/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Security.DuplexSponge.Backtrack
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.SpongeTable

/-!
# Recovering verifier-message keys from a permutation trace

BackTrack first follows recorded forward-first permutation edges backwards to a hash anchor.
It then replays the sponge cursors forwards to recover the salt and encoded prover messages.
The codec's parser (`Codec.parse`) selects the corresponding branches of the interaction tree. Each
recovered key is checked by replaying `honestSqueezeInput` against the supplied table.

## Main definitions

* `SpongeTable.toQueryLog` converts the newest-first table to a chronological query log.
* `recoverSqueezeKey` recovers a key by scanning the trace and parsing the recorded units.

## Main results

* `honestSqueezeInput_of_recoverSqueezeKey` checks every returned key against the table.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Section 5.2.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS DSTraceStorage

variable {StmtIn U : Type} [SpongeSize U]

/-- The sampled-answer table as a chronological query log, preserving forward/inverse tags. -/
def SpongeTable.toQueryLog (table : SpongeTable StmtIn U) :
    QueryLog (duplexSpongeOracle StmtIn U) :=
  table.reverse.map fun
    | .hash stmt capacity => ⟨.inl stmt, capacity⟩
    | .forward input output => ⟨.inr (.inl input), output⟩
    | .inverse input output => ⟨.inr (.inr output), input⟩

variable [SpongeUnit U] [DecidableEq U]

/-- State of the forward cursor replay. The inputs include the final unanswered permutation
query; the outputs contain only the recorded replies preceding that query. -/
structure BacktrackReplay (U : Type) [SpongeSize U] [SpongeUnit U] where
  sponge : CanonicalDuplexSponge U
  inputs : List (CanonicalSpongeState U)
  outputs : List (CanonicalSpongeState U)

namespace BacktrackReplay

/-- Consume one recorded permutation edge, checking its entire input state. -/
def permute (replay : BacktrackReplay U) : Option (BacktrackReplay U) := do
  let input ← replay.inputs.head?
  guard (input = replay.sponge.state)
  let output ← replay.outputs.head?
  pure { replay with
    sponge := { replay.sponge with state := output }
    inputs := replay.inputs.tail
    outputs := replay.outputs.tail }

/-- Recover one absorbed unit from the next recorded input, permuting first when the rate
is full. The operation advances the absorb cursor and resets the squeeze cursor to `r`. -/
def absorbUnit (replay : BacktrackReplay U) : Option (U × BacktrackReplay U) := do
  let replay ←
    if replay.sponge.absorbPos = SpongeSize.R U then do
      let next ← replay.permute
      pure { next with sponge := { next.sponge with absorbPos := 0 } }
    else pure replay
  let recorded ← replay.inputs.head?
  let symbol := recorded[replay.sponge.absorbPos]
  let sponge : CanonicalDuplexSponge U :=
    { state := replay.sponge.state.set replay.sponge.absorbPos symbol
      absorbPos := replay.sponge.absorbPos + 1
      squeezePos := Fin.last (SpongeSize.R U) }
  pure (symbol, { replay with sponge := sponge })

/-- Recover an absorb's units from the recorded inputs, advancing the actual absorb cursor.
Empty input preserves both cursors. -/
def absorb : (length : Nat) → BacktrackReplay U → Option (Vector U length × BacktrackReplay U)
  | 0, replay => some (#v[], replay)
  | length + 1, replay => do
      let (symbol, next) ← replay.absorbUnit
      let (rest, final) ← absorb length next
      pure (rest.insertIdx 0 symbol, final)

/-- Find the unanswered permutation call within a verifier message, or finish replaying the
message. The left result is its zero-based permutation-call index; the right result continues
with the next protocol node. -/
def squeeze : Nat → Nat → BacktrackReplay U → Option (Nat ⊕ BacktrackReplay U)
  | 0, _, replay => some (.inr replay)
  | length + 1, block, replay => do
      let replay := { replay with sponge := { replay.sponge with absorbPos := 0 } }
      if replay.sponge.squeezePos = SpongeSize.R U then
        if replay.outputs.isEmpty then
          guard (replay.inputs = [replay.sponge.state])
          pure (.inl block)
        else do
          let next ← replay.permute
          squeeze length (block + 1)
            { next with sponge := { next.sponge with squeezePos := 1 } }
      else
        squeeze length block
          { replay with
            sponge := { replay.sponge with squeezePos := replay.sponge.squeezePos + 1 } }

end BacktrackReplay

/-- Replay the interaction tree using the recovered message encodings. Verifier messages select
its unique receiver branch; they need no decoded value to identify later prover-message nodes. -/
def recoverVerifierNode : (protocol : ProtocolSpec) → (codec : Codec protocol U) →
    BacktrackReplay U → Option (ChallengeNode plainRoles protocol × Nat)
  | .pure _, _, _ => none
  | .liftBind (.message X) rest, codec, replay => do
      let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
      let (encoded, next) ← replay.absorb (codec.messageSize root)
      let message ← codec.parse root encoded
      guard (codec.encode root message = encoded)
      let (node, block) ← recoverVerifierNode (rest message) (codec.child message) next
      pure (⟨.inr ⟨message, node.val⟩, node.property⟩, block)
  | .liftBind (.challenge C) rest, codec, replay => do
      let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
      match ← replay.squeeze (codec.challengeSize root) 0 with
      | .inl block => pure (root, block)
      | .inr next => do
          let (node, block) ← recoverVerifierNode (rest ()) (codec.child ()) next
          pure (⟨.inr ⟨(), node.val⟩, node.property⟩, block)

variable [DecidableEq StmtIn] {δ : Nat} {protocol : ProtocolSpec}

/-- Parse the salt and protocol path carried by a concrete backward-chain certificate. -/
def parseBacktrackChain (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (input : CanonicalSpongeState U)
    (chain : Backtrack.BacktrackSequence table.toQueryLog input) :
    Option (SqueezeKey StmtIn U δ protocol) := do
  let capacity ← table.hashLookup chain.stmt
  let start : CanonicalDuplexSponge U :=
    { state := ((Vector.replicate (SpongeSize.R U) (0 : U)) ++ capacity).cast (by simp)
      absorbPos := 0
      squeezePos := Fin.last (SpongeSize.R U) }
  let replay : BacktrackReplay U := ⟨start, chain.inputState, chain.outputState⟩
  let (salt, next) ← replay.absorb δ
  let (node, block) ← recoverVerifierNode protocol codec next
  pure ⟨chain.stmt, salt, node, block⟩

/-- **[CO25, §5.2]** Scan backwards and parse the recovered chain. Conflicting predecessors
remain an error, distinct from finding no parseable verifier-message boundary. -/
def backtrackSqueezeKey (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (input : CanonicalSpongeState U) :
    ExperimentOutput (SqueezeKey StmtIn U δ protocol) :=
  let trace := table.toQueryLog
  let index := ListBacked.DefaultTraceDelta.ofQueryLog (U := U) trace
  match Backtrack.backtrackChain trace index (TraceNabla.ofQueryLog_isSubset trace) input with
  | .err => .err
  | .noResult => .noResult
  | .some chain => match parseBacktrackChain codec table input chain with
    | none => .noResult
    | some key => .some key

/-- The optional candidate used by the block hybrids; a scan error also yields no candidate. -/
def recoverSqueezeKeyCandidate (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (input : CanonicalSpongeState U) :
    Option (SqueezeKey StmtIn U δ protocol) :=
  match backtrackSqueezeKey codec table input with
  | .some key => some key
  | _ => none

/-- Recover a candidate with BackTrack and check its complete honest sponge evaluation. -/
def recoverSqueezeKey (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (input : CanonicalSpongeState U) :
    Option (SqueezeKey StmtIn U δ protocol) :=
  (recoverSqueezeKeyCandidate codec table input).filter fun key =>
    decide (honestSqueezeInput codec table key = some input)

/-- Every returned key reconstructs the queried permutation input under the supplied table. -/
theorem honestSqueezeInput_of_recoverSqueezeKey (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) (h : recoverSqueezeKey codec table input = some key) :
    honestSqueezeInput codec table key = some input := by
  unfold recoverSqueezeKey at h
  exact of_decide_eq_true ((Option.filter_eq_some_iff.mp h).2)

end Interactive.DuplexSponge
