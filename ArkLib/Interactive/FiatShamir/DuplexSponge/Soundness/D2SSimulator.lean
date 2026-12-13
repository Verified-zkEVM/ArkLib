/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.Backtrack
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Compiler

/-!
# The duplex-sponge simulator of the soundness hybrids

The simulator answers public hash and permutation queries lazily. A fresh forward query whose
input is the honest input of a squeeze key (`honestSqueezeInput`) not yet programmed receives the
rate block that a *block oracle* assigns to that key and a uniform capacity. Every other fresh
answer is uniform. Cached answers are returned unchanged.

The block oracle is abstract. The hybrids answer it with fresh uniform blocks, with blocks of
cached uniform challenge words, or with blocks of encoded challenges of the target Fiat–Shamir
oracle. `challengeWordBlock` turns a challenge word oracle into a block oracle.

The squeeze-key parser follows the recorded permutation chain with BackTrack, recovers the salt
and encoded prover messages by replaying the sponge cursors, and checks the resulting key by
honest evaluation. `Codec.parse` supplies the concrete partial inverse of each prover
message encoder. No existence test over possible protocol transcripts selects the key.
The remaining `noncomputable` declarations use classical equality to compare arbitrary
interaction-tree keys in the programmed-key cache.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Section 5.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  {δ : Nat} {protocol : ProtocolSpec}

/-- The block oracle: one rate block for each squeeze key. -/
def squeezeBlockSpec (StmtIn U : Type) [SpongeSize U] (δ : Nat) (protocol : ProtocolSpec) :
    OracleSpec (SqueezeKey StmtIn U δ protocol) :=
  fun _ => Vector U (SpongeSize.R U)

/-- Recover a squeeze key by BackTrack and cursor replay, rejecting malformed encodings. -/
def parseSqueezeKey (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (input : CanonicalSpongeState U) :
    Option (SqueezeKey StmtIn U δ protocol) :=
  recoverSqueezeKey codec table input

/-- Recompose a state from a rate block and a capacity segment. -/
def joinSpongeState (rate : Vector U (SpongeSize.R U)) (capacity : Vector U (SpongeSize.C U)) :
    CanonicalSpongeState U :=
  (rate ++ capacity).cast (SpongeSize.R_plus_C_eq_N U)

omit [SpongeUnit U] [DecidableEq U] in
/-- Joining a rate block and a capacity segment is a bijection onto states. -/
theorem joinSpongeState_bijective :
    Function.Bijective (Function.uncurry (joinSpongeState (U := U))) := by
  constructor
  · rintro ⟨r, c⟩ ⟨r', c'⟩ h
    have h' := congrArg Vector.toList h
    simp only [Function.uncurry_apply_pair, joinSpongeState, Vector.toList_cast,
      Vector.toList_append] at h'
    obtain ⟨hr, hc⟩ := List.append_inj h' (by simp)
    rw [Vector.toList_inj] at hr hc
    rw [hr, hc]
  · intro v
    exact ⟨(v.rateSegment, v.capacitySegment), CanonicalSpongeState.rate_capacity_recompose v⟩

/-- The simulator state: the table of sampled answers and the programmed forward edges. -/
structure SimulatorState (StmtIn U : Type) [SpongeSize U] (δ : Nat) (protocol : ProtocolSpec) where
  table : SpongeTable StmtIn U := []
  programmed : List (SqueezeKey StmtIn U δ protocol × CanonicalSpongeState U) := []

/-- The source oracles of the simulator: the block oracle and private uniform coins. -/
abbrev SimulatorSource (StmtIn U : Type) [SpongeSize U] (δ : Nat) (protocol : ProtocolSpec) :=
  OracleComp (squeezeBlockSpec StmtIn U δ protocol + unifSpec)

section Handlers

variable [∀ n, SampleableType (Vector U n)]

/-- Uniform vector drawn from the private coins. -/
def simulatorUniform (n : Nat) : SimulatorSource StmtIn U δ protocol (Vector U n) :=
  liftComp ($ᵗ (Vector U n)) _

/-- The simulator's hash answer: cached, or a uniform capacity. -/
def simulatorHash (stmt : StmtIn) :
    StateT (SimulatorState StmtIn U δ protocol) (SimulatorSource StmtIn U δ protocol)
      (Vector U (SpongeSize.C U)) := do
  let state ← get
  match state.table.hashLookup stmt with
  | some value => pure value
  | none => do
      let value ← StateT.lift (simulatorUniform (SpongeSize.C U))
      set { state with table := .hash stmt value :: state.table }
      pure value

/-- The simulator's inverse answer: cached, or a uniform input. -/
def simulatorInverse (output : CanonicalSpongeState U) :
    StateT (SimulatorState StmtIn U δ protocol) (SimulatorSource StmtIn U δ protocol)
      (CanonicalSpongeState U) := do
  let state ← get
  match state.table.inverseLookup output with
  | some input => pure input
  | none => do
      let input ← StateT.lift (simulatorUniform (SpongeSize.N U))
      set { state with table := .inverse input output :: state.table }
      pure input

/-- The squeeze key parsed at a fresh input, unless that key is already programmed. -/
noncomputable def freshSqueezeKey (codec : Codec protocol U)
    (state : SimulatorState StmtIn U δ protocol) (input : CanonicalSpongeState U) :
    Option (SqueezeKey StmtIn U δ protocol) := by
  classical
  exact (parseSqueezeKey codec state.table input).filter
    fun key => !(state.programmed.any fun entry => decide (entry.1 = key))

/-- The simulator's forward answer. A fresh input whose parsed squeeze key is not yet
programmed gets that key's rate block and a uniform capacity; any other fresh input gets a
uniform output. Each key is therefore programmed at most once. -/
noncomputable def simulatorForward (codec : Codec protocol U) (input : CanonicalSpongeState U) :
    StateT (SimulatorState StmtIn U δ protocol) (SimulatorSource StmtIn U δ protocol)
      (CanonicalSpongeState U) := do
  let state ← get
  match state.table.forwardLookup input with
  | some output => pure output
  | none =>
      match freshSqueezeKey codec state input with
      | some key => do
          let rate ← StateT.lift
            (query (spec := squeezeBlockSpec StmtIn U δ protocol + unifSpec) (.inl key))
          let capacity ← StateT.lift (simulatorUniform (SpongeSize.C U))
          let output := joinSpongeState rate capacity
          set { state with
            table := .forward input output :: state.table
            programmed := (key, output) :: state.programmed }
          pure output
      | none => do
          let output ← StateT.lift (simulatorUniform (SpongeSize.N U))
          set { state with table := .forward input output :: state.table }
          pure output

/-- The simulator as a handler of the public duplex-sponge oracle. -/
noncomputable def simulatorImpl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (SimulatorState StmtIn U δ protocol) (SimulatorSource StmtIn U δ protocol)) where
  toFun
  | .inl stmt => simulatorHash stmt
  | .inr (.inl input) => simulatorForward codec input
  | .inr (.inr output) => simulatorInverse output

end Handlers

/-! ## Challenge-word block oracles -/

/-- The challenge-word oracle: for a statement, salt and challenge node, a challenge together
with an encoded word of the codec's length at that node. -/
def challengeWordSpec (StmtIn U : Type) (δ : Nat) {protocol : ProtocolSpec}
    (codec : Codec protocol U) :
    OracleSpec (StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :=
  fun key => Move plainRoles (key.2.2.val.position protocol) ×
    Vector U (codec.challengeSize key.2.2)

/-- The rate block of a squeeze key read from its challenge word. Units past the end of the word
are uniform padding. -/
def challengeWordBlock [∀ n, SampleableType (Vector U n)] (codec : Codec protocol U) :
    QueryImpl (squeezeBlockSpec StmtIn U δ protocol)
      (OracleComp (challengeWordSpec StmtIn U δ codec + unifSpec)) where
  toFun key := do
    let answer ← query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
      (.inl (key.stmt, key.salt, key.node))
    let units := answer.2.toList.drop (key.block * SpongeSize.R U)
    let pad ← liftComp ($ᵗ (Vector U (SpongeSize.R U))) _
    pure (Vector.ofFn fun i => (units ++ pad.toList).getD i.val 0)

end Interactive.DuplexSponge
