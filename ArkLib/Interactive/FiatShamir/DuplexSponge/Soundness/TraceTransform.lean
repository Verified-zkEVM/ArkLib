/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.D2SQuery
public import Mathlib.Data.List.Sigma

/-!
# Translating duplex-sponge query logs

**[CO25, §5.5]** The trace translator runs BackTrack at each recorded forward query. A recovered
first squeeze input identifies a statement, salt and verifier-message node. LookAhead reads the
recorded successor chain and samples any missing rate blocks. Its answer is memoized by that key
and decoded before being emitted as a canonical FS query.

Ambient entries and the source tags of emitted entries are preserved in order. Repeated forward
queries emit repeated translated entries, reusing the same memoized word. BackTrack conflicts and
failed LookAhead calls abort; entries without a parseable first squeeze boundary are omitted.

## Main definitions

* `forwardTable` keeps hash and forward-permutation occurrences from a mixed query log.
* `lookupOrLookAhead` samples a word once per recovered key.
* `d2sTrace` translates the tagged log by concrete backward and forward scans.
-/

@[expose] public section

namespace Interactive.DuplexSponge.TraceTransform

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS DSTraceStorage

variable {ι StmtIn U Tag : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}

/-- The source log with explicit caller-supplied tags, such as prover or verifier. -/
abbrev TaggedLog (Tag : Type) {κ : Type} (spec : OracleSpec κ) :=
  List (Tag × Sigma spec)

/-- Hash and forward occurrences, newest first. Inverse-query occurrences are excluded from
both BackTrack and LookAhead. -/
def forwardTable (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)) :
    SpongeTable StmtIn U :=
  (log.filterMap fun (_, entry) => match entry with
    | ⟨.inr (.inl stmt), capacity⟩ => some (.hash stmt capacity)
    | ⟨.inr (.inr (.inl input)), output⟩ => some (.forward input output)
    | _ => none).reverse

/-- Canonical verifier-message queries keyed by statement, salt and interaction-tree node. -/
def targetSpec (StmtIn U : Type) (δ : Nat) (protocol : ProtocolSpec) :
    OracleSpec (StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :=
  fun key => Move plainRoles (key.2.2.val.position protocol)

/-- Stored encoded verifier messages. The list lookup uses complete keys, including their node. -/
abbrev Memo (StmtIn U : Type) (δ : Nat) {protocol : ProtocolSpec} (codec : Codec protocol U) :=
  List ((key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol) ×
    Vector U (codec.challengeSize key.2.2))

variable [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Reuse a stored word or run LookAhead, sampling only the unrecorded suffix. -/
def lookupOrLookAhead (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (input : CanonicalSpongeState U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (memo : Memo StmtIn U δ codec) :
    OptionT (OracleComp (Unit →ₒ U))
      (Vector U (codec.challengeSize key.2.2) × Memo StmtIn U δ codec) := do
  match memo.dlookup key with
  | some word => pure (word, memo)
  | none =>
    let index := ListBacked.DefaultTraceDelta.ofQueryLog table.toQueryLog
    match ← liftM (Lookahead.lookAhead index.p input (codec.challengeSize key.2.2)) with
    | .err | .noResult => failure
    | .some word => pure (word, memo ++ [⟨key, word⟩])

/-- **[CO25, §5.5.2]** Translate the combined tagged prover and verifier log. The whole source
log supplies the scan table, while the output preserves the order of source occurrences. -/
def d2sTrace (codec : Codec protocol U)
    (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)) :
    OptionT (OracleComp (Unit →ₒ U))
      (TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol)) := do
  let table := forwardTable log
  let rec go (remaining : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
      (memo : Memo StmtIn U δ codec) :
      OptionT (OracleComp (Unit →ₒ U))
        (TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol)) := do
    match remaining with
    | [] => pure []
    | (tag, entry) :: rest =>
      match entry with
      | ⟨.inl q, answer⟩ =>
        pure ((tag, ⟨.inl q, answer⟩) :: (← go rest memo))
      | ⟨.inr (.inr (.inl input)), _⟩ =>
        match backtrackSqueezeKey (δ := δ) codec table input with
        | .err => failure
        | .noResult => go rest memo
        | .some recovered =>
          if recovered.block ≠ 0 then go rest memo else do
            let key := (recovered.stmt, recovered.salt, recovered.node)
            let (word, memo) ← lookupOrLookAhead codec table input key memo
            let answer := codec.decode recovered.node word
            pure ((tag, ⟨.inr key, answer⟩) :: (← go rest memo))
      | _ => go rest memo
  go log []

/-- Repeated recovered keys return their stored word and leave the memo unchanged. -/
theorem lookupOrLookAhead_of_cached (codec : Codec protocol U)
    (table : SpongeTable StmtIn U) (input : CanonicalSpongeState U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (memo : Memo StmtIn U δ codec) (word : Vector U (codec.challengeSize key.2.2))
    (h : memo.dlookup key = some word) :
    lookupOrLookAhead codec table input key memo = pure (word, memo) := by
  simp [lookupOrLookAhead, h]

/-- A log consisting solely of ambient queries is passed through, including all its tags. -/
theorem d2sTrace_ambient (codec : Codec protocol U)
    (log : TaggedLog Tag ambient) :
    d2sTrace (StmtIn := StmtIn) (δ := δ) codec
      (log.map fun (tag, entry) => (tag, ⟨.inl entry.1, entry.2⟩)) =
      pure (log.map fun (tag, entry) => (tag, ⟨.inl entry.1, entry.2⟩)) := by
  have hgo : ∀ (remaining : TaggedLog Tag ambient) (table : SpongeTable StmtIn U)
      (memo : Memo StmtIn U δ codec),
      d2sTrace.go codec table
        (remaining.map fun (tag, entry) => (tag, ⟨.inl entry.1, entry.2⟩)) memo =
        pure (remaining.map fun (tag, entry) => (tag, ⟨.inl entry.1, entry.2⟩)) := by
    intro remaining
    induction remaining with
    | nil => intros; rfl
    | cons head rest ih =>
      intros
      simp [d2sTrace.go, ih]
  exact hgo log _ []

end Interactive.DuplexSponge.TraceTransform
