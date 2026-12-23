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

The trace translator runs BackTrack at each recorded forward query. A recovered
first squeeze input identifies a statement, salt and verifier-message node. LookAhead reads the
recorded successor chain and samples any missing rate blocks. Its answer is memoized by that key
and decoded before being emitted as a canonical FS query.

The translator preserves ambient entries and the source tags of emitted entries in order.
Repeated queries at a recovered first squeeze input emit repeated entries with the same
memoized word. BackTrack conflicts and failed LookAhead calls abort. The translator skips
sponge entries without a parseable first squeeze boundary.

## Main definitions

* `occurrenceTable` preserves the query directions used by BackTrack.
* `forwardTable` keeps hash and forward-permutation occurrences for LookAhead.
* `lookupOrLookAhead` samples a word once per recovered key.
* `d2sTrace` translates the tagged log by concrete backward and forward scans.

## Main statements

* `d2sTrace_queryKeys_of_mem_support` preserves recovered query order, tags and multiplicity.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Section 5.5.2.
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

/-- All sponge occurrences, newest first. Inverse queries remain available to decide which
query direction first created each edge during BackTrack. -/
def occurrenceTable (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)) :
    SpongeTable StmtIn U :=
  (log.filterMap fun (_, entry) => match entry with
    | ⟨.inr q, answer⟩ => some (SpongeTableEntry.ofQuery q answer)
    | _ => none).reverse

/-- Hash and forward occurrences for LookAhead. Inverse answers do not supply successor
blocks, but their original occurrences remain in `occurrenceTable` for BackTrack. -/
def forwardTable (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)) :
    SpongeTable StmtIn U :=
  (occurrenceTable log).filter fun
    | .inverse _ _ => false
    | _ => true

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

/-- Translate the combined tagged prover and verifier log. The whole source
log determines first-occurrence directions for BackTrack; only hash and forward entries supply
the LookAhead table. The output preserves the order of source occurrences. -/
def d2sTrace (codec : Codec protocol U)
    (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)) :
    OptionT (OracleComp (Unit →ₒ U))
      (TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol)) := do
  let occurrences := occurrenceTable log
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
        match backtrackSqueezeKey (δ := δ) codec occurrences input with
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
  have hgo : ∀ (remaining : TaggedLog Tag ambient) (occurrences table : SpongeTable StmtIn U)
      (memo : Memo StmtIn U δ codec),
      d2sTrace.go codec occurrences table
        (remaining.map fun (tag, entry) => (tag, ⟨.inl entry.1, entry.2⟩)) memo =
        pure (remaining.map fun (tag, entry) => (tag, ⟨.inl entry.1, entry.2⟩)) := by
    intro remaining
    induction remaining with
    | nil => intros; rfl
    | cons head rest ih =>
      intros
      simp [d2sTrace.go, ih]
  exact hgo log _ _ []

/-- Query keys emitted by D2STrace, with their original tags and occurrence order.
Only first-block squeeze boundaries emit verifier-message keys; no deduplication is performed. -/
def recoveredQueryKeys (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U)) :
    List (Tag × (ambient + targetSpec StmtIn U δ protocol).Domain) :=
  log.filterMap fun (tag, entry) => match entry with
    | ⟨.inl q, _⟩ => some (tag, .inl q)
    | ⟨.inr (.inr (.inl input)), _⟩ =>
      match backtrackSqueezeKey (δ := δ) codec occurrences input with
      | .some key => if key.block = 0 then some (tag, .inr (key.stmt, key.salt, key.node)) else none
      | _ => none
    | _ => none

/-- Every successful scan emits exactly the recovered query keys, including repeated keys and
caller tags. This statement holds for every possible result of the private-coin queries. -/
private theorem d2sTrace_go_queryKeys_of_mem_support (codec : Codec protocol U)
    (occurrences table : SpongeTable StmtIn U)
    (remaining : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (memo : Memo StmtIn U δ codec)
    (translated : TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol))
    (h : some translated ∈ support (d2sTrace.go codec occurrences table remaining memo).run) :
    translated.map (fun (tag, entry) => (tag, entry.1)) =
      recoveredQueryKeys codec occurrences remaining := by
  induction remaining generalizing memo translated with
  | nil =>
    simp only [d2sTrace.go, OptionT.run_pure, support_pure, Set.mem_singleton_iff,
      Option.some.injEq] at h
    subst translated
    rfl
  | cons entry remaining ih =>
    rcases entry with ⟨tag, ⟨q | stmt | input | output, answer⟩⟩
    · simp only [d2sTrace.go, OptionT.run_bind, Option.elimM, OptionT.run_pure,
        mem_support_bind_iff] at h
      obtain ⟨result, hresult, h⟩ := h
      cases result with
      | none => simp at h
      | some translated' =>
        simp only [Option.elim_some, support_pure, Set.mem_singleton_iff,
          Option.some.injEq] at h
        subst translated
        simpa only [List.map_cons, recoveredQueryKeys, List.filterMap_cons] using
          congrArg ((tag, Sum.inl q) :: ·) (ih memo translated' hresult)
    · exact ih memo translated h
    · simp only [d2sTrace.go] at h
      cases hkey : backtrackSqueezeKey (δ := δ) codec occurrences input with
      | err => simp [hkey] at h
      | noResult =>
        simp only [hkey] at h
        simpa [recoveredQueryKeys, hkey] using ih memo translated h
      | some key =>
        by_cases hblock : key.block = 0
        · simp only [hkey, hblock, ne_eq, not_true_eq_false, ite_false,
            OptionT.run_bind, Option.elimM, OptionT.run_pure, mem_support_bind_iff] at h
          obtain ⟨result, hresult, h⟩ := h
          cases result with
          | none => simp at h
          | some pair =>
            simp only [Option.elim_some, mem_support_bind_iff] at h
            obtain ⟨result, hresult, h⟩ := h
            cases result with
            | none => simp at h
            | some translated' =>
              simp only [Option.elim_some, support_pure, Set.mem_singleton_iff,
                Option.some.injEq] at h
              subst translated
              simpa [recoveredQueryKeys, hkey, hblock] using
                congrArg ((tag, Sum.inr (key.stmt, key.salt, key.node)) :: ·)
                  (ih pair.2 translated' hresult)
        · simp only [hkey, hblock, ne_eq, not_false_eq_true, ite_true] at h
          simpa [recoveredQueryKeys, hkey, hblock] using ih memo translated h
    · exact ih memo translated h


/-- Every successful D2STrace run preserves the order, tags and multiplicity of recovered query
keys, for every possible private-coin outcome. -/
theorem d2sTrace_queryKeys_of_mem_support (codec : Codec protocol U)
    (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (translated : TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol))
    (h : some translated ∈ support (d2sTrace codec log).run) :
    translated.map (fun (tag, entry) => (tag, entry.1)) =
      recoveredQueryKeys codec (occurrenceTable log) log :=
  d2sTrace_go_queryKeys_of_mem_support codec (occurrenceTable log) (forwardTable log)
    log [] translated h

end Interactive.DuplexSponge.TraceTransform
