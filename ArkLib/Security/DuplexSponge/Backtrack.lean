/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Security.DuplexSponge.Trace

/-!
# BackTrack on finite hash and permutation traces

The backward scan follows permutation predecessors to a hash anchor [CO25, §5.2].
Each output shares its capacity with the next input. A chain certificate allows a pair
recorded in either direction [CO25, Definition 5.3]. The executable scan restricts its
search to pairs first recorded by forward queries.

An inverse query can supply a competing predecessor by choosing an input with the target
capacity. Such a match need not involve a collision between two oracle answers. The scan
uses the direction of the first query to exclude these candidates before checking for forks.

## Main definitions

* `BacktrackSequence` certifies a chain's hash anchor, recorded edges and capacity linkage.
* `linearScanBackwards` performs the bounded predecessor scan.
* `backtrackChain` builds the forward-first index and scans with fuel `trace.length + 1`.

The compiler parses the recovered units. Predecessor lookup enumerates the table entries.
The running time in [CO25, Eq. (13)] assumes logarithmic lookups. The backward scan would
need an index by output capacity that also detects conflicting predecessors.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

open OracleComp OracleSpec

namespace DuplexSpongeFS.Backtrack

open DSTraceStorage

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]

section CoreDefinitions

/-- A chain ending at `state`. The hash of `stmt` supplies the first input capacity.
Each recorded permutation changes the capacity and supplies the next input capacity. -/
structure BacktrackSequence (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (state : CanonicalSpongeState U) where
  /-- The statement whose hash anchors the chain. -/
  stmt : StmtIn
  /-- Permutation inputs in order, followed by the target state. -/
  inputState : List (CanonicalSpongeState U)
  /-- Permutation outputs in order. -/
  outputState : List (CanonicalSpongeState U)

  /-- Each output has a following input. -/
  inputState_length_eq_outputState_length_succ : inputState.length = outputState.length + 1

  /-- The final input is the target state. -/
  last_inputState_eq_state : inputState[inputState.length - 1] = state

  /-- The trace records a hash query that supplies the initial capacity. -/
  hash_in_trace : ⟨.inl stmt, (Vector.drop inputState[0] (SpongeSize.R U))⟩ ∈ trace

  /-- The trace records each permutation pair in at least one direction. -/
  permute_or_inv_in_trace : ∀ i : Fin outputState.length,
    ⟨.inr (.inl inputState[i]), outputState[i]⟩ ∈ trace
    ∨ ⟨.inr (.inr outputState[i]), inputState[i]⟩ ∈ trace

  /-- Each output shares its capacity with the next input. -/
  capacitySegment_output_eq_input : ∀ i : Fin outputState.length,
    outputState[i].capacitySegment = inputState[i.val + 1].capacitySegment

  /-- Each pair changes the capacity. -/
  capacitySegment_input_ne_output : ∀ i : Fin outputState.length,
    inputState[i].capacitySegment ≠ outputState[i].capacitySegment

/-- The flattened sequence of states: `[s_{in,0}, s_{out,0}, s_{in,1}, s_{out,1}, ..., s]`. -/
def BacktrackSequence.flattenStateSequence
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {state : CanonicalSpongeState U}
    (seq : BacktrackSequence trace state) : List (CanonicalSpongeState U) :=
  (seq.inputState.zip seq.outputState).foldr (fun p acc => p.1 :: p.2 :: acc) [state]

/-- Supplied finite family `S_BT(tr, s)` of hash-anchored
backtracking sequences ending at `s`. Distinct members with the same statement form an
antichain under sublist inclusion of their flattened states. This internal condition does
not assert global maximality or enumerate all valid sequences; the family may be empty. -/
structure BacktrackSequenceFamily (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (state : CanonicalSpongeState U) where
  /-- `S_BT(tr, s)` — finite set of backtrack sequences. -/
  seqFamily : Finset (BacktrackSequence trace state)
  /-- Internal antichain condition: distinct members with the same statement cannot have
  one flattened state list included as a sublist of the other. -/
  maximality : ∀ s ∈ seqFamily, ∀ s' ∈ seqFamily, s ≠ s' →
    ¬ (s.stmt = s'.stmt ∧ s.flattenStateSequence.Sublist s'.flattenStateSequence)

/-- `S_BT(tr,s)` family of backtracking sequences. -/
abbrev S_BT
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (state : CanonicalSpongeState U) :=
  BacktrackSequenceFamily trace state

omit [SpongeUnit U] in
/-- Extensionality for `BacktrackSequence`: two sequences are equal once their three data fields
(`stmt`, `inputState`, `outputState`) agree.  The remaining fields are `Prop`-valued, so they are
equal by proof irrelevance. -/
@[ext]
lemma BacktrackSequence.ext
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {state : CanonicalSpongeState U}
    {s₁ s₂ : BacktrackSequence trace state}
    (hstmt : s₁.stmt = s₂.stmt)
    (hin : s₁.inputState = s₂.inputState)
    (hout : s₁.outputState = s₂.outputState) : s₁ = s₂ := by
  cases s₁; cases s₂
  simp only at hstmt hin hout
  subst hstmt; subst hin; subst hout
  rfl

end CoreDefinitions

section BacktrackProcedure

variable [DecidableEq StmtIn] [DecidableEq U] {T_H T_P : Type}
    [LawfulTraceNablaImpl T_H T_P StmtIn U]

section S_BT_BacktrackComputation

/-- Collect distinct permutation pairs whose output capacity matches `nextInputCap`.
The scan separately checks for repeated capacities. -/
def predecessorCandidates
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (nextInputCap : Vector U (SpongeSize.C U)) :
    List (CanonicalSpongeState U × CanonicalSpongeState U) := by
  exact ((TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p).filterMap fun pair =>
    let stateOut := pair.2
    if stateOut.capacitySegment = nextInputCap then some pair else none).dedup

/-! ### Detecting forks in the predecessor scan -/

/-- Three-way classification of lookup results, used to detect scan-time forks. -/
inductive LookupResult (α : Type _) where
  | noMatch
  | unique (a : α)
  | conflict

/-- Distinguish a missing match, a single match and a conflict. -/
def classifyLookup {α : Type _} (xs : List α) : LookupResult α :=
  match xs with
  | [] => .noMatch
  | [a] => .unique a
  | _ :: _ :: _ => .conflict

/-- Collect distinct statements whose hash supplied the initial capacity of the chain. -/
def hashAnchorCandidates
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (cap : Vector U (SpongeSize.C U)) : List StmtIn := by
  classical
  exact ((TraceTableOps.entries (V := Vector U (SpongeSize.C U)) trΔ.h).filterMap fun pair =>
    if pair.2 = cap then some pair.1 else none).dedup

/-- Membership in the list of predecessor candidates. -/
lemma mem_predecessorCandidates_iff (trΔ : TraceNabla T_H T_P StmtIn U)
    (cap : Vector U (SpongeSize.C U))
    (pair : CanonicalSpongeState U × CanonicalSpongeState U) :
    pair ∈ predecessorCandidates trΔ cap ↔
      pair ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p ∧
        pair.2.capacitySegment = cap := by
  classical
  simp only [predecessorCandidates, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, hEq⟩
    split at hEq
    · next hcap => exact ⟨(Option.some.inj hEq) ▸ hq, by rw [← Option.some.inj hEq]; exact hcap⟩
    · exact absurd hEq (by simp)
  · rintro ⟨hmem, hcap⟩
    exact ⟨pair, hmem, by rw [ite_eq_left hcap]⟩

/-- Membership in the list of possible hash anchors. -/
lemma mem_hashAnchorCandidates_iff (trΔ : TraceNabla T_H T_P StmtIn U)
    (cap : Vector U (SpongeSize.C U)) (stmt : StmtIn) :
    stmt ∈ hashAnchorCandidates trΔ cap ↔
      (stmt, cap) ∈ TraceTableOps.entries (V := Vector U (SpongeSize.C U)) trΔ.h := by
  classical
  simp only [hashAnchorCandidates, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, hEq⟩
    split at hEq
    · next hcap => rw [← Option.some.inj hEq, ← hcap]; simpa using hq
    · exact absurd hEq (by simp)
  · intro hmem
    exact ⟨(stmt, cap), hmem, by simp⟩

/-! ### Helper lemmas connecting `trΔ.h`/`trΔ.p` entries to the original `trace`

The key insight: `toMultiSet_ofEntries` equates public-entry and abstract membership, while
`mem_toMultiSet_insert_iff` says each fold step preserves old pairs and represents the current
pair. Induction therefore connects table membership back to an original trace entry. -/

/-- An intermediate data structure representing a partially constructed backtrack sequence.
It carries all incremental properties of a valid chain from `head` to
`targetState`, without the hash anchor. This allows us to construct the sequence
iteratively via prepending (`::`), making structural induction proofs trivial. -/
structure PartialBacktrackSequence (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (head targetState : CanonicalSpongeState U) where
  inputState : List (CanonicalSpongeState U)
  outputState : List (CanonicalSpongeState U)

  inputState_length_eq_outputState_length_succ : inputState.length = outputState.length + 1

  first_inputState_eq_head : inputState.head? = some head
  last_inputState_eq_state : inputState[inputState.length - 1]'(by omega) = targetState

  permute_or_inv_in_trace : ∀ i : Fin outputState.length,
    ⟨.inr (.inl inputState[i]), outputState[i]⟩ ∈ trace
    ∨ ⟨.inr (.inr outputState[i]), inputState[i]⟩ ∈ trace

  capacitySegment_output_eq_input : ∀ i : Fin outputState.length,
    outputState[i].capacitySegment = inputState[i.val + 1].capacitySegment

  capacitySegment_input_ne_output : ∀ i : Fin outputState.length,
    inputState[i].capacitySegment ≠ outputState[i].capacitySegment

def emptyPartialSequence (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (targetState : CanonicalSpongeState U) :
    PartialBacktrackSequence trace targetState targetState :=
  { inputState := [targetState]
    outputState := []
    inputState_length_eq_outputState_length_succ := rfl
    first_inputState_eq_head := rfl
    last_inputState_eq_state := rfl
    permute_or_inv_in_trace := by intro i; exact i.elim0
    capacitySegment_output_eq_input := by intro i; exact i.elim0
    capacitySegment_input_ne_output := by intro i; exact i.elim0 }

def prependPartialSequence
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (targetState seq_head : CanonicalSpongeState U)
    (s_in s_out : CanonicalSpongeState U)
    (seq : PartialBacktrackSequence trace seq_head targetState)
    (hMatch : s_out.capacitySegment = seq_head.capacitySegment)
    (hEntry : ⟨.inr (.inl s_in), s_out⟩ ∈ trace ∨ ⟨.inr (.inr s_out), s_in⟩ ∈ trace)
    (hNoLoop : s_in.capacitySegment ≠ s_out.capacitySegment) :
    PartialBacktrackSequence trace s_in targetState :=
  { inputState := s_in :: seq.inputState
    outputState := s_out :: seq.outputState
    inputState_length_eq_outputState_length_succ := by
      have h := seq.inputState_length_eq_outputState_length_succ
      simp [h]
    first_inputState_eq_head := rfl
    last_inputState_eq_state := by
      cases seq with
      | mk inputState outputState hLen hFirst hLast hTrace hCapOut hCapIn =>
          cases inputState with
          | nil =>
              simp at hLen
          | cons a tail =>
              exact hLast
    permute_or_inv_in_trace := by
      intro i
      match i with
      | ⟨0, h⟩ => exact hEntry
      | ⟨i' + 1, h⟩ =>
          have hi' : i' < seq.outputState.length := by
            have hl : (s_out :: seq.outputState).length = seq.outputState.length + 1 := rfl
            omega
          exact seq.permute_or_inv_in_trace ⟨i', hi'⟩
    capacitySegment_output_eq_input := by
      intro i
      match i with
      | ⟨0, h⟩ =>
          cases seq with
          | mk inputState outputState hLen hFirst hLast hTrace hCapOut hCapIn =>
              cases inputState with
              | nil =>
                  simp at hLen
              | cons a tail =>
                  have ha : a = seq_head := Option.some.inj hFirst
                  have hc : (s_in :: a :: tail)[1] = seq_head := ha
                  rw [hc]
                  exact hMatch
      | ⟨i' + 1, h⟩ =>
          have hi' : i' < seq.outputState.length := by
            have hl : (s_out :: seq.outputState).length = seq.outputState.length + 1 := rfl
            omega
          exact seq.capacitySegment_output_eq_input ⟨i', hi'⟩
    capacitySegment_input_ne_output := by
      intro i
      match i with
      | ⟨0, h⟩ => exact hNoLoop
      | ⟨i' + 1, h⟩ =>
          have hi' : i' < seq.outputState.length := by
            have hl : (s_out :: seq.outputState).length = seq.outputState.length + 1 := rfl
            omega
          exact seq.capacitySegment_input_ne_output ⟨i', hi'⟩ }

def completeBacktrackSequence
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (targetState head : CanonicalSpongeState U)
    (stmt : StmtIn)
    (seq : PartialBacktrackSequence trace head targetState)
    (hHash : ⟨.inl stmt, (Vector.drop head (SpongeSize.R U))⟩ ∈ trace) :
    BacktrackSequence trace targetState :=
  { stmt := stmt
    inputState := seq.inputState
    outputState := seq.outputState
    inputState_length_eq_outputState_length_succ := seq.inputState_length_eq_outputState_length_succ
    last_inputState_eq_state := by
      have h := seq.last_inputState_eq_state
      exact h
    hash_in_trace := by
      cases seq with
      | mk inputState outputState hLen hFirst hLast hTrace hCapOut hCapIn =>
          cases inputState with
          | nil =>
              simp at hLen
          | cons a tail =>
              have ha : a = head := Option.some.inj hFirst
              have ht : (a :: tail)[0]'(by omega) = head := ha
              have ht2 : (a :: tail)[0] = head := ht
              rw [ht2]
              exact hHash
    permute_or_inv_in_trace := seq.permute_or_inv_in_trace
    capacitySegment_output_eq_input := seq.capacitySegment_output_eq_input
    capacitySegment_input_ne_output := seq.capacitySegment_input_ne_output }

/-! ### Bridge lemmas: `classifyLookup` + `filterMap` → entry membership -/

omit [SpongeSize U] in
lemma classifyLookup_filterMap_singleton_mem {α β : Type _} [DecidableEq β]
    (l : List α) (f : α → Option β) (b : β)
    (h : classifyLookup (l.filterMap f).dedup = .unique b) :
    ∃ a ∈ l, f a = some b := by
  have hs : (l.filterMap f).dedup = [b] := by
    match he : (l.filterMap f).dedup with
    | [] | _ :: _ :: _ => simp [he, classifyLookup] at h
    | [a] => simpa [he, classifyLookup] using h
  exact List.mem_filterMap.mp (List.mem_dedup.mp (hs ▸ List.mem_singleton_self b))

lemma hash_unique_mem_entries
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (cap : Vector U (SpongeSize.C U))
    (stmt : StmtIn)
    (h : classifyLookup (hashAnchorCandidates trΔ cap) = .unique stmt) :
    (stmt, cap) ∈ TraceTableOps.entries (V := Vector U (SpongeSize.C U)) trΔ.h := by
  unfold hashAnchorCandidates at h
  classical
  have ⟨pair, hMem, hEq⟩ := classifyLookup_filterMap_singleton_mem
      (TraceTableOps.entries (V := Vector U (SpongeSize.C U)) trΔ.h)
      (fun pair => if pair.2 = cap then some pair.1 else none) stmt h
  rcases pair with ⟨x, c⟩
  split at hEq <;> simp_all

lemma pred_unique_mem_and_cap
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (cap : Vector U (SpongeSize.C U))
    (s_in s_out : CanonicalSpongeState U)
    (h : classifyLookup (predecessorCandidates trΔ cap) = .unique (s_in, s_out)) :
    (s_in, s_out) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p ∧
      s_out.capacitySegment = cap := by
  unfold predecessorCandidates at h
  classical
  have ⟨pair, hMem, hEq⟩ := classifyLookup_filterMap_singleton_mem
      (TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p)
      (fun pair => if pair.2.capacitySegment = cap then some pair else none) (s_in, s_out) h
  split at hEq
  · next hCap =>
      injection hEq with hInj; subst hInj
      exact ⟨hMem, hCap.symm ▸ rfl⟩
  · contradiction

/-- Output of a linear backwards scan: either a fork was detected, or the scan terminated
with an optional BacktrackSequence. -/
inductive LinearScanResult (trace : QueryLog (duplexSpongeOracle StmtIn U))
  (targetState : CanonicalSpongeState U) where
  | forkErr
  | noResult
  | done (seq : BacktrackSequence trace targetState)

/-- Follow unique predecessors from `currentState`, prepending each to `acc`. If there is no
predecessor, look for a hash anchor. A conflict or a repeated capacity in `vCap` returns
`.forkErr`. Each recursive call consumes one unit of `fuel`. -/
def linearScanBackwards
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    (fuel : Nat) (currentState targetState : CanonicalSpongeState U)
    (vCap : List (Vector U (SpongeSize.C U)))
    (acc : PartialBacktrackSequence trace currentState targetState) :
    LinearScanResult trace targetState :=
  match fuel with
  | 0 => .noResult
  | fuel' + 1 =>
    match hClsPred : classifyLookup (predecessorCandidates (T_P := T_P) (U := U) trΔ
      currentState.capacitySegment) with
    | .noMatch =>
        match hClsHash : classifyLookup (hashAnchorCandidates (T_H := T_H) (T_P := T_P)
          (StmtIn := StmtIn) (U := U) trΔ currentState.capacitySegment) with
        | .noMatch => .noResult
        | .unique stmt =>
            -- Found unique anchor `h`: sequence is complete
            have hHash : ⟨.inl stmt, (Vector.drop currentState (SpongeSize.R U))⟩ ∈ trace := by
              have hMem : (stmt, currentState.capacitySegment) ∈
                TraceTableOps.entries (V := Vector U (SpongeSize.C U)) trΔ.h :=
                hash_unique_mem_entries trΔ currentState.capacitySegment stmt hClsHash
              exact h_trΔ.1 _ _ hMem
            .done (completeBacktrackSequence trace targetState currentState stmt acc hHash)
        | .conflict => .forkErr -- `L_h` collision → `E_fork`
    | .unique pred =>
        let s_in := pred.1
        let s_out := pred.2
        if hNoLoop : s_in.capacitySegment = s_out.capacitySegment then
          .forkErr -- Self-loop → `E_inv`
        else
          have hNoLoop' : s_in.capacitySegment ≠ s_out.capacitySegment := hNoLoop
          if s_in.capacitySegment ∈ vCap then
            .forkErr -- Cycle detected
          else
            have hMatch : s_out.capacitySegment = currentState.capacitySegment :=
              (pred_unique_mem_and_cap trΔ currentState.capacitySegment s_in s_out hClsPred).2
            have hEntry : ⟨.inr (.inl s_in), s_out⟩ ∈ trace ∨
              ⟨.inr (.inr s_out), s_in⟩ ∈ trace := by
              have hMem : (s_in, s_out) ∈
                TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p :=
                (pred_unique_mem_and_cap trΔ currentState.capacitySegment s_in s_out hClsPred).1
              exact h_trΔ.2 _ _ hMem
            let acc' := prependPartialSequence trace targetState currentState
              s_in s_out acc hMatch hEntry hNoLoop'
            linearScanBackwards trace trΔ h_trΔ fuel' s_in targetState
              (s_in.capacitySegment :: vCap) acc'
    | .conflict => .forkErr -- `L_p` collision → `E_fork`

end S_BT_BacktrackComputation

/-- Recover the hash-anchored chain ending at `state` by scanning the
forward-first trace index. Conflicting predecessors and capacity cycles return `err`.
Missing anchors and exhausted fuel return `noResult`. The result contains the recorded states,
which the protocol-specific replay parses into a salt and prover-message prefix. -/
def backtrackChain
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (trΔ : TraceNabla T_H T_P StmtIn U) (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    (state : CanonicalSpongeState U) : ExperimentOutput (BacktrackSequence trace state) :=
  match linearScanBackwards trace
      { trΔ with p := buildForwardPermutationIndex trace trΔ.p } h_trΔ.forwardIndex
      (trace.length + 1) state state [state.capacitySegment] (emptyPartialSequence trace state) with
  | .forkErr => .err
  | .noResult => .noResult
  | .done seq => .some seq

/-! ## Correctness on an indexed chain -/

variable {trace : QueryLog (duplexSpongeOracle StmtIn U)}

/-- `HonestScanPrefix tr_∇ 𝕩 rem cur` — the `BackTrack` backwards scan starting at `cur` walks
exactly the pair list `rem` (nearest predecessor first) and anchors at the hash entry of `𝕩`.

This is the reusable shape of an **honest duplex-sponge chain** as `BackTrack` sees it:
`rem = [(s_{m-1}, s_{out,m-1}), …, (s_0, s_{out,0})]` lists the reconstructed permutation steps
from the queried state back to the chain start `s_0`, whose capacity is the one returned by the
statement hash query `h(𝕩)`.

Consumers build this from their own sponge invariant: the honest execution issues
`h(𝕩)` once, then a linear sequence of permutation queries whose output capacity is the
next input capacity, so each `predecessorCandidates` lookup along the chain is a singleton and the
lookup at the start is empty. -/
inductive HonestScanPrefix (trΔ : TraceNabla T_H T_P StmtIn U) (stmt : StmtIn) :
    List (CanonicalSpongeState U × CanonicalSpongeState U) → CanonicalSpongeState U → Prop where
  /-- Chain start: no permutation predecessor, and a unique hash anchor carrying `𝕩`. -/
  | anchor {cur : CanonicalSpongeState U}
      (hNoPred : predecessorCandidates trΔ cur.capacitySegment = [])
      (hHash : hashAnchorCandidates trΔ cur.capacitySegment = [stmt]) :
      HonestScanPrefix trΔ stmt [] cur
  /-- One reconstructed permutation step `(s_in, s_out)` with `s_out.cap = cur.cap`, unique in
  `tr_∇.p` and loop-free (`s_in.cap ≠ s_out.cap`). -/
  | step {cur s_in s_out : CanonicalSpongeState U}
      {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
      (hPred : predecessorCandidates trΔ cur.capacitySegment = [(s_in, s_out)])
      (hNoLoop : s_in.capacitySegment ≠ s_out.capacitySegment)
      (hRest : HonestScanPrefix trΔ stmt rem s_in) :
      HonestScanPrefix trΔ stmt ((s_in, s_out) :: rem) cur

/-- A hash-anchored path in the supplied index, listed nearest predecessor first.
Unlike `HonestScanPrefix`, this mathematical relation requires only membership: it neither
assumes unique lookups nor executes a search. Competing paths and overlapping anchors are allowed.
The forward-first index determines which permutation edges are eligible. -/
inductive AnchoredChain (trΔ : TraceNabla T_H T_P StmtIn U) (stmt : StmtIn) :
    List (CanonicalSpongeState U × CanonicalSpongeState U) → CanonicalSpongeState U → Prop where
  | anchor {cur : CanonicalSpongeState U}
      (hHash : stmt ∈ hashAnchorCandidates trΔ cur.capacitySegment) :
      AnchoredChain trΔ stmt [] cur
  | step {cur s_in s_out : CanonicalSpongeState U}
      {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
      (hPred : (s_in, s_out) ∈ predecessorCandidates trΔ cur.capacitySegment)
      (hNoLoop : s_in.capacitySegment ≠ s_out.capacitySegment)
      (hRest : AnchoredChain trΔ stmt rem s_in) :
      AnchoredChain trΔ stmt ((s_in, s_out) :: rem) cur

/-- The executable scan's stronger certificate supplies an anchored path. -/
lemma HonestScanPrefix.anchoredChain
    {trΔ : TraceNabla T_H T_P StmtIn U} {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {state : CanonicalSpongeState U} (h : HonestScanPrefix trΔ stmt rem state) :
    AnchoredChain trΔ stmt rem state := by
  induction h with
  | anchor _ hHash => exact .anchor (by rw [hHash]; simp)
  | step hPred hLoop _ ih => exact .step (by rw [hPred]; simp) hLoop ih

/-- The input-state list `[s_0, …, s_m]` reconstructed by a `HonestScanPrefix rem state`
in forward order, from the chain start to the queried state. -/
def HonestScanPrefix.inputStates
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (state : CanonicalSpongeState U) : List (CanonicalSpongeState U) :=
  (rem.map Prod.fst).reverse ++ [state]

/-- The output-state list `[s_{out,0}, …, s_{out,m-1}]` reconstructed by a
`HonestScanPrefix rem state` in forward order. -/
def HonestScanPrefix.outputStates
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U)) :
    List (CanonicalSpongeState U) :=
  (rem.map Prod.snd).reverse

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
@[simp] lemma HonestScanPrefix.inputStates_length
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (state : CanonicalSpongeState U) :
    (HonestScanPrefix.inputStates rem state).length = rem.length + 1 := by
  simp [HonestScanPrefix.inputStates]

omit [DecidableEq StmtIn] [DecidableEq U] [SpongeUnit U] in
@[simp] lemma HonestScanPrefix.outputStates_length
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U)) :
    (HonestScanPrefix.outputStates (U := U) rem).length = rem.length := by
  simp [HonestScanPrefix.outputStates]

omit [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U] in
lemma classifyLookup_of_eq_nil {α : Type _} {xs : List α} (h : xs = []) :
    classifyLookup xs = .noMatch := by subst h; rfl

omit [SpongeSize U] [DecidableEq StmtIn] [DecidableEq U] in
lemma classifyLookup_of_eq_singleton {α : Type _} {xs : List α} {a : α} (h : xs = [a]) :
    classifyLookup xs = .unique a := by subst h; rfl

/-- The backwards linear scan follows an `HonestScanPrefix` to the end and returns the
reconstructed `BacktrackSequence`, for **any** starting accumulator. -/
lemma linearScanBackwards_done_of_honestScanPrefix
    {trΔ : TraceNabla T_H T_P StmtIn U} (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    {state : CanonicalSpongeState U} {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    {cur : CanonicalSpongeState U}
    (hchain : HonestScanPrefix trΔ stmt rem cur) :
    ∀ {fuel : ℕ}, rem.length < fuel →
    ∀ {vCap : List (Vector U (SpongeSize.C U))},
      (∀ p ∈ rem, p.1.capacitySegment ∉ vCap) →
      (rem.map fun p => p.1.capacitySegment).Nodup →
    ∀ acc : PartialBacktrackSequence trace cur state,
      ∃ seq : BacktrackSequence trace state,
        linearScanBackwards trace trΔ h_trΔ fuel cur state vCap acc = .done seq ∧
        seq.stmt = stmt ∧
        seq.inputState = (rem.map Prod.fst).reverse ++ acc.inputState ∧
        seq.outputState = (rem.map Prod.snd).reverse ++ acc.outputState := by
  induction hchain with
  | @anchor cur hNoPred hHash =>
      intro fuel hfuel vCap _ _ acc
      obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hcp : classifyLookup (predecessorCandidates (T_H := T_H) trΔ cur.capacitySegment)
          = .noMatch :=
        classifyLookup_of_eq_nil
          hNoPred
      have hch : classifyLookup (hashAnchorCandidates (T_P := T_P) trΔ cur.capacitySegment)
          = .unique stmt :=
        classifyLookup_of_eq_singleton
          hHash
      simp only [linearScanBackwards]
      split <;> rename_i heq <;> rw [hcp] at heq <;> cases heq
      split <;> rename_i heq <;> rw [hch] at heq <;> cases heq
      exact ⟨_, rfl, rfl, by simp [completeBacktrackSequence],
        by simp [completeBacktrackSequence]⟩
  | @step cur s_in s_out rem hPred hNoLoop hRest ih =>
      intro fuel hfuel vCap hFresh hNodup acc
      obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hcp : classifyLookup (predecessorCandidates (T_H := T_H) trΔ cur.capacitySegment)
          = .unique (s_in, s_out) :=
        classifyLookup_of_eq_singleton
          hPred
      have hmem : s_in.capacitySegment ∉ vCap := hFresh (s_in, s_out) (List.mem_cons_self ..)
      have hNodupCons :
          (s_in.capacitySegment :: rem.map fun p => p.1.capacitySegment).Nodup := by
        exact hNodup
      have hNodup' : (rem.map fun p => p.1.capacitySegment).Nodup := hNodupCons.of_cons
      have hFresh' : ∀ p ∈ rem, p.1.capacitySegment ∉ s_in.capacitySegment :: vCap := by
        intro p hp hmem'
        rcases List.mem_cons.mp hmem' with h | h
        · exact (List.nodup_cons.mp hNodupCons).1
            (h ▸ List.mem_map_of_mem (f := fun p => p.1.capacitySegment) hp)
        · exact hFresh p (List.mem_cons_of_mem _ hp) h
      have hfuel' : rem.length < fuel' := by simp only [List.length_cons] at hfuel; omega
      simp only [linearScanBackwards]
      split <;> rename_i heq <;> rw [hcp] at heq <;> cases heq
      simp only [dite_eq_right hNoLoop, ite_eq_right hmem]
      obtain ⟨seq, h1, h2, h3, h4⟩ := ih hfuel' hFresh' hNodup' _
      exact ⟨seq, h1, h2, by rw [h3]; simp [prependPartialSequence],
        by rw [h4]; simp [prependPartialSequence]⟩

/-- Starting at the target with an empty accumulator and `vCap = [state.cap]`, the scan
reconstructs an indexed honest chain `rem` in full. -/
lemma linearScanBackwards_top_of_honestScanPrefix
    {trΔ : TraceNabla T_H T_P StmtIn U} (h_trΔ : trΔ.IsSubsetOfQueryLog trace)
    {state : CanonicalSpongeState U} {stmt : StmtIn}
    {rem : List (CanonicalSpongeState U × CanonicalSpongeState U)}
    (hchain : HonestScanPrefix trΔ stmt rem state)
    {depthBound : ℕ} (hfuel : rem.length < depthBound)
    (hFresh : ∀ p ∈ rem, p.1.capacitySegment ≠ state.capacitySegment)
    (hNodup : (rem.map fun p => p.1.capacitySegment).Nodup) :
    ∃ seq : BacktrackSequence trace state,
      linearScanBackwards trace trΔ h_trΔ depthBound state state [state.capacitySegment]
          (emptyPartialSequence trace state) = .done seq ∧
      seq.stmt = stmt ∧
      seq.inputState = HonestScanPrefix.inputStates rem state ∧
      seq.outputState = HonestScanPrefix.outputStates rem := by
  obtain ⟨seq, h1, h2, h3, h4⟩ :=
    linearScanBackwards_done_of_honestScanPrefix h_trΔ hchain hfuel
      (vCap := [state.capacitySegment])
      (fun p hp hmem => hFresh p hp (List.mem_singleton.mp hmem)) hNodup
      (emptyPartialSequence trace state)
  refine ⟨seq, h1, h2, ?_, ?_⟩
  · rw [h3]; simp [HonestScanPrefix.inputStates, emptyPartialSequence]
  · rw [h4]; simp [HonestScanPrefix.outputStates, emptyPartialSequence]

end BacktrackProcedure

end DuplexSpongeFS.Backtrack
