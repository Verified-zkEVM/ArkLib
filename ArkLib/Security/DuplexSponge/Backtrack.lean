/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Security.DuplexSponge.Trace

/-!
# BackTrack on finite hash and permutation traces

**[CO25, §5.2]** The backward scan follows recorded capacity predecessors to a hash anchor.
It distinguishes a missing predecessor from conflicting predecessors and rejects capacity cycles.
Only forward-created permutation edges participate in predecessor recovery; an inverse-created
edge must not supply a competing predecessor at an adversary-chosen capacity.

## Main definitions

* `BacktrackSequence` certifies a chain's hash anchor, recorded edges and capacity linkage.
* `BacktrackSequence.Index` records the first query occurrence supporting each edge.
* `linearScanBackwards` performs the bounded predecessor scan.
* `backtrackChain` builds the forward-first index and scans with fuel `trace.length + 1`.

Protocol-dependent parsing of the recovered units belongs to the compiler's soundness layer.
-/

@[expose] public section

open OracleComp OracleSpec

namespace DuplexSpongeFS.Backtrack

open DSTraceStorage

variable {StmtIn U : Type} [SpongeUnit U] [SpongeSize U]

section CoreDefinitions
/-- **[CO25, Definition 5.3]** A backtracking sequence (Definition 5.3) for a given
  hash-duplex-sponge oracle trace `tr` and final permutation state `s` consists of the following
  data:
- An input statement `𝕩`
- A list `inputState = [sᵢₙ, ...]` of input states
- A list `outputState = [sₒᵤₜ, ...]` of output states

subject to the following conditions:
- The last of the input states is the given final state
- There is one more input state than output state
- The statement is queried with the hash, and returns the capacity of the first input state
  `(hash, 𝕩, inputState[0].capacitySegment) ∈ tr` -/
structure BacktrackSequence (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (state : CanonicalSpongeState U) where
  /-- `𝕩^(k) ∈ {0,1}^≤n` — input statement for this backtracking sequence. -/
  stmt : StmtIn
  /-- `[s_{in,0}^(k), …, s_{in,m_k}^(k)]` — input permutation states of the chain; length
  `m_k + 1`. -/
  inputState : List (CanonicalSpongeState U)
  /-- `[s_{out,0}^(k), …, s_{out,m_k-1}^(k)]` — output permutation states; one shorter than
  inputs. -/
  outputState : List (CanonicalSpongeState U)

  /-- `|inputState| = |outputState| + 1` -/
  inputState_length_eq_outputState_length_succ : inputState.length = outputState.length + 1

  /-- `inputState[m_k] = s` — last input equals the given final state.
    [CO25, Def 5.3, condition (a)]. -/
  last_inputState_eq_state : inputState[inputState.length - 1] = state

  /-- `(h, 𝕩, inputState[0].capacitySegment) ∈ tr` — hash query anchors capacity.
    [CO25, Def 5.3, condition (b)]. -/
  hash_in_trace : ⟨.inl stmt, (Vector.drop inputState[0] (SpongeSize.R U))⟩ ∈ trace

  /-- **input-output states agree with p**: For all `ι < m_k`, either
    `(p, s_{in,ι}, s_{out,ι}) ∈ tr` or `(p⁻¹, s_{out,ι}, s_{in,ι}) ∈ tr`.
    [CO25, Def 5.3, condition (c)]. -/
  permute_or_inv_in_trace : ∀ i : Fin outputState.length,
    ⟨.inr (.inl inputState[i]), outputState[i]⟩ ∈ trace
    ∨ ⟨.inr (.inr outputState[i]), inputState[i]⟩ ∈ trace

  /-- **the capacity segment is shared across queries**: `s_{C,out,ι} = s_{C,in,ι+1}`
    for all `ι < m_k`. [CO25, Def 5.3, condition (d)]. -/
  capacitySegment_output_eq_input : ∀ i : Fin outputState.length,
    outputState[i].capacitySegment = inputState[i.val + 1].capacitySegment

  /-- **no “loops” across query and answer capacity segments**: `s_{C,in,ι} ≠ s_{C,out,ι}`
    for all `ι < m_k`. [CO25, Def 5.3, condition (e)]. -/
  capacitySegment_input_ne_output : ∀ i : Fin outputState.length,
    inputState[i].capacitySegment ≠ outputState[i].capacitySegment

noncomputable section

/-- The flattened sequence of states: `[s_{in,0}, s_{out,0}, s_{in,1}, s_{out,1}, ..., s]`. -/
def BacktrackSequence.flattenStateSequence
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {state : CanonicalSpongeState U}
    (seq : BacktrackSequence trace state) : List (CanonicalSpongeState U) :=
  (seq.inputState.zip seq.outputState).foldr (fun p acc => p.1 :: p.2 :: acc) [state]

noncomputable def matchesEntry
    (entry x : (t : (duplexSpongeOracle StmtIn U).Domain) ×
      (duplexSpongeOracle StmtIn U).Range t) : Bool := by
  classical
  exact decide (x = entry)

noncomputable def matchesEitherEntry
    (entryA entryB x : (t : (duplexSpongeOracle StmtIn U).Domain) ×
      (duplexSpongeOracle StmtIn U).Range t) : Bool := by
  classical
  exact decide (x = entryA ∨ x = entryB)

/-- First-occurrence index of an entry in a trace. -/
def firstOccurrenceIndex
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (entry : (t : (duplexSpongeOracle StmtIn U).Domain) ×
      (duplexSpongeOracle StmtIn U).Range t)
    (hEntry : entry ∈ trace) : Fin trace.length := by
  classical
  exact ⟨trace.findIdx (matchesEntry entry), List.findIdx_lt_length_of_exists
    ⟨entry, hEntry, by simp [matchesEntry]⟩⟩

/-- First-occurrence index of EITHER entryA or entryB in a trace. -/
def firstOccurrenceOfEither
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (entryA entryB : (t : (duplexSpongeOracle StmtIn U).Domain) ×
      (duplexSpongeOracle StmtIn U).Range t)
    (hEntry : entryA ∈ trace ∨ entryB ∈ trace) : Fin trace.length := by
  classical
  exact ⟨trace.findIdx (matchesEitherEntry entryA entryB),
    List.findIdx_lt_length_of_exists (by
      rcases hEntry with hA | hB
      · exact ⟨entryA, hA, by simp [matchesEitherEntry]⟩
      · exact ⟨entryB, hB, by simp [matchesEitherEntry]⟩)⟩

/-- **[CO25, Definition 5.4]** First-occurrence indices `(j_h; j₀, …, jₘ)` for one
backtracking sequence. Indices are zero-based; `jₘ = trace.length` denotes the upcoming query. -/
def BacktrackSequence.Index (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (state : CanonicalSpongeState U) (seq : BacktrackSequence trace state) :
    Fin trace.length × (Fin seq.inputState.length → Fin (trace.length + 1)) := by
    classical
    have hInputStateNonempty : 0 < seq.inputState.length := by
      rw [seq.inputState_length_eq_outputState_length_succ]
      exact Nat.succ_pos _
    let inputState0 : CanonicalSpongeState U := -- first permutation state after the hash query
      seq.inputState[0]' hInputStateNonempty
    -- Get first occurrence indices of queries
    let firstHashQueryIdx : Fin trace.length :=
      firstOccurrenceIndex (StmtIn := StmtIn) (U := U)
        trace
        ⟨.inl seq.stmt, (Vector.drop inputState0 (SpongeSize.R U))⟩
        seq.hash_in_trace
    -- tight occurence index function for inner permutation query pairs `(s_{in,i},s_{out,i})`
    let permQueryIdxFunc : Fin seq.outputState.length → Fin trace.length := fun i =>
      let inputIdx : Fin seq.inputState.length := ⟨i.1, by
        have hi : i.1 < seq.outputState.length + 1 := Nat.lt_succ_of_lt i.2
        rw [seq.inputState_length_eq_outputState_length_succ]; exact hi⟩
      firstOccurrenceOfEither (trace := trace)
        (entryA := ⟨.inr (.inl seq.inputState[inputIdx]), seq.outputState[i]⟩)
        (entryB := ⟨.inr (.inr seq.outputState[i]), seq.inputState[inputIdx]⟩)
        (hEntry := seq.permute_or_inv_in_trace (i := i))
    -- simple utility for mapping indices from smaller Fin to larger Fin
    let embedTraceFinIdx : Fin trace.length → Fin (trace.length + 1) :=
      fun j => ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    exact (firstHashQueryIdx, fun (pairIdx: Fin (seq.inputState.length)) =>
      if h : pairIdx.1 < seq.outputState.length then
        embedTraceFinIdx (permQueryIdxFunc ⟨pairIdx.1, h⟩) -- inner pairs
      else
        ⟨trace.length, Nat.lt_succ_self trace.length⟩) -- last pair

/-! ### First-occurrence / `Index` specification lemmas

These expose what `BacktrackSequence.Index` computes: the hash-query index points at the hash
anchor entry (and is the first such occurrence), and each permutation-step index points at one of
the two query forms `(p, s_in, s_out)` / `(p⁻¹, s_out, s_in)` (and is the first occurrence of
either form).  Downstream (Lemmas 5.12/5.14/5.16) these "first occurrence" facts are what place
the representative into the base trace `tr̄`. -/

section IndexSpec

variable {trace : QueryLog (duplexSpongeOracle StmtIn U)}
  {state : CanonicalSpongeState U}

omit [SpongeUnit U] in
/-- `firstOccurrenceIndex` indexes the given entry. -/
lemma firstOccurrenceIndex_get
    (entry : (t : (duplexSpongeOracle StmtIn U).Domain) ×
      (duplexSpongeOracle StmtIn U).Range t) (hEntry : entry ∈ trace) :
    trace.get (firstOccurrenceIndex trace entry hEntry) = entry := by
  classical
  rw [List.get_eq_getElem]
  have h := of_decide_eq_true (List.findIdx_getElem (xs := trace)
    (p := matchesEntry entry)
    (w := (firstOccurrenceIndex trace entry hEntry).isLt))
  with_unfolding_all exact h

omit [SpongeUnit U] in
/-- No earlier position than `firstOccurrenceIndex` carries the entry. -/
lemma firstOccurrenceIndex_not_mem_take
    (entry : (t : (duplexSpongeOracle StmtIn U).Domain) ×
      (duplexSpongeOracle StmtIn U).Range t) (hEntry : entry ∈ trace) :
    entry ∉ trace.take (firstOccurrenceIndex trace entry hEntry).val := by
  classical
  intro hmem
  simpa [matchesEntry] using
    (List.false_of_mem_take_findIdx (p := matchesEntry entry) hmem)

omit [SpongeUnit U] in
/-- `firstOccurrenceOfEither` indexes one of the two entries. -/
lemma firstOccurrenceOfEither_get
    (entryA entryB : (t : (duplexSpongeOracle StmtIn U).Domain) ×
      (duplexSpongeOracle StmtIn U).Range t)
    (hEntry : entryA ∈ trace ∨ entryB ∈ trace) :
    trace.get (firstOccurrenceOfEither trace entryA entryB hEntry) = entryA ∨
    trace.get (firstOccurrenceOfEither trace entryA entryB hEntry) = entryB := by
  classical
  rw [List.get_eq_getElem]
  have h := of_decide_eq_true (List.findIdx_getElem (xs := trace)
    (p := matchesEitherEntry entryA entryB)
    (w := (firstOccurrenceOfEither trace entryA entryB hEntry).isLt))
  with_unfolding_all exact h

omit [SpongeUnit U] in
/-- No earlier position than `firstOccurrenceOfEither` carries either entry. -/
lemma firstOccurrenceOfEither_not_mem_take
    (entryA entryB : (t : (duplexSpongeOracle StmtIn U).Domain) ×
      (duplexSpongeOracle StmtIn U).Range t)
    (hEntry : entryA ∈ trace ∨ entryB ∈ trace) :
    entryA ∉ trace.take (firstOccurrenceOfEither trace entryA entryB hEntry).val ∧
    entryB ∉ trace.take (firstOccurrenceOfEither trace entryA entryB hEntry).val := by
  classical
  constructor <;> intro hmem <;>
    simpa [matchesEitherEntry] using
      (List.false_of_mem_take_findIdx (p := matchesEitherEntry entryA entryB) hmem)

omit [SpongeUnit U] in
/-- The hash-query index `j_h` of a sequence indexes the hash anchor entry. -/
lemma BacktrackSequence.Index_fst_get (seq : BacktrackSequence trace state)
    (hpos : 0 < seq.inputState.length) :
    trace.get (BacktrackSequence.Index trace state seq).1
      = ⟨.inl seq.stmt, Vector.drop (seq.inputState[0]'hpos) (SpongeSize.R U)⟩ :=
  firstOccurrenceIndex_get _ seq.hash_in_trace

omit [SpongeUnit U] in
/-- The hash anchor entry of a sequence does not occur before its `j_h` index. -/
lemma BacktrackSequence.Index_fst_not_mem_take (seq : BacktrackSequence trace state)
    (hpos : 0 < seq.inputState.length) :
    (⟨.inl seq.stmt, Vector.drop (seq.inputState[0]'hpos) (SpongeSize.R U)⟩ :
      duplexSpongeTraceEntry)
        ∉ trace.take ((BacktrackSequence.Index trace state seq).1).val :=
  firstOccurrenceIndex_not_mem_take _ seq.hash_in_trace

omit [SpongeUnit U] in
/-- The value of the permutation-step index reduces to the first occurrence of either query form. -/
lemma BacktrackSequence.Index_snd_val (seq : BacktrackSequence trace state)
    (i : Fin seq.outputState.length) (hi : (i : ℕ) < seq.inputState.length) :
    ((BacktrackSequence.Index trace state seq).2 ⟨i.val, hi⟩).val
      = (firstOccurrenceOfEither trace
          ⟨.inr (.inl seq.inputState[i.val]), seq.outputState[i.val]⟩
          ⟨.inr (.inr seq.outputState[i.val]), seq.inputState[i.val]⟩
          (seq.permute_or_inv_in_trace i)).val := by
  classical
  simp only [BacktrackSequence.Index]
  rw [dite_eq_left i.isLt]
  rfl

omit [SpongeUnit U] in
/-- Each permutation-step index `j_ι` indexes one of the two query forms of the step. -/
lemma BacktrackSequence.Index_snd_getElem? (seq : BacktrackSequence trace state)
    (i : Fin seq.outputState.length) (hi : (i : ℕ) < seq.inputState.length) :
    (trace)[((BacktrackSequence.Index trace state seq).2 ⟨i.val, hi⟩).val]?
        = some ⟨.inr (.inl seq.inputState[i.val]), seq.outputState[i.val]⟩ ∨
    (trace)[((BacktrackSequence.Index trace state seq).2 ⟨i.val, hi⟩).val]?
        = some ⟨.inr (.inr seq.outputState[i.val]), seq.inputState[i.val]⟩ := by
  classical
  have hval := BacktrackSequence.Index_snd_val (trace := trace) (state := state) seq i hi
  have hb : (firstOccurrenceOfEither trace
      ⟨.inr (.inl seq.inputState[i.val]), seq.outputState[i.val]⟩
      ⟨.inr (.inr seq.outputState[i.val]), seq.inputState[i.val]⟩
      (seq.permute_or_inv_in_trace i)).val < trace.length :=
    (firstOccurrenceOfEither trace _ _ (seq.permute_or_inv_in_trace i)).isLt
  rcases firstOccurrenceOfEither_get (trace := trace)
      ⟨.inr (.inl seq.inputState[i.val]), seq.outputState[i.val]⟩
      ⟨.inr (.inr seq.outputState[i.val]), seq.inputState[i.val]⟩
      (seq.permute_or_inv_in_trace i) with h | h <;>
    rw [List.get_eq_getElem] at h
  · exact Or.inl (by rw [hval, List.getElem?_eq_getElem hb, h])
  · exact Or.inr (by rw [hval, List.getElem?_eq_getElem hb, h])

omit [SpongeUnit U] in
/-- Past the last permutation step, the index function returns `|trace|` (the "current state"
sentinel). -/
lemma BacktrackSequence.Index_snd_eq_length (seq : BacktrackSequence trace state)
    {k : ℕ} (hk : seq.outputState.length ≤ k) (hki : k < seq.inputState.length) :
    ((BacktrackSequence.Index trace state seq).2 ⟨k, hki⟩).val = trace.length := by
  classical
  simp only [BacktrackSequence.Index]
  rw [dite_eq_right (by omega)]

omit [SpongeUnit U] in
/-- Neither query form of step `ι` occurs before its `j_ι` index. -/
lemma BacktrackSequence.Index_snd_not_mem_take (seq : BacktrackSequence trace state)
    (i : Fin seq.outputState.length) (hi : (i : ℕ) < seq.inputState.length) :
    (⟨.inr (.inl seq.inputState[i.val]), seq.outputState[i.val]⟩ : duplexSpongeTraceEntry)
        ∉ trace.take ((BacktrackSequence.Index trace state seq).2 ⟨i.val, hi⟩).val ∧
    (⟨.inr (.inr seq.outputState[i.val]), seq.inputState[i.val]⟩ : duplexSpongeTraceEntry)
        ∉ trace.take ((BacktrackSequence.Index trace state seq).2 ⟨i.val, hi⟩).val := by
  rw [BacktrackSequence.Index_snd_val]
  exact firstOccurrenceOfEither_not_mem_take _ _ (seq.permute_or_inv_in_trace i)

end IndexSpec

/-- **[CO25, Definition 5.3]** Supplied finite family `S_BT(tr, s)` of hash-anchored
backtracking sequences ending at `s`. Distinct members with the same statement form an
antichain under sublist inclusion of their flattened states. This internal condition does
not assert global maximality or enumerate all valid sequences; the family may be empty. -/
structure BacktrackSequenceFamily (trace : QueryLog (duplexSpongeOracle StmtIn U))
    (state : CanonicalSpongeState U) where
  /-- `S_BT(tr, s)` — finite set of backtrack sequences [CO25, Def 5.3]. -/
  seqFamily : Finset (BacktrackSequence trace state)
  /-- Internal antichain condition: distinct members with the same statement cannot have
  one flattened state list included as a sublist of the other. -/
  maximality : ∀ s ∈ seqFamily, ∀ s' ∈ seqFamily, s ≠ s' →
    ¬ (s.stmt = s'.stmt ∧ s.flattenStateSequence.Sublist s'.flattenStateSequence)

/-- **[CO25, Definition 5.3]** `S_BT(tr,s)` family of backtracking sequences. -/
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

/-- **[CO25, Definition 5.4]** Index list payload attached to one sequence. -/
abbrev BacktrackIndexList
    (trace : QueryLog (duplexSpongeOracle StmtIn U))
    {state : CanonicalSpongeState U}
    (seq : BacktrackSequence trace state) :=
  Fin trace.length × (Fin seq.inputState.length → Fin (trace.length + 1))

open Classical in
/-- **[CO25, Definition 5.4]** `J_BT(tr,s)` — the image of `S_BT(tr,s)` under
`BacktrackSequence.Index`. Every sequence in `S_BT` is paired with its unique index list; no
sequence is omitted. -/
def J_BT
    {trace : QueryLog (duplexSpongeOracle StmtIn U)}
    {state : CanonicalSpongeState U}
    (family : BacktrackSequenceFamily trace state) :
    Finset (Sigma fun seq : BacktrackSequence trace state => BacktrackIndexList trace seq) :=
  family.seqFamily.image (fun seq => ⟨seq, BacktrackSequence.Index trace state seq⟩)

end
end CoreDefinitions

section BacktrackProcedure

variable [DecidableEq StmtIn] [DecidableEq U] {T_H T_P : Type}
    [LawfulTraceNablaImpl T_H T_P StmtIn U]

section S_BT_BacktrackComputation

/- Design note [CO25, §5.2]: we deliberately provide **no executable enumeration** of the full
backtrack-sequence family `S_BT(tr, s)` (Definition 5.3). `backtrackChain` uses a single-chain
linear scan with scan-time fork detection — CO25's own "look for at most one element" optimization.
The finite family remains available as a mathematical specification.

Forward-first restriction: a scan-time fork is **not**
in general subsumed by `E_fork,p ∪ E_fork,h,p`. The
bidirectional `tr_∇.p` records the pair created by an inverse query `p⁻¹(t) = s'`, and a prover
that picks `t` with `t.capacitySegment = cur.capacitySegment` (but `t ≠ cur`) branches the scan
at `cur` for free. CO25's family cannot contain that decoy chain: Def. 5.3(b) requires a hash
anchor for the chain's first input capacity, which the `p⁻¹`-rooted chain does not have. The
event `E` of Def. 5.7 does not fire either, since it charges only *answer* capacities while `t`
is the adversary-chosen *input* of the `p⁻¹` query. `backtrackChain` therefore runs the scan
over the forward-first sub-index of `tr_∇.p`. -/

/-- Paper §5.2 partial-cap-segment matching for `BackTrack`: enumerate all distinct
`(stateIn, stateOut)` pairs in `tr_∇.p` whose output capacity matches the next input capacity.
The linear scan separately rejects self-loops (`stateIn.cap = stateOut.cap`) and repeated input
capacities as invalid candidates.

Black-box over `[LawfulTraceTable T_P ...]` via `TraceTableOps.entries`; both forward and inverse
permutation directions already collapse into the same bidirectional `tr_∇.p`
(cf. `TraceNabla.ofQueryLog` dispatch). -/
-- TODO: Replace this linear `entries` scan with a conflict-aware, logarithmic lookup by output
-- capacity, as required by [CO25, Eq. (15)].
def predecessorCandidates
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (nextInputCap : Vector U (SpongeSize.C U)) :
    List (CanonicalSpongeState U × CanonicalSpongeState U) := by
  exact ((TraceTableOps.entries (V := CanonicalSpongeState U) trΔ.p).filterMap fun pair =>
    let stateOut := pair.2
    if stateOut.capacitySegment = nextInputCap then some pair else none).dedup

/-! ### Linear-scan helpers ([CO25, §5.2] BackTrack "look for at most one element" optimization)

The paper's Algorithm 1 enumerates all maximal sequences then post-filters. [CO25, §5.2] notes
the procedure can equivalently `look for at most one element` — i.e. abort on scan-time forks.
This is faithful only once the candidate source is restricted to mappings from which a
hash-anchored chain can be built; use `backtrackChain` when modeling the oracle wrapper. -/

/-- Three-way classification of lookup results, used to detect scan-time forks. -/
inductive LookupResult (α : Type _) where
  | noMatch
  | unique (a : α)
  | conflict

def classifyLookup {α : Type _} (xs : List α) : LookupResult α :=
  match xs with
  | [] => .noMatch
  | [a] => .unique a
  | _ :: _ :: _ => .conflict

/-- Hash-anchor lookup of the `BackTrack` scan ([CO25, Definition 5.3, second item; §5.2
time-complexity paragraph]): collect distinct statements whose stored capacity
matches the chain's initial capacity. Multiple distinct matches indicate `E_fork,h,p`. -/
def hashAnchorCandidates
    (trΔ : TraceNabla T_H T_P StmtIn U)
    (cap : Vector U (SpongeSize.C U)) : List StmtIn := by
  classical
  exact ((TraceTableOps.entries (V := Vector U (SpongeSize.C U)) trΔ.h).filterMap fun pair =>
    if pair.2 = cap then some pair.1 else none).dedup

/-- Membership in the `BackTrack` Step 2(b) candidate list. -/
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

/-- Membership in the `BackTrack` Step 2(c) hash-anchor list. -/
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

/-- **[CO25, §5.2]** BackTrack linear backwards scan: from `currentState`, classify the predecessor
candidates in `tr_∇.p`. `[]` ends the scan; `[pred]` continues; `_::_::_` is a fork → `.forkErr`.
Loops in capacity segment are detected using `vCap` and result in `.forkErr`.
Structurally recursive on `fuel`; the caller supplies `fuel = depthBound`.
Uses a tail-recursive accumulator `acc` to build the sequence by prepending. -/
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
    -- Look up predecessor in `tr_∇.p` [CO25, §5.2 Step 2; time-complexity paragraph]
    match hClsPred : classifyLookup (predecessorCandidates (T_P := T_P) (U := U) trΔ
      currentState.capacitySegment) with
    | .noMatch =>
        -- Not in `tr_∇.p`, check `tr_∇.h` [CO25, §5.2 Step 2; time-complexity paragraph]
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
        -- Found unique predecessor `p / p⁻¹` [CO25, Definition 5.3, third and fourth items]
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
            -- Prepend to sequence and continue scanning [CO25, §5.2 Step 2, Eq. (11)]
            let acc' := prependPartialSequence trace targetState currentState
              s_in s_out acc hMatch hEntry hNoLoop'
            linearScanBackwards trace trΔ h_trΔ fuel' s_in targetState
              (s_in.capacitySegment :: vCap) acc'
    | .conflict => .forkErr -- `L_p` collision → `E_fork`

end S_BT_BacktrackComputation

/-- **[CO25, §5.2]** Recover the hash-anchored chain ending at `state` by scanning the
forward-first trace index. Conflicting predecessors and capacity cycles return `err`;
missing anchors and exhausted fuel return `noResult`. The result contains the recorded states,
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
  `tr_∇.p` and loop-free (`s_in.cap ≠ s_out.cap`, [CO25, Def 5.3 (e)]). -/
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
([CO25, Def 5.3] `inputState`), in paper order (chain start first, queried state last). -/
def HonestScanPrefix.inputStates
    (rem : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (state : CanonicalSpongeState U) : List (CanonicalSpongeState U) :=
  (rem.map Prod.fst).reverse ++ [state]

/-- The output-state list `[s_{out,0}, …, s_{out,m-1}]` reconstructed by a
`HonestScanPrefix rem state` ([CO25, Def 5.3] `outputState`), in paper order. -/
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
