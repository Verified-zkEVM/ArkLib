/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Security.DuplexSponge.Trace
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Lookahead sequence family and procedure

The caller supplies the encoded verifier-message length; the algorithm does not depend on a
protocol representation. It defines the sequence family `S_LA(tr_∇.p, s, i)` and the procedure
`LookAhead(tr_∇.p, s, i)` from [CO25, §5.3].

## Declaration order

1. **Admissible chains ([CO25, §5.3, Step 1]).** `LookaheadSequence` records a nonempty
   linked sequence of table pairs with no capacity self-loop. `LookaheadSequenceFamily`
   and `S_LA` describe supplied bounded antichains; they do not assert exhaustiveness
   or global maximality. `successorCandidates` supplies the distinct successor lookup.
2. **Output sampling (Step 2(c)).** `sampleRateVectorsExact`, `takeVector` and
   `sampleVerifierMessageFromSequence` retain the `m` recorded output-rate blocks,
   sample `L_V(i) - m` fresh blocks, and truncate to `ℓ_V(i)` alphabet elements.
3. **Executable procedure.** `linearScanForwards` follows successors for at most
   `L_V(i)` steps. `linearLookAhead` and `lookAhead` dispatch on its result:
   * `.forkErr` gives `err`;
   * `.done none` gives `noResult`;
   * `.done (some seq)` samples the vector described in Step 2(c).

## Main statements

* `lookAhead_of_complete_chain` reads a complete recorded word without drawing coins.
* `lookAhead_evalDistEq_of_chain` retains the recorded rate prefix and samples independent
  uniform blocks for the missing suffix.

## Block lengths

The supplied `length` is `ℓ_V(i)` in the paper, and `numBlocks length = ⌈ℓ_V(i) / r⌉`.
`linearScanForwards_seq_length_le` bounds the recorded prefix by that number of blocks.
The scan constructs its chain from table entries; it does not select an element of a supplied
sequence family. Uniqueness and maximality require the corresponding assumptions on the table.

## Table access and conflicting successors

The procedure reads `tr_∇.p` through `TraceTableOps.entries`; `successorCandidates`
deduplicates the recorded outputs for a given input. Multiple distinct raw successors
cause an error before capacity self-loops are filtered. Thus the maximal-chain
correspondence is conditional on successor uniqueness, not an equivalence on arbitrary
inconsistent tables. This local conflict test is not the BackTrack event `E_fork,p`.
-/

@[expose] public section

open OracleComp OracleSpec

namespace DuplexSpongeFS.Lookahead

open DSTraceStorage

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]

section

/-- Number of rate blocks needed for `length` symbols: `⌈length / r⌉`. -/
def numBlocks (length : Nat) : Nat :=
  (length + SpongeSize.R U - 1) / SpongeSize.R U

omit [SpongeUnit U] [DecidableEq U] in
/-- The rounded block count contains at least the requested number of symbols. -/
lemma length_le_numBlocks_mul_R (length : Nat) :
    length ≤ numBlocks (U := U) length * SpongeSize.R U := by
  have hR := SpongeSize.R_pos U
  have hmod := Nat.mod_lt (length + SpongeSize.R U - 1) hR
  have hdiv := Nat.mod_add_div (length + SpongeSize.R U - 1) (SpongeSize.R U)
  unfold numBlocks
  rw [Nat.mul_comm]
  omega

/-! ## §5.3 paper structures — `LookaheadSequence`, `S_LA(tr_∇.p, s, i)` -/

/-- **[CO25, §5.3, Eq. (16)]** A look-ahead sequence (Equation 16) over a black-box permutation
  table `tr_∇.p` and an initial state, consists of:
- A list of `(s_in, s_out)` query-answer pairs,

subject to the following conditions:
- The list is nonempty
- The first input state is the given initial state
- Every pair appears in the query-answer entries of `tr_∇.p`
- Consecutive pairs are linked by output/input equality
- No-loop: `cap(s_in) ≠ cap(s_out)` at every step
-/
structure LookaheadSequence
    {T_P : Type}
    [LawfulTraceTable T_P (CanonicalSpongeState U) (CanonicalSpongeState U)]
    (trΔp : T_P)
    (state : CanonicalSpongeState U) where
  /-- `S_LA^(k)` chain (LookAhead §5.3 Step 1, Eq. (16)): `(s_{in,ι}, s_{out,ι})` pairs. -/
  pairs : List (CanonicalSpongeState U × CanonicalSpongeState U)
  /-- `ℓ ≥ 1` — non-empty chain (`.found` branch of LookAhead §5.3 Step 2.c). -/
  nonempty : pairs ≠ []
  /-- `s_{in,0} = state` — LookAhead §5.3 Step 1(b). -/
  first_inputState_eq_state : pairs.head?.map Prod.fst = some state
  /-- `(s_{in,ι}, s_{out,ι}) ∈ tr_∇.p` — LookAhead §5.3 Step 1(c) query-answer membership. -/
  inputOutput_mem_entries : ∀ pair ∈ pairs,
    pair ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔp
  /-- `s_{out,ι-1} = s_{in,ι}` — LookAhead §5.3 Step 1(c) consecutive linkage. -/
  outputState_eq_next_inputState : List.IsChain (fun a b => a.2 = b.1) pairs
  /-- `cap(s_{in,ι}) ≠ cap(s_{out,ι})` — LookAhead §5.3 Step 1(d) no-loop guard. -/
  capacitySegment_inputState_ne_outputState : ∀ pair ∈ pairs,
    pair.1.capacitySegment ≠ pair.2.capacitySegment

variable {T_P : Type}
  [LawfulTraceTable T_P (CanonicalSpongeState U) (CanonicalSpongeState U)]

def LookaheadSequence.inputState
    {trΔp : T_P}
    {state : CanonicalSpongeState U} (seq : LookaheadSequence trΔp state) :
    List (CanonicalSpongeState U) :=
  seq.pairs.map Prod.fst

def LookaheadSequence.outputState
    {trΔp : T_P}
    {state : CanonicalSpongeState U} (seq : LookaheadSequence trΔp state) :
    List (CanonicalSpongeState U) :=
  seq.pairs.map Prod.snd

omit [SpongeUnit U] in
lemma LookaheadSequence.inputState_length_eq_outputState_length
    {trΔp : T_P}
    {state : CanonicalSpongeState U} (seq : LookaheadSequence trΔp state) :
    seq.inputState.length = seq.outputState.length := by
  simp [LookaheadSequence.inputState, LookaheadSequence.outputState]

/-- The flattened sequence of states: `[s_{in,0}, s_{out,0}, s_{in,1}, s_{out,1}, ...]`. -/
def LookaheadSequence.flattenStateSequence
    {trΔp : T_P}
    {state : CanonicalSpongeState U} (seq : LookaheadSequence trΔp state) :
    List (CanonicalSpongeState U) :=
  -- `state` is already included (`seq.pairs[0].1`)
  seq.pairs.foldr (fun p acc => p.1 :: p.2 :: acc) []

/-- **[CO25, §5.3, Eq. (16)]** Supplied finite family of lookahead sequences from `s`,
each of length at most `L_V(i)`. The flattened state lists form an antichain within the
family; this does not require global maximality or exhaustiveness. -/
structure LookaheadSequenceFamily
    (trΔp : T_P)
    (state : CanonicalSpongeState U) (length : Nat) where
  /-- `S_LA` — the finite family of look-ahead sequences (LookAhead §5.3 Step 1). -/
  seqFamily : Finset (LookaheadSequence trΔp state)
  /-- Distinct family members have incomparable flattened state lists under sublist inclusion. -/
  maximality : ∀ s ∈ seqFamily, ∀ s' ∈ seqFamily,
    s ≠ s' →
      ¬ (s.flattenStateSequence.Sublist s'.flattenStateSequence)
  /-- `m_k ≤ L_V(i)` — LookAhead §5.3 Step 1(a) length bound. -/
  length_le_numPermQueriesVerifierMessage :
    ∀ s ∈ seqFamily, s.inputState.length ≤ numBlocks (U := U) length

/-- **[CO25, §5.3]** `S_LA(tr_∇.p, s, i)`: the supplied lookahead-family type. -/
abbrev S_LA
    (trΔp : T_P)
    (state : CanonicalSpongeState U) (length : Nat) :=
  LookaheadSequenceFamily trΔp state length

/-! ## §5.3 — Executable successor scan -/

/-- Distinct successor candidates from the query-answer entries of `tr_∇.p`.

Unlike `TraceTableOps.inlu`, this retains all distinct matches so the scan can distinguish
no successor from conflicting successors. -/
-- TODO: Replace this linear `entries` scan with a conflict-aware, logarithmic lookup by input
-- state, as required by [CO25, Eq. (17)].
def successorCandidates
    (trΔp : T_P) (current : CanonicalSpongeState U) :
    List (CanonicalSpongeState U) :=
  ((TraceTableOps.entries (V := CanonicalSpongeState U) trΔp).filterMap fun pair =>
    if pair.1 = current then
      some pair.2
    else none).dedup

omit [SpongeUnit U] in
/-- The successor enumeration records precisely the table pairs with the given input. -/
lemma mem_successorCandidates_iff_mem_entries (p : T_P) (s next : CanonicalSpongeState U) :
    next ∈ successorCandidates (T_P := T_P) (U := U) p s ↔
      (s, next) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) p := by
  classical
  simp only [successorCandidates, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, hEq⟩
    split at hEq
    · next hs => rw [← Option.some.inj hEq, ← hs]; simpa using hq
    · exact absurd hEq (by simp)
  · intro hmem
    exact ⟨(s, next), hmem, by simp⟩

omit [SpongeUnit U] in
/-- A singleton successor enumeration is exactly a successful conflict-free table lookup. -/
lemma successorCandidates_eq_singleton_iff_inlu (p : T_P) (s next : CanonicalSpongeState U) :
    successorCandidates (T_P := T_P) (U := U) p s = [next] ↔
      TraceTableOps.inlu p s = some next := by
  classical
  rw [LawfulTraceTable.inlu_eq_some]
  simp only [← TraceTableOps.mem_entries_iff_mem_toMultiSet,
    ← mem_successorCandidates_iff_mem_entries]
  constructor
  · intro h
    simp [h]
  · rintro ⟨hmem, hunique⟩
    apply List.Perm.eq_singleton
    apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_dedup _) (by simp)
    ext t
    simp only [List.mem_toFinset, List.mem_singleton]
    exact ⟨fun ht => hunique t ht, fun ht => ht ▸ hmem⟩

def singletonLookaheadSequence
    (trΔp : T_P)
    (state next : CanonicalSpongeState U)
    (hEntry : (state, next) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔp)
    (hNoLoop : state.capacitySegment ≠ next.capacitySegment) :
    LookaheadSequence trΔp state :=
  { pairs := [(state, next)]
    nonempty := by simp
    first_inputState_eq_state := by simp
    inputOutput_mem_entries := by
      intro pair hPair
      have hPair' : pair = (state, next) := List.mem_singleton.mp hPair
      subst hPair'
      exact hEntry
    outputState_eq_next_inputState := by simp
    capacitySegment_inputState_ne_outputState := by
      intro pair hPair
      have hPair' : pair = (state, next) := List.mem_singleton.mp hPair
      subst hPair'
      exact hNoLoop }

def prependLookaheadSequence
    (trΔp : T_P)
    (state next : CanonicalSpongeState U)
    (hEntry : (state, next) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔp)
    (hNoLoop : state.capacitySegment ≠ next.capacitySegment)
    (tail : LookaheadSequence trΔp next) :
    LookaheadSequence trΔp state :=
  { pairs := (state, next) :: tail.pairs
    nonempty := by simp
    first_inputState_eq_state := by simp
    inputOutput_mem_entries := by
      intro pair hPair
      rcases List.mem_cons.mp hPair with hEq | hRest
      · subst hEq
        exact hEntry
      · exact tail.inputOutput_mem_entries pair hRest
    outputState_eq_next_inputState := by
      cases hPairs : tail.pairs with
      | nil =>
          exact (tail.nonempty hPairs).elim
      | cons head rest =>
          have hHead : head.1 = next := by
            have hHd := tail.first_inputState_eq_state
            rw [hPairs] at hHd
            simpa only [List.head?_cons, Option.map_some, Option.some.injEq] using hHd
          have hTailChain : List.IsChain (fun a b => a.2 = b.1) (head :: rest) := by
            have hCh := tail.outputState_eq_next_inputState
            rw [hPairs] at hCh
            exact hCh
          exact List.IsChain.cons_cons hHead.symm hTailChain
    capacitySegment_inputState_ne_outputState := by
      intro pair hPair
      rcases List.mem_cons.mp hPair with hEq | hRest
      · subst hEq
        exact hNoLoop
      · exact tail.capacitySegment_inputState_ne_outputState pair hRest }

omit [SpongeUnit U] in
lemma inputState_length_eq_pairs_length
    {trΔp : T_P}
    {state : CanonicalSpongeState U} (seq : LookaheadSequence trΔp state) :
    seq.inputState.length = seq.pairs.length := by
  simp [LookaheadSequence.inputState]

/-! ## §5.3, Step 2(c) — Complete the recorded verifier-message blocks

For a returned chain with `m ≤ L_V(i)` pairs:
1. Keep its `m` output-rate blocks, in chain order.
2. Sample `L_V(i) - m` fresh uniform rate blocks.
3. Concatenate and retain the first `ℓ_V(i)` alphabet elements.

The later scan and dispatch definitions choose this sampling branch without enumerating `S_LA`.
-/


def sampleArrayExact :
    (m : Nat) → OracleComp (Unit →ₒ U) {xs : Array U // xs.size = m}
  | 0 => pure ⟨#[], rfl⟩
  | m + 1 => do
      let u ← query (spec := (Unit →ₒ U)) ()
      let ⟨xs, hxs⟩ ← sampleArrayExact m
      pure ⟨xs.push u, by simp [hxs]⟩

def sampleRateVector : OracleComp (Unit →ₒ U) (Vector U (SpongeSize.R U)) := do
  let ⟨xs, hxs⟩ ← sampleArrayExact (U := U) (SpongeSize.R U)
  pure ⟨xs, hxs⟩

def sampleRateVectorsExact :
    (m : Nat) → OracleComp (Unit →ₒ U)
      {blocks : List (Vector U (SpongeSize.R U)) // blocks.length = m}
  | 0 => pure ⟨[], rfl⟩
  | m + 1 => do
      let head ← sampleRateVector (U := U)
      let ⟨tail, htail⟩ ← sampleRateVectorsExact m
      pure ⟨head :: tail, by simp [htail]⟩

omit [SpongeUnit U] [DecidableEq U] in
private theorem sampleRateVectorsExact_bind_of_zero {α : Type} (count : Nat) (h : count = 0)
    (next : {blocks : List (Vector U (SpongeSize.R U)) // blocks.length = count} →
      OracleComp (Unit →ₒ U) α) :
    (sampleRateVectorsExact count >>= next) = next ⟨[], h.symm⟩ := by
  subst count
  simp [sampleRateVectorsExact]

omit [SpongeUnit U] [DecidableEq U] in
lemma length_flatten_vector_toList (blocks : List (Vector U (SpongeSize.R U))) :
    (List.flatten (blocks.map Vector.toList)).length = blocks.length * (SpongeSize.R U) := by
  induction blocks with
  | nil => simp
  | cons x xs ih =>
      simp [ih, Nat.right_distrib, Nat.add_comm]

def takeVector (n : Nat) (xs : List U) (h : n ≤ xs.length) : Vector U n :=
  Vector.ofFn (fun j => xs[j.1]'(Nat.lt_of_lt_of_le j.2 h))

omit [SpongeSize U] [SpongeUnit U] [DecidableEq U] in
/-- Taking a vector retains the same prefix as `List.take`. -/
theorem takeVector_toList (length : Nat) (units : List U) (h : length ≤ units.length) :
    (takeVector length units h).toList = units.take length := by
  apply List.ext_getElem
  · simp [takeVector, Nat.min_eq_left h]
  · intro i hi hj
    simp [takeVector]

/-- **[CO25, §5.3]** Step 2(c) — given a lookahead sequence of length `m₁ ≤ L_V(i)`,
sample the `L_V(i) - m₁` missing rate blocks uniformly from `Σ^r`, concatenate with the known
output-rate blocks, and return the first `ℓ_V(i)` units as `ρ̂_i ∈ Σ^{ℓ_V(i)}`. -/
def sampleVerifierMessageFromSequence
    {trΔp : T_P}
    {state : CanonicalSpongeState U}
    (seq : LookaheadSequence trΔp state)
    (length : Nat)
    (hInputLenLe : seq.inputState.length ≤ numBlocks (U := U) length) :
    OracleComp (Unit →ₒ U) (Vector U (length)) := do
  -- `L_V(i)` — total number of permutation calls in the verifier squeeze window for round `i`.
  let maxSteps := numBlocks (U := U) length
  -- `knownBlocks = [s_{R,out,0}^{(1)}, …, s_{R,out,m₁-1}^{(1)}]` — the `m₁` output-rate
  -- segments already determined by the unique maximal sequence `S_LA^{(1)}`.
  let knownBlocks : List (Vector U (SpongeSize.R U)) :=
    seq.outputState.map CanonicalSpongeState.rateSegment
  -- `|knownBlocks| = |inputState| = m₁` (output and input lists have equal length by
  -- `LookaheadSequence.inputState_length_eq_outputState_length`).
  have hKnownLenEqInputLen : knownBlocks.length = seq.inputState.length := by
    have hKnownLenEqOutputLen : knownBlocks.length = seq.outputState.length := by
      simp [knownBlocks]
    have hOutputLenEqInputLen : seq.outputState.length = seq.inputState.length := by
      exact (LookaheadSequence.inputState_length_eq_outputState_length
        (T_P := T_P) (U := U) seq).symm
    exact hKnownLenEqOutputLen.trans hOutputLenEqInputLen
  -- `m₁ ≤ L_V(i)` (from the family length bound).
  have hKnownLenLeMax : knownBlocks.length ≤ maxSteps := hKnownLenEqInputLen ▸ hInputLenLe
  -- `L_V(i) - m₁` — number of additional random rate blocks to sample.
  let missingBlocks := maxSteps - knownBlocks.length
  -- Sample `s_{R,out,m₁}^{(1)}, …, s_{R,out,L_V(i)-1}^{(1)} ←$ U(Σ^r)`.
  let ⟨randomBlocks, hRandomLen⟩ ← sampleRateVectorsExact (U := U) missingBlocks
  -- `allBlocks = [s_{R,out,0}^{(1)}, …, s_{R,out,L_V(i)-1}^{(1)}]` — full output-rate list.
  let allBlocks := knownBlocks ++ randomBlocks
  -- `units = s_{R,out,0}^{(1)} ‖ s_{R,out,1}^{(1)} ‖ ⋯ ‖ s_{R,out,L_V(i)-1}^{(1)}` —
  -- concatenation of all `L_V(i)` rate blocks into a flat unit list.
  let units : List U := List.flatten (allBlocks.map Vector.toList)
  -- `|allBlocks| ≥ L_V(i)` (known `m₁` + sampled `L_V(i) - m₁`).
  have hMax_le_allBlocks : maxSteps ≤ allBlocks.length := by
    simp [allBlocks, missingBlocks, hRandomLen, Nat.add_sub_of_le hKnownLenLeMax]
  -- `|units| ≥ L_V(i) · r` (each rate block contributes exactly `r` units).
  have hMaxR_le_units : maxSteps * (SpongeSize.R U) ≤ units.length := by
    have hmul : maxSteps * (SpongeSize.R U) ≤ allBlocks.length * (SpongeSize.R U) :=
      Nat.mul_le_mul_right (SpongeSize.R U) hMax_le_allBlocks
    have hUnitsLen : units.length = allBlocks.length * (SpongeSize.R U) := by
      exact length_flatten_vector_toList (U := U) allBlocks |>.symm ▸ rfl
    rw [hUnitsLen]; exact hmul
  -- `ℓ_V(i) ≤ L_V(i) · r ≤ |units|` — the verifier message size fits within the concatenated units.
  have hVMsg_le_units : length ≤ units.length := by
    have hVMsg_le_maxR : length ≤ maxSteps * (SpongeSize.R U) := by
      exact length_le_numBlocks_mul_R (U := U) length
    exact le_trans hVMsg_le_maxR hMaxR_le_units
  -- Return `ρ̂_i := units[0 : ℓ_V(i)] ∈ Σ^{ℓ_V(i)}`.
  pure (takeVector (U := U) (length) units hVMsg_le_units)

/-! ### Bridge lemma: `successorCandidates` → entry membership -/

omit [SpongeUnit U] in
lemma successor_singleton_mem_entries
    (trΔp : T_P) (current next : CanonicalSpongeState U)
    (h : successorCandidates (T_P := T_P) (U := U) trΔp current = [next]) :
    (current, next) ∈ TraceTableOps.entries (V := CanonicalSpongeState U) trΔp := by
  unfold successorCandidates at h
  classical
  have hMemDedup : next ∈
      ((TraceTableOps.entries (V := CanonicalSpongeState U) trΔp).filterMap
        (fun pair => if pair.1 = current then some pair.2 else none)).dedup := by
    rw [h]
    exact .head ..
  have hMem : next ∈ (TraceTableOps.entries (V := CanonicalSpongeState U) trΔp).filterMap
      (fun pair => if pair.1 = current then some pair.2 else none) :=
    List.mem_dedup.mp hMemDedup
  obtain ⟨pair, hPairMem, hPairEq⟩ := List.mem_filterMap.mp hMem
  split at hPairEq
  · next hCurr =>
      have hSnd : pair.2 = next := by injection hPairEq
      have hPairEq' : pair = (current, next) := Prod.ext hCurr hSnd
      rw [hPairEq'] at hPairMem; exact hPairMem
  · contradiction

/-! ### Linear-scan helpers

A lookup with multiple distinct successors returns `forkErr`. Successor uniqueness
excludes this branch on good traces. This local conflict test is not identified
with the paper's BackTrack fork event. -/

/-- Output of linear forwards scan: either a fork was detected,
or scan terminated with an optional sequence. -/
inductive LinearForwardScanResult {T_P : Type}
  [LawfulTraceTable T_P (CanonicalSpongeState U) (CanonicalSpongeState U)]
    (trΔp : T_P) (state : CanonicalSpongeState U) where
  | forkErr
  | done (seq? : Option (LookaheadSequence trΔp state))

/-- **[CO25, §5.3]** LookAhead linear forwards scan: from `current`, classify successor candidates
in `tr_∇.p`. `[]` ends the scan; `[next]` continues unless it is a self-loop, which terminates the
current candidate; `_::_::_` produces `.forkErr`. -/
def linearScanForwards
    (trΔp : T_P) (fuel : Nat) (current : CanonicalSpongeState U) :
    LinearForwardScanResult (U := U) trΔp current :=
  match fuel with
  | 0 => .done none
  | fuel' + 1 =>
    -- Look up successor in `tr_∇.p` ([CO25, §5.3])
    let succs := successorCandidates (T_P := T_P) (U := U) trΔp current
    match hSuccs : succs with
    | [] => .done none -- No successor, sequence ends
    | [next] =>
        -- Found unique successor ([CO25, §5.3] maximal sequence)
        if hLoop : current.capacitySegment = next.capacitySegment then
          .done none -- Step 1(d): terminate here; a forward self-loop is an `E_p` case
        else
          have hNoLoop : current.capacitySegment ≠ next.capacitySegment := hLoop
          have hEntry : (current, next) ∈ TraceTableOps.entries trΔp :=
            successor_singleton_mem_entries trΔp current next hSuccs
          match linearScanForwards trΔp fuel' next with
          | .forkErr => .forkErr
          | .done none =>
              .done (some (singletonLookaheadSequence (T_P := T_P) (U := U)
                trΔp current next hEntry hNoLoop))
          | .done (some tailSeq) =>
              .done (some (prependLookaheadSequence (T_P := T_P) (U := U) trΔp
                current next hEntry hNoLoop tailSeq))
    | _ :: _ :: _ => .forkErr -- Conflicting recorded successors

omit [SpongeUnit U] in
lemma linearScanForwards_seq_length_le
    (trΔp : T_P) (fuel : Nat) (current : CanonicalSpongeState U)
    {seq : LookaheadSequence trΔp current}
    (hScan : linearScanForwards (T_P := T_P) (U := U) trΔp fuel current = .done (some seq)) :
    seq.pairs.length ≤ fuel := by
  induction fuel generalizing current seq with
  | zero => simp [linearScanForwards] at hScan
  | succ fuel' ih =>
      simp only [linearScanForwards] at hScan
      -- body matches on successorCandidates result
      split at hScan
      · -- succs = []: .done none, contradiction
        simp at hScan
      · next next hSuccEq => -- succs = [next]
          split at hScan
          · -- Self-loop returns `.done none`, contradicting `.done (some seq)`.
            simp at hScan
          · -- no loop: match on recursive result
            split at hScan
            · -- recursive .forkErr, contradiction
              simp at hScan
            · -- recursive .done none: singleton sequence, pairs.length = 1 ≤ fuel' + 1
              injection hScan with hEq
              injection hEq with hEq2
              subst hEq2
              exact Nat.succ_le_succ (Nat.zero_le fuel')
            · next tailSeq hTailScan =>
              -- recursive .done (some tailSeq): prepend, length = tailLen + 1 ≤ fuel' + 1
              injection hScan with hEq
              injection hEq with hEq2
              subst hEq2
              have hTailLen := ih next hTailScan
              exact Nat.succ_le_succ hTailLen
      · -- succs = _ :: _ :: _: .forkErr, contradiction
        simp at hScan

omit [SpongeUnit U] in
/-- Recover a nonempty chain up to the scan budget. If the recorded chain is shorter than the
budget, its final state must have no recorded successor. -/
theorem linearScanForwards_of_chain (table : T_P)
    (current : CanonicalSpongeState U) (outputs : List (CanonicalSpongeState U))
    (fuel : Nat) (hne : outputs ≠ []) (hlen : outputs.length ≤ fuel)
    (hchain : (current :: outputs).IsChain (fun input output =>
      TraceTableOps.inlu table input = some output ∧
        input.capacitySegment ≠ output.capacitySegment))
    (hstop : outputs.length < fuel →
      ∀ last, outputs.getLast? = some last → successorCandidates table last = []) :
    ∃ seq, linearScanForwards table fuel current = .done (some seq) ∧
      seq.outputState = outputs := by
  induction outputs generalizing current fuel with
  | nil => exact False.elim (hne rfl)
  | cons next outputs ih =>
    obtain ⟨⟨hlookup, hcap⟩, htail⟩ := List.isChain_cons_cons.mp hchain
    have hsucc := (successorCandidates_eq_singleton_iff_inlu table current next).mpr hlookup
    have hentry := successor_singleton_mem_entries table current next hsucc
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      cases outputs with
      | nil =>
        refine ⟨singletonLookaheadSequence table current next hentry hcap, ?_, rfl⟩
        have hscan : linearScanForwards table fuel next = .done none := by
          cases fuel with
          | zero => rfl
          | succ fuel =>
            have hnext := hstop (by simp) next rfl
            rw [linearScanForwards]
            dsimp only
            split
            · rfl
            · rename_i next' h; rw [hnext] at h; cases h
            · rename_i a b rest h; rw [hnext] at h; cases h
        rw [linearScanForwards]
        dsimp only
        split
        · rename_i h; simp [hsucc] at h
        · rename_i next' h
          have heq : next' = next := (List.cons.inj (h.symm.trans hsucc)).1
          subst next'
          rw [dite_eq_right hcap, hscan]
        · rename_i a b rest h; simp [hsucc] at h
      | cons second rest =>
        have hstop' : (second :: rest).length < fuel →
            ∀ last, (second :: rest).getLast? = some last →
              successorCandidates table last = [] := by
          intro hlt last hlast
          exact hstop (by simpa using hlt) last (by simpa using hlast)
        obtain ⟨seq, hscan, houtputs⟩ := ih next fuel (by simp) (by simpa using hlen) htail hstop'
        refine ⟨prependLookaheadSequence table current next hentry hcap seq, ?_, ?_⟩
        · rw [linearScanForwards]
          dsimp only
          split
          · rename_i h; simp [hsucc] at h
          · rename_i next' h
            have heq : next' = next := (List.cons.inj (h.symm.trans hsucc)).1
            subst next'
            rw [dite_eq_right hcap, hscan]
          · rename_i a b rest h; simp [hsucc] at h
        · simpa [LookaheadSequence.outputState, prependLookaheadSequence] using
            congrArg (next :: ·) houtputs

omit [SpongeUnit U] in
/-- A complete chain of unique successors is recovered in order, with no fresh sampling. -/
theorem linearScanForwards_of_complete_chain (table : T_P)
    (current : CanonicalSpongeState U) (outputs : List (CanonicalSpongeState U))
    (hne : outputs ≠ [])
    (hchain : (current :: outputs).IsChain (fun input output =>
      TraceTableOps.inlu table input = some output ∧
        input.capacitySegment ≠ output.capacitySegment)) :
    ∃ seq, linearScanForwards table outputs.length current = .done (some seq) ∧
      seq.outputState = outputs :=
  linearScanForwards_of_chain table current outputs outputs.length hne le_rfl hchain
    (fun h => False.elim (Nat.lt_irrefl _ h))

/-- **[CO25, §5.3]** Scan at most `L_V(i)` successor pairs. Conflicting successors return
`err`; an empty chain returns `noResult`. For a nonempty chain, sample the missing rate blocks
and return `ρ̂ᵢ ∈ Σ^{ℓ_V(i)}`. No supplied family is enumerated. -/
def linearLookAhead
    (trΔp : T_P) (state : CanonicalSpongeState U) (length : Nat) :
    OracleComp (Unit →ₒ U) (ExperimentOutput (Vector U (length))) := do
  let maxSteps := numBlocks (U := U) length
  match hScan : linearScanForwards (T_P := T_P) (U := U) trΔp maxSteps state with
  | .forkErr => pure ExperimentOutput.err
  | .done none => pure ExperimentOutput.noResult
  | .done (some seq) =>
      have hLen : seq.inputState.length ≤ numBlocks (U := U) length := by
        -- scan-invariant: `pairs.length ≤ maxSteps = numBlocks length`.
        rw [inputState_length_eq_pairs_length]
        exact linearScanForwards_seq_length_le trΔp maxSteps state hScan
      let rhoHat_i ← sampleVerifierMessageFromSequence (T_P := T_P) (U := U)
        (seq := seq) (length := length) (hInputLenLe := hLen)
      pure (ExperimentOutput.some rhoHat_i)

/-- **[CO25, §5.3]** `LookAhead(tr_∇.p, s, i)`: scan from full state `s` and return
`err`, `noResult`, or an encoded verifier message `ρ̂ᵢ ∈ Σ^{ℓ_V(i)}`. Missing rate blocks
are sampled through `Unit →ₒ U`. Delegates to `linearLookAhead`; supplied chain families
are separate specifications, not computed by this procedure. -/
def lookAhead
    (trΔp : T_P)
    (state : CanonicalSpongeState U) (length : Nat) :
    OracleComp (Unit →ₒ U) (ExperimentOutput (Vector U (length))) :=
  linearLookAhead trΔp state length

omit [SpongeUnit U] in
/-- When all `⌈length / r⌉` blocks are recorded along a unique chain without capacity
self-loops, LookAhead returns their truncated concatenation and draws no coins. -/
theorem lookAhead_of_complete_chain (table : T_P)
    (current : CanonicalSpongeState U) (outputs : List (CanonicalSpongeState U))
    (length : Nat) (hne : outputs ≠ [])
    (hchain : (current :: outputs).IsChain (fun input output =>
      TraceTableOps.inlu table input = some output ∧
        input.capacitySegment ≠ output.capacitySegment))
    (hlen : outputs.length = numBlocks (U := U) length)
    (word : Vector U length)
    (hword : word.toList =
      ((outputs.map CanonicalSpongeState.rateSegment).flatMap Vector.toList).take length) :
    lookAhead table current length = pure (.some word) := by
  obtain ⟨seq, hscan, houtputs⟩ :=
    linearScanForwards_of_complete_chain table current outputs hne hchain
  rw [hlen] at hscan
  unfold lookAhead linearLookAhead
  dsimp only
  split
  · rename_i h; simp only [hscan, reduceCtorEq] at h
  · rename_i h
    rw [hscan] at h
    cases LinearForwardScanResult.done.inj h
  · rename_i found h
    have heq : found = seq := Option.some.inj (LinearForwardScanResult.done.inj
      (h.symm.trans hscan))
    subst found
    have hknown : (seq.outputState.map CanonicalSpongeState.rateSegment).length =
        numBlocks (U := U) length := by simp [houtputs, hlen]
    unfold sampleVerifierMessageFromSequence
    dsimp only
    rw [sampleRateVectorsExact_bind_of_zero _ (Nat.sub_eq_zero_of_le hknown.ge)]
    simp only [LawfulMonad.pure_bind, List.append_nil]
    congr 1
    apply congrArg ExperimentOutput.some
    apply Vector.toList_inj.mp
    rw [takeVector_toList, hword, houtputs]
    rfl

/-! ## Distribution of the sampled suffix -/

section Sampling

variable [SampleableType U]

omit [SpongeUnit U] [SpongeSize U] [DecidableEq U] in
/-- The concrete unit sampler used by LookAhead gives a uniform vector. -/
theorem sampleArrayExact_vector_evalDistEq (length : Nat) :
    (fun xs : {xs : Array U // xs.size = length} => (⟨xs.1, xs.2⟩ : Vector U length)) <$>
      simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
        (sampleArrayExact (U := U) length) =ᵈ ($ᵗ (Vector U length)) := by
  induction length with
  | zero =>
    have hconst : (fun _ : Vector U 0 => (#v[] : Vector U 0)) = id := by
      funext v
      ext i hi
      omega
    have h := (EvalDistEq.map_const ($ᵗ (Vector U 0)) (#v[] : Vector U 0)).symm
    simpa only [sampleArrayExact, simulateQ_pure, map_pure, hconst,
      LawfulFunctor.id_map] using h
  | succ length ih =>
    have hstep := EvalDistEq.bind_right ($ᵗ U) fun unit => ih.map (fun v => v.push unit)
    have hbij : Function.Bijective (Function.uncurry fun (unit : U) (prior : Vector U length) =>
        prior.push unit) :=
      ⟨fun x y h => Prod.ext (Vector.push_eq_push.mp h).1 (Vector.push_eq_push.mp h).2,
        fun v => ⟨(v.back, v.pop), Vector.push_pop_back v⟩⟩
    have huniform := SampleableType.evalDistEq_uniformSample_pair_of_bijective hbij
    refine EvalDistEq.trans ?_ huniform
    simpa only [sampleArrayExact, simulateQ_bind, simulateQ_HasQuery_query,
      simulateQ_pure, map_bind, map_pure, Functor.map_map, bind_map_left,
      Function.comp_def, map_eq_pure_bind, bind_assoc, pure_bind, Vector.push] using hstep

omit [SpongeUnit U] [DecidableEq U] in
/-- Independent uniform rate blocks give the law of the concrete block sampler. -/
theorem sampleRateVectorsExact_evalDistEq (count : Nat) :
    Subtype.val <$> simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (sampleRateVectorsExact (U := U) count) =ᵈ
      List.Vector.toList <$> ($ᵗ (List.Vector (Vector U (SpongeSize.R U)) count)) := by
  induction count with
  | zero =>
    have hval : (List.Vector.toList : List.Vector (Vector U (SpongeSize.R U)) 0 → _) =
        fun _ => [] := by
      funext v
      rw [v.eq_nil]
      rfl
    simpa only [sampleRateVectorsExact, simulateQ_pure, map_pure, hval] using
      (EvalDistEq.map_const ($ᵗ (List.Vector (Vector U (SpongeSize.R U)) 0))
        ([] : List (Vector U (SpongeSize.R U)))).symm
  | succ count ih =>
    have hhead : simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
        (sampleRateVector (U := U)) =ᵈ ($ᵗ (Vector U (SpongeSize.R U))) := by
      simpa only [sampleRateVector, simulateQ_bind, simulateQ_pure,
        map_eq_pure_bind] using sampleArrayExact_vector_evalDistEq (U := U) (SpongeSize.R U)
    have huniform := (SampleableType.evalDistEq_uniformSample_vector_succ
      (α := Vector U (SpongeSize.R U)) count).symm.map List.Vector.toList
    refine EvalDistEq.trans ?_ huniform
    have h := hhead.bind_congr fun head => ih.bind_left fun tail => pure (head :: tail)
    simpa only [sampleRateVectorsExact, simulateQ_bind, simulateQ_pure, map_bind,
      map_pure, bind_map_left, List.Vector.toList_cons] using h

omit [SampleableType U] [SpongeSize U] [DecidableEq U] in
private theorem takeVector_eq_ofFn_getD (length : Nat) (units : List U)
    (h : length ≤ units.length) :
    takeVector length units h = Vector.ofFn (fun i => units.getD i.val 0) := by
  ext i hi
  simp [takeVector, List.getD_eq_getElem?_getD, Nat.lt_of_lt_of_le hi h]

variable {T : Type} [DuplexSpongeFS.DSTraceStorage.LawfulTraceTable T
  (CanonicalSpongeState U) (CanonicalSpongeState U)]

/-- LookAhead's suffix consists of independent uniform blocks beyond the recorded prefix. -/
theorem sampleVerifierMessageFromSequence_evalDistEq
    {table : T} {input : CanonicalSpongeState U} (seq : LookaheadSequence table input)
    (length : Nat) (hlen : seq.inputState.length ≤ numBlocks (U := U) length) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (sampleVerifierMessageFromSequence seq length hlen) =ᵈ
      (do
        let fresh ← $ᵗ (List.Vector (Vector U (SpongeSize.R U))
          (numBlocks (U := U) length - seq.outputState.length))
        pure (Vector.ofFn fun i : Fin length =>
          ((seq.outputState.map CanonicalSpongeState.rateSegment ++ fresh.1).flatMap
            Vector.toList).getD i.val 0)) := by
  unfold sampleVerifierMessageFromSequence
  dsimp only
  simp only [simulateQ_bind, simulateQ_pure, takeVector_eq_ofFn_getD]
  rw [List.length_map]
  have h := (sampleRateVectorsExact_evalDistEq (U := U)
    (numBlocks (U := U) length - seq.outputState.length)).bind_left
      (fun fresh => pure (Vector.ofFn fun i : Fin length =>
        ((seq.outputState.map CanonicalSpongeState.rateSegment ++ fresh).flatMap
          Vector.toList).getD i.val 0))
  simpa only [bind_map_left, List.flatMap_def, List.Vector.toList] using h

/-- Along a nonempty maximal chain, LookAhead retains the recorded rate prefix and samples
only the missing blocks. The final word is truncated to the requested length. -/
theorem lookAhead_evalDistEq_of_chain (table : T)
    (input : CanonicalSpongeState U) (outputs : List (CanonicalSpongeState U))
    (length : Nat) (hne : outputs ≠ [])
    (hlen : outputs.length ≤ numBlocks (U := U) length)
    (hchain : (input :: outputs).IsChain (fun before after =>
      DuplexSpongeFS.DSTraceStorage.TraceTableOps.inlu table before = some after ∧
        before.capacitySegment ≠ after.capacitySegment))
    (hstop : outputs.length < numBlocks (U := U) length →
      ∀ last, outputs.getLast? = some last → successorCandidates table last = []) :
    simulateQ (⟨fun _ => $ᵗ U⟩ : QueryImpl (Unit →ₒ U) ProbComp)
      (lookAhead table input length) =ᵈ
      (do
        let fresh ← $ᵗ (List.Vector (Vector U (SpongeSize.R U))
          (numBlocks (U := U) length - outputs.length))
        pure (DuplexSpongeFS.ExperimentOutput.some (Vector.ofFn fun i : Fin length =>
          ((outputs.map CanonicalSpongeState.rateSegment ++ fresh.1).flatMap
            Vector.toList).getD i.val 0))) := by
  obtain ⟨seq, hscan, houtputs⟩ :=
    linearScanForwards_of_chain table input outputs _ hne hlen hchain hstop
  subst outputs
  unfold lookAhead linearLookAhead
  dsimp only
  split
  · rename_i h; simp only [hscan, reduceCtorEq] at h
  · rename_i h
    rw [hscan] at h
    cases LinearForwardScanResult.done.inj h
  · rename_i found h
    have heq : found = seq := Option.some.inj (LinearForwardScanResult.done.inj
      (h.symm.trans hscan))
    subst found
    simp only [simulateQ_bind, simulateQ_pure]
    have hs := (sampleVerifierMessageFromSequence_evalDistEq seq length
      (by simpa only [seq.inputState_length_eq_outputState_length] using hlen)).bind_left
        (fun word => pure (DuplexSpongeFS.ExperimentOutput.some word))
    simpa only [bind_assoc, pure_bind] using hs

end Sampling

end

end DuplexSpongeFS.Lookahead
