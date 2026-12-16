/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.PermutationProgramming.KilledProgramming
public import ArkLib.Security.PermutationProgramming.Conditioning
public import ArkLib.Security.PermutationProgramming.UniformRestriction
public import PolyFun.Control.Monad.Support.Instances
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.QueryTracking.QueryBound
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Capacity hits and freshness in permutation programming

For either direction of a fresh normal query, the answer is uniform on unused
endpoints. Restriction to those endpoints cannot increase the probability of hitting
a forbidden capacity when the forbidden set contains every used endpoint capacity.

The freshness invariant accounts for rate overwrites and table updates. A passive
monitor counts a capacity hit for a fresh normal answer or programming target while
preserving the underlying hybrid execution.

## Main definitions

* `DuplexSpongeFS.CapacityBounds.Invariant` tracks freshness of the current
  input capacity and the programmed endpoints.
* `DuplexSpongeFS.CapacityBounds.BadStep` detects a forbidden capacity on a
  fresh normal or programmed answer.
* `DuplexSpongeFS.CapacityBounds.monitoredWithAux` records hits during
  adaptive execution and keeps auxiliary queries outside the capacity count.

## Main results

* `DuplexSpongeFS.CapacityBounds.probEvent_uniformUnusedOutputs_capacity_le` and
  `DuplexSpongeFS.CapacityBounds.probEvent_uniformUnusedInputs_capacity_le` bound
  the chance of hitting forbidden capacities under the restricted forward and inverse answer laws.
* `DuplexSpongeFS.CapacityBounds.map_forget_monitoredWithAux` recovers the
  underlying hybrid by erasing the collision flag.
* `DuplexSpongeFS.CapacityBounds.probEvent_monitoredWithAux_le` sums the
  per-query hit bounds under a bound on the combined table length and number of monitored calls.
The monitored handlers inherit the ideal conditional samplers from permutation programming.
The capacity predicates and finite-set bookkeeping remain computable.

-/

@[expose] public section

/-! ## Capacity bounds at fresh endpoints -/

section
open OracleComp
namespace DuplexSpongeFS.CapacityBounds
open PermutationConditioning RandomPermutation
variable {State Rate Capacity : Type} [Fintype State] [DecidableEq State]
  [Finite Rate] [Fintype Capacity] [Nonempty Rate]

omit [Fintype State] [DecidableEq State] in
/-- Every capacity has the same number of rate realizations under a uniform full-state draw. -/
theorem probEvent_uniform_capacity_eq [SampleableType State]
    (split : State ≃ Rate × Capacity) (exposed : Finset Capacity) :
    Pr{let y ← $ᵗ State}[(split y).2 ∈ exposed] =
      (exposed.card : ENNReal) / Fintype.card Capacity := by
  classical
  let _ := Fintype.ofFinite Rate
  let _ := Fintype.ofEquiv (Rate × Capacity) split.symm
  have he : {s : State // (split s).2 ∈ exposed} ≃ Rate × ↥exposed :=
    { toFun := fun s => ((split s.val).1, ⟨(split s.val).2, s.property⟩)
      invFun := fun z => ⟨split.symm (z.1, z.2.val), by simp⟩
      left_inv := fun s => by apply Subtype.ext; simp
      right_inv := fun z => by simp }
  have hcard : Fintype.card State = Fintype.card Rate * Fintype.card Capacity := by
    simpa using Fintype.card_congr split
  rw [SampleableType.prEvent_uniformSample, ← Fintype.card_subtype,
    Fintype.card_congr he, Fintype.card_prod, Fintype.card_coe, hcard]
  have hR : (Fintype.card Rate : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Nat.cast_mul, ENNReal.mul_div_mul_left _ _ hR (ENNReal.natCast_ne_top _)]

/-- Excluding used outputs can only reduce a capacity event containing all of them. -/
theorem probEvent_uniformUnusedOutputs_capacity_le (split : State ≃ Rate × Capacity)
    (trace : List (State × State)) (x : UnusedInputs trace)
    (htrace : Nonempty (Extensions trace)) (exposed : Finset Capacity)
    (hexposed : ∀ e ∈ trace, (split e.2).2 ∈ exposed) :
    Pr{let y ← uniformUnusedOutputs trace x htrace}[(split y.val).2 ∈ exposed] ≤
      (exposed.card : ENNReal) / Fintype.card Capacity := by
  classical
  let _ : Nonempty State := ⟨x.val⟩
  let _ := SampleableType.ofFintype State
  let _ := unusedOutputs_nonempty trace x htrace
  let _ := SampleableType.ofFintype (UnusedOutputs trace)
  change Pr{let y ← $ᵗ (UnusedOutputs trace)}[(split y.val).2 ∈ exposed] ≤ _
  refine (OracleComp.UniformRestriction.prEvent_uniformSubtype_le_of_contains_complement
    (fun y => ∀ e ∈ trace, y ≠ e.2) (fun y => (split y).2 ∈ exposed) ?_).trans_eq
      (probEvent_uniform_capacity_eq split exposed)
  intro y hy
  push Not at hy
  obtain ⟨e, he, rfl⟩ := hy
  exact hexposed e he

/-- The same exclusion argument applies to inverse queries through the reversed trace. -/
theorem probEvent_uniformUnusedInputs_capacity_le (split : State ≃ Rate × Capacity)
    (t : Trace State) (y : UnusedOutputs t.edges) (exposed : Finset Capacity)
    (hexposed : ∀ e ∈ t.edges, (split e.1).2 ∈ exposed) :
    Pr{let x ← uniformUnusedInputs t y}[(split x.val).2 ∈ exposed] ≤
      (exposed.card : ENNReal) / Fintype.card Capacity := by
  let ht := t.compatible.map (inverseExtensionsEquiv t.edges)
  let _ := unusedOutputs_nonempty (t.edges.map Prod.swap) (reversedInput t y) ht
  let _ := SampleableType.ofFintype (UnusedOutputs (t.edges.map Prod.swap))
  let _ := t.compatible.map (inverseAnswer t y)
  let _ := SampleableType.ofFintype (UnusedInputs t.edges)
  have hm := SampleableType.prEvent_uniformSample_equiv (reversedUnusedEquiv t.edges)
    (fun x => (split x.val).2 ∈ exposed)
  change Pr{let x ← $ᵗ (UnusedInputs t.edges)}[(split x.val).2 ∈ exposed] ≤ _
  rw [← hm]
  exact probEvent_uniformUnusedOutputs_capacity_le split (t.edges.map Prod.swap)
    (reversedInput t y) ht exposed (by
      intro e he
      have he' : e.swap ∈ t.edges := by
        simpa using List.mem_map_of_mem (f := Prod.swap) he
      exact hexposed e.swap he')

end DuplexSpongeFS.CapacityBounds

namespace DuplexSpongeFS.CapacityBounds

variable {S C : Type*}

/-- A capacity has not occurred at either endpoint of the preceding trace. -/
def CapacityFresh (trace : List (S × S)) (capacity : S → C) (value : C) : Prop :=
  ∀ edge ∈ trace, capacity edge.1 ≠ value ∧ capacity edge.2 ≠ value

variable [DecidableEq C]

/-- Capacities already exposed at either endpoint. Duplicated queries do not enlarge this set. -/
def endpointCapacities (trace : List (S × S)) (capacity : S → C) : Finset C :=
  (trace.map (fun edge => capacity edge.1) ++ trace.map (fun edge => capacity edge.2)).toFinset

/-- An exposed capacity is one of the endpoints of a recorded edge. -/
theorem mem_endpointCapacities {trace : List (S × S)} {capacity : S → C} {value : C} :
    value ∈ endpointCapacities trace capacity ↔
      ∃ edge ∈ trace, capacity edge.1 = value ∨ capacity edge.2 = value := by
  simp only [endpointCapacities, List.mem_toFinset, List.mem_append, List.mem_map]
  aesop

/-- Set nonmembership is exactly the trace-level freshness predicate. -/
theorem capacityFresh_iff_notMem_endpointCapacities
    {trace : List (S × S)} {capacity : S → C} {value : C} :
    CapacityFresh trace capacity value ↔ value ∉ endpointCapacities trace capacity := by
  simp only [CapacityFresh, mem_endpointCapacities, not_exists, not_and, not_or]

/-- Each recorded pair contributes at most two exposed capacities. -/
theorem card_endpointCapacities_le (trace : List (S × S)) (capacity : S → C) :
    (endpointCapacities trace capacity).card ≤ 2 * trace.length := by
  exact (List.toFinset_card_le _).trans_eq (by simp [List.length_append, two_mul])

/-- Answer capacities forbidden at this prefix: the current query endpoint plus all prior
endpoints. For an inverse query, pass its known output as `known`. -/
def forbiddenCapacities (trace : List (S × S)) (capacity : S → C) (known : S) : Finset C :=
  insert (capacity known) (endpointCapacities trace capacity)

/-- The extra current-endpoint exclusion is exactly the no-self-loop condition. -/
theorem notMem_forbiddenCapacities_iff
    {trace : List (S × S)} {capacity : S → C} {known answer : S} :
    capacity answer ∉ forbiddenCapacities trace capacity known ↔
      capacity known ≠ capacity answer ∧ CapacityFresh trace capacity (capacity answer) := by
  simp only [forbiddenCapacities, Finset.mem_insert, not_or,
    capacityFresh_iff_notMem_endpointCapacities, ne_comm]

/-- At most two prior endpoints per trace entry, plus the current query endpoint, are forbidden. -/
theorem card_forbiddenCapacities_le
    (trace : List (S × S)) (capacity : S → C) (known : S) :
    (forbiddenCapacities trace capacity known).card ≤ 2 * trace.length + 1 := by
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (card_endpointCapacities_le trace capacity) 1)

end DuplexSpongeFS.CapacityBounds

end

/-! ## Input capacity freshness -/

section

namespace DuplexSpongeFS.CapacityBounds

open OracleComp OracleSpec
open PermutationConditioning DualTable

variable {S C : Type}

/-- The current capacity has not yet been used as an input capacity. It may equal an already
exposed output capacity, as it normally does immediately after a permutation call. -/
def InputCapacityFresh (trace : List (S × S)) (capacity : S → C) (current : S) : Prop :=
  ∀ edge ∈ trace, capacity current ≠ capacity edge.1

/-- Any state update that leaves the capacity unchanged preserves input freshness. -/
theorem InputCapacityFresh.of_capacity_eq
    {trace : List (S × S)} {capacity : S → C} {current next : S}
    (h : InputCapacityFresh trace capacity current) (hCap : capacity next = capacity current) :
    InputCapacityFresh trace capacity next := by
  intro edge hMem
  rw [hCap]
  exact h edge hMem

/-- Capacity freshness implies the exact full-state unused-input condition. -/
theorem InputCapacityFresh.unusedInputs
    {trace : List (S × S)} {capacity : S → C} {current : S}
    (h : InputCapacityFresh trace capacity current) :
    ∀ edge ∈ trace, current ≠ edge.1 := by
  intro edge hMem hEq
  exact h edge hMem (congrArg capacity hEq)

/-- A new answer capacity is a fresh input capacity even after recording its edge. The new
trace may reorder old entries, so this applies to either of the two table-update orders. -/
theorem inputCapacityFresh_after_insert
    {trace newTrace : List (S × S)} {capacity : S → C} {input output : S}
    (hSubset : newTrace ⊆ (input, output) :: trace)
    (hNe : capacity input ≠ capacity output)
    (hFresh : CapacityFresh trace capacity (capacity output)) :
    InputCapacityFresh newTrace capacity output := by
  intro edge hMem
  rcases List.mem_cons.mp (hSubset hMem) with rfl | hOld
  · exact hNe.symm
  · exact (hFresh edge hOld).1.symm

/-- The established invariant after the first fresh answer or programming call. -/
structure Invariant (original programmed : List (S × S)) (capacity : S → C) (current : S) :
    Prop where
  freshProgram : FreshProgram original programmed
  inputFresh : InputCapacityFresh (original ++ programmed) capacity current

/-- In particular, rate overwrites between calls do not affect the established invariant. -/
theorem Invariant.of_capacity_eq
    {original programmed : List (S × S)} {capacity : S → C} {current next : S}
    (h : Invariant original programmed capacity current)
    (hCap : capacity next = capacity current) : Invariant original programmed capacity next :=
  ⟨h.freshProgram, h.inputFresh.of_capacity_eq hCap⟩

/-- The two full-state guard conditions follow from a fresh current input capacity and a
fresh answer capacity. This permits cross-side equalities with old outputs. -/
theorem normalSafe_of_capacity_fresh
    {trace : List (S × S)} {capacity : S → C} {input output : S}
    (hInput : InputCapacityFresh trace capacity input)
    (hOutput : CapacityFresh trace capacity (capacity output)) :
    NormalSafe trace (input, output) := by
  refine ⟨hInput.unusedInputs, ?_⟩
  intro edge hMem hEq
  exact (hOutput edge hMem).2 (congrArg capacity hEq.symm)

section FreshSteps

variable [DecidableEq C]

/-- A normal absorption call is safe for the programming table, and its fresh answer
preserves the invariant for the next permutation state. -/
theorem Invariant.record_normal
    {original programmed : List (S × S)} {capacity : S → C} {input output : S}
    (h : Invariant original programmed capacity input)
    (hOutput : capacity output ∉ forbiddenCapacities (original ++ programmed) capacity input) :
    NormalSafe programmed (input, output) ∧
      Invariant (original ++ [(input, output)]) programmed capacity output := by
  obtain ⟨hNe, hFresh⟩ := notMem_forbiddenCapacities_iff.mp hOutput
  have hSafeAll := normalSafe_of_capacity_fresh h.inputFresh hFresh
  have hSafe : NormalSafe programmed (input, output) :=
    ⟨fun edge hMem => hSafeAll.1 edge (List.mem_append_right _ hMem),
      fun edge hMem => hSafeAll.2 edge (List.mem_append_right _ hMem)⟩
  refine ⟨hSafe, fresh_program_record_normal _ _ _ h.freshProgram hSafe, ?_⟩
  apply inputCapacityFresh_after_insert (trace := original ++ programmed) _ hNe hFresh
  intro edge hMem
  simp only [List.mem_append, List.mem_cons] at hMem ⊢
  aesop

/-- A special squeezing call has a fresh source and target for the combined table, and
recording it preserves the invariant. This is the stronger guard used by killed programming. -/
theorem Invariant.record_special
    {original programmed : List (S × S)} {capacity : S → C} {input output : S}
    (h : Invariant original programmed capacity input)
    (hOutput : capacity output ∉ forbiddenCapacities (original ++ programmed) capacity input) :
    NormalSafe (original ++ programmed) (input, output) ∧
      Invariant original (programmed ++ [(input, output)]) capacity output := by
  obtain ⟨hNe, hFresh⟩ := notMem_forbiddenCapacities_iff.mp hOutput
  have hSafe := normalSafe_of_capacity_fresh h.inputFresh hFresh
  refine ⟨hSafe, fresh_program_append original programmed h.freshProgram
    ⟨input, hSafe.1⟩ ⟨output, hSafe.2⟩, ?_⟩
  apply inputCapacityFresh_after_insert (trace := original ++ programmed) _ hNe hFresh
  intro edge hMem
  simp only [List.mem_append, List.mem_cons] at hMem ⊢
  aesop

end FreshSteps

end DuplexSpongeFS.CapacityBounds

end

/-! ## Hybrid capacity monitor -/

section

open OracleSpec OracleComp MeasureTheory

namespace DuplexSpongeFS.CapacityBounds

open PermutationConditioning RandomPermutation
open OracleComp.PermutationProgramming.KilledProgramming AnswerDomination

variable {State Rate Capacity : Type} [Fintype State] [DecidableEq State] [SampleableType State]

/-- The state supplied by a forward or inverse query. -/
def queryState : (permutationOracle State).Domain → State
  | .inl x => x
  | .inr y => y

/-- The state returned in either query direction. -/
def answerState (q : (permutationOracle State).Domain) :
    (permutationOracle State).Range q → State :=
  match q with
  | .inl _ => id
  | .inr _ => id

/-- A bad capacity answer either equals the current query capacity or occurs at an earlier
endpoint. These sufficient bad events do not characterize programming failure.

This is the paper's capacity-collision event `E_squeeze` for one call ([CO25, Claims 7.6
and 7.8]): the answer is fresh or programmed, and its capacity equals that of its input or of an
earlier endpoint. -/
def CapacityHit (capacity : State → Capacity) (t : Tables State)
    (known answer : State) : Prop :=
  ¬(capacity known ≠ capacity answer ∧ CapacityFresh t.combined capacity (capacity answer))

/-- Test fresh normal answers and every special iid answer. Replayed original-table edges
are exempt even if their endpoint capacities are already present. -/
def BadStep (capacity : State → Capacity) (t : Tables State) (q : (source State).Domain) :
    (source State).Range q → Prop :=
  match q with
  | .inl q => fun a => edge q a ∉ t.original ∧
      CapacityHit capacity t (queryState q) (answerState q a)
  | .inr x => fun y => CapacityHit capacity t x y

/-- A passive cumulative monitor of the actual hybrid. It never freezes or rejects a run. -/
noncomputable def monitoredImpl (capacity : State → Capacity) :
    QueryImpl (source State) (StateT (Tables State × Bool) (OptionT ProbComp)) where
  toFun q := by
    classical
    exact StateT.mk fun t => do
      let z ← (hybridImpl q).run t.1
      pure (z.1, (z.2, t.2 || decide (BadStep capacity t.1 q z.1)))

omit [SampleableType State] in
/-- The original-table hybrid normal call has its concrete answer law and chronological update. -/
theorem hybridNormal_eq_answerLaw (t : Tables State)
    (ht : Nonempty (Extensions t.original)) (q : (permutationOracle State).Domain) :
    hybridNormal t q = (liftM ((fun a => (a, t.recordNormal q a)) <$>
      answerLaw t.original ht q) : OptionT ProbComp _) := by
  simp only [hybridNormal, ht, dite_true, Subdistribution.gate_true]

omit [Fintype State] [DecidableEq State] in
/-- The special call really is an iid full-state draw, regardless of its source or old program. -/
theorem hybridProgram_eq_uniform (t : Tables State) (x : State) :
    hybridProgram t x = (liftM ((fun y => (y, t.recordProgram x y)) <$> ($ᵗ State)) :
      OptionT ProbComp _) := Subdistribution.gate_true _ _

variable [Finite Rate] [Fintype Capacity]

omit [Fintype State] [DecidableEq State] [SampleableType State] [Fintype Capacity] in
private theorem capacityHit_iff_mem (capacity : State → Capacity) (t : Tables State)
    (known answer : State) [DecidableEq Capacity] :
    CapacityHit capacity t known answer ↔
      capacity answer ∈ forbiddenCapacities t.combined capacity known := by
  rw [CapacityHit, ← notMem_forbiddenCapacities_iff, not_not]

/-- Each fresh answer pays for at most two capacities per previous call and the query
capacity. Removing already-used endpoints cannot increase this event's probability. -/
theorem probEvent_hybridImpl_badStep_le [Nonempty Rate]
    (split : State ≃ Rate × Capacity) (t : Tables State)
    (ht : Nonempty (Extensions t.original)) (q : (source State).Domain)
    (K : ℕ) (hlen : t.combined.length < K) :
    Pr{let z ← (hybridImpl q).run t}[BadStep (fun s => (split s).2) t q z.1] ≤
      ((2 * K - 1 : ℕ) : ENNReal) / Fintype.card Capacity := by
  classical
  cases q with
  | inl q =>
    change Pr{let z ← hybridNormal t q}[BadStep (fun s => (split s).2) t (.inl q) z.1] ≤ _
    rw [hybridNormal_eq_answerLaw t ht q,
      show ∀ mx : ProbComp ((permutationOracle State).Range q × Tables State),
        (liftM mx : OptionT ProbComp _) = OptionT.lift mx from fun _ => rfl,
      OptionT.prEvent_lift, prEvent_map]
    by_cases hknown : ∃ a, edge q a ∈ t.original
    · obtain ⟨a, ha⟩ := hknown
      rw [(evalDistEq_iff_evalDist_eq.mpr
          (answerLaw_eq_pure_of_recorded t.original ht q a ha)).prEvent_eq,
        prEvent_eq_zero_of_forall_mem_support]
      · exact zero_le
      · intro a' ha'
        rw [support_pure, Set.mem_singleton_iff] at ha'
        subst ha'
        simp only [BadStep, ha, not_true_eq_false, false_and, not_false_eq_true]
    · have hupper : Pr{let a ← answerLaw t.original ht q}[
            BadStep (fun s => (split s).2) t (.inl q) a] ≤
          Pr{let a ← answerLaw t.original ht q}[(split (answerState q a)).2 ∈
            forbiddenCapacities t.combined (fun s => (split s).2) (queryState q)] :=
        prEvent_mono _ _ _ fun a ha => (capacityHit_iff_mem _ _ _ _).mp ha.2
      refine hupper.trans ?_
      cases q with
      | inl x =>
        let fresh : UnusedInputs t.original := ⟨x, by
          intro e he hx
          exact hknown ⟨e.2, by simpa only [edge, hx, Prod.mk.eta] using he⟩⟩
        change Pr{let a ← answerLaw t.original ht (.inl fresh.val)}[
            (split a).2 ∈ forbiddenCapacities t.combined (fun s => (split s).2) x] ≤ _
        rw [fresh_forward_answerLaw t.original ht fresh]
        refine (probEvent_uniformUnusedOutputs_capacity_le split t.original fresh ht
          (forbiddenCapacities t.combined (fun s => (split s).2) x) ?_).trans ?_
        · intro e he
          apply Finset.mem_insert_of_mem
          exact mem_endpointCapacities.mpr ⟨e, List.mem_append_left _ he,
            Or.inr rfl⟩
        · exact ENNReal.div_le_div_right (Nat.cast_le.mpr
            ((card_forbiddenCapacities_le _ _ _).trans (by omega))) _
      | inr y =>
        let fresh : UnusedOutputs t.original := ⟨y, by
          intro e he hy
          exact hknown ⟨e.1, by simpa only [edge, hy, Prod.mk.eta] using he⟩⟩
        let trace : Trace State := ⟨t.original, ht⟩
        have hAnswer := ((evalDistEq_iff_evalDist_eq.mpr
          (map_inverseAnswer_uniformExtensions trace fresh)).prEvent_eq
          (fun a => (split a.val).2 ∈ forbiddenCapacities t.combined (fun s => (split s).2) y))
        rw [prEvent_map] at hAnswer
        rw [answerLaw_eq_uniformExtensions, prEvent_map]
        change Pr{let p ← uniformExtensions t.original ht}[
            (split (inverseAnswer trace fresh p).val).2 ∈
              forbiddenCapacities t.combined (fun s => (split s).2) y] ≤ _
        rw [hAnswer]
        refine (probEvent_uniformUnusedInputs_capacity_le split ⟨t.original, ht⟩ fresh
          (forbiddenCapacities t.combined (fun s => (split s).2) y) ?_).trans ?_
        · intro e he
          apply Finset.mem_insert_of_mem
          exact mem_endpointCapacities.mpr ⟨e, List.mem_append_left _ he,
            Or.inl rfl⟩
        · exact ENNReal.div_le_div_right (Nat.cast_le.mpr
            ((card_forbiddenCapacities_le _ _ _).trans (by omega))) _
  | inr x =>
    change Pr{let z ← hybridProgram t x}[BadStep (fun s => (split s).2) t (.inr x) z.1] ≤ _
    rw [hybridProgram_eq_uniform,
      show ∀ mx : ProbComp (State × Tables State),
        (liftM mx : OptionT ProbComp _) = OptionT.lift mx from fun _ => rfl,
      OptionT.prEvent_lift, prEvent_map]
    simp only [BadStep, capacityHit_iff_mem]
    rw [probEvent_uniform_capacity_eq split]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr
      ((card_forbiddenCapacities_le _ _ _).trans (by omega))) _

omit [SampleableType State] [Finite Rate] [Fintype Capacity] in
/-- A supported normal answer records precisely its chronological normal edge. -/
theorem hybridNormal_support_state (t : Tables State) (ht : Nonempty (Extensions t.original))
    (q : (permutationOracle State).Domain) (z : (permutationOracle State).Range q × Tables State)
    (hz : z ∈ support (hybridNormal t q)) : z.2 = t.recordNormal q z.1 := by
  simp only [hybridNormal, ht, dite_true] at hz
  exact (Subdistribution.gate_state_of_mem_support _ _ _ _ hz).symm

omit [Fintype State] [DecidableEq State] [Finite Rate] [Fintype Capacity] in
/-- A supported special answer records precisely its chronological programmed edge. -/
theorem hybridProgram_support_state (t : Tables State) (x : State) (z : State × Tables State)
    (hz : z ∈ support (hybridProgram t x)) : z.2 = t.recordProgram x z.1 :=
  (Subdistribution.gate_state_of_mem_support _ _ _ _ hz).symm

omit [Finite Rate] [Fintype Capacity] in
/-- A false monitored flag implies both a previously false flag and a safe current capacity
answer. The underlying answer is in the support of the unchanged hybrid transition. -/
theorem monitoredImpl_support_not_bad (capacity : State → Capacity) (t : Tables State)
    (b : Bool) (q : (source State).Domain)
    (z : (source State).Range q × Tables State × Bool)
    (hz : z ∈ support ((monitoredImpl capacity q).run (t, b))) (hfalse : z.2.2 = false) :
    b = false ∧ ¬BadStep capacity t q z.1 ∧
      (z.1, z.2.1) ∈ support ((hybridImpl q).run t) := by
  classical
  change z ∈ support ((fun a => (a.1, a.2, b || decide (BadStep capacity t q a.1))) <$>
    (hybridImpl q).run t) at hz
  rw [support_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  have hb := Bool.or_eq_false_iff.mp hfalse
  exact ⟨hb.1, decide_eq_false_iff_not.mp hb.2, ha⟩

omit [Finite Rate] [Fintype Capacity] in
/-- Every reachable hybrid step preserves original-table compatibility and adds exactly one
edge to the two tables together, including replayed normal edges. -/
theorem hybridImpl_support_invariants (t : Tables State)
    (ht : Nonempty (Extensions t.original)) (q : (source State).Domain)
    (z : (source State).Range q × Tables State)
    (hz : z ∈ support ((hybridImpl q).run t)) :
    Nonempty (Extensions z.2.original) ∧ z.2.combined.length = t.combined.length + 1 := by
  classical
  cases q with
  | inl q =>
    change z ∈ support (hybridNormal t q) at hz
    rw [hybridNormal_eq_answerLaw t ht q] at hz
    replace hz := MonadAttach.support_liftM_subset (m := ProbComp) (n := OptionT ProbComp) _ hz
    rw [support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    rw [answerLaw_eq_uniformExtensions, support_map] at ha
    obtain ⟨p, _, rfl⟩ := ha
    refine ⟨⟨DualTable.recordExtension t.original p _
      ((permutationOracleImpl_eq_iff p.val q _).mp rfl)⟩, ?_⟩
    simp only [Tables.recordNormal, Tables.combined, List.length_append,
      List.length_singleton]
    omega
  | inr x =>
    change z ∈ support (hybridProgram t x) at hz
    rw [hybridProgram_eq_uniform] at hz
    replace hz := MonadAttach.support_liftM_subset (m := ProbComp) (n := OptionT ProbComp) _ hz
    rw [support_map] at hz
    obtain ⟨y, _, rfl⟩ := hz
    refine ⟨ht, ?_⟩
    simp only [Tables.recordProgram, Tables.combined, List.length_append,
      List.length_singleton, Nat.add_assoc]

section Auxiliary

variable {ι : Type} {spec : OracleSpec ι}

omit [Finite Rate] [Fintype Capacity] in
/-- Auxiliary-first monitor: auxiliary calls change neither tables nor the accumulated flag. -/
noncomputable def monitoredWithAux (capacity : State → Capacity)
    (aux : QueryImpl spec (OptionT ProbComp)) :
    QueryImpl (spec + source State) (StateT (Tables State × Bool) (OptionT ProbComp)) where
  toFun
  | .inl q => StateT.mk fun t => (fun a => (a, t)) <$> aux q
  | .inr q => monitoredImpl capacity q

omit [Finite Rate] [Fintype Capacity] in
/-- Forgetting the passive flag recovers the actual hybrid execution exactly, for arbitrary
adaptive source computations and auxiliary handlers. -/
theorem map_forget_monitoredWithAux (capacity : State → Capacity)
    (aux : QueryImpl spec (OptionT ProbComp))
    {β : Type} (oa : OracleComp (spec + source State) β) (t : Tables State) (b : Bool) :
    (fun z => (z.1, z.2.1)) <$> (simulateQ (monitoredWithAux capacity aux) oa).run (t, b) =
      (simulateQ (withAux aux hybridImpl) oa).run t := by
  classical
  apply map_run_simulateQ_eq_of_query_map_eq
    (monitoredWithAux capacity aux) (withAux aux hybridImpl) Prod.fst
  intro q s
  cases q <;> simp [monitoredWithAux, withAux, monitoredImpl, Prod.map]

omit [Fintype State] [DecidableEq State] [SampleableType State] [Finite Rate] [Fintype Capacity] in
/-- Count both normal permutation calls and special iid calls, but not auxiliary queries. -/
def isSampleQuery : (ι ⊕ ((State ⊕ State) ⊕ State)) → Bool
  | .inl _ => false
  | .inr _ => true

/-- For at most `n` monitored calls and `initial table length + n ≤ K`, the per-call
numerators are bounded by `2(K − n) + 1, …, 2K − 1`. Their sum is `n(2K − n)`, giving
`Pr[hit] ≤ n(2K − n) / |𝒞|` for capacity space `𝒞`. -/
theorem probEvent_monitoredWithAux_le [Nonempty Rate]
    (aux : QueryImpl spec (OptionT ProbComp)) {β : Type}
    (split : State ≃ Rate × Capacity) (oa : OracleComp (spec + source State) β)
    (t : Tables State) (ht : Nonempty (Extensions t.original)) (K n : ℕ)
    (hBound : IsQueryBoundP oa (fun q => isSampleQuery q = true) n)
    (hLen : t.combined.length + n ≤ K) :
    Pr{let z ← (simulateQ (monitoredWithAux (fun s => (split s).2) aux) oa).run (t, false)}[
      z.2.2 = true] ≤
      ((n * (2 * K - n) : ℕ) : ENNReal) / Fintype.card Capacity := by
  classical
  induction oa using OracleComp.inductionOn generalizing t n with
  | pure b =>
    change Pr{let z ← (pure (b, t, false) : OptionT ProbComp _)}[z.2.2 = true] ≤ _
    rw [OptionT.prEvent_eq_run]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun o ho => ?_).trans_le zero_le
    simp only [OptionT.run_pure, support_pure, Set.mem_singleton_iff] at ho
    subst ho
    simp only [Option.elim_some, Bool.false_eq_true, not_false_eq_true]
  | query_bind q f ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases q with
    | inl q =>
      have hf : ∀ r, IsQueryBoundP (f r) (fun q => isSampleQuery q = true) n := by
        have h := (isQueryBoundP_query_bind_iff
          (p := fun q => isSampleQuery q = true) (.inl q) f n).mp hBound
        simp only [isSampleQuery, Bool.false_eq_true, not_false_eq_true,
          true_or, ite_false, true_and] at h
        exact h
      change Pr{let z ← ((fun a => (a, t, false)) <$> aux q) >>=
          (fun z => (simulateQ (monitoredWithAux (fun s => (split s).2) aux)
            (f z.1)).run z.2)}[z.2.2 = true] ≤ _
      rw [bind_map_left]
      exact prEvent_bind_le_of_forall_le _ _ _ fun r => ih r t ht n (hf r) hLen
    | inr q =>
      have hf : 0 < n ∧ ∀ r,
          IsQueryBoundP (f r) (fun q => isSampleQuery q = true) (n - 1) := by
        have h := (isQueryBoundP_query_bind_iff
          (p := fun q => isSampleQuery q = true) (.inr q) f n).mp hBound
        simp only [isSampleQuery, not_true_eq_false, false_or, ite_true] at h
        exact h
      change Pr{let z ← (do
          let z ← (hybridImpl q).run t
          pure (z.1, z.2, false || decide (BadStep (fun s => (split s).2) t q z.1))) >>=
            (fun z => (simulateQ (monitoredWithAux (fun s => (split s).2) aux)
              (f z.1)).run z.2)}[z.2.2 = true] ≤ _
      have hb := prEvent_bind_le_prEvent_add_of_support ((hybridImpl q).run t)
        (fun z => (simulateQ (monitoredWithAux (fun s => (split s).2) aux)
          (f z.1)).run (z.2, decide (BadStep (fun s => (split s).2) t q z.1)))
        (fun z => BadStep (fun s => (split s).2) t q z.1) (fun z => z.2.2 = true)
        (by
          intro z hz hgood
          obtain ⟨hcompat, hlength⟩ := hybridImpl_support_invariants t ht q z hz
          simpa only [decide_eq_false hgood] using
            ih z.1 z.2 hcompat (n - 1) (hf.2 z.1) (by omega))
      simp only [bind_assoc, pure_bind, Bool.false_or] at hb ⊢
      refine hb.trans ?_
      have hnK : n ≤ K := by omega
      have hstep := probEvent_hybridImpl_badStep_le split t ht q (K - n + 1) (by omega)
      refine (add_le_add hstep le_rfl).trans_eq ?_
      simp only [div_eq_mul_inv]
      rw [← add_mul, ← Nat.cast_add]
      congr 2
      have hn : n - 1 + 1 = n := by omega
      have hk : K - n + n = K := Nat.sub_add_cancel hnK
      have ha : 2 * K - n + n = 2 * K := Nat.sub_add_cancel (by omega)
      have hb : 2 * K - (n - 1) + (n - 1) = 2 * K :=
        Nat.sub_add_cancel (by omega)
      have hs : 2 * (K - n + 1) - 1 + 1 = 2 * (K - n + 1) := by omega
      nlinarith

end Auxiliary

end DuplexSpongeFS.CapacityBounds

end
