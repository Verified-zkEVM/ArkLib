/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module
public import ArkLib.Security.PermutationProgramming.PermutationTrace
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.AbsorbTrace
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.LazyTable
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Permutation.CapacityBounds
/-!
# The chooser's capacity forest

An adaptive chooser making `Q` permutation calls produces a capacity forest
except with probability at most `Q² / |capacity|`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.AbsorbTraceProof

open OracleComp OracleSpec
open PermutationConditioning RandomPermutation
open DuplexSpongeFS.CapacityBounds (
  forbiddenCapacities notMem_forbiddenCapacities_iff card_forbiddenCapacities_le
  probEvent_uniformUnusedOutputs_capacity_le probEvent_uniformUnusedInputs_capacity_le)
open scoped ENNReal

variable {S R C U : Type} [Fintype S] [DecidableEq S] [Finite R] [Nonempty R]
  [Fintype C] [DecidableEq C]

omit [Fintype S] [DecidableEq S] [Finite R] [Nonempty R] [Fintype C] in
/-- In a fresh answer the new capacity avoids the previously exposed capacities and the
capacity of the known endpoint. Either query direction extends the forest. -/
private theorem forest_cons_of_freshAnswer (split : S ≃ R × C) (rate : S → List U)
    (trace : List (S × S)) (x y : S)
    (forest : CapacityForest trace (fun s => (split s).2) rate)
    (fresh : (split y).2 ∉ forbiddenCapacities trace (fun s => (split s).2) x) :
    CapacityForest ((x, y) :: trace) (fun s => (split s).2) rate := by
  obtain ⟨hne, hfresh⟩ := notMem_forbiddenCapacities_iff.mp fresh
  exact forest.cons x y hne (.inr hfresh)

omit [Fintype S] [DecidableEq S] [Finite R] [Nonempty R] [Fintype C] in
private theorem forest_cons_of_freshInverseAnswer (split : S ≃ R × C) (rate : S → List U)
    (trace : List (S × S)) (x y : S)
    (forest : CapacityForest trace (fun s => (split s).2) rate)
    (fresh : (split x).2 ∉ forbiddenCapacities trace (fun s => (split s).2) y) :
    CapacityForest ((x, y) :: trace) (fun s => (split s).2) rate := by
  obtain ⟨hne, hfresh⟩ := notMem_forbiddenCapacities_iff.mp fresh
  exact forest.cons x y hne.symm (.inl hfresh)

omit [DecidableEq C] in
/-- One actual chooser query breaks the forest only on a fresh forward or inverse capacity hit. -/
theorem lazyImpl_forestFailure_le (split : S ≃ R × C) (rate : S → List U)
    (t : RandomPermutation.Trace S) (q : S ⊕ S)
    (forest : CapacityForest t.edges (fun s => (split s).2) rate) :
    Pr{let z ← (PermutationTrace.lazyImpl q).run t}[¬ CapacityForest z.2.edges
      (fun s => (split s).2) rate] ≤
        ((2 * t.edges.length + 1 : ℕ) : ℝ≥0∞) / Fintype.card C := by
  classical
  let cap := fun s : S => (split s).2
  cases q with
  | inl x =>
    let seen := forbiddenCapacities t.edges cap x
    have hcard := ENNReal.div_le_div_right
      (Nat.cast_le.mpr (card_forbiddenCapacities_le t.edges cap x)) (Fintype.card C)
    simp only [PermutationTrace.lazyImpl, StateT.run_mk, prEvent_map,
      PermutationTrace.sampleExtensions, RandomPermutation.record, RandomPermutation.edge,
      permutationOracleImpl]
    by_cases fresh : ∀ e ∈ t.edges, x ≠ e.1
    · let input : UnusedInputs t.edges := ⟨x, fresh⟩
      let _ := unusedOutputs_nonempty t.edges input t.compatible
      let _ := SampleableType.ofFintype (UnusedOutputs t.edges)
      let : MeasurableSpace (UnusedOutputs t.edges) := ⊤
      have law := (evalDistEq_iff_evalDist_eq.mpr
        (map_answer_uniformExtensions t.edges input t.compatible)).prEvent_eq
        (fun y => cap y.val ∈ seen)
      rw [prEvent_map] at law
      refine (prEvent_mono _ _ _ (fun p hp => ?_)).trans
        (law.le.trans ((probEvent_uniformUnusedOutputs_capacity_le split t.edges input
          t.compatible seen ?_).trans hcard))
      · by_contra hfresh
        exact hp (forest_cons_of_freshAnswer split rate t.edges x (p.val x) forest hfresh)
      · intro e he
        by_contra hfresh
        exact (notMem_forbiddenCapacities_iff.mp hfresh).2 e he |>.2 rfl
    · push Not at fresh
      obtain ⟨e, he, heq⟩ := fresh
      refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).trans_le zero_le
      intro p _ hbad
      have hfun := p.property e he
      exact hbad (forest.cons_of_mem (by simpa only [heq, hfun] using he))
  | inr y =>
    let seen := forbiddenCapacities t.edges cap y
    have hcard := ENNReal.div_le_div_right
      (Nat.cast_le.mpr (card_forbiddenCapacities_le t.edges cap y)) (Fintype.card C)
    simp only [PermutationTrace.lazyImpl, StateT.run_mk, prEvent_map,
      PermutationTrace.sampleExtensions, RandomPermutation.record, RandomPermutation.edge,
      permutationOracleImpl]
    by_cases fresh : ∀ e ∈ t.edges, y ≠ e.2
    · let trace : RandomPermutation.Trace S := ⟨t.edges, t.compatible⟩
      let output : UnusedOutputs trace.edges := ⟨y, fresh⟩
      let _ := trace.compatible.map (inverseAnswer trace output)
      let _ := SampleableType.ofFintype (UnusedInputs trace.edges)
      let : MeasurableSpace (UnusedInputs trace.edges) := ⊤
      have law := (evalDistEq_iff_evalDist_eq.mpr
        (map_inverseAnswer_uniformExtensions trace output)).prEvent_eq
        (fun x => cap x.val ∈ seen)
      rw [prEvent_map] at law
      refine (prEvent_mono _ _ _ (fun p hp => ?_)).trans
        (law.le.trans ((probEvent_uniformUnusedInputs_capacity_le split trace output
          seen ?_).trans hcard))
      · by_contra hfresh
        exact hp (forest_cons_of_freshInverseAnswer split rate t.edges (p.val.symm y)
          y forest hfresh)
      · intro e he
        by_contra hfresh
        exact (notMem_forbiddenCapacities_iff.mp hfresh).2 e he |>.1 rfl
    · push Not at fresh
      obtain ⟨e, he, heq⟩ := fresh
      refine (prEvent_eq_zero_of_forall_mem_support _ _ ?_).trans_le zero_le
      intro p _ hbad
      have hfun : p.val.symm y = e.1 :=
        p.val.symm_apply_eq.mpr ((p.property e he).trans heq.symm).symm
      apply hbad
      apply forest.cons_of_mem
      rw [hfun, heq]
      exact he

end Interactive.DuplexSponge.AbsorbTraceProof

namespace Interactive.DuplexSponge.AbsorbTraceProof

open OracleSpec OracleComp
open scoped ENNReal

/-- The actual routed chooser's lazy trace stays a capacity forest except with probability
`Q² / |capacity|`. Auxiliary and programmer queries do not change its original trace. -/
theorem logImpl_forestFailure_le {S R C U ι α : Type} {aux : OracleSpec ι}
    [Fintype S] [DecidableEq S] [Finite R] [Nonempty R] [SampleableType S]
    [Fintype C]
    (auxImpl : QueryImpl aux ProbComp) (split : S ≃ R × C) (rate : S → List U)
    (program : OracleComp (LazyTable.Source (aux := aux) (S := S)) α) (Q : Nat)
    (hQ : program.IsQueryBoundP (fun q => LazyTable.lazyCall q = true) Q) :
    Pr{let z ← ((simulateQ (LazyTable.logImpl auxImpl) program).run
      (PermutationTrace.emptyTrace, []))}[¬ CapacityForest z.2.1.edges
        (fun s => (split s).2) rate] ≤
      ((Q ^ 2 : Nat) : ℝ≥0∞) / Fintype.card C := by
  let cap := fun s : S => (split s).2
  let forest := fun st : LazyTable.State S => CapacityForest st.1.edges cap rate
  have hstep (st : LazyTable.State S) (hf : forest st)
      (q : (LazyTable.Source (aux := aux) (S := S)).Domain) :
      Pr{let z ← (LazyTable.logImpl auxImpl q).run st}[¬ forest z.2] ≤
        ((if LazyTable.lazyCall q = true then 2 * st.1.edges.length + 1 else 0 :
          Nat) : ENNReal) / Fintype.card C := by
    rcases st with ⟨trace, programmed⟩
    rcases q with q | (q | x)
    · simp [LazyTable.logImpl, StateT.run_mk, LazyTable.lazyCall, forest] at hf ⊢
      simp [hf]
    · simpa [LazyTable.logImpl, StateT.run_mk, prEvent_map, LazyTable.lazyCall, forest]
        using lazyImpl_forestFailure_le split rate trace q hf
    · simp [LazyTable.logImpl, StateT.run_mk, LazyTable.lazyCall, forest] at hf ⊢
      simp [hf]
  have hgrowth (st : LazyTable.State S)
      (q : (LazyTable.Source (aux := aux) (S := S)).Domain)
      (z : (LazyTable.Source (aux := aux) (S := S)).Range q × LazyTable.State S)
      (hz : z ∈ support ((LazyTable.logImpl auxImpl q).run st)) :
      z.2.1.edges.length ≤ st.1.edges.length + (if LazyTable.lazyCall q = true then 1 else 0) := by
    rcases st with ⟨trace, programmed⟩
    rcases q with q | (q | x) <;>
      simp only [LazyTable.logImpl, StateT.run_mk, PermutationTrace.lazyImpl, support_map,
        Set.mem_image] at hz
    · obtain ⟨_, _, rfl⟩ := hz
      simp [LazyTable.lazyCall]
    · obtain ⟨_, ⟨p, _, rfl⟩, rfl⟩ := hz
      simp [LazyTable.lazyCall, RandomPermutation.record]
    · obtain ⟨_, _, rfl⟩ := hz
      simp [LazyTable.lazyCall]
  simpa [forest, cap, PermutationTrace.emptyTrace, pow_two] using
    CapacityMonitor.adaptiveFailure_le (LazyTable.logImpl auxImpl)
      (fun q => LazyTable.lazyCall q = true) (fun st => st.1.edges.length) forest (Fintype.card C)
      hstep hgrowth program (PermutationTrace.emptyTrace, []) Q (CapacityForest.nil cap rate) hQ

end Interactive.DuplexSponge.AbsorbTraceProof
