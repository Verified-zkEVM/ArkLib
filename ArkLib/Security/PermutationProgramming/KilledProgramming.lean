/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.PermutationProgramming.Subdistribution
public import ArkLib.Security.PermutationProgramming.Oracle
public import ArkLib.Security.PermutationProgramming.Conditioning
public import VCVio.EvalDist.EvalDistEq
public import VCVio.EvalDist.Instances.OptionT

/-!
# Adaptive permutation programming with discarded runs

The real oracle samples completions of the original and programmed tables together.
The hybrid samples normal answers from the original table and programming targets from
the full state space. Its restricted version discards precisely the histories that
violate freshness or compatibility. The proof bounds the distance between the real
and unrestricted hybrid laws by the probability of those discarded histories.

The lazy computations use `OptionT ProbComp`. Their run laws include the failure
outcome `none`, and successful joint outcomes retain the full completed permutation.

## Main definitions

* `OracleComp.PermutationProgramming.KilledProgramming.Tables` stores the chronological original and
  programmed edges.
* `OracleComp.PermutationProgramming.KilledProgramming.realImpl`,
  `OracleComp.PermutationProgramming.KilledProgramming.hybridImpl`, and
  `OracleComp.PermutationProgramming.KilledProgramming.killedImpl` are the three lazy handlers.
* `OracleComp.PermutationProgramming.KilledProgramming.finish` retains the source output, both
  tables, and the completed permutation.
* `OracleComp.PermutationProgramming.KilledMass.Good` requires a compatible original table and
  fresh, mutually distinct programmed endpoints.

## Main results

* `OracleComp.PermutationProgramming.KilledProgramming.tvDist_finish_withAux_le_killed_mass` bounds
  the joint run-law distance by the probability of failure in the restricted hybrid.
* `OracleComp.PermutationProgramming.KilledMass.tvDist_finishWithAux_le_bad` bounds the same
  distance by the probability of a bad table when the unrestricted hybrid prefix returns with
  probability one.
The ideal real, hybrid, and killed handlers use classical finite conditional samplers and
compatibility predicates. The table append and query classification operations remain computable.

-/

@[expose] public section

/-! ## Lazy handlers and domination -/

section

open OracleComp OracleSpec MeasureTheory

namespace OracleComp.PermutationProgramming.KilledProgramming

open PermutationConditioning DualTable AnswerDomination Subdistribution

variable {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]

/-- Distinguish public permutation queries from honest squeezing/programming queries. -/
abbrev source (α : Type) := permutationOracle α + forwardPermutationOracle α

/-- Lists retain repetitions; no cardinality is silently replaced by trace length. -/
structure Tables (α : Type) where
  /-- Edges answered by public permutation queries, in forward orientation. -/
  original : List (α × α)
  /-- Edges installed by programming queries. -/
  programmed : List (α × α)

/-- The constraints imposed on the real permutation. -/
def Tables.combined (t : Tables α) := t.original ++ t.programmed

/-- Record a forward or inverse public query in forward orientation. -/
def Tables.recordNormal (t : Tables α) (q : (permutationOracle α).Domain)
    (a : (permutationOracle α).Range q) : Tables α :=
  { t with original := t.original ++ [RandomPermutation.edge q a] }

/-- Record a programmed forward edge. -/
def Tables.recordProgram (t : Tables α) (x y : α) : Tables α :=
  { t with programmed := t.programmed ++ [(x, y)] }

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Compatibility of the combined table implies compatibility of its original part. -/
theorem Tables.original_compatible (t : Tables α)
    (hc : Nonempty (Extensions t.combined)) : Nonempty (Extensions t.original) := by
  obtain ⟨p⟩ := hc
  exact ⟨⟨p.val, fun e he => p.property e (List.mem_append_left _ he)⟩⟩

/-- Real normal-query transition, including the updated original table. Incompatible states
are assigned zero mass; they are unreachable from compatible states. -/
noncomputable def realNormal (t : Tables α) (q : (permutationOracle α).Domain) :
    OptionT ProbComp ((permutationOracle α).Range q × Tables α) := by
  classical
  exact if hc : Nonempty (Extensions t.combined) then
    gate (answerLaw t.combined hc q) (fun _ => True) (t.recordNormal q)
  else failure

/-- Real programming query: an ordinary forward query to the combined permutation. -/
noncomputable def realProgram (t : Tables α) (x : α) : OptionT ProbComp (α × Tables α) := by
  classical
  exact if hc : Nonempty (Extensions t.combined) then
    gate (answerLaw t.combined hc (.inl x)) (fun _ => True) (t.recordProgram x)
  else failure

/-- Killed hybrid normal query: retain only edges avoiding both programmed endpoint sets. -/
noncomputable def killedNormal (t : Tables α) (q : (permutationOracle α).Domain) :
    OptionT ProbComp ((permutationOracle α).Range q × Tables α) := by
  classical
  exact if hc : Nonempty (Extensions t.combined) then
    if FreshProgram t.original t.programmed then
      gate (answerLaw t.original (t.original_compatible hc) q)
        (fun a => NormalSafe t.programmed (RandomPermutation.edge q a)) (t.recordNormal q)
    else failure
  else failure

/-- Killed hybrid programming query: an independent uniform target, retained only when both
the source and target are fresh for the combined table. -/
noncomputable def killedProgram (t : Tables α) (x : α) : OptionT ProbComp (α × Tables α) := by
  classical
  exact if Nonempty (Extensions t.combined) ∧ FreshProgram t.original t.programmed then
    gate ($ᵗ α) (fun y => NormalSafe t.combined (x, y)) (t.recordProgram x)
  else failure

omit [SampleableType α] in
/-- Exact pointwise domination for the joint normal answer and updated tables. -/
theorem killedNormal_le (t : Tables α) (q : (permutationOracle α).Domain)
    (z : (permutationOracle α).Range q × Tables α) :
    Pr{let y ← killedNormal t q}[y = z] ≤ Pr{let y ← realNormal t q}[y = z] := by
  classical
  by_cases hc : Nonempty (Extensions t.combined)
  · by_cases hf : FreshProgram t.original t.programmed
    · simp only [killedNormal, realNormal, hc, hf, dite_true, ite_true]
      exact gate_le _ _ _ _
        (killed_normal_answer_mass_le t.original t.programmed
          (t.original_compatible hc) hf q) z
    · simp [killedNormal, hc, hf]
  · simp [killedNormal, realNormal, hc]

/-- Exact pointwise domination for the joint programming answer and updated tables. -/
theorem killedProgram_le (t : Tables α) (x : α) (z : α × Tables α) :
    Pr{let y ← killedProgram t x}[y = z] ≤ Pr{let y ← realProgram t x}[y = z] := by
  classical
  by_cases hc : Nonempty (Extensions t.combined)
  · by_cases hf : FreshProgram t.original t.programmed
    · simp only [killedProgram, realProgram, hc, hf, and_self, ↓reduceIte, dite_true]
      exact gate_le _ _ _ _ (killed_programming_answer_mass_le t.combined hc x) z
    · simp [killedProgram, hf]
  · simp [killedProgram, realProgram, hc]

/-- Real dual-table oracle, with both directions available to normal queries. -/
noncomputable def realImpl : QueryImpl (source α) (StateT (Tables α) (OptionT ProbComp)) where
  toFun
  | .inl q => StateT.mk fun t => realNormal (α := α) t q
  | .inr x => StateT.mk fun t => realProgram (α := α) t x

/-- The killed, independently programmed hybrid oracle. -/
noncomputable def killedImpl : QueryImpl (source α) (StateT (Tables α) (OptionT ProbComp)) where
  toFun
  | .inl q => StateT.mk fun t => killedNormal (α := α) t q
  | .inr x => StateT.mk fun t => killedProgram (α := α) t x

/-- Unrestricted hybrid normal query: only the original table constrains its answer. -/
noncomputable def hybridNormal (t : Tables α) (q : (permutationOracle α).Domain) :
    OptionT ProbComp ((permutationOracle α).Range q × Tables α) := by
  classical
  exact if ht : Nonempty (Extensions t.original) then
    gate (answerLaw t.original ht q) (fun _ => True) (t.recordNormal q)
  else failure

/-- Unrestricted hybrid programming query. Conflicting programs retain total swap semantics. -/
noncomputable def hybridProgram (t : Tables α) (x : α) : OptionT ProbComp (α × Tables α) :=
  gate ($ᵗ α) (fun _ => True) (t.recordProgram x)

/-- The unmodified hybrid oracle before its deferred program installation. -/
noncomputable def hybridImpl : QueryImpl (source α) (StateT (Tables α) (OptionT ProbComp)) where
  toFun
  | .inl q => StateT.mk fun t => hybridNormal (α := α) t q
  | .inr x => StateT.mk fun t => hybridProgram (α := α) t x

omit [SampleableType α] in
/-- Killing bad normal transitions only decreases the original hybrid mass. -/
theorem killedNormal_le_hybrid (t : Tables α) (q : (permutationOracle α).Domain)
    (z : (permutationOracle α).Range q × Tables α) :
    Pr{let y ← killedNormal t q}[y = z] ≤ Pr{let y ← hybridNormal t q}[y = z] := by
  classical
  by_cases hc : Nonempty (Extensions t.combined)
  · by_cases hf : FreshProgram t.original t.programmed
    · have ht := t.original_compatible hc
      simp only [killedNormal, hybridNormal, hc, hf, ht, dite_true, ite_true]
      apply gate_le
      intro a
      split_ifs
      exacts [le_rfl, zero_le]
    · simp [killedNormal, hc, hf]
  · simp [killedNormal, hc]

omit [Fintype α] [DecidableEq α] in
/-- Killing bad programming transitions only decreases the original hybrid mass. -/
theorem killedProgram_le_hybrid (t : Tables α) (x : α) (z : α × Tables α) :
    Pr{let y ← killedProgram t x}[y = z] ≤ Pr{let y ← hybridProgram t x}[y = z] := by
  classical
  by_cases h : Nonempty (Extensions t.combined) ∧ FreshProgram t.original t.programmed
  · simp only [killedProgram, hybridProgram, h]
    apply gate_le
    intro a
    split_ifs
    exacts [le_rfl, zero_le]
  · unfold killedProgram
    split_ifs
    simp

/-- Complete the actual hybrid's base permutation and install its entire deferred program. -/
noncomputable def hybridCompletion (t : Tables α) : OptionT ProbComp (Equiv.Perm α) := by
  classical
  exact if ht : Nonempty (Extensions t.original) then
    liftM ((fun p => install p t.programmed) <$> uniformPermutations t.original ht)
  else failure

/-- Complete the real permutation uniformly under all its exposed constraints. -/
noncomputable def realCompletion (t : Tables α) : OptionT ProbComp (Equiv.Perm α) := by
  classical
  exact if hc : Nonempty (Extensions t.combined) then
    liftM (uniformPermutations t.combined hc)
  else failure

/-- Kill any non-fresh final table before installing the hybrid's program. -/
noncomputable def killedCompletion (t : Tables α) : OptionT ProbComp (Equiv.Perm α) := by
  classical
  exact if FreshProgram t.original t.programmed then hybridCompletion t else failure

omit [SampleableType α] in
/-- The killed completion is a subdistribution of the actual hybrid completion. -/
theorem killedCompletion_le_hybrid (t : Tables α) (p : Equiv.Perm α) :
    Pr{let y ← killedCompletion t}[y = p] ≤ Pr{let y ← hybridCompletion t}[y = p] := by
  classical
  unfold killedCompletion
  split_ifs <;> simp

omit [SampleableType α] in
/-- The complete installed permutation agrees in law on fresh tables. This is the step that
protects arbitrary subsequent oracle queries, not only the visible transcript. -/
theorem killedCompletion_le_real (t : Tables α) (p : Equiv.Perm α) :
    Pr{let y ← killedCompletion t}[y = p] ≤ Pr{let y ← realCompletion t}[y = p] := by
  classical
  by_cases hf : FreshProgram t.original t.programmed
  · by_cases ht : Nonempty (Extensions t.original)
    · have hc : Nonempty (Extensions t.combined) :=
        extensions_append_nonempty t.original t.programmed hf ht
      simp only [killedCompletion, hf, ite_true, hybridCompletion, ht, dite_true,
        realCompletion, hc]
      refine le_of_eq ?_
      change Pr{let y ← OptionT.lift ((fun p => install p t.programmed) <$>
          uniformPermutations t.original ht)}[y = p] =
        Pr{let y ← OptionT.lift (uniformPermutations t.combined hc)}[y = p]
      rw [OptionT.prEvent_lift, OptionT.prEvent_lift]
      exact (evalDistEq_iff_evalDist_eq.mpr
        (map_install_uniformPermutations t.original t.programmed hf ht)).prEvent_eq _
    · simp [killedCompletion, hf, hybridCompletion, ht]
  · simp [killedCompletion, hf]

/-- Run an adaptive program and retain its output, both tables, and the entire final permutation. -/
def finish {ι β : Type} {oSpec : OracleSpec ι}
    (impl : QueryImpl oSpec (StateT (Tables α) (OptionT ProbComp)))
    (complete : Tables α → OptionT ProbComp (Equiv.Perm α)) (oa : OracleComp oSpec β)
    (t : Tables α) : OptionT ProbComp ((β × Tables α) × Equiv.Perm α) := do
  let result ← (simulateQ impl oa).run t
  let p ← complete result.2
  pure (result, p)

/-- Add arbitrary common auxiliary queries, such as private coins and a fixed sampled hash.
These queries do not change the two permutation tables. -/
def withAux {ι : Type} {aux : OracleSpec ι} (auxImpl : QueryImpl aux (OptionT ProbComp))
    (impl : QueryImpl (source α) (StateT (Tables α) (OptionT ProbComp))) :
    QueryImpl (aux + source α) (StateT (Tables α) (OptionT ProbComp)) where
  toFun
  | .inl q => StateT.mk fun t => do
      let a ← auxImpl q
      pure (a, t)
  | .inr q => impl q

/-- Adaptive comparison with common auxiliary queries and the entire final permutation.
The auxiliary handler may be chosen from a previously sampled hash family. -/
theorem tvDist_finish_withAux_le_killed_mass {ι β : Type} {aux : OracleSpec ι}
    (auxImpl : QueryImpl aux (OptionT ProbComp)) (oa : OracleComp (aux + source α) β)
    (t : Tables α) :
    discreteTVDist (finish (withAux auxImpl hybridImpl) hybridCompletion oa t).run
        (finish (withAux auxImpl realImpl) realCompletion oa t).run ≤
      (Pr{let o ← (finish (withAux auxImpl killedImpl) killedCompletion oa t).run}[
        o = none]).toReal := by
  apply discreteTVDist_le_failure_of_common _ _
    (finish (withAux auxImpl killedImpl) killedCompletion oa t)
  all_goals
    intro z
    apply Subdistribution.bind_le
    · apply probOutput_simulateQ_run_le
      intro q s a s'
      cases q with
      | inl q => exact le_rfl
      | inr q =>
        cases q with
        | inl q => first
          | exact killedNormal_le_hybrid s q (a, s')
          | exact killedNormal_le s q (a, s')
        | inr x => first
          | exact killedProgram_le_hybrid s x (a, s')
          | exact killedProgram_le s x (a, s')
    · intro result output
      apply Subdistribution.bind_le
      · first
        | exact killedCompletion_le_hybrid result.2
        | exact killedCompletion_le_real result.2
      · intro p z'
        exact le_rfl

end OracleComp.PermutationProgramming.KilledProgramming

end

/-! ## Discarded mass and the hybrid bad event -/

section

open OracleComp OracleSpec MeasureTheory

namespace OracleComp.PermutationProgramming.KilledMass

open PermutationConditioning DualTable Subdistribution KilledProgramming

variable {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]

/-- Well-formed original constraints and fresh, mutually distinct programmed endpoints. -/
def Good (t : Tables α) : Prop :=
  Nonempty (Extensions t.original) ∧ FreshProgram t.original t.programmed

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Appending a normal query cannot restore a lost good-table invariant. -/
theorem good_of_recordNormal (t : Tables α) (q : (permutationOracle α).Domain)
    (a : (permutationOracle α).Range q) (h : Good (t.recordNormal q a)) : Good t := by
  obtain ⟨⟨p⟩, hf⟩ := h
  refine ⟨⟨⟨p.val, fun e he => p.property e (List.mem_append_left _ he)⟩⟩, ?_⟩
  exact (fresh_program_record_normal_iff t.original t.programmed _).mp hf |>.1

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Goodness after programming is exactly prior goodness and freshness of the new endpoints. -/
theorem good_recordProgram_iff (t : Tables α) (x y : α) :
    Good (t.recordProgram x y) ↔ Good t ∧ NormalSafe t.combined (x, y) := by
  simp only [Good, Tables.recordProgram, Tables.combined, fresh_program_append_singleton_iff]
  exact and_assoc.symm

omit [SampleableType α] in
/-- At a good output, the normal-query killed and unrestricted hybrid masses are equal. -/
theorem killedNormal_eq_hybrid_of_good (t : Tables α) (q : (permutationOracle α).Domain)
    (z : (permutationOracle α).Range q × Tables α) (hz : Good z.2) :
    Pr{let y ← killedNormal t q}[y = z] = Pr{let y ← hybridNormal t q}[y = z] := by
  classical
  let _ : DecidableEq (Tables α) := Classical.decEq _
  by_cases ht : Nonempty (Extensions t.original)
  · by_cases hn : t.recordNormal q z.1 = z.2
    · have hg : Good (t.recordNormal q z.1) := hn.symm ▸ hz
      have hfhs := (fresh_program_record_normal_iff t.original t.programmed
        (RandomPermutation.edge q z.1)).mp hg.2
      have hc : Nonempty (Extensions t.combined) :=
        extensions_append_nonempty t.original t.programmed hfhs.1 ht
      simp only [killedNormal, hybridNormal, hc, hfhs.1, ht, dite_true, ite_true]
      rw [gate_apply, gate_apply]
      simp only [hfhs.2, hn, and_self, ite_true]
    · unfold killedNormal hybridNormal
      split_ifs <;> (repeat rw [gate_apply]) <;>
        simp only [hn, and_false, ite_false, prEvent_failure]
  · have hc : ¬Nonempty (Extensions t.combined) := fun h => ht (t.original_compatible h)
    unfold killedNormal hybridNormal
    split_ifs
    rfl

omit [Fintype α] [DecidableEq α] in
/-- At a good output, the programming-query killed and unrestricted hybrid masses are equal. -/
theorem killedProgram_eq_hybrid_of_good (t : Tables α) (x : α)
    (z : α × Tables α) (hz : Good z.2) :
    Pr{let y ← killedProgram t x}[y = z] = Pr{let y ← hybridProgram t x}[y = z] := by
  classical
  let _ : DecidableEq (Tables α) := Classical.decEq _
  by_cases hn : t.recordProgram x z.1 = z.2
  · have hg := (good_recordProgram_iff t x z.1).mp (hn.symm ▸ hz)
    have hc : Nonempty (Extensions t.combined) :=
      extensions_append_nonempty t.original t.programmed hg.1.2 hg.1.1
    have hguard : Nonempty (Extensions t.combined) ∧ FreshProgram t.original t.programmed :=
      ⟨hc, hg.1.2⟩
    simp only [killedProgram, hybridProgram, hguard, and_self, ↓reduceIte]
    rw [gate_apply, gate_apply]
    simp only [hg.2, hn, and_self, ite_true]
  · unfold killedProgram hybridProgram
    split_ifs <;> (repeat rw [gate_apply]) <;>
      simp only [hn, and_false, ite_false, prEvent_failure]

/-- The unrestricted hybrid cannot regain goodness once a table becomes bad. -/
theorem hybrid_bad_mono (q : (source α).Domain) (t : Tables α) (ht : ¬Good t)
    (z : (source α).Range q × Tables α)
    (hz : z ∈ support ((hybridImpl q).run t)) : ¬Good z.2 := by
  intro hg
  cases q with
  | inl q =>
    change z ∈ support (hybridNormal t q) at hz
    unfold hybridNormal at hz
    split_ifs at hz with hc
    · have he := gate_state_of_mem_support _ _ _ z hz
      exact ht (good_of_recordNormal t q z.1 (he.symm ▸ hg))
    · simp at hz
  | inr x =>
    change z ∈ support (hybridProgram t x) at hz
    have he := gate_state_of_mem_support _ _ _ z hz
    exact ht ((good_recordProgram_iff t x z.1).mp (he.symm ▸ hg)).1

omit [SampleableType α] in
/-- A bad final table has no surviving completion. -/
theorem killedCompletion_eq_zero_of_not_good (t : Tables α) (h : ¬Good t) :
    killedCompletion t = failure := by
  classical
  by_cases hf : FreshProgram t.original t.programmed
  · have ht : ¬Nonempty (Extensions t.original) := fun ht => h ⟨ht, hf⟩
    simp only [killedCompletion, hf, ite_true, hybridCompletion, ht, dite_false]
  · simp only [killedCompletion, hf, ite_false]

omit [SampleableType α] in
/-- Equality of good prefix masses suffices when all bad final tables are discarded. The two
finished computations then have the same law, failure included. -/
theorem finish_eq_of_good_run {ι β : Type} {oSpec : OracleSpec ι}
    (implLeft implRight : QueryImpl oSpec (StateT (Tables α) (OptionT ProbComp)))
    (oa : OracleComp oSpec β) (t : Tables α)
    (heq : ∀ z, Good z.2 → Pr{let y ← (simulateQ implLeft oa).run t}[y = z] =
      Pr{let y ← (simulateQ implRight oa).run t}[y = z]) :
    (letI : MeasurableSpace (Option ((β × Tables α) × Equiv.Perm α)) := ⊤
    𝒟[(finish implLeft killedCompletion oa t).run] =
      𝒟[(finish implRight killedCompletion oa t).run]) := by
  classical
  refine OptionT.evalDist_run_eq_of_evalDistEq (evalDistEq_iff_evalDist_eq.mpr ?_)
  let : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
  let : MeasurableSpace (β × Tables α) := ⊤
  simp only [finish, OptionT.evalDist_bind_of_discrete]
  ext T hT
  rw [Measure.bind_apply hT Measurable.of_discrete.aemeasurable,
    Measure.bind_apply hT Measurable.of_discrete.aemeasurable,
    lintegral_evalDist_eq_tsum_of_support_finite _
      (OptionT.support_finite_of_run _ (support_finite _)),
    lintegral_evalDist_eq_tsum_of_support_finite _
      (OptionT.support_finite_of_run _ (support_finite _))]
  apply tsum_congr
  intro result
  by_cases hg : Good result.2
  · rw [heq result hg]
  · rw [killedCompletion_eq_zero_of_not_good result.2 hg]
    simp only [failure_bind, OptionT.evalDist_failure, FunLike.coe_zero, Pi.zero_apply, mul_zero]

omit [SampleableType α] in
/-- For a total prefix ending in tables `T_final`, completing only good tables gives
`Pr[completed outcome = none] = Pr[¬Good(T_final)]`. -/
theorem probFailure_finish_killedCompletion {ι β : Type} {oSpec : OracleSpec ι}
    (impl : QueryImpl oSpec (StateT (Tables α) (OptionT ProbComp))) (oa : OracleComp oSpec β)
    (t : Tables α) (htotal : Pr{let _ ← (simulateQ impl oa).run t}[True] = 1) :
    Pr{let o ← (finish impl killedCompletion oa t).run}[o = none] =
      Pr{let z ← (simulateQ impl oa).run t}[¬Good z.2] := by
  classical
  have hsucc : Pr{let _ ← finish impl killedCompletion oa t}[True] =
      Pr{let z ← (simulateQ impl oa).run t}[Good z.2] := by
    unfold finish
    simpa only [bind_pure] using prEvent_bind_congr ((simulateQ impl oa).run t)
      (fun result => killedCompletion result.2 >>= fun p => pure (result, p))
      pure (fun _ => True) (fun result => Good result.2) (fun result => by
        by_cases hg : Good result.2
        · simp only [killedCompletion, hg.2, ite_true, hybridCompletion, hg.1, dite_true,
            prEvent_norm]
          change Pr{let _ ← (OptionT.lift (_ : ProbComp (Equiv.Perm α)) :
            OptionT ProbComp (Equiv.Perm α))}[True] = _
          rw [OptionT.prEvent_lift, OracleComp.prEvent_true_eq_one]
          simp [hg]
        · simp [killedCompletion_eq_zero_of_not_good result.2 hg, hg])
  have htot := prEvent_add_prEvent_not ((simulateQ impl oa).run t) (fun z => Good z.2)
  rw [← prEvent_true_eq_evalDist_apply_univ, prEvent_map, htotal] at htot
  rw [OptionT.prEvent_run_eq_none, hsucc, ← htot, ENNReal.add_sub_cancel_left]
  exact (prEvent_le_one _).trans_lt ENNReal.one_lt_top |>.ne

/-- Common auxiliary queries leave a bad table bad. -/
theorem hybridWithAux_bad_mono {ι : Type} {aux : OracleSpec ι}
    (auxImpl : QueryImpl aux (OptionT ProbComp)) (q : (aux + source α).Domain)
    (t : Tables α) (ht : ¬Good t) (z : (aux + source α).Range q × Tables α)
    (hz : z ∈ support ((withAux auxImpl hybridImpl q).run t)) : ¬Good z.2 := by
  cases q with
  | inl q =>
    obtain ⟨a, _, hz⟩ := MonadAttach.mem_support_bind.mp hz
    have he := MonadAttach.mem_support_pure.mp hz
    exact he.symm ▸ ht
  | inr q => exact hybrid_bad_mono q t ht z hz

/-- Good masses still agree when the computation has common private-coin or hash queries. -/
theorem killed_runWithAux_eq_hybrid_of_good {ι β : Type} {aux : OracleSpec ι}
    (auxImpl : QueryImpl aux (OptionT ProbComp)) (oa : OracleComp (aux + source α) β)
    (t : Tables α) (z : β × Tables α) (hz : Good z.2) :
    Pr{let y ← (simulateQ (withAux auxImpl killedImpl) oa).run t}[y = z] =
      Pr{let y ← (simulateQ (withAux auxImpl hybridImpl) oa).run t}[y = z] := by
  apply probOutput_run_eq_of_good _ _ Good _ (hybridWithAux_bad_mono auxImpl) oa t z hz
  intro q s a s' hs'
  cases q with
  | inl q => rfl
  | inr q =>
    cases q with
    | inl q => exact killedNormal_eq_hybrid_of_good s q (a, s') hs'
    | inr x => exact killedProgram_eq_hybrid_of_good s x (a, s') hs'

/-- Adaptive up-to-bad comparison including auxiliary randomness and the full final permutation. -/
theorem tvDist_finishWithAux_le_bad {ι β : Type} {aux : OracleSpec ι}
    (auxImpl : QueryImpl aux (OptionT ProbComp)) (oa : OracleComp (aux + source α) β)
    (t : Tables α)
    (htotal : Pr{let _ ← (simulateQ (withAux auxImpl hybridImpl) oa).run t}[True] = 1) :
    discreteTVDist (finish (withAux auxImpl hybridImpl) hybridCompletion oa t).run
        (finish (withAux auxImpl realImpl) realCompletion oa t).run ≤
      (Pr{let z ← (simulateQ (withAux auxImpl hybridImpl) oa).run t}[¬Good z.2]).toReal := by
  have heq := finish_eq_of_good_run (withAux auxImpl killedImpl) (withAux auxImpl hybridImpl)
    oa t (killed_runWithAux_eq_hybrid_of_good auxImpl oa t)
  calc
    _ ≤ (Pr{let o ← (finish (withAux auxImpl killedImpl) killedCompletion oa t).run}[
          o = none]).toReal :=
      tvDist_finish_withAux_le_killed_mass auxImpl oa t
    _ = _ := by
      rw [(evalDistEq_iff_evalDist_eq.mpr heq).prEvent_eq,
        probFailure_finish_killedCompletion _ oa t htotal]

end OracleComp.PermutationProgramming.KilledMass

end
