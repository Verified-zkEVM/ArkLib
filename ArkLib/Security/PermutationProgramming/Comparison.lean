/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Security.PermutationProgramming.KilledProgramming
public import ArkLib.Security.PermutationProgramming.Subdistribution
public import VCVio.EvalDist.EvalDistEq
public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection

/-!
# Permutation programming comparison

The eager real experiment answers all tagged permutation queries with one uniform
permutation. The eager hybrid answers normal queries with one uniform base permutation,
draws independent uniform programming targets, and installs the recorded program at
termination. Both experiments allow adaptive total auxiliary queries.

The lazy-to-eager equalities retain the result, both chronological tables, and the final
permutation. The total variation bound uses the bad-table probability in the eager
hybrid. Conflicting programs are evaluated by chronological swaps.

## Main definitions

* `OracleComp.PermutationProgramming.Endpoints.eagerRealWithAux` samples one real
  permutation and retains the source output, chronological tables, and final permutation.
* `OracleComp.PermutationProgramming.Endpoints.eagerHybridWithAux` samples one base
  permutation and installs the program recorded during hybrid execution.

## Main results

* `OracleComp.PermutationProgramming.Endpoints.real_finishWithAux_empty` and
  `OracleComp.PermutationProgramming.Endpoints.hybrid_finishWithAux_empty` equate the lazy
  and eager joint run laws from empty tables, including the final permutation.
* `OracleComp.PermutationProgramming.Comparison.tvDist_eagerWithAux_le_bad` bounds the joint
  total variation distance between the eager experiments by the probability of a bad table in the
  eager hybrid.
-/

@[expose] public section

/-! ## Eager endpoints and their run laws -/

section

open OracleComp OracleSpec MeasureTheory

namespace OracleComp.PermutationProgramming.Endpoints

open PermutationConditioning KilledProgramming

variable {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]

/-- Eager hybrid: only normal queries inspect the base permutation; every programming
target is a new independent uniform sample, even when its source or target repeats. -/
def eagerHybridImpl (p : Equiv.Perm α) : QueryImpl (source α) (StateT (Tables α) ProbComp) where
  toFun
  | .inl q => StateT.mk fun t =>
      pure (permutationOracleImpl p q, t.recordNormal q (permutationOracleImpl p q))
  | .inr x => StateT.mk fun t =>
      (fun y => (y, t.recordProgram x y)) <$> ($ᵗ α)

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Eager real oracle: both tags inspect the very same permutation. -/
def eagerRealImpl (p : Equiv.Perm α) : QueryImpl (source α) (StateT (Tables α) ProbComp) where
  toFun
  | .inl q => StateT.mk fun t =>
      pure (permutationOracleImpl p q, t.recordNormal q (permutationOracleImpl p q))
  | .inr x => StateT.mk fun t => pure (p x, t.recordProgram x (p x))

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem record_original (t : Tables α) (q : (permutationOracle α).Domain)
    (p : Extensions t.original) :
    Nonempty (Extensions (t.recordNormal q (permutationOracleImpl p.val q)).original) :=
  ⟨DualTable.recordExtension t.original p _
    ((RandomPermutation.permutationOracleImpl_eq_iff p.val q _).mp rfl)⟩

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem record_combined (t : Tables α) (q : (permutationOracle α).Domain)
    (p : Extensions t.combined) :
    Nonempty (Extensions (t.recordNormal q (permutationOracleImpl p.val q)).combined) := by
  refine ⟨extensionsEquivOfMemIff (t.combined ++ [_]) _
    (fun e => by simp only [Tables.combined, Tables.recordNormal, List.mem_append,
      List.mem_singleton]; tauto)
    (DualTable.recordExtension t.combined p _
      ((RandomPermutation.permutationOracleImpl_eq_iff p.val q _).mp rfl))⟩

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem program_combined (t : Tables α) (x : α) (p : Extensions t.combined) :
    Nonempty (Extensions (t.recordProgram x (p.val x)).combined) := by
  simpa only [Tables.combined, Tables.recordProgram, List.append_assoc] using
    (⟨DualTable.recordExtension t.combined p (x, p.val x) rfl⟩ :
      Nonempty (Extensions (t.combined ++ [(x, p.val x)])))

omit [SampleableType α] in
/-- Full-completion disintegration is insensitive to the position at which the exposed
constraint is recorded. This changes only the constraint representation, never swap order. -/
private theorem bind_observe (trace : List (α × α)) (ht : Nonempty (Extensions trace))
    (q : (permutationOracle α).Domain)
    (next : (permutationOracle α).Range q → List (α × α))
    (hm : ∀ a e, e ∈ next a ↔ e ∈ trace ∨ e = RandomPermutation.edge q a)
    (hn : ∀ p : Extensions trace, Nonempty (Extensions (next (permutationOracleImpl p.val q))))
    {β : Type} [MeasurableSpace β]
    (k : (permutationOracle α).Range q → Equiv.Perm α → ProbComp β) :
    𝒟[uniformExtensions trace ht >>= fun p =>
      uniformExtensions (next (permutationOracleImpl p.val q)) (hn p) >>=
        fun p' => k (permutationOracleImpl p.val q) p'.val] =
      𝒟[uniformExtensions trace ht >>= fun p => k (permutationOracleImpl p.val q) p.val] := by
  refine Eq.trans ?_ (DualTable.bind_uniformExtensions_recordNormal ⟨trace, ht⟩ q k)
  refine evalDist_bind_congr _ _ _ fun p => ?_
  have hu := uniformPermutations_congr (next (permutationOracleImpl p.val q))
    (DualTable.recordNormal ⟨trace, ht⟩ q p).edges (hn p)
    (DualTable.recordNormal ⟨trace, ht⟩ q p).compatible (by
      intro e
      simpa only [DualTable.recordNormal, List.mem_append, List.mem_singleton] using
        hm (permutationOracleImpl p.val q) e)
  simpa only [uniformPermutations, bind_map_left] using
    ((evalDistEq_iff_evalDist_eq.mpr hu).bind_left (k (permutationOracleImpl p.val q))).evalDist_eq

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Rewrite the distribution of the monadic lift generated by the endpoint runners. -/
private theorem evalDist_liftM {A : Type} [MeasurableSpace A] (mx : ProbComp A) :
    𝒟[(liftM mx : OptionT ProbComp A)] = 𝒟[mx] :=
  OptionT.evalDist_lift mx

/-- No ordinary or programmed edges are present at the start of either experiment. -/
def emptyTables : Tables α := ⟨[], []⟩

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem empty_compatible : Nonempty (Extensions ([] : List (α × α))) :=
  ⟨⟨Equiv.refl α, by simp⟩⟩

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- A computation whose successful-output law is that of a total computation is lossless. -/
private theorem prEvent_true_of_evalDist_eq {A : Type} {mx : OptionT ProbComp A}
    {my : ProbComp A} (h : (letI : MeasurableSpace A := ⊤; 𝒟[mx] = 𝒟[my])) :
    Pr{let _ ← mx}[True] = 1 := by
  let : MeasurableSpace A := ⊤
  rw [prEvent_true_eq_evalDist_apply_univ, h, ← prEvent_true_eq_evalDist_apply_univ,
    OracleComp.prEvent_true_eq_one]

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Lift a total first draw while comparing continuation laws in the underlying monad. -/
private theorem bind_lift_eq {A B : Type} [MeasurableSpace B]
    (mx : ProbComp A) (f : A → OptionT ProbComp B) (g : A → ProbComp B)
    (h : ∀ a, 𝒟[f a] = 𝒟[g a]) :
    𝒟[(liftM mx : OptionT ProbComp A) >>= f] = 𝒟[mx >>= g] := by
  have hl (a : A) : 𝒟[f a] = 𝒟[(liftM (g a) : OptionT ProbComp B)] :=
    (h a).trans (evalDist_liftM (g a)).symm
  rw [evalDist_bind_congr _ _ _ hl, ← liftM_bind, evalDist_liftM]

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- One source query followed by its continuation, with completion deferred to termination. -/
private theorem finish_query_bind {ι β : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT (Tables α) (OptionT ProbComp)))
    (complete : Tables α → OptionT ProbComp (Equiv.Perm α)) (q : spec.Domain)
    (next : spec.Range q → OracleComp spec β) (t : Tables α) :
    finish impl complete ((liftM (OracleSpec.query q) : OracleComp spec _) >>= next) t =
      (impl q).run t >>= fun z => finish impl complete (next z.1) z.2 := by
  simp only [finish, simulateQ_bind, StateT.run_bind, simulateQ_spec_query, bind_assoc]

section Auxiliary

variable {ι : Type} {aux : OracleSpec ι}

omit [Fintype α] [DecidableEq α] [SampleableType α] in
private theorem withAux_query_inr (auxImpl : QueryImpl aux (OptionT ProbComp))
    (impl : QueryImpl (source α) (StateT (Tables α) (OptionT ProbComp)))
    (q : (source α).Domain) :
    withAux auxImpl impl (.inr q) = impl q := rfl

private theorem hybridImpl_normal_query (q : (permutationOracle α).Domain) :
    hybridImpl (.inl q) = StateT.mk (fun t => hybridNormal t q) := rfl

omit [SampleableType α] in
private theorem realImpl_normal_query (q : (permutationOracle α).Domain) :
    realImpl (.inl q) = StateT.mk (fun t => realNormal t q) := rfl

private theorem hybridImpl_program_query (x : α) :
    hybridImpl (.inr x) = StateT.mk (fun t => hybridProgram t x) := rfl

omit [SampleableType α] in
private theorem realImpl_program_query (x : α) :
    realImpl (.inr x) = StateT.mk (fun t => realProgram t x) := rfl

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Total counterpart of `KilledProgramming.withAux`, leaving both tables unchanged on
auxiliary calls. The fixed auxiliary handler is independent of the hidden permutation. -/
def withAuxTotal (auxImpl : QueryImpl aux ProbComp)
    (impl : QueryImpl (source α) (StateT (Tables α) ProbComp)) :
    QueryImpl (aux + source α) (StateT (Tables α) ProbComp) where
  toFun
  | .inl q => StateT.mk fun t => do
      let a ← auxImpl q
      pure (a, t)
  | .inr q => impl q

/-- Eager hybrid completion with the same auxiliary handler as the lazy experiment. -/
def eagerHybridFinishWithAux (auxImpl : QueryImpl aux ProbComp) {β : Type} (p : Equiv.Perm α)
    (oa : OracleComp (aux + source α) β) (t : Tables α) :
    ProbComp ((β × Tables α) × Equiv.Perm α) := do
  let z ← (simulateQ (withAuxTotal auxImpl (eagerHybridImpl p)) oa).run t
  pure (z, install p z.2.programmed)

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Eager real completion with auxiliary calls that do not alter the fixed permutation. -/
def eagerRealFinishWithAux (auxImpl : QueryImpl aux ProbComp) {β : Type} (p : Equiv.Perm α)
    (oa : OracleComp (aux + source α) β) (t : Tables α) :
    ProbComp ((β × Tables α) × Equiv.Perm α) := do
  let z ← (simulateQ (withAuxTotal auxImpl (eagerRealImpl p)) oa).run t
  pure (z, p)

/-- Successful-output form of the hybrid eager/lazy equality with auxiliary queries. -/
private theorem hybrid_finishWithAux_eq_eager_aux (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (oa : OracleComp (aux + source α) β) (t : Tables α)
    (ht : Nonempty (Extensions t.original)) :
    (letI : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
    𝒟[finish (withAux (auxImpl.liftTarget (OptionT ProbComp)) hybridImpl) hybridCompletion oa t] =
      𝒟[uniformExtensions t.original ht >>= fun p =>
        eagerHybridFinishWithAux auxImpl p.val oa t]) := by
  classical
  let : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
  induction oa using OracleComp.inductionOn generalizing t with
  | pure b =>
    simp only [finish, simulateQ_pure, StateT.run_pure, pure_bind, hybridCompletion, ht,
      dite_true, eagerHybridFinishWithAux, uniformPermutations, Functor.map_map]
    rw [bind_pure_comp, ← liftM_map, evalDist_liftM, Functor.map_map, map_eq_bind_pure_comp]
    rfl
  | query_bind q next ih =>
    cases q with
    | inl q =>
      simp only [finish_query_bind, withAux, StateT.run_mk, bind_assoc, pure_bind]
      refine (bind_lift_eq _ _ _ fun a => ih a t ht).trans ?_
      refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine evalDist_bind_congr _ _ _ fun p => ?_
      simp only [eagerHybridFinishWithAux, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        withAuxTotal, StateT.run_mk, bind_assoc, pure_bind]
      rfl
    | inr q =>
      cases q with
      | inl q =>
        simp only [finish_query_bind, withAux_query_inr, hybridImpl_normal_query,
          StateT.run_mk, hybridNormal, ht, dite_true, Subdistribution.gate_true,
          AnswerDomination.answerLaw_eq_uniformExtensions, Functor.map_map,
          liftM_map, bind_map_left]
        refine (bind_lift_eq _ _ _ fun (p : Extensions t.original) =>
          ih (permutationOracleImpl p.val q) _ (record_original t q p)).trans ?_
        refine (bind_observe t.original ht q (fun a => (t.recordNormal q a).original)
          (fun a e => by simp [Tables.recordNormal]) (record_original t q)
          (fun a p => eagerHybridFinishWithAux auxImpl p (next a) (t.recordNormal q a))).trans ?_
        refine evalDist_bind_congr _ _ _ fun p => ?_
        simp only [eagerHybridFinishWithAux, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, withAuxTotal, eagerHybridImpl, StateT.run_mk, pure_bind]
      | inr x =>
        simp only [finish_query_bind, withAux_query_inr, hybridImpl_program_query,
          StateT.run_mk, hybridProgram, Subdistribution.gate_true, liftM_map, bind_map_left]
        refine (bind_lift_eq ($ᵗ α) _ _ fun (y : α) => ih y (t.recordProgram x y) ht).trans ?_
        refine (OracleComp.evalDist_bind_bind_swap ($ᵗ α) (uniformExtensions t.original ht)
          (fun y p =>
            eagerHybridFinishWithAux auxImpl p.val (next y) (t.recordProgram x y))).trans ?_
        refine evalDist_bind_congr _ _ _ fun p => ?_
        simp only [eagerHybridFinishWithAux, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, withAuxTotal, eagerHybridImpl, StateT.run_mk, bind_map_left, bind_assoc]
        rfl

omit [SampleableType α] in
/-- Successful-output form of the real eager/lazy equality with auxiliary queries. -/
private theorem real_finishWithAux_eq_eager_aux (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (oa : OracleComp (aux + source α) β) (t : Tables α)
    (ht : Nonempty (Extensions t.combined)) :
    (letI : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
    𝒟[finish (withAux (auxImpl.liftTarget (OptionT ProbComp)) realImpl) realCompletion oa t] =
      𝒟[uniformExtensions t.combined ht >>= fun p =>
        eagerRealFinishWithAux auxImpl p.val oa t]) := by
  classical
  let : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
  induction oa using OracleComp.inductionOn generalizing t with
  | pure b =>
    simp only [finish, simulateQ_pure, StateT.run_pure, pure_bind, realCompletion, ht,
      dite_true, eagerRealFinishWithAux, uniformPermutations]
    rw [bind_pure_comp, ← liftM_map, evalDist_liftM, Functor.map_map, map_eq_bind_pure_comp]
    rfl
  | query_bind q next ih =>
    cases q with
    | inl q =>
      simp only [finish_query_bind, withAux, StateT.run_mk, bind_assoc, pure_bind]
      refine (bind_lift_eq _ _ _ fun a => ih a t ht).trans ?_
      refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
      refine evalDist_bind_congr _ _ _ fun p => ?_
      simp only [eagerRealFinishWithAux, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        withAuxTotal, StateT.run_mk, bind_assoc, pure_bind]
      rfl
    | inr q =>
      cases q with
      | inl q =>
        simp only [finish_query_bind, withAux_query_inr, realImpl_normal_query,
          StateT.run_mk, realNormal, ht, dite_true, Subdistribution.gate_true,
          AnswerDomination.answerLaw_eq_uniformExtensions, Functor.map_map,
          liftM_map, bind_map_left]
        refine (bind_lift_eq _ _ _ fun (p : Extensions t.combined) =>
          ih (permutationOracleImpl p.val q) _ (record_combined t q p)).trans ?_
        refine (bind_observe t.combined ht q (fun a => (t.recordNormal q a).combined)
          (fun a e => by
            simp only [Tables.combined, Tables.recordNormal, List.mem_append, List.mem_singleton]
            tauto) (record_combined t q)
          (fun a p => eagerRealFinishWithAux auxImpl p (next a) (t.recordNormal q a))).trans ?_
        refine evalDist_bind_congr _ _ _ fun p => ?_
        simp only [eagerRealFinishWithAux, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, withAuxTotal, eagerRealImpl, StateT.run_mk, pure_bind]
      | inr x =>
        simp only [finish_query_bind, withAux_query_inr, realImpl_program_query,
          StateT.run_mk, realProgram, ht, dite_true, Subdistribution.gate_true,
          AnswerDomination.answerLaw_eq_uniformExtensions, Functor.map_map,
          liftM_map, bind_map_left]
        refine (bind_lift_eq _ _ _ fun (p : Extensions t.combined) =>
          ih (p.val x) _ (program_combined t x p)).trans ?_
        refine (bind_observe t.combined ht (.inl x) (fun a => (t.recordProgram x a).combined)
          (fun a e => by
            simp only [Tables.combined, Tables.recordProgram, List.mem_append, List.mem_singleton,
              RandomPermutation.edge]
            tauto) (program_combined t x)
          (fun a p => eagerRealFinishWithAux auxImpl p (next a) (t.recordProgram x a))).trans ?_
        refine evalDist_bind_congr _ _ _ fun p => ?_
        simp only [eagerRealFinishWithAux, simulateQ_bind, simulateQ_spec_query,
          StateT.run_bind, withAuxTotal, eagerRealImpl, StateT.run_mk, pure_bind]
        rfl

/-- Eager hybrid with common auxiliary queries and one uniformly sampled base permutation. -/
def eagerHybridWithAux [SampleableType (Equiv.Perm α)] (auxImpl : QueryImpl aux ProbComp)
    {β : Type} (oa : OracleComp (aux + source α) β) :
    ProbComp ((β × Tables α) × Equiv.Perm α) :=
  ($ᵗ (Equiv.Perm α)) >>= fun p => eagerHybridFinishWithAux auxImpl p oa emptyTables

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Eager real experiment with common auxiliary queries and one uniform permutation. -/
def eagerRealWithAux [SampleableType (Equiv.Perm α)] (auxImpl : QueryImpl aux ProbComp)
    {β : Type} (oa : OracleComp (aux + source α) β) :
    ProbComp ((β × Tables α) × Equiv.Perm α) :=
  ($ᵗ (Equiv.Perm α)) >>= fun p => eagerRealFinishWithAux auxImpl p oa emptyTables

/-- Empty-table hybrid endpoint equality with auxiliary queries. The complete joint law
retains all bad programs with their original total swap semantics. -/
theorem hybrid_finishWithAux_empty [SampleableType (Equiv.Perm α)]
    (auxImpl : QueryImpl aux ProbComp) {β : Type} (oa : OracleComp (aux + source α) β) :
    (letI : MeasurableSpace (Option ((β × Tables α) × Equiv.Perm α)) := ⊤
    𝒟[(finish (withAux (auxImpl.liftTarget (OptionT ProbComp)) hybridImpl) hybridCompletion oa
      emptyTables).run] =
      𝒟[(liftM (eagerHybridWithAux auxImpl oa) : OptionT ProbComp _).run]) := by
  refine OptionT.evalDist_run_eq_of_evalDistEq (evalDistEq_iff_evalDist_eq.mpr ?_)
  let : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
  rw [evalDist_liftM, hybrid_finishWithAux_eq_eager_aux auxImpl oa emptyTables empty_compatible]
  exact RandomPermutation.uniformExtensions_empty_bind _
    (fun p => eagerHybridFinishWithAux auxImpl p oa emptyTables)

omit [SampleableType α] in
/-- Empty-table real endpoint equality with auxiliary queries, retaining the full permutation. -/
theorem real_finishWithAux_empty [SampleableType (Equiv.Perm α)]
    (auxImpl : QueryImpl aux ProbComp) {β : Type} (oa : OracleComp (aux + source α) β) :
    (letI : MeasurableSpace (Option ((β × Tables α) × Equiv.Perm α)) := ⊤
    𝒟[(finish (withAux (auxImpl.liftTarget (OptionT ProbComp)) realImpl) realCompletion oa
      emptyTables).run] =
      𝒟[(liftM (eagerRealWithAux auxImpl oa) : OptionT ProbComp _).run]) := by
  refine OptionT.evalDist_run_eq_of_evalDistEq (evalDistEq_iff_evalDist_eq.mpr ?_)
  let : MeasurableSpace ((β × Tables α) × Equiv.Perm α) := ⊤
  rw [evalDist_liftM, real_finishWithAux_eq_eager_aux auxImpl oa emptyTables empty_compatible]
  exact RandomPermutation.uniformExtensions_empty_bind _
    (fun p => eagerRealFinishWithAux auxImpl p oa emptyTables)

/-- A total auxiliary handler and compatible original constraints make the hybrid endpoint
total. There is no freshness or compatibility requirement on programmed edges. -/
theorem hybrid_finishWithAux_neverFail (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (oa : OracleComp (aux + source α) β) (t : Tables α)
    (ht : Nonempty (Extensions t.original)) :
    Pr{let _ ← (finish (withAux (auxImpl.liftTarget (OptionT ProbComp)) hybridImpl)
      hybridCompletion oa t)}[True] = 1 :=
  prEvent_true_of_evalDist_eq (hybrid_finishWithAux_eq_eager_aux auxImpl oa t ht)

/-- Operational totality premise for `KilledMass.tvDist_finishWithAux_le_bad`: arbitrary
total auxiliary queries cannot introduce failure into a compatible-original hybrid prefix. -/
theorem hybrid_prefixWithAux_neverFail (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (oa : OracleComp (aux + source α) β) (t : Tables α)
    (ht : Nonempty (Extensions t.original)) :
    Pr{let _ ← (simulateQ (withAux (auxImpl.liftTarget (OptionT ProbComp)) hybridImpl) oa).run t}[
      True] = 1 :=
  le_antisymm (prEvent_le_one _) ((hybrid_finishWithAux_neverFail auxImpl oa t ht).symm.le.trans
    (Subdistribution.prEvent_true_bind_le _ _))

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Stateless real answers: the supplied auxiliary law, both directions of `p` on normal
queries, and `p` on special queries. No internal table is observable through this interface. -/
def eagerRealAnswersWithAux (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm α) :
    QueryImpl (aux + source α) ProbComp where
  toFun
  | .inl q => auxImpl q
  | .inr (.inl q) => pure (permutationOracleImpl p q)
  | .inr (.inr x) => pure (p x)

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Erasing the real oracle's recording state yields exactly its stateless answer semantics. -/
theorem eagerRealWithAux_run_forget_tables (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (p : Equiv.Perm α) (oa : OracleComp (aux + source α) β) (t : Tables α) :
    Prod.fst <$> (simulateQ (withAuxTotal auxImpl (eagerRealImpl p)) oa).run t =
      simulateQ (eagerRealAnswersWithAux auxImpl p) oa := by
  have h := OracleComp.run'_simulateQ_eq_of_query_map_eq
    (withAuxTotal auxImpl (eagerRealImpl p))
    ((eagerRealAnswersWithAux auxImpl p).liftTarget (StateT Unit ProbComp))
    (fun _ => ()) (fun q s => by
      rcases q with q | (q | x) <;>
        simp [withAuxTotal, eagerRealImpl, eagerRealAnswersWithAux, QueryImpl.liftTarget,
          Functor.map_map]) oa t
  simpa [StateT.run'_eq] using h

omit [Fintype α] [DecidableEq α] [SampleableType α] in
/-- Project the real run to its source output under one uniformly sampled permutation. -/
theorem eagerRealWithAux_output [SampleableType (Equiv.Perm α)]
    (auxImpl : QueryImpl aux ProbComp) {β : Type} (oa : OracleComp (aux + source α) β) :
    (fun z => z.1.1) <$> eagerRealWithAux auxImpl oa =
      ($ᵗ (Equiv.Perm α)) >>= fun p => simulateQ (eagerRealAnswersWithAux auxImpl p) oa := by
  simp only [eagerRealWithAux, map_bind, eagerRealFinishWithAux, Functor.map_map,
    bind_pure_comp, eagerRealWithAux_run_forget_tables]

omit [Fintype α] [DecidableEq α] in
/-- Before the final installation, hybrid queries use the base permutation for ordinary
queries and independently uniform answers for programming queries. -/
def eagerHybridAnswersWithAux (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm α) :
    QueryImpl (aux + source α) ProbComp where
  toFun
  | .inl q => auxImpl q
  | .inr (.inl q) => pure (permutationOracleImpl p q)
  | .inr (.inr _) => $ᵗ α

omit [Fintype α] [DecidableEq α] in
/-- Project the stateless answers out of the hybrid's recorded prefix. -/
theorem eagerHybridWithAux_run_forget_tables (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (p : Equiv.Perm α) (oa : OracleComp (aux + source α) β) (t : Tables α) :
    Prod.fst <$> (simulateQ (withAuxTotal auxImpl (eagerHybridImpl p)) oa).run t =
      simulateQ (eagerHybridAnswersWithAux auxImpl p) oa := by
  have h := OracleComp.run'_simulateQ_eq_of_query_map_eq
    (withAuxTotal auxImpl (eagerHybridImpl p))
    ((eagerHybridAnswersWithAux auxImpl p).liftTarget (StateT Unit ProbComp))
    (fun _ => ()) (fun q s => by
      rcases q with q | (q | x) <;>
        simp [withAuxTotal, eagerHybridImpl, eagerHybridAnswersWithAux,
          QueryImpl.liftTarget, Functor.map_map]) oa t
  simpa [StateT.run'_eq] using h

omit [Fintype α] in
/-- Project the hybrid to its source output. The final permutation installation and both
recorded tables disappear from the result. -/
theorem eagerHybridWithAux_output [SampleableType (Equiv.Perm α)]
    (auxImpl : QueryImpl aux ProbComp) {β : Type} (oa : OracleComp (aux + source α) β) :
    (fun z => z.1.1) <$> eagerHybridWithAux auxImpl oa =
      ($ᵗ (Equiv.Perm α)) >>= fun p => simulateQ (eagerHybridAnswersWithAux auxImpl p) oa := by
  simp only [eagerHybridWithAux, map_bind, eagerHybridFinishWithAux, Functor.map_map,
    bind_pure_comp, eagerHybridWithAux_run_forget_tables]

end Auxiliary

end OracleComp.PermutationProgramming.Endpoints

end

/-! ## Adaptive programming distance -/

section

open OracleComp OracleSpec MeasureTheory

namespace OracleComp.PermutationProgramming.Comparison

open PermutationConditioning KilledProgramming Endpoints KilledMass

/-- A total joint completion cannot change an event of its retained original output.
Totality of the completion kernel is needed only on the support of the original draw. -/
theorem probEvent_complete_fst {A B : Type} (d : OptionT ProbComp A)
    (complete : A → OptionT ProbComp B)
    (h : Pr{let _ ← (do let a ← d; let b ← complete a; pure (a, b))}[True] = 1)
    (event : A → Prop) :
    Pr{let z ← (do let a ← d; let b ← complete a; pure (a, b))}[event z.1] =
      Pr{let a ← d}[event a] := by
  have hle (predicate : A → Prop) :
      Pr{let z ← (do let a ← d; let b ← complete a; pure (a, b))}[predicate z.1] ≤
        Pr{let a ← d}[predicate a] := by
    have hb := prEvent_bind_le_prEvent_add d
      (fun a => complete a >>= fun b => (pure (a, b) : OptionT ProbComp (A × B)))
      predicate (fun z => predicate z.1) (ε := 0) fun a ha => by
        simp only [prEvent_norm]
        exact (prEvent_eq_zero_of_forall_not _ _ fun _ => ha).le
    simpa only [add_zero] using hb
  have htot := prEvent_add_prEvent_not
    (do let a ← d; let b ← complete a; pure (a, b) : OptionT ProbComp (A × B))
    (fun z => event z.1)
  rw [← prEvent_true_eq_evalDist_apply_univ, prEvent_map, h] at htot
  have hd := prEvent_add_prEvent_not d event
  rw [← prEvent_true_eq_evalDist_apply_univ, prEvent_map] at hd
  have hd1 : Pr{let a ← d}[event a] + Pr{let a ← d}[¬event a] ≤ 1 :=
    hd ▸ prEvent_le_one _
  refine le_antisymm (hle event) ?_
  have hne : Pr{let z ← (do let a ← d; let b ← complete a; pure (a, b))}[¬event z.1] ≠ ⊤ :=
    ((prEvent_le_one _).trans_lt ENNReal.one_lt_top).ne
  refine (ENNReal.add_le_add_iff_right hne).mp ?_
  rw [htot]
  exact (add_le_add le_rfl (hle fun a => ¬event a)).trans hd1

variable {α : Type} [Fintype α] [DecidableEq α] [SampleableType α]

/-- Completion preserves every hybrid output/table event, also for an arbitrary compatible
initial original trace and a possibly conflicting deferred program. -/
theorem probEvent_hybrid_finishWithAux {ι β : Type} {aux : OracleSpec ι}
    (auxImpl : QueryImpl aux ProbComp) (oa : OracleComp (aux + source α) β)
    (t : Tables α) (ht : Nonempty (Extensions t.original)) (event : β × Tables α → Prop) :
    Pr{let z ← (finish (withAux (auxImpl.liftTarget (OptionT ProbComp)) hybridImpl) hybridCompletion
        oa t)}[event z.1] =
      Pr{let z ← (simulateQ (withAux (auxImpl.liftTarget (OptionT ProbComp)) hybridImpl) oa).run t}[
        event z] :=
  probEvent_complete_fst
    ((simulateQ (withAux (auxImpl.liftTarget (OptionT ProbComp)) hybridImpl) oa).run t)
    (fun z : β × Tables α => hybridCompletion z.2)
    (hybrid_finishWithAux_neverFail auxImpl oa t ht) event

/-- The eager hybrid and the unrestricted lazy hybrid prefix have the same table-event law. -/
theorem probEvent_eagerHybridWithAux [SampleableType (Equiv.Perm α)] {ι β : Type}
    {aux : OracleSpec ι} (auxImpl : QueryImpl aux ProbComp)
    (oa : OracleComp (aux + source α) β) (event : β × Tables α → Prop) :
    Pr{let z ← eagerHybridWithAux auxImpl oa}[event z.1] =
      Pr{let z ← ((simulateQ (withAux (auxImpl.liftTarget (OptionT ProbComp)) hybridImpl) oa).run
        emptyTables)}[event z] := by
  rw [← probEvent_hybrid_finishWithAux auxImpl oa emptyTables empty_compatible event,
    OptionT.prEvent_eq_run,
    (evalDistEq_iff_evalDist_eq.mpr (hybrid_finishWithAux_empty auxImpl oa)).prEvent_eq,
    ← OptionT.prEvent_eq_run]
  exact (OptionT.prEvent_lift _ _).symm

omit [Fintype α] in
/-- Let `Hyb` and `Real` denote the eager joint outcomes `(result, tables, π_final)`.
With a total auxiliary handler, `TV(Hyb, Real) ≤ Pr_Hyb[¬Good(tables)]`. -/
theorem tvDist_eagerWithAux_le_bad [SampleableType (Equiv.Perm α)] {ι β : Type}
    {aux : OracleSpec ι} (auxImpl : QueryImpl aux ProbComp)
    (oa : OracleComp (aux + source α) β) :
    discreteTVDist (eagerHybridWithAux auxImpl oa) (eagerRealWithAux auxImpl oa) ≤
      (Pr{let z ← eagerHybridWithAux auxImpl oa}[¬Good z.1.2]).toReal := by
  let _ : Fintype α := Fintype.ofFinite α
  have h := tvDist_finishWithAux_le_bad (auxImpl.liftTarget (OptionT ProbComp)) oa emptyTables
    (hybrid_prefixWithAux_neverFail auxImpl oa emptyTables empty_compatible)
  rw [discreteTVDist.congr_evalDistEq
    (evalDistEq_iff_evalDist_eq.mpr (hybrid_finishWithAux_empty auxImpl oa))
    (evalDistEq_iff_evalDist_eq.mpr
      (real_finishWithAux_empty auxImpl oa)), OptionT.discreteTVDist_run_liftM] at h
  rw [probEvent_eagerHybridWithAux auxImpl oa (fun z => ¬Good z.2)]
  exact h

end OracleComp.PermutationProgramming.Comparison

end
