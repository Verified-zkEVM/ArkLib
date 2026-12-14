/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.Model
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable

/-!
# Uniform tables for the legacy state-restoration bridge

In the empty ambient world, the lazy challenge cache and the eager uniform table give the same
distribution. A bijection of keys and their answer types preserves the uniform distribution on
tables.
-/

@[expose] public section

namespace Interactive.Legacy

open OracleComp OracleSpec MeasureTheory

variable {ι κ α : Type} {spec : OracleSpec ι} {legacy : OracleSpec κ}

/-- An empty ambient world with a pure initial state and uniform draws as imports. -/
def srEmptyWorld : StatefulOracle unifSpec emptySpec.{0, 0} :=
  .empty

/-- Read a legacy table at the corresponding key and decode the answer. -/
def srTransportTable (key : spec.Domain ≃ legacy.Domain)
    (answer : ∀ q, spec.Range q ≃ legacy.Range (key q))
    (table : QueryImpl legacy Id) : QueryImpl spec Id :=
  ⟨fun q => (answer q).symm (table (key q))⟩

private def srTableEquiv (key : spec.Domain ≃ legacy.Domain)
    (answer : ∀ q, spec.Range q ≃ legacy.Range (key q)) :
    QueryImpl legacy Id ≃ ((q : ι) → spec.Range q) :=
  (⟨fun t => t.toFun, QueryImpl.ofFn, fun t => by cases t; rfl, fun _ => rfl⟩ :
    QueryImpl legacy Id ≃ ((q : κ) → legacy.Range q)).trans (key.piCongr answer).symm

/-- Forward private coins while answering challenge queries from a fixed table. -/
def srFixedTableImpl (table : QueryImpl spec Id) :
    QueryImpl (unifSpec + (emptySpec.{0, 0} + spec)) ProbComp :=
  unifSpec.passthrough + ((⟨fun q => nomatch q⟩ : QueryImpl []ₒ ProbComp) +
    table.liftTarget ProbComp)

private def dropEmpty :
    QueryImpl (unifSpec + (emptySpec.{0, 0} + spec)) (OracleComp (unifSpec + spec)) :=
  ⟨fun
    | .inl q => liftM ((unifSpec + spec).query (.inl q))
    | .inr (.inl q) => nomatch q
    | .inr (.inr q) => liftM ((unifSpec + spec).query (.inr q))⟩

private theorem experiment_eq_rom [DecidableEq ι] [∀ q, SampleableType (spec.Range q)]
    (program : OracleComp (unifSpec + ([]ₒ + spec)) α) :
    (srEmptyWorld.prod (.cached spec)).experiment program =
      (simulateQ spec.romImpl (simulateQ dropEmpty program)).run' ∅ := by
  unfold StatefulOracle.experiment StatefulOracle.runGame
  simp only [StatefulOracle.prod, srEmptyWorld, StatefulOracle.empty, StatefulOracle.ofStateless,
    StatefulOracle.cached, StatefulOracle.ofHandler, pure_bind]
  let handler : QueryImpl (unifSpec + ([]ₒ + spec))
      (StateT (PUnit × spec.QueryCache) ProbComp) :=
    (QueryImpl.id' unifSpec).liftTarget (StateT (PUnit × spec.QueryCache) ProbComp) +
      (QueryImpl.Stateful.ofStateless (QueryImpl.empty : QueryImpl []ₒ ProbComp)).parallelStateT
        spec.randomOracle
  change (simulateQ handler program).run' (PUnit.unit, ∅) = _
  let base : QueryImpl (unifSpec + ([]ₒ + spec)) (StateT spec.QueryCache ProbComp) :=
    ⟨fun
      | .inl q => spec.romImpl (.inl q)
      | .inr (.inl q) => nomatch q
      | .inr (.inr q) => spec.romImpl (.inr q)⟩
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply (impl := base)]
  · apply run'_simulateQ_eq_of_query_map_eq _ base Prod.snd
    rintro (q | q | q) ⟨st, cache⟩
    · simp [handler, base, unifFwdImpl, QueryImpl.liftTarget, Prod.map]
    · exact q.elim
    · simp [handler, base, OracleSpec.romImpl, QueryImpl.parallelStateT_apply, Prod.map]
  · rintro (q | q | q)
    · exact simulateQ_spec_query spec.romImpl (.inl q)
    · exact q.elim
    · exact simulateQ_spec_query spec.romImpl (.inr q)

private theorem simulateQ_transport_dropEmpty (table : QueryImpl spec Id)
    (program : OracleComp (unifSpec + ([]ₒ + spec)) α) :
    simulateQ (unifFwdAnswerImpl table) (simulateQ dropEmpty program) =
      simulateQ (srFixedTableImpl table) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q | q)
  · exact simulateQ_spec_query (unifFwdAnswerImpl table) (.inl q)
  · exact q.elim
  · exact simulateQ_spec_query (unifFwdAnswerImpl table) (.inr q)

/-- The initializer has the uniform distribution on full tables with its discrete measurable
structure. -/
abbrev SamplesRandomFunction (init : ProbComp (QueryImpl legacy Id)) : Prop :=
  let : MeasurableSpace (QueryImpl legacy Id) := ⊤
  𝒟[init] = ProbabilityTheory.uniformOn Set.univ

/-- A draw from a `SampleableType` on the table type has the uniform distribution on tables. -/
theorem samplesRandomFunction_selectElem (sampler : SampleableType (QueryImpl legacy Id)) :
    SamplesRandomFunction sampler.selectElem := by
  let : MeasurableSpace (QueryImpl legacy Id) := ⊤
  exact sampler.evalDist_selectElem_eq_uniform

/-- Mapping a uniform draw bijectively onto the table type gives a uniform initializer. -/
theorem samplesRandomFunction_map {β : Type} [SampleableType β]
    (e : β ≃ QueryImpl legacy Id) : SamplesRandomFunction (e <$> ($ᵗ β)) :=
  samplesRandomFunction_selectElem (SampleableType.ofEquiv e)

/-- With finitely many keys, the lazy cache and a uniformly sampled legacy table give the
same distribution for every program in the empty world. Both experiments preserve private draws. -/
theorem srExperiment_evalDistEq_eager [DecidableEq ι] [Finite ι]
    [∀ q, SampleableType (spec.Range q)]
    (init : ProbComp (QueryImpl legacy Id)) (hInit : SamplesRandomFunction init)
    (key : spec.Domain ≃ legacy.Domain)
    (answer : ∀ q, spec.Range q ≃ legacy.Range (key q))
    (program : OracleComp (unifSpec + ([]ₒ + spec)) α) :
    (srEmptyWorld.prod (.cached spec)).experiment program =ᵈ
      (init >>= fun table =>
        simulateQ (srFixedTableImpl (srTransportTable key answer table)) program) := by
  let : Fintype ι := Fintype.ofFinite ι
  let : ∀ q, Fintype (spec.Range q) := fun q => Fintype.ofFinite (spec.Range q)
  let : Nonempty ((q : ι) → spec.Range q) := ⟨fun q => Classical.arbitrary (spec.Range q)⟩
  let : SampleableType ((q : ι) → spec.Range q) := SampleableType.ofFintype _
  let : MeasurableSpace α := ⊤
  have hEager : (srEmptyWorld.prod (.cached spec)).experiment program =ᵈ
      ($ᵗ ((q : ι) → spec.Range q) >>= fun g =>
        simulateQ (srFixedTableImpl (QueryImpl.ofFn g)) program) := by
    apply EvalDistEq.of_evalDist_eq
    rw [experiment_eq_rom, evalDist_simulateQ_romImpl_run'_eq_completeTable]
    simp only [completeTable_empty, simulateQ_transport_dropEmpty]
  let run (g : (q : ι) → spec.Range q) :=
    simulateQ (srFixedTableImpl (QueryImpl.ofFn g)) program
  let : MeasurableSpace (QueryImpl legacy Id) := ⊤
  let : MeasurableSpace ((q : ι) → spec.Range q) := ⊤
  have hLegacy : srTableEquiv key answer <$> init =ᵈ
      ($ᵗ ((q : ι) → spec.Range q) : ProbComp _) := by
    apply EvalDistEq.of_evalDist_eq
    rw [evalDist_map_of_discrete, show 𝒟[init] = _ from hInit,
      SampleableType.evalDist_uniformSample]
    exact ProbabilityTheory.map_uniformOn_univ_of_bijective Measurable.of_discrete
      (srTableEquiv key answer).bijective
  refine hEager.trans ?_
  have hLegacyBind := hLegacy.bind_left run
  rw [bind_map_left] at hLegacyBind
  exact hLegacyBind.symm

end Interactive.Legacy
