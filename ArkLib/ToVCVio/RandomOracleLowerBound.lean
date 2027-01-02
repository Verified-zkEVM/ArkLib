/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import VCVio.OracleComp.QueryTracking.RandomOracle.DependentTable
public import VCVio.OracleComp.QueryTracking.RandomOracle.FiniteSupport
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Comparing lazy random oracle programs using fixed tables

## Main statements

* `OracleComp.evalDistEq_romImpl_of_forall_tables` transfers equality in distribution for
  two programs that agree under every fixed table extending the initial cache.
* `OracleComp.le_prEvent_romImpl_of_forall_tables` transfers a lower bound that holds for every
  fixed answer table extending the initial cache to the lazy random oracle.

## Implementation notes

Private draws remain fresh. The set of keys can be infinite because a single program with
finite oracle responses can reach only a finite set of keys. Restrict to those keys, complete
their cache with a uniformly sampled table and extend the table back to all keys.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace OracleComp

open OracleSpec
open scoped ENNReal

variable {ι α : Type} {R : ι → Type}

/-- Restricting keys leaves the simulated output unchanged when the table supplies the
same answers on every retained key. -/
private theorem fixed_restrict (S : Finset ι)
    (prog : OracleComp (unifSpec + ofFn R) α)
    (h : AllQueriesSatisfy prog (Sum.elim (fun _ => True) (· ∈ S)))
    (g : ∀ q, R q) :
    simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn (fun q : S => g q.val)))
        (restrictRandomOracleQueries S prog h) =
      simulateQ (unifFwdAnswerImpl (QueryImpl.ofFn g)) prog := by
  induction prog using OracleComp.inductionOn with
  | pure => simp
  | query_bind q k ih =>
    have hk := (allQueriesSatisfy_query_bind_iff _ _ _).mp h
    cases q with
    | inl n =>
      rw [restrictRandomOracleQueries_uniformQuery_bind, simulateQ_bind, simulateQ_spec_query,
        simulateQ_bind, simulateQ_spec_query]
      exact bind_congr fun u => ih u (hk.2 u)
    | inr t =>
      rw [restrictRandomOracleQueries_hashQuery_bind, simulateQ_bind, simulateQ_spec_query,
        simulateQ_bind, simulateQ_spec_query]
      exact bind_congr fun u => ih u (hk.2 u)

variable [DecidableEq ι]

/-- Project the finite restriction law onto the output, dropping the log and final cache. -/
private theorem lazy_restrict [∀ q, SampleableType (R q)] (S : Finset ι)
    (prog : OracleComp (unifSpec + ofFn R) α)
    (h : AllQueriesSatisfy prog (Sum.elim (fun _ => True) (· ∈ S)))
    (cache : (ofFn R).QueryCache) :
    (simulateQ (ofFn R).romImpl prog).run' cache =
      (simulateQ (ofFn (fun q : S => R q.val)).romImpl
        (restrictRandomOracleQueries S prog h)).run' (restrictCache S cache) := by
  rw [StateT.run'_eq, StateT.run'_eq, ← randomOracleLoggedRun_project,
    ← randomOracleLoggedRun_project, ← randomOracleLoggedRun_restrictCache S prog h cache]
  simp only [Functor.map_map]
  rfl

omit [DecidableEq ι] in
/-- Extend a finite table to all keys, retaining cached values even outside the finite set. -/
private theorem extend_table {ambient : OracleSpec ι} [∀ q, SampleableType (ambient q)]
    (cache : ambient.QueryCache) (S : Finset ι) (g : ∀ q : S, ambient q.val) :
    ∃ full : ∀ q, ambient q, cache.AgreesWithFn (QueryImpl.ofFn full) ∧
      completeTable (restrictCache S cache) g = fun q : S => full q.val := by
  classical
  let full := completeTable cache fun q => if h : q ∈ S then g ⟨q, h⟩ else Classical.arbitrary _
  have hagree : cache.AgreesWithFn (QueryImpl.ofFn full) := by
    intro t r h
    change full t = r
    simp only [full, completeTable, h, Option.getD_some]
  have he : completeTable (restrictCache S cache) g = fun q : S => full q.val := by
    funext q
    simp [full, completeTable, restrictCache, q.property]
  exact ⟨full, hagree, he⟩

/-- A common lower bound for all fixed tables extending `cache` holds for the lazy random
oracle starting from that cache. The type of keys need not be finite. -/
theorem le_prEvent_romImpl_of_forall_tables {ambient : OracleSpec ι}
    [∀ q, SampleableType (ambient q)]
    (prog : OracleComp (unifSpec + ambient) α) (event : α → Prop)
    (cache : ambient.QueryCache) (ε : ℝ≥0∞)
    (fixed : ∀ table : QueryImpl ambient Id, cache.AgreesWithFn table →
      ε ≤ Pr{let x ← simulateQ (unifFwdAnswerImpl table) prog}[event x]) :
    ε ≤ Pr{let x ← (simulateQ ambient.romImpl prog).run' cache}[event x] := by
  let S := possibleRandomOracleKeys (R := ambient.Range) prog
  have hk := allQueriesSatisfy_possibleRandomOracleKeys (R := ambient.Range) prog
  let : ∀ q : S, Fintype (ambient q.val) := fun _ => Fintype.ofFinite _
  let : Nonempty ((q : S) → ambient q.val) := ⟨fun _ => Classical.arbitrary _⟩
  let : SampleableType ((q : S) → ambient q.val) := SampleableType.ofFintype _
  let : MeasurableSpace α := ⊤
  rw [lazy_restrict S prog hk cache, prEvent_eq_evalDist_of_discrete,
    evalDist_simulateQ_romImpl_run'_eq_completeTable, ← prEvent_eq_evalDist_of_discrete]
  refine le_prEvent_bind_of_forall_le _ (prEvent_true_eq_one _) _ _ fun g => ?_
  obtain ⟨full, hagree, he⟩ := extend_table cache S g
  rw [he, fixed_restrict]
  exact fixed _ hagree

/-- Two programs with the same output law under each fixed table extending the cache have
the same output law under lazy sampling. They may make different queries in different orders.
The common finite restriction includes every key either program can reach. -/
theorem evalDistEq_romImpl_of_forall_tables {ambient : OracleSpec ι}
    [∀ q, SampleableType (ambient q)]
    (x y : OracleComp (unifSpec + ambient) α) (cache : ambient.QueryCache)
    (fixed : ∀ table : QueryImpl ambient Id, cache.AgreesWithFn table →
      simulateQ (unifFwdAnswerImpl table) x =ᵈ simulateQ (unifFwdAnswerImpl table) y) :
    (simulateQ ambient.romImpl x).run' cache =ᵈ (simulateQ ambient.romImpl y).run' cache := by
  let S := possibleRandomOracleKeys (R := ambient.Range) x ∪
    possibleRandomOracleKeys (R := ambient.Range) y
  have hx : AllQueriesSatisfy x (Sum.elim (fun _ => True) (· ∈ S)) := by
    refine (allQueriesSatisfy_possibleRandomOracleKeys (R := ambient.Range) x).mono ?_
    rintro (_ | q) h
    · trivial
    · exact Finset.mem_union_left _ h
  have hy : AllQueriesSatisfy y (Sum.elim (fun _ => True) (· ∈ S)) := by
    refine (allQueriesSatisfy_possibleRandomOracleKeys (R := ambient.Range) y).mono ?_
    rintro (_ | q) h
    · trivial
    · exact Finset.mem_union_right _ h
  let : ∀ q : S, Fintype (ambient q.val) := fun _ => Fintype.ofFinite _
  let : Nonempty ((q : S) → ambient q.val) := ⟨fun _ => Classical.arbitrary _⟩
  let : SampleableType ((q : S) → ambient q.val) := SampleableType.ofFintype _
  let : MeasurableSpace α := ⊤
  rw [lazy_restrict S x hx cache, lazy_restrict S y hy cache]
  refine EvalDistEq.of_evalDist_eq ?_
  rw [evalDist_simulateQ_romImpl_run'_eq_completeTable,
    evalDist_simulateQ_romImpl_run'_eq_completeTable]
  refine (EvalDistEq.bind_right _ fun g => ?_).evalDist_eq
  obtain ⟨full, hagree, he⟩ := extend_table cache S g
  rw [he, fixed_restrict, fixed_restrict]
  exact fixed _ hagree

end OracleComp
