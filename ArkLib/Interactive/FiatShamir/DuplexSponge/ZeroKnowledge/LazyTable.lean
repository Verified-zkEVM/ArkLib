/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.EagerTable
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.CapacityMonitor

/-!
# Dual tables of the lazy trace

The lazy conditional trace with programmer history, its chronological query log, and the
exact marginal used by the eager-hybrid table comparison.
-/

@[expose] public section

/-!
## Lazy mixed trace with programmed-target history

The conditional permutation trace and independent programmer draws carry the same honest
history as the sharp capacity monitor. Normal inverse calls remain available in the public
prefix, while the honest phase routes only forward normal calls.
-/

namespace Interactive.DuplexSponge.LazyTable

open OracleComp OracleSpec

variable {S : Type} {ι : Type} {aux : OracleSpec ι}
  [Fintype S] [DecidableEq S] [SampleableType S]

abbrev State (S : Type) := RandomPermutation.Trace S × List (S × S)

/-- Track programmer targets alongside the actual lazy conditional permutation trace. A proof
device, noncomputable through `PermutationTrace.lazyImpl`. -/
noncomputable def historyImpl (auxImpl : QueryImpl aux ProbComp) :
    QueryImpl (EagerTable.TraceSource (aux := aux) (S := S))
      (StateT (State S) ProbComp) where
  toFun
  | .inl q => StateT.mk fun (trace, programmed) =>
      (fun z => (z.1, (z.2, programmed))) <$> (PermutationTrace.lazyImpl q).run trace
  | .inr (.inl q) => StateT.mk fun (trace, programmed) =>
      (fun a => (a, (trace, programmed))) <$> auxImpl q
  | .inr (.inr x) => StateT.mk fun (trace, programmed) =>
      (fun y => (y, (trace, (x, y) :: programmed))) <$> ($ᵗ S)

/-- Erasing the programmer list recovers exactly the mixed conditional permutation trace. -/
private theorem erase (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (program : OracleComp (EagerTable.TraceSource (aux := aux) (S := S)) β)
    (state : State S) :
    Prod.map id Prod.fst <$> (simulateQ (historyImpl auxImpl) program).run state =
      (simulateQ (PermutationTrace.lazyImplWith
        (EagerTable.traceAuxImpl auxImpl)) program).run state.1 := by
  apply map_run_simulateQ_eq_of_query_map_eq
  intro q state
  rcases q with q | q | q <;>
    simp [historyImpl, PermutationTrace.lazyImplWith,
      EagerTable.traceAuxImpl, StateT.run_mk,
      Prod.map, Functor.map_map]

end Interactive.DuplexSponge.LazyTable

/-!
## Lazy mixed history and chronological query log

The lazy trace prepends each observed normal edge, and the programmer history prepends
each independently sampled edge. Reversing both lists yields exactly the chronological
tables extracted from the source query log.
-/

namespace Interactive.DuplexSponge.LazyTable

open OracleComp OracleSpec PermutationConditioning PermutationProgramming

variable {S : Type} {ι : Type} {aux : OracleSpec ι}
  [Fintype S] [DecidableEq S] [SampleableType S]

abbrev Source := EagerTable.Source (aux := aux) (S := S)

/-- Calls to the lazy bidirectional permutation. -/
def lazyCall {κ τ : Type} : κ ⊕ ((τ ⊕ τ) ⊕ τ) → Bool
  | .inr (.inl _) => true
  | _ => false

/-- The lazy trace with a log of the programmer's targets. A proof device, noncomputable through
`PermutationTrace.lazyImpl`. -/
noncomputable def logImpl (auxImpl : QueryImpl aux ProbComp) :
    QueryImpl (Source (aux := aux) (S := S))
      (StateT (LazyTable.State S) ProbComp) where
  toFun
  | .inl q => StateT.mk fun (trace, programmed) =>
      (fun a => (a, (trace, programmed))) <$> auxImpl q
  | .inr (.inl q) => StateT.mk fun (trace, programmed) =>
      (fun z => (z.1, (z.2, programmed))) <$> (PermutationTrace.lazyImpl q).run trace
  | .inr (.inr x) => StateT.mk fun (trace, programmed) =>
      (fun y => (y, (trace, (x, y) :: programmed))) <$> ($ᵗ S)

/-- The explicit logged handler is the routed mixed lazy handler. -/
private theorem routed_impl (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (program : OracleComp (Source (aux := aux) (S := S)) β) :
    simulateQ (LazyTable.historyImpl auxImpl)
      (simulateQ EagerTable.traceRoute program) =
      simulateQ (logImpl auxImpl) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  rcases q with q | q | x <;>
    simp [logImpl, LazyTable.historyImpl,
      EagerTable.traceRoute]

private theorem run_logged_query {β : Type} (auxImpl : QueryImpl aux ProbComp)
    (q : (Source (aux := aux) (S := S)).Domain)
    (next : (Source (aux := aux) (S := S)).Range q →
      OracleComp (Source (aux := aux) (S := S)) β)
    (state : LazyTable.State S) :
    (simulateQ (logImpl auxImpl)
      ((liftM (OracleSpec.query (spec := Source (aux := aux) (S := S)) q) >>= next :
        OracleComp (Source (aux := aux) (S := S)) β).withQueryLog)).run state =
      ((logImpl auxImpl q).run state >>= fun r =>
        (fun z => ((z.1.1, ⟨q, r.1⟩ :: z.1.2), z.2)) <$>
          (simulateQ (logImpl auxImpl) (next r.1).withQueryLog).run r.2) := by
  simp only [withQueryLog_bind, withQueryLog_query, simulateQ_bind, simulateQ_map,
    simulateQ_spec_query, StateT.run_bind, StateT.run_map, bind_assoc, pure_bind,
    List.singleton_append]
  rfl

private theorem one_step (auxImpl : QueryImpl aux ProbComp)
    (q : (Source (aux := aux) (S := S)).Domain)
    (state : LazyTable.State S)
    {r : (Source (aux := aux) (S := S)).Range q ×
      LazyTable.State S}
    (hr : r ∈ support ((logImpl auxImpl q).run state)) :
    r.2.1.edges.reverse = state.1.edges.reverse ++
      (EagerTable.tablesFromLog [⟨q, r.1⟩]).original ∧
    r.2.2.reverse = state.2.reverse ++
      (EagerTable.tablesFromLog [⟨q, r.1⟩]).programmed := by
  rcases q with q | q | x
  · simp only [logImpl, StateT.run_mk, support_map, Set.mem_image] at hr
    obtain ⟨a, _, rfl⟩ := hr
    simp [EagerTable.tablesFromLog,
      EagerTable.normalEdge,
      EagerTable.programmedEdge]
  · cases q with
    | inl x =>
        simp only [logImpl, StateT.run_mk,
          support_map, Set.mem_image] at hr
        obtain ⟨z, hz, rfl⟩ := hr
        simp only [PermutationTrace.lazyImpl, StateT.run_mk,
          support_map, Set.mem_image] at hz
        obtain ⟨p, _, heq⟩ := hz
        subst z
        simp [EagerTable.tablesFromLog,
          EagerTable.normalEdge,
          EagerTable.programmedEdge,
          RandomPermutation.record, RandomPermutation.edge]
    | inr y =>
        simp only [logImpl, StateT.run_mk,
          support_map, Set.mem_image] at hr
        obtain ⟨z, hz, rfl⟩ := hr
        simp only [PermutationTrace.lazyImpl, StateT.run_mk,
          support_map, Set.mem_image] at hz
        obtain ⟨p, _, heq⟩ := hz
        subst z
        simp [EagerTable.tablesFromLog,
          EagerTable.normalEdge,
          EagerTable.programmedEdge,
          RandomPermutation.record, RandomPermutation.edge]
  · simp only [logImpl, StateT.run_mk,
      support_map, Set.mem_image] at hr
    obtain ⟨y, _, rfl⟩ := hr
    simp [EagerTable.tablesFromLog,
      EagerTable.normalEdge,
      EagerTable.programmedEdge]

omit [Fintype S] [DecidableEq S] [SampleableType S] in
private theorem tablesFromLog_cons
    (q : (Source (aux := aux) (S := S)).Domain)
    (a : (Source (aux := aux) (S := S)).Range q)
    (log : QueryLog (Source (aux := aux) (S := S))) :
    EagerTable.tablesFromLog (⟨q, a⟩ :: log) =
      EagerTable.appendTables
        (EagerTable.tablesFromLog [⟨q, a⟩])
        (EagerTable.tablesFromLog log) := by
  rcases q with q | q | x
  · simp [EagerTable.tablesFromLog,
      EagerTable.normalEdge,
      EagerTable.programmedEdge,
      EagerTable.appendTables, List.filterMap_cons]
  · cases q <;>
      simp [EagerTable.tablesFromLog,
        EagerTable.normalEdge,
        EagerTable.programmedEdge,
        EagerTable.appendTables, List.filterMap_cons]
  · simp [EagerTable.tablesFromLog,
      EagerTable.normalEdge,
      EagerTable.programmedEdge,
      EagerTable.appendTables, List.filterMap_cons]

/-- The complete adaptive source log reconstructs both newest-first history lists. -/
private theorem history_from_log (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (program : OracleComp (Source (aux := aux) (S := S)) β)
    (state : LazyTable.State S)
    {z : (β × QueryLog (Source (aux := aux) (S := S))) ×
      LazyTable.State S}
    (hz : z ∈ support ((simulateQ (logImpl auxImpl) program.withQueryLog).run state)) :
    z.2.1.edges.reverse = state.1.edges.reverse ++
      (EagerTable.tablesFromLog z.1.2).original ∧
    z.2.2.reverse = state.2.reverse ++
      (EagerTable.tablesFromLog z.1.2).programmed := by
  induction program using OracleComp.inductionOn generalizing state z with
  | pure a =>
      simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure,
        mem_support_pure_iff] at hz
      obtain rfl := hz
      simp [EagerTable.tablesFromLog]
  | query_bind q next ih =>
      rw [run_logged_query] at hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨r, hr, htail⟩ := hz
      obtain ⟨tail, htailSource, heq⟩ := mem_support_map_peel _ _ htail
      cases heq
      have hstep := one_step auxImpl q state hr
      have hrest := ih r.1 r.2 htailSource
      rw [tablesFromLog_cons]
      constructor
      · rw [hrest.1, hstep.1]
        simp [EagerTable.appendTables, List.append_assoc]
      · rw [hrest.2, hstep.2]
        simp [EagerTable.appendTables, List.append_assoc]

/-- From an empty trace, the shared generic table is precisely the final monitored history. -/
private theorem table_eq_history (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (program : OracleComp (Source (aux := aux) (S := S)) β)
    {z : (β × QueryLog (Source (aux := aux) (S := S))) ×
      LazyTable.State S}
    (hz : z ∈ support ((simulateQ (logImpl auxImpl) program.withQueryLog).run
      (PermutationTrace.emptyTrace, []))) :
    EagerTable.tablesFromLog z.1.2 =
      EagerTable.tables
        (CapacityMonitor.toHistory z.2.1 z.2.2) := by
  obtain ⟨hn, hp⟩ := history_from_log auxImpl program _ hz
  dsimp only [EagerTable.tablesFromLog,
    EagerTable.tables, CapacityMonitor.toHistory]
  congr 1
  · simpa only [EagerTable.tablesFromLog] using
      (show (EagerTable.tablesFromLog z.1.2).original =
        z.2.1.edges.reverse from by
          simpa [PermutationTrace.emptyTrace] using hn.symm)
  · simpa only [EagerTable.tablesFromLog] using
      (show (EagerTable.tablesFromLog z.1.2).programmed =
        z.2.2.reverse from by simpa using hp.symm)

end Interactive.DuplexSponge.LazyTable

/-!
## Exact trace marginal of the logged lazy history

The augmented history adds only passive programmer bookkeeping. Erasing it recovers the
conditional trace law used by the eager-hybrid table comparison, with the complete source log.
-/

namespace Interactive.DuplexSponge.LazyTable

open OracleComp OracleSpec PermutationConditioning

variable {S : Type} {ι : Type} {aux : OracleSpec ι}
  [Fintype S] [DecidableEq S] [SampleableType S]

private theorem trace_marginal (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β)
    (state : LazyTable.State S) :
    Prod.map id Prod.fst <$>
      (simulateQ (LazyTable.logImpl auxImpl) program.withQueryLog).run state =
      (simulateQ (PermutationTrace.lazyImplWith
        (EagerTable.traceAuxImpl auxImpl))
        (simulateQ EagerTable.traceRoute program.withQueryLog)).run
          state.1 := by
  rw [← LazyTable.routed_impl]
  exact LazyTable.erase auxImpl
    (simulateQ EagerTable.traceRoute program.withQueryLog) state

/-- Retain the augmented lazy history when sampling the final compatible permutation. A proof
device, noncomputable through `logImpl`. -/
noncomputable def completed (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β) :
    ProbComp (((β × QueryLog (EagerTable.Source (aux := aux) (S := S))) ×
      LazyTable.State S) × Equiv.Perm S) := do
  let z ← (simulateQ (LazyTable.logImpl auxImpl) program.withQueryLog).run
    (PermutationTrace.emptyTrace, [])
  let p ← uniformExtensions z.2.1.edges z.2.1.compatible
  pure (z, p.val)

/-- Erasing the augmented history after completion recovers the exact lazy trace law. -/
private theorem completed_trace_marginal (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β) :
    (fun z => ((z.1.1, z.1.2.1.edges), z.2)) <$> completed auxImpl program =
      PermutationTrace.lazyRunWith (EagerTable.traceAuxImpl auxImpl)
        (simulateQ EagerTable.traceRoute program.withQueryLog)
        PermutationTrace.emptyTrace := by
  simp only [completed, PermutationTrace.lazyRunWith, map_bind]
  have hm := trace_marginal auxImpl program
    (PermutationTrace.emptyTrace, ([] : List (S × S)))
  rw [← hm]
  simp only [bind_map_left]
  rfl

/-- The hybrid's output/table marginal is the final newest-first lazy history, reversed into
the shared generic table order. -/
private theorem hybrid_table_eq_completed_history (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β)
    [SampleableType (Equiv.Perm S)] :
    (letI : MeasurableSpace (β × PermutationProgramming.KilledProgramming.Tables S) := ⊤;
      𝒟[(fun z => (z.1.1.1,
        EagerTable.tables
          (CapacityMonitor.toHistory z.1.2.1 z.1.2.2))) <$>
          completed auxImpl program] =
      𝒟[(fun z => z.1) <$>
        PermutationProgramming.Endpoints.eagerHybridWithAux auxImpl program]) := by
  let : MeasurableSpace (β × PermutationProgramming.KilledProgramming.Tables S) := ⊤
  have hlog :
      (fun z => (z.1.1.1, EagerTable.tablesFromLog z.1.1.2)) <$>
        completed auxImpl program =
      (fun z => (z.1.1.1,
        EagerTable.tables
          (CapacityMonitor.toHistory z.1.2.1 z.1.2.2))) <$>
        completed auxImpl program := by
    simp only [map_eq_pure_bind]
    apply bind_congr_of_forall_mem_support
    intro z hz
    have hrun : z.1 ∈ support
        ((simulateQ (LazyTable.logImpl auxImpl) program.withQueryLog).run
          (PermutationTrace.emptyTrace, [])) := by
      simp only [completed, mem_support_bind_iff, mem_support_pure_iff] at hz
      obtain ⟨w, hw, p, hp, heq⟩ := hz
      cases heq
      exact hw
    rw [LazyTable.table_eq_history auxImpl program hrun]
  have htrace := congrArg
    (fun c => (fun z => (z.1.1.1,
      EagerTable.tablesFromLog z.1.1.2)) <$> c)
    (completed_trace_marginal auxImpl program)
  calc
    _ = 𝒟[(fun z => (z.1.1.1,
        EagerTable.tablesFromLog z.1.1.2)) <$>
          completed auxImpl program] := congrArg (fun c => 𝒟[c]) hlog.symm
    _ = 𝒟[(fun z => (z.1.1.1,
        EagerTable.tablesFromLog z.1.1.2)) <$>
          PermutationTrace.lazyRunWith (EagerTable.traceAuxImpl auxImpl)
            (simulateQ EagerTable.traceRoute program.withQueryLog)
            PermutationTrace.emptyTrace] := by
              simpa only [Functor.map_map] using congrArg (fun c => 𝒟[c]) htrace
    _ = _ := EagerTable.hybrid_table_eq_lazy auxImpl program

/-- The bad-table probability charged by the shared comparison is exactly the bad-history
probability of the completed conditional run. -/
theorem hybrid_bad_eq_history_bad (auxImpl : QueryImpl aux ProbComp) {β : Type}
    (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β)
    [SampleableType (Equiv.Perm S)] :
    Pr{let z ← PermutationProgramming.Endpoints.eagerHybridWithAux auxImpl program}[
      ¬PermutationProgramming.KilledMass.Good z.1.2] =
    Pr{let z ← completed auxImpl program}[
      ¬PermutationProgramming.KilledMass.Good
        (EagerTable.tables
          (CapacityMonitor.toHistory z.1.2.1 z.1.2.2))] := by
  let : MeasurableSpace (β × PermutationProgramming.KilledProgramming.Tables S) := ⊤
  have h := (EvalDistEq.of_evalDist_eq
    (hybrid_table_eq_completed_history auxImpl program)).prEvent_eq
      (fun z : β × PermutationProgramming.KilledProgramming.Tables S =>
        ¬PermutationProgramming.KilledMass.Good z.2)
  simpa only [prEvent_map] using h.symm

end Interactive.DuplexSponge.LazyTable
