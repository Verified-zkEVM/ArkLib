/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestFreshness
public import ArkLib.Security.PermutationProgramming.KilledProgramming
public import ArkLib.Security.PermutationProgramming.PermutationTrace
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import ArkLib.Security.PermutationProgramming.Comparison

/-!
# Dual tables of the eager hybrid

The dual table of the eager hybrid is the normal/program projection of its chronological
query log, and the honest monitor invariant makes it good.
-/

@[expose] public section

/-!
## The honest monitor invariant implies a good generic programming table

The monitor prepends observed edges while the generic dual-table game appends them. Reversing
each monitor list identifies the two representations without changing compatibility or
programming freshness.
-/

namespace Interactive.DuplexSponge.EagerTable

open OracleComp

variable {S C : Type}

/-- Convert the monitor's newest-first history to the generic oldest-first table. -/
def tables (h : CapacityMonitor.History S) : PermutationProgramming.KilledProgramming.Tables S :=
  ⟨h.original.reverse, h.programmed.reverse⟩

/-- The monitor's current-input invariant contains exactly the table freshness and original
compatibility required by the shared generic comparison. -/
theorem good_of_invariant (h : CapacityMonitor.History S) (capacity : S → C)
    (current : S) (hinv : HonestFreshness.Invariant h capacity current) :
    PermutationProgramming.KilledMass.Good (tables h) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p⟩ := h.compatible
    exact ⟨⟨p.1, fun e he => p.2 e (by simpa [tables] using he)⟩⟩
  · have hf := hinv.programFresh
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [tables, List.map_reverse, List.nodup_reverse] using hf.sourcesNodup
    · simpa only [tables, List.map_reverse, List.nodup_reverse] using hf.targetsNodup
    · intro edge he old ho
      exact hf.inputsFresh edge (by simpa [tables] using he) old
        (by simpa [tables] using ho)
    · intro edge he old ho
      exact hf.outputsFresh edge (by simpa [tables] using he) old
        (by simpa [tables] using ho)

end Interactive.DuplexSponge.EagerTable

/-!
## Joint log for normal permutation and programming queries

Normal queries enter the exact eager/lazy bidirectional trace. Programming queries enter its
stateless auxiliary oracle as independent uniform samples. A query log reconstructs the two
generic tables while retaining all adaptive query and answer data.
-/

namespace Interactive.DuplexSponge.EagerTable

open OracleComp OracleSpec PermutationConditioning

variable {S : Type} {ι : Type} {aux : OracleSpec ι}

abbrev Source := aux + PermutationProgramming.KilledProgramming.source S

abbrev TraceSource := permutationOracle S + (aux + forwardPermutationOracle S)

/-- Reorder the generic programming source for the exact permutation-trace theorem. -/
def traceRoute : QueryImpl (Source (aux := aux) (S := S))
    (OracleComp (TraceSource (aux := aux) (S := S))) where
  toFun
  | .inl q => query (spec := TraceSource (aux := aux) (S := S)) (.inr (.inl q))
  | .inr (.inl q) => query (spec := TraceSource (aux := aux) (S := S)) (.inl q)
  | .inr (.inr x) => query (spec := TraceSource (aux := aux) (S := S)) (.inr (.inr x))

/-- The programmer's draw is an auxiliary query independent of the original permutation. -/
def traceAuxImpl [SampleableType S] (auxImpl : QueryImpl aux ProbComp) :
    QueryImpl (aux + forwardPermutationOracle S) ProbComp where
  toFun
  | .inl q => auxImpl q
  | .inr _ => $ᵗ S

/-- Normalize one normal query and answer into a forward-oriented edge. -/
def normalEdge
    (entry : (q : (Source (aux := aux) (S := S)).Domain) ×
      (Source (aux := aux) (S := S)).Range q) : Option (S × S) :=
  match entry with
  | ⟨.inr (.inl (.inl x)), y⟩ => some (x, y)
  | ⟨.inr (.inl (.inr y)), x⟩ => some (x, y)
  | _ => none

/-- Extract one independently programmed forward edge. -/
def programmedEdge
    (entry : (q : (Source (aux := aux) (S := S)).Domain) ×
      (Source (aux := aux) (S := S)).Range q) : Option (S × S) :=
  match entry with
  | ⟨.inr (.inr x), y⟩ => some (x, y)
  | _ => none

/-- Query logs and the shared generic tables are both chronological. -/
def tablesFromLog (log : QueryLog (Source (aux := aux) (S := S))) :
    PermutationProgramming.KilledProgramming.Tables S :=
  ⟨log.filterMap normalEdge, log.filterMap programmedEdge⟩

private theorem tablesFromLog_aux (q : aux.Domain) (a : aux.Range q)
    (log : QueryLog (Source (aux := aux) (S := S))) :
    tablesFromLog (⟨.inl q, a⟩ :: log) = tablesFromLog log := by
  simp [tablesFromLog, List.filterMap_cons, normalEdge, programmedEdge]

private theorem tablesFromLog_normal (q : (permutationOracle S).Domain)
    (a : (permutationOracle S).Range q)
    (log : QueryLog (Source (aux := aux) (S := S))) :
    tablesFromLog (⟨.inr (.inl q), a⟩ :: log) =
      ⟨RandomPermutation.edge q a :: (tablesFromLog log).original,
        (tablesFromLog log).programmed⟩ := by
  cases q <;>
    simp [tablesFromLog, List.filterMap_cons, normalEdge, programmedEdge,
      RandomPermutation.edge]

private theorem tablesFromLog_program (x y : S)
    (log : QueryLog (Source (aux := aux) (S := S))) :
    tablesFromLog (⟨.inr (.inr x), y⟩ :: log) =
      ⟨(tablesFromLog log).original, (x, y) :: (tablesFromLog log).programmed⟩ := by
  simp [tablesFromLog, List.filterMap_cons, normalEdge, programmedEdge]

variable [Fintype S] [DecidableEq S] [SampleableType S]

/-- The exact adaptive eager/lazy permutation law applies to the logged mixed source: normal
forward/inverse calls condition a single permutation, while programming calls are independent
uniform auxiliary draws. The log retains both kinds of observations for table reconstruction. -/
private theorem mixedJointLaw {β : Type}
    (auxImpl : QueryImpl aux ProbComp)
    (program : OracleComp (Source (aux := aux) (S := S)) β)
    (trace : PermutationTrace.Trace S) :
    (letI : MeasurableSpace
      (((β × QueryLog (Source (aux := aux) (S := S))) ×
        List (S × S)) × Equiv.Perm S) := ⊤;
    𝒟[PermutationTrace.lazyRunWith (traceAuxImpl auxImpl)
      (simulateQ traceRoute program.withQueryLog) trace] =
    𝒟[uniformExtensions trace.edges trace.compatible >>= fun p =>
      (fun z => (z, p.1)) <$> PermutationTrace.eagerRunWith (traceAuxImpl auxImpl)
        p.1 (simulateQ traceRoute program.withQueryLog) trace.edges]) := by
  exact PermutationTrace.lazyRunWith_eq_eagerRunWith _ _ _

end Interactive.DuplexSponge.EagerTable

/-!
## The eager hybrid table is determined by its query log

For a fixed base permutation, normal queries read that permutation and programming queries
draw independent uniform answers. The eager hybrid's dual table is exactly the chronological
normal/program projection of the same query and answer log.
-/

namespace Interactive.DuplexSponge.EagerTable

open OracleComp OracleSpec PermutationProgramming

variable {S : Type} {ι : Type} {aux : OracleSpec ι}

/-- Stateless answers of the eager hybrid. Its table is passive bookkeeping. -/
def answers [SampleableType S] (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm S) :
    QueryImpl (EagerTable.Source (aux := aux) (S := S)) ProbComp where
  toFun
  | .inl q => auxImpl q
  | .inr (.inl q) => pure (RandomPermutation.reply p q)
  | .inr (.inr _) => $ᵗ S

/-- Append a chronological log fragment to the two tables. -/
def appendTables (t u : KilledProgramming.Tables S) : KilledProgramming.Tables S :=
  ⟨t.original ++ u.original, t.programmed ++ u.programmed⟩

private theorem appendTables_empty (t : KilledProgramming.Tables S) :
    appendTables t ⟨[], []⟩ = t := by
  cases t
  simp [appendTables]

private theorem appendTables_normal (t u : KilledProgramming.Tables S)
    (q : (permutationOracle S).Domain) (a : (permutationOracle S).Range q) :
    appendTables (t.recordNormal q a) u =
      appendTables t ⟨RandomPermutation.edge q a :: u.original, u.programmed⟩ := by
  cases t
  simp [appendTables, KilledProgramming.Tables.recordNormal, List.append_assoc]

private theorem appendTables_program (t u : KilledProgramming.Tables S) (x y : S) :
    appendTables (t.recordProgram x y) u =
      appendTables t ⟨u.original, (x, y) :: u.programmed⟩ := by
  cases t
  simp [appendTables, KilledProgramming.Tables.recordProgram, List.append_assoc]

/-- Eager hybrid execution equals stateless answers with an exact dual table reconstructed
from the complete chronological query log. -/
private theorem eagerHybrid_table_from_log {β : Type}
    [SampleableType S]
    (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm S)
    (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β)
    (t : KilledProgramming.Tables S) :
    (simulateQ (Endpoints.withAuxTotal auxImpl (Endpoints.eagerHybridImpl p)) program).run t =
    (fun z => (z.1, appendTables t (EagerTable.tablesFromLog z.2))) <$>
      simulateQ (answers auxImpl p) program.withQueryLog := by
  induction program using OracleComp.inductionOn generalizing t with
  | pure a => simp [appendTables_empty, EagerTable.tablesFromLog]
  | query_bind q f ih =>
      simp only [simulateQ_bind, StateT.run_bind, withQueryLog_bind,
        withQueryLog_query, simulateQ_map, simulateQ_spec_query]
      simp only [ih]
      cases q with
      | inl q =>
          simp [Endpoints.withAuxTotal, answers,
            EagerTable.tablesFromLog_aux]
      | inr q =>
          cases q with
          | inl q =>
              cases q <;>
                simp [Endpoints.withAuxTotal, Endpoints.eagerHybridImpl, answers,
                  EagerTable.tablesFromLog_normal, appendTables_normal]
          | inr x =>
              simp [Endpoints.withAuxTotal, Endpoints.eagerHybridImpl, answers,
                EagerTable.tablesFromLog_program, appendTables_program]

end Interactive.DuplexSponge.EagerTable

/-!
## The eager mixed trace erases to the hybrid's stateless answers

The normal and programming tags are routed through the generic bidirectional trace and
independent programmer sampler. Erasing the passive normal trace gives the exact eager hybrid
answer process, including its query log.
-/

namespace Interactive.DuplexSponge.EagerTable

open OracleComp OracleSpec

variable {S : Type} {ι : Type} {aux : OracleSpec ι} [SampleableType S]

def eagerMixed (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm S) :
    QueryImpl (EagerTable.Source (aux := aux) (S := S))
      (StateT (List (S × S)) ProbComp) where
  toFun
  | .inl q => StateT.mk fun trace => (fun a => (a, trace)) <$> auxImpl q
  | .inr (.inl q) => StateT.mk fun trace =>
      pure (RandomPermutation.reply p q,
        RandomPermutation.edge q (RandomPermutation.reply p q) :: trace)
  | .inr (.inr _) => StateT.mk fun trace =>
      (fun y => (y, trace)) <$> ($ᵗ S)

private theorem eager_route (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm S)
    {β : Type} (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β)
    (trace : List (S × S)) :
    PermutationTrace.eagerRunWith (EagerTable.traceAuxImpl auxImpl) p
      (simulateQ EagerTable.traceRoute program) trace =
      (simulateQ (eagerMixed auxImpl p) program).run trace := by
  unfold PermutationTrace.eagerRunWith
  have h : simulateQ
      (PermutationTrace.eagerImplWith (EagerTable.traceAuxImpl auxImpl) p)
      (simulateQ EagerTable.traceRoute program) =
      simulateQ (eagerMixed auxImpl p) program := by
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    intro q
    rcases q with q | q | q <;>
      simp [eagerMixed, EagerTable.traceRoute,
        EagerTable.traceAuxImpl, PermutationTrace.eagerImplWith]
    cases q <;> rfl
  exact congrArg (StateT.run · trace) h

private theorem eager_erase (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm S)
    {β : Type} (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β)
    (trace : List (S × S)) :
    (fun z => z.1) <$> (simulateQ (eagerMixed auxImpl p) program).run trace =
      simulateQ (EagerTable.answers auxImpl p) program := by
  induction program using OracleComp.inductionOn generalizing trace with
  | pure a => simp
  | query_bind q f ih =>
      simp only [simulateQ_bind, StateT.run_bind, map_bind, simulateQ_spec_query]
      simp only [ih]
      rcases q with q | q | q <;>
        simp [eagerMixed, EagerTable.answers]

private theorem eager_route_erase (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm S)
    {β : Type} (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β)
    (trace : List (S × S)) :
    (fun z => z.1) <$>
      PermutationTrace.eagerRunWith (EagerTable.traceAuxImpl auxImpl) p
        (simulateQ EagerTable.traceRoute program) trace =
      simulateQ (EagerTable.answers auxImpl p) program := by
  rw [eager_route]
  exact eager_erase auxImpl p program trace

end Interactive.DuplexSponge.EagerTable

/-!
## Hybrid tables from a conditional mixed trace

The bad table in the generic eager hybrid is the normal/program projection of the same
adaptive query log used in the conditional permutation trace.
-/

namespace Interactive.DuplexSponge.EagerTable

open OracleComp OracleSpec PermutationProgramming PermutationConditioning

variable {S : Type} {ι : Type} {aux : OracleSpec ι} [SampleableType S]

private theorem fixed_table_from_trace (auxImpl : QueryImpl aux ProbComp) (p : Equiv.Perm S)
    {β : Type} (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β) :
    (fun z => (z.1.1, EagerTable.tablesFromLog z.1.2)) <$>
      PermutationTrace.eagerRunWith (EagerTable.traceAuxImpl auxImpl) p
        (simulateQ EagerTable.traceRoute program.withQueryLog) [] =
      (simulateQ (Endpoints.withAuxTotal auxImpl (Endpoints.eagerHybridImpl p)) program).run
        Endpoints.emptyTables := by
  calc
    _ = (fun z => (z.1, EagerTable.tablesFromLog z.2)) <$>
      simulateQ (EagerTable.answers auxImpl p) program.withQueryLog := by
        rw [← EagerTable.eager_route_erase auxImpl p program.withQueryLog []]
        simp only [Functor.map_map]
    _ = _ := by
      simpa [EagerTable.appendTables, Endpoints.emptyTables] using
        (EagerTable.eagerHybrid_table_from_log auxImpl p program
          Endpoints.emptyTables).symm

variable [Fintype S] [DecidableEq S] [SampleableType (Equiv.Perm S)]

/-- The generic eager-hybrid bad table is the table extracted from a lazy conditional
permutation trace with independently sampled programming targets. -/
theorem hybrid_table_eq_lazy (auxImpl : QueryImpl aux ProbComp)
    {β : Type} (program : OracleComp (EagerTable.Source (aux := aux) (S := S)) β) :
    (letI : MeasurableSpace (β × KilledProgramming.Tables S) := ⊤;
      𝒟[(fun z => (z.1.1.1,
        EagerTable.tablesFromLog z.1.1.2)) <$>
        PermutationTrace.lazyRunWith (EagerTable.traceAuxImpl auxImpl)
          (simulateQ EagerTable.traceRoute program.withQueryLog)
          PermutationTrace.emptyTrace] =
      𝒟[(fun z => z.1) <$> Endpoints.eagerHybridWithAux auxImpl program]) := by
  let : MeasurableSpace (β × KilledProgramming.Tables S) := ⊤
  let project := fun z :
      (((β × QueryLog (EagerTable.Source (aux := aux) (S := S))) ×
        List (S × S)) × Equiv.Perm S) =>
      (z.1.1.1, EagerTable.tablesFromLog z.1.1.2)
  have htrace := EagerTable.mixedJointLaw auxImpl program
    PermutationTrace.emptyTrace
  have hproject := (EvalDistEq.of_evalDist_eq htrace).map project
  calc
    _ = 𝒟[project <$> (uniformExtensions PermutationTrace.emptyTrace.edges
        PermutationTrace.emptyTrace.compatible >>= fun p =>
        (fun z => (z, p.1)) <$>
          PermutationTrace.eagerRunWith (EagerTable.traceAuxImpl auxImpl)
            p.1 (simulateQ EagerTable.traceRoute program.withQueryLog)
            PermutationTrace.emptyTrace.edges)] := hproject.evalDist_eq
    _ = 𝒟[($ᵗ (Equiv.Perm S)) >>= fun p =>
        (simulateQ (Endpoints.withAuxTotal auxImpl (Endpoints.eagerHybridImpl p)) program).run
          Endpoints.emptyTables] := by
        have hu := PermutationTrace.uniformExtensions_empty_bind
          (α := S)
          (ht := by simpa only [PermutationTrace.emptyTrace] using
            (PermutationTrace.emptyTrace (α := S)).compatible)
          (k := fun p => project <$>
            ((fun z => (z, p)) <$>
              PermutationTrace.eagerRunWith (EagerTable.traceAuxImpl auxImpl)
                p (simulateQ EagerTable.traceRoute program.withQueryLog) []))
        simp only [map_bind] at *
        refine hu.trans ?_
        apply evalDist_bind_congr
        intro p
        simp only [Functor.map_map]
        exact congrArg (fun c => 𝒟[c]) (fixed_table_from_trace auxImpl p program)
    _ = _ := by
      simp [Endpoints.eagerHybridWithAux, Endpoints.eagerHybridFinishWithAux, map_bind]

end Interactive.DuplexSponge.EagerTable
