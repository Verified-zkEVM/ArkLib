/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation

/-!
# Query cost of routed oracle decisions

An IOP's query complexity counts the verifier's queries to the oracles. Composition and
`liftContext` route a decision through an oracle map: each query to an inner oracle becomes a
program over the outer oracles. This file shows when a weighted query bound on the decision
gives a bound on the routed decision.

`OracleMap.withAmbient_worstCaseCost` is the result. Routing with `OracleMap.withAmbient` keeps
every ambient query and replaces every bundle query by the map's implementing program over the
input bundle. Suppose each ambient query costs no more after routing, and each implementing
program fits the charge of the bundle query it implements. Then the original program's weighted
bound also bounds the routed program. This is VCVio's `WorstCaseCostBound.simulateQ` for the
handler `OracleMap.withAmbient`.

Query multiplicities of a recorded run are counted with VCVio's `QueryLog.countQ`, which adds
over appended logs (`QueryLog.countQ_append`).

## Universes

The ambient index, bundle-query indices, responses, results, backing data and cost carrier lie
in `Type`, as the universe policy of record D2 puts all data there. VCVio's `CostModel`,
`costDist`, `WorstCaseCostBound` and `WorstCaseCostBound.simulateQ` are universe-polymorphic since
VCVio PR #1220 (https://github.com/Verified-zkEVM/VCVio/pull/1220), and this wrapper instantiates
them at `Type`. A caller at a larger universe can prove a structural bound with PolyFun's
universe-polymorphic completed-path transfer `PFunctor.FreeM.Path.charge_liftM_le_of_forall`.
-/

@[expose] public section

namespace Interactive
open OracleComp OracleSpec Oracle

/-- A weighted bound on a decision over the output bundle transfers to the same decision routed
through an oracle map. Ambient queries are charged at most their original cost. The program
implementing each output query, charged at the target cost of the input queries it makes, fits
the original charge of that output query.

As with `WorstCaseCostBound` itself, the bound covers completed paths only. A query with an empty
response type ends no completed path, so the bound says nothing about its charge.

The indices, responses and cost carrier lie in `Type`, as the universe policy of record D2 puts
all data there; the module docstring has the details. -/
theorem OracleMap.withAmbient_worstCaseCost {ι α ω : Type} {ambient : OracleSpec ι}
    {In : OracleBundle} {Out : OracleBundle}
    [AddCommMonoid ω] [Preorder ω] [IsOrderedAddMonoid ω]
    (route : OracleMap In Out) {program : OracleComp (ambient + Out.spec) α}
    {sourceCost : CostModel (ambient + Out.spec) ω}
    {targetCost : CostModel (ambient + In.spec) ω} {budget : ω}
    (hprogram : WorstCaseCostBound program sourceCost budget)
    (hambient : ∀ q, targetCost.queryCost (.inl q) ≤ sourceCost.queryCost (.inl q))
    (hroute : ∀ q, WorstCaseCostBound (route.impl q)
      ⟨fun r => targetCost.queryCost (.inr r)⟩ (sourceCost.queryCost (.inr q))) :
    WorstCaseCostBound (simulateQ (route.withAmbient ambient) program) targetCost budget := by
  refine hprogram.simulateQ _ fun q => ?_
  rcases q with q | q
  · change WorstCaseCostBound
      (liftM ((ambient + In.spec).query (.inl q)) : OracleComp (ambient + In.spec) _) targetCost _
    rw [worstCaseCostBound_iff_support_bound]
    intro z hz
    exact ((worstCaseCostBound_iff_support_bound _ _ _).mp
      (worstCaseCostBound_query (.inl q) targetCost) z hz).trans (hambient q)
  · exact (hroute q).simulateQ _ fun r => worstCaseCostBound_query (.inr r) targetCost

end Interactive
