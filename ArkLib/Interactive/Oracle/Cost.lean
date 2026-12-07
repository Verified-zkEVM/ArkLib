/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation

/-!
# Query cost through an oracle map

An IOP's query complexity counts the verifier's queries to the oracles. Composition and
`OracleVerifier.liftContext` run a decision on oracles other than the ones it queries: an oracle
map answers each query to an inner oracle by a program that queries the outer oracles. This file
shows when a weighted bound on the queries of the decision gives a bound on the queries of the
decision answered through the map.

`simulateQ route.impl` replaces each query to the output bundle of `route` by the program of
`route` that answers it from the input bundle. Suppose that each answering program costs at most
the query it answers. Then the weighted bound of the original program also bounds the new program.
This is VCVio's `WorstCaseCostBound.simulateQ` for the handler `route.impl`.

To count how often a recorded run made each query, use VCVio's `QueryLog.countQ`, which adds over
appended logs (`QueryLog.countQ_append`).

## Main statements

* `OracleMap.worstCaseCost_simulateQ`: a worst-case weighted query bound transfers through an
  oracle map.

## Implementation notes

The bundle query indices, the responses, the results, the oracle data and the
cost type lie in `Type`. ArkLib's universe policy puts all data there (design record D2,
`docs/design/interaction-rebuild/D2-ownership-and-universes.md`). VCVio's `CostModel`,
`costDist`, `WorstCaseCostBound` and `WorstCaseCostBound.simulateQ` are universe-polymorphic since
VCVio PR #1220 (https://github.com/Verified-zkEVM/VCVio/pull/1220), and this theorem instantiates
them at `Type`. A caller at a larger universe can prove a bound on each completed path with
PolyFun's universe-polymorphic `PFunctor.FreeM.Path.charge_liftM_le_of_forall`.
-/

@[expose] public section

namespace Interactive
open OracleComp OracleSpec

/-- A weighted query bound on a program over the output bundle of `route` transfers to the same
program with its queries answered through `route`. The hypothesis `hroute` is that the program of
`route` for each output query, with its input queries charged by `targetCost`, costs at most the
`sourceCost` of that output query.

As with `WorstCaseCostBound` itself, the bound covers completed paths only. A query with an empty
response type ends no completed path, so the bound says nothing about its cost.

The indices, responses and cost type lie in `Type`, following ArkLib's universe policy. -/
theorem OracleMap.worstCaseCost_simulateQ {α ω : Type}
    {In : OracleBundle} {Out : OracleBundle}
    [AddCommMonoid ω] [Preorder ω] [IsOrderedAddMonoid ω]
    (route : OracleMap In Out) {program : OracleComp Out.spec α}
    {sourceCost : CostModel Out.spec ω}
    {targetCost : CostModel In.spec ω} {budget : ω}
    (hprogram : WorstCaseCostBound program sourceCost budget)
    (hroute : ∀ q, WorstCaseCostBound (route.impl q) targetCost (sourceCost.queryCost q)) :
    WorstCaseCostBound (simulateQ route.impl program) targetCost budget :=
  hprogram.simulateQ _ hroute

end Interactive
