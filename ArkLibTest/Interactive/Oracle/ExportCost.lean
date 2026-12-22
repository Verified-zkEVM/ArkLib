/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.Cost
import ArkLibTest.Interactive.Oracle.Routing

/-!
# The worst-case cost of one exported oracle query

The routing tests' prefix output map `RoutingTests.exportMap` exports `input false + sent.1`.
`RoutingTests.exportMap_raw_trace` shows that one exported query makes exactly two bundle
queries. Here the same map gets a worst-case cost bound. At unit cost per bundle query, one
exported query costs at most two, and a query charged two units stays within two units after
routing through the map. A last example shows that the bound covers completed paths only.
-/

open Interactive Interaction OracleComp
open Interactive.RoutingTests (prefixBundle exported exportMap)

namespace Interactive.ExportCostTests

/-- Each query costs one unit. -/
def unitCost {ι : Type} (spec : OracleSpec ι) : CostModel spec Nat := ⟨fun _ => 1⟩

/-- Every query to the exported oracle is charged two units. -/
def exportCost : CostModel exported.spec Nat := ⟨fun _ => 2⟩

/-- The exported query's implementation makes two unit-cost queries. -/
theorem exportMap_cost (q : exported.spec.Domain) :
    WorstCaseCostBound (exportMap.impl q) (unitCost prefixBundle.spec) 2 := by
  exact (worstCaseCostBound_query _ _).bind fun _ => (worstCaseCostBound_query _ _).bind
    fun _ => (worstCaseCostBound_pure _ _ (0 : Nat)).mpr le_rfl

-- A use of `OracleMap.worstCaseCost_simulateQ`: one exported query, charged two units, routed
-- through `exportMap` costs at most two unit-cost queries to the prefix bundle.
example : WorstCaseCostBound
    (simulateQ exportMap.impl
      (liftM (exported.spec.query ⟨⟨⟩, ()⟩) : OracleComp exported.spec Nat))
    (unitCost _) 2 := by
  have hquery : WorstCaseCostBound
      (liftM (exported.spec.query ⟨⟨⟩, ()⟩) : OracleComp exported.spec Nat) exportCost 2 :=
    worstCaseCostBound_query ⟨⟨⟩, ()⟩ exportCost
  exact OracleMap.worstCaseCost_simulateQ (In := prefixBundle) (Out := exported)
    (sourceCost := exportCost) (targetCost := unitCost _) exportMap hquery exportMap_cost

-- `WorstCaseCostBound` bounds completed paths only. A query with an empty response type ends no
-- completed path, so a program that makes one, charged one unit, satisfies the bound zero.
example : WorstCaseCostBound ((Unit →ₒ Empty).query () : OracleComp (Unit →ₒ Empty) Empty)
    (⟨fun _ => (1 : Nat)⟩ : CostModel (Unit →ₒ Empty) Nat) 0 := by
  rw [worstCaseCostBound_iff_support_bound]
  intro z hz
  exact z.1.elim

end Interactive.ExportCostTests

run_cmd do
  for decl in [``Interactive.OracleMap.worstCaseCost_simulateQ] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
