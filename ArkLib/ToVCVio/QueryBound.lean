/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import VCVio.OracleComp.QueryTracking.CostModel

/-!
# Worst-case cost from a query bound

`OracleComp.IsQueryBoundP.worstCaseCostBound` turns a bound on the counted queries of a program
into a worst-case cost bound: a program that makes at most `Q` counted queries, each costing at
most `cap`, costs at most `Q * cap` when all uncounted queries are free. The state-restoration
proof uses it to charge the game. This result should move upstream to VCVio.
-/

@[expose] public section

open OracleComp OracleSpec

/-- A program that makes at most `Q` counted queries has worst-case cost at most `Q * cap`
when each counted query costs at most `cap` and every other query is free. -/
theorem OracleComp.IsQueryBoundP.worstCaseCostBound {ι α : Type} {spec : OracleSpec ι}
    {program : OracleComp spec α} {counts : ι → Prop} [DecidablePred counts]
    {Q : ℕ} (bounded : IsQueryBoundP program counts Q) {weight : ι → ENNReal} {cap : ENNReal}
    (hweight : ∀ q, weight q ≤ if counts q then cap else 0) :
    WorstCaseCostBound program ⟨weight⟩ (Q * cap) := by
  let scale : ℕ →+o ENNReal :=
    { toFun := fun n => n * cap
      map_zero' := by simp
      map_add' := by
        intro a b
        simp [Nat.cast_add, add_mul]
      monotone' := by
        intro a b hab
        exact mul_le_mul_left (Nat.cast_le.mpr hab) cap }
  have scaled := ((isQueryBoundP_iff_isChargeBound counts program Q).mp bounded).map scale
  have weighted := scaled.mono_charge (c' := weight) fun q => by
    change weight q ≤ ((if counts q then 1 else 0 : ℕ) : ENNReal) * cap
    by_cases h : counts q <;> simpa [h] using hweight q
  intro path
  have h := PFunctor.FreeM.Path.charge_le_of_isChargeBound weighted path
  rw [map_zero, zero_add] at h
  exact h
