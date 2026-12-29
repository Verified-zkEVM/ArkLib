/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import VCVio.OracleComp.QueryTracking.CostModel
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core

/-!
# Worst-case cost and query-log counts

`OracleComp.IsQueryBoundP.worstCaseCostBound` turns a bound on the counted queries of a program
into a worst-case cost bound: a program that makes at most `Q` counted queries, each costing at
most `cap`, costs at most `Q * cap` when all uncounted queries are free. The state-restoration
proof uses it to charge the game. This result should move upstream to VCVio.

`OracleComp.countQ_le_of_mem_support_withQueryLog` turns the same kind of bound into a bound on
the query log. Let a computation make at most `n` queries selected by `p` on every path. Then the
log of every outcome of `withQueryLog` has at most `n` such entries.
`OracleSpec.QueryLog.countQ_snd_le` concerns a log of a sum of specifications. The entries of its
right portion that `fun q => p (.inr q)` selects are at most the entries of the whole log that `p`
selects. The proofs of `Interactive.srGame_countedQueries_le` and
`Interactive.NARG.nargProgram_countedQueries_le` use both lemmas.

The two lemmas are staged for upstream VCVio too. The first belongs next to `withQueryLog` in
`VCVio/OracleComp/QueryTracking/LoggingOracle/Core.lean`, and the second next to `QueryLog.snd` in
`VCVio/OracleComp/QueryTracking/Structures.lean`. ArkLib deletes each lemma once the VCVio pin
includes it.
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

namespace OracleComp

open OracleSpec

/-- A computation that makes at most `n` queries selected by `p` on every path leaves at most `n`
such entries in its query log. -/
theorem countQ_le_of_mem_support_withQueryLog {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {oa : OracleComp spec α} {p : ι → Prop} [DecidablePred p] {n : ℕ}
    (hbound : IsQueryBoundP oa p n) {z : α × QueryLog spec} (hz : z ∈ support oa.withQueryLog) :
    z.2.countQ p ≤ n := by
  change z ∈ support (simulateQ loggingOracle oa).run at hz
  induction oa using OracleComp.inductionOn generalizing n z with
  | pure x =>
    simp only [simulateQ_pure] at hz
    obtain rfl := (mem_support_pure_iff _ _).mp hz
    simp [QueryLog.countQ]
  | query_bind t mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hbound
    obtain ⟨hpos, hrest⟩ := hbound
    rw [run_simulateQ_loggingOracle_query_bind, support_bind] at hz
    simp only [Set.mem_iUnion, support_map] at hz
    obtain ⟨u, _, z', hz', rfl⟩ := hz
    have hz'' := ih u (hrest u) hz'
    rw [QueryLog.countQ_cons]
    by_cases ht : p t
    · simp only [ht, ite_true, not_true_eq_false, false_or] at hz'' hpos ⊢
      omega
    · simpa only [ht, ite_false] using hz''

end OracleComp

namespace OracleSpec.QueryLog

/-- The right portion of a log has at most as many entries selected by a predicate as the whole
log has entries selected by its extension to the sum. -/
theorem countQ_snd_le {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁} {spec₂ : OracleSpec ι₂}
    (log : QueryLog (spec₁ + spec₂)) (p : ι₁ ⊕ ι₂ → Prop) [DecidablePred p] :
    QueryLog.countQ (QueryLog.snd log) (fun q => p (.inr q)) ≤ QueryLog.countQ log p := by
  induction log with
  | nil => simp [QueryLog.snd, QueryLog.countQ]
  | cons e log ih =>
    obtain ⟨t | t, u⟩ := e
    · have hs : QueryLog.snd (⟨.inl t, u⟩ :: log : QueryLog (spec₁ + spec₂)) =
          QueryLog.snd log := rfl
      rw [hs, countQ_cons]
      split_ifs <;> omega
    · have hs : QueryLog.snd (⟨.inr t, u⟩ :: log : QueryLog (spec₁ + spec₂)) =
          ⟨t, u⟩ :: QueryLog.snd log := rfl
      rw [hs, countQ_cons, countQ_cons]
      split_ifs <;> omega

end OracleSpec.QueryLog
