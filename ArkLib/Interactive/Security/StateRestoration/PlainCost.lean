/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.StateRestoration.Notions
public import VCVio.OracleComp.QueryTracking.CostModel.Simulation

/-!
# Query costs for plain state restoration

`OracleComp.IsQueryBoundP.worstCaseCostBound` turns a bound on the counted queries of a program
into a worst-case cost bound. `srGame_worstCaseCostBound` uses it to charge the state-restoration
game: each keyed query costs its node error, so the game costs at most the prover's query budget
times the largest node error plus the largest sum of node errors along a completion path.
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

namespace Interactive

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {Out : StmtIn → Path protocol → Type}

/-- Charge each keyed query by its node error. The prover's coins and the world are free. -/
def srQueryWeight (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun key => ε key.2))

private theorem completeWith_cost {κ : Type} {spec : OracleSpec κ}
    (cost : CostModel spec ℝ≥0∞) (protocol : ProtocolSpec) (path : Path protocol)
    (draw : (c : ChallengeNode plainRoles protocol) → OracleComp spec (challengeSpec plainRoles
      protocol c))
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (hdraw : ∀ c, WorstCaseCostBound (draw c) cost (ε c)) :
    WorstCaseCostBound (completeWith protocol path draw) cost
      (∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  induction protocol using FreeM.rec with
  | pure _ =>
    cases path
    rw [completeWith, challengeNodesOn, Finset.sum_empty]
    exact (worstCaseCostBound_pure _ _ _).mpr le_rfl
  | liftBind a rest ih =>
    obtain ⟨branch, path⟩ := path
    cases a with
    | message X =>
      rw [completeWith, worstCaseCostBound_map_iff, sum_challengeNodesOn_sender rfl]
      exact ih branch path _ _ (fun c => hdraw (ChallengeNode.child branch c))
    | challenge C =>
      cases branch
      rw [completeWith, sum_challengeNodesOn_receiver rfl]
      refine (hdraw ⟨.inl ⟨⟩, rfl⟩).bind fun c => ?_
      rw [worstCaseCostBound_map_iff]
      exact ih () path _ _ (fun c => hdraw ⟨.inr ⟨(), c.val⟩, c.property⟩)

private theorem complete_cost
    (stmt : StmtIn) (path : Path protocol) (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    WorstCaseCostBound (complete stmt path) ⟨fun key => ε key.2⟩
      (∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) :=
  completeWith_cost _ protocol path _ ε fun c =>
    worstCaseCostBound_query (spec := keyedChallengeSpec StmtIn protocol) (stmt, c) _

/-- The game's worst-case query cost is bounded by the prover's query budget times the
supremum of the node errors plus the supremum of their sums along completion paths.
Coin and world queries carry zero charge. -/
theorem srGame_worstCaseCostBound (V : Verifier ambient protocol StmtIn StmtOut) (adv : SRProver
    ambient StmtIn protocol Out)
    {counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop}
    [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key))) {Q : ℕ} (hadv : IsQueryBoundP adv counts Q)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞) :
    WorstCaseCostBound (srGame V adv) ⟨srQueryWeight ε⟩
      (Q * (⨆ c, ε c) +
        ⨆ path, ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) := by
  unfold srGame
  have hweight : ∀ q, srQueryWeight ε q ≤ if counts q then ⨆ c, ε c else 0 := by
    rintro (q | q | key)
    · exact zero_le
    · exact zero_le
    · simpa only [hcounts key, ite_true, srQueryWeight, Sum.elim_inr] using le_iSup ε key.2
  apply (((isQueryBoundP_withQueryLog_iff adv counts Q).mpr hadv).worstCaseCostBound hweight).bind
  rintro ⟨⟨stmt, path, out⟩, log⟩
  have hcomplete := (complete_cost stmt path ε).simulateQ
    (targetCost := ⟨srQueryWeight (ι := ι) ε⟩) QueryImpl.challengeWithCoins fun key =>
      worstCaseCostBound_query (spec := unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
        (.inr (.inr key)) _
  refine (hcomplete.bind (B := 0) fun view => ?_).mono (by
    rw [add_zero]
    exact le_iSup (fun path => ∑ c ∈ challengeNodesOn plainRoles protocol path, ε c) path)
  rw [← map_eq_pure_bind, worstCaseCostBound_map_iff]
  have hzero : ∀ {α : Type} (program : OracleComp ambient α),
      WorstCaseCostBound program ⟨fun _ => (0 : ℝ≥0∞)⟩ 0 := by
    intro α program path'
    exact (Path.charge_const_zero program path').le
  exact (hzero _).simulateQ QueryImpl.verifierWithCoins fun q =>
    worstCaseCostBound_query (spec := unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
      (.inr (.inl q)) _

end Interactive
