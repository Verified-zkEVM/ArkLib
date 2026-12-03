/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.StateRestoration.Budget
public import ArkLib.Interactive.Security.StateRestoration.Notions

/-! # Query costs for plain state restoration -/

@[expose] public section

namespace Interactive

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

variable {ι S : Type} {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
  {Out : S → Path s → Type}

/-- Charge each keyed query by its node error. The prover's coins and the world are free. -/
def srQueryWeight (ε : ChallengeNode plainRoles s → ℝ≥0∞) :
    ℕ ⊕ (ι ⊕ (S × ChallengeNode plainRoles s)) → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun key => ε key.2))

private theorem completeWith_cost {κ : Type} {spec : OracleSpec κ}
    (cost : CostModel spec ℝ≥0∞) (s : Protocol) (path : Path s)
    (draw : (c : ChallengeNode plainRoles s) → OracleComp spec (challengeSpec plainRoles s c))
    (ε : ChallengeNode plainRoles s → ℝ≥0∞)
    (hdraw : ∀ c, WorstCaseCostBound (draw c) cost (ε c)) :
    WorstCaseCostBound (completeWith s path draw) cost
      (∑ c ∈ challengeNodesOn plainRoles s path, ε c) := by
  induction s using FreeM.rec with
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
    (stmt : S) (path : Path s) (ε : ChallengeNode plainRoles s → ℝ≥0∞) :
    WorstCaseCostBound (complete stmt path) ⟨fun key => ε key.2⟩
      (∑ c ∈ challengeNodesOn plainRoles s path, ε c) :=
  completeWith_cost _ s path _ ε fun c =>
    worstCaseCostBound_query (spec := keyedChallengeSpec S s) (stmt, c) _

/-- The game's worst-case query cost is bounded by the prover's query budget times the
supremum of the node errors plus the supremum of their sums along completion paths.
Coin and world queries carry zero charge. -/
theorem srGame_worstCaseCostBound (V : Verifier ambient s S T) (adv : SRProver ambient S s Out)
    {counts : ℕ ⊕ (ι ⊕ (S × ChallengeNode plainRoles s)) → Prop} [DecidablePred counts]
    (hcounts : ∀ key, counts (.inr (.inr key))) {Q : ℕ} (hadv : IsQueryBoundP adv counts Q)
    (ε : ChallengeNode plainRoles s → ℝ≥0∞) :
    WorstCaseCostBound (srGame V adv) ⟨srQueryWeight ε⟩
      (Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles s path, ε c) := by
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
      worstCaseCostBound_query (spec := unifSpec + (ambient + keyedChallengeSpec S s))
        (.inr (.inr key)) _
  refine (hcomplete.bind (B := 0) fun view => ?_).mono (by
    rw [add_zero]
    exact le_iSup (fun path => ∑ c ∈ challengeNodesOn plainRoles s path, ε c) path)
  rw [← map_eq_pure_bind, worstCaseCostBound_map_iff]
  have hzero : ∀ {α : Type} (program : OracleComp ambient α),
      WorstCaseCostBound program ⟨fun _ => (0 : ℝ≥0∞)⟩ 0 := by
    intro α program p
    exact (Path.charge_const_zero program p).le
  exact (hzero _).simulateQ QueryImpl.verifierWithCoins fun q =>
    worstCaseCostBound_query (spec := unifSpec + (ambient + keyedChallengeSpec S s))
      (.inr (.inl q)) _

end Interactive
