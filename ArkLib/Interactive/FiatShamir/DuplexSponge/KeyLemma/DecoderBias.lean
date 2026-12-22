/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.Canonical
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.WordGames

/-!
# Decoder bias in the logged main lemma

## Main results

* `hyb1_hyb2_tv_le`: the sampler comparison for full public logs, including aborting runs.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Claim 5.22.
-/

@[expose] public section

namespace Interactive.DuplexSponge.KeyLemma

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped NNReal

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} {δ : Nat}
  {protocol : ProtocolSpec} [SpongeUnit U] [SpongeSize U]
  [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  (codec : Codec protocol U)

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem loggedProgram_isQueryBound
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    (wordHybridProgram V codec adv).IsQueryBoundP D2SQuery.queryCounts
      (Q + verifierQueryBound U δ H) := by
  have hprover : adv.nargProgram.IsQueryBoundP D2SQuery.queryCounts Q :=
    (isQueryBoundP_congr_pred (by rintro (coin | ambientQuery | spongeQuery) <;> rfl)).mp hQ
  have hP := D2SQuery.partialHandler_run_isQueryBound (δ := δ) (codec := codec)
    adv.nargProgram hprover {}
  unfold wordHybridProgram
  refine isQueryBoundP_bind ((isQueryBoundP_withQueryLog_iff _ _ _).mpr hP) fun p _ => ?_
  rw [← Nat.add_zero (verifierQueryBound U δ H)]
  refine isQueryBoundP_bind (m := 0)
    ((isQueryBoundP_withQueryLog_iff _ _ _).mpr ?_) fun _ _ => isQueryBoundP_pure _ _ _
  unfold verifierWordPhase
  split
  · exact isQueryBoundP_pure _ _ _
  · rename_i x state _
    refine (isQueryBoundP_map_iff _ _ _).mpr ?_
    apply D2SQuery.partialHandler_run_isQueryBound (δ := δ) (codec := codec)
    have hv := isQueryBoundP_withQueryLog_duplexSpongeFiatShamir_decide (δ := δ)
      codec hBudget V x.1 x.2.1
    have hlift := isQueryBoundP_liftComp_public
      ((isQueryBoundP_withQueryLog_iff _ _ _).mp hv)
    exact (isQueryBoundP_congr_pred
      (by rintro (coin | ambientQuery | spongeQuery) <;> rfl)).mp hlift

/-- Swapping the word sampler pays at most the maximum decoder
bias per sponge query. -/
theorem hyb1_hyb2_tv_le [Fintype U] [SampleableType U]
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    discreteTVDist (hyb1 world V codec adv) (hyb2 world V codec adv) ≤
      ((Q + verifierQueryBound U δ H : ℕ) : ℝ) * (bias.max : ℝ) := by
  classical
  letI : ∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol)) :=
    ‹∀ q, SampleableType (challengeSpec plainRoles protocol q)›
  rw [hyb1, hyb2, wordHybrid_eq_nativeWordGameThen, wordHybrid_eq_nativeWordGameThen]
  have hcharge := isChargeBound_of_wordQueryBound bias (wordHybridProgram V codec adv) _
    (loggedProgram_isQueryBound codec hBudget V adv hQ)
  simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
    discreteTVDist_nativeWordGameThen_word_challenge_le bias world (wordHybridProgram V codec adv)
      (fun x _ _ => pure x) hcharge

/-- Swapping the word sampler for the direct verifier charges every verifier-message node
of the proof path once. The prover charges at most its sponge-query budget times the maximum
decoder bias. -/
theorem directWordGame_word_challenge_tv_le [Fintype U] [SampleableType U]
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    (bias : Codec.PathBias protocol codec)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    discreteTVDist
      (nativeWordGameThen codec world (wordSampler codec) (directWordProgram codec V adv)
        (fun x _ _ => pure x))
      (nativeWordGameThen codec world
        (letI : ∀ node : ChallengeNode plainRoles protocol,
            SampleableType (Move plainRoles (node.val.position protocol)) :=
          ‹∀ q, SampleableType (challengeSpec plainRoles protocol q)›
         challengeSampler codec)
        (directWordProgram codec V adv)
        (fun x _ _ => pure x)) ≤ (Q : ℝ) * (bias.max : ℝ) + (bias.total : ℝ) := by
  letI : ∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol)) :=
    ‹∀ q, SampleableType (challengeSpec plainRoles protocol q)›
  have hprover : adv.nargProgram.IsQueryBoundP D2SQuery.queryCounts Q :=
    (isQueryBoundP_congr_pred (by rintro (coin | ambientQuery | spongeQuery) <;> rfl)).mp hQ
  have hP := D2SQuery.transform_isQueryBound (δ := δ) (codec := codec) adv.nargProgram hprover
  have hcharge : IsChargeBound (directWordProgram codec V adv)
      (nativeWordCharge (ambient := ambient) bias) (Q * bias.max + bias.total) := by
    unfold directWordProgram
    refine IsChargeBound.bind (isChargeBound_of_wordQueryBound bias _ Q
      ((isQueryBoundP_withQueryLog_iff _ _ _).mpr hP)) fun p => ?_
    cases p.1 with
    | none => exact isChargeBound_pure _
    | some x =>
      dsimp only
      rw [← map_eq_pure_bind]
      apply (isChargeBound_map_iff' _ _).mpr
      exact (isChargeBound_map_iff' Prod.fst _).mp (by
        rw [directWordDecision_map_fst]
        exact isChargeBound_nativeDirectDecide bias V x.1 x.2.1)
  simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast] using
    discreteTVDist_nativeWordGameThen_word_challenge_le bias world _ (fun x _ _ => pure x) hcharge

end Interactive.DuplexSponge.KeyLemma
