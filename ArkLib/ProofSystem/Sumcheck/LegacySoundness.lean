/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.LegacyEquivalence
public import ArkLib.Interactive.Legacy.OracleSecurity

/-!
# Legacy Sumcheck soundness regression checks

These comparison checks retain the transferred security results for the compatibility
`verifier`, which runs the legacy decision fold with routed message queries. The
interaction-layer `indexedVerifier` has its own soundness proof in `Soundness`, over indexed
domains, which does not import this module.

`verifier_soundness_of_legacy` states that the compatibility `verifier` is sound for the
Sumcheck languages over an injective domain, against every prover and every prover output type,
with error the sum over the challenges of `deg / |R|`, the error of the legacy knowledge
soundness.

The legacy Sumcheck states round-by-round knowledge soundness; round-by-round soundness follows by
`Verifier.rbrSoundness_of_rbrKnowledgeSoundness`, and soundness by the guarded implication
`OracleVerifier.soundness_of_rbrSoundness_of_guarded`, all in the legacy layer. The result is
then transferred through `oracleSoundness_of_legacy` and `LegacyEquivalence` at the same
error. Challenges are sampled uniformly. Since the legacy specification has one challenge per
round, the error is `n * (deg / |R|)`.
-/

@[expose] public section

namespace Sumcheck
open scoped ENNReal NNReal
open Polynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens Interactive.Oracle
  OracleComp OracleSpec ProtocolSpec Interactive.Legacy

private theorem soundness_withCoins_of_guarded {ι : Type} {spec : OracleSpec ι}
    {k : ℕ} {p : ProtocolSpec k} [∀ i, SampleableType (p.Challenge i)]
    {S T : Type} (world : StatefulOracle spec) {V : _root_.Verifier spec S T p}
    (G : V.GuardedForm) {L : Set S} {L' : Set T} {ε : p.ChallengeIdx → ℝ≥0}
    (h : V.rbrSoundness world.init world.impl L L' ε) :
    V.liftOracles.soundness world.init world.withCoins.impl L L' (∑ i, ε i) := by
  let G' : (V.liftOracles (targetSpec := unifSpec + spec)).GuardedForm :=
    { check := G.check
      out := G.out
      verify_eq := fun stmt tr => by
        change OptionT.mk (liftComp (V.verify stmt tr).run (unifSpec + spec)) = _
        rw [G.verify_eq stmt tr]
        split <;> rfl }
  apply G'.soundness_of_rbrSoundness
  obtain ⟨F, bound⟩ := h
  refine ⟨⟨F.toFun, F.toFun_empty, F.toFun_next, ?_⟩, bound⟩
  intro stmt tr hfalse
  have same : simulateQ world.withCoins.impl
      ((V.liftOracles (targetSpec := unifSpec + spec)).run stmt tr) =
      simulateQ world.impl (V.run stmt tr) :=
    QueryImpl.simulateQ_add_liftComp_right _ _ _
  rw [same]
  exact F.toFun_full stmt tr hfalse

variable (R : Type) [CommSemiring R] [DecidableEq R] [SampleableType R] (deg n : ℕ)
  {d : ℕ} (D : Fin d ↪ R) {ι : Type} (ambient : OracleSpec ι)
  (world : StatefulOracle ambient)

/-- Soundness of the compatibility `verifier`, transferred from the legacy verifier: a statement
outside the round-`0` language is accepted into the final language with probability at most
`deg / |R|` per challenge, for every prover. -/
theorem verifier_soundness_of_legacy [Fintype R] [IsDomain R] :
    ∀ Out : Transcript oracleSig (protocol R deg n) → Type,
      letI : MeasurableSpace (Outcome oracleSig (protocol R deg n) Out
        (fun _ => Spec.StatementRound R n (Fin.last n) × (∀ i, Spec.OracleStatement R n deg i))) :=
          ⊤
      letI : MeasurableSpace (Spec.StatementRound R n 0 × ∀ i, Spec.OracleStatement R n deg i) := ⊤
      soundness ((verifier R deg n D ambient).classicalModel (Out := Out)
        (world.prod (.ofStateless (challengeQueryImpl oracleSig (protocol R deg n)))))
        (legacyLang (Spec.relationRound R n deg D 0).language)
        ((legacyLang (Spec.relationRound R n deg D (Fin.last n)).language).const _)
        (fun obs => Transcript.path obs.1) (fun obs => obs.2.2)
        ((∑ _ : (Spec.pSpec R deg n).ChallengeIdx, (deg : ℝ≥0) / Fintype.card R : ℝ≥0) :
          ℝ≥0∞) := by
  let : MeasurableSpace (Spec.StatementRound R n 0 × ∀ i, Spec.OracleStatement R n deg i) := ⊤
  let : ∀ t, Inhabited (ambient.Range t) := fun t => ⟨supportedAnswer world.init world.impl t⟩
  rw [challengeQueryImpl_eq_legacy]
  intro Out
  refine ((verifier_agrees R deg n D ambient).soundness_iff (mObs := ⊤) _ _ _ _ _).mpr ?_
  revert Out
  have hs := oracleSoundness_of_legacy world (Spec.oracleVerifier R deg D n ambient)
    (_root_.OracleVerifier.soundness_of_rbrSoundness_of_guarded
      (Spec.oracleVerifierGuardedForm R deg D n ambient)
      (_root_.Verifier.rbrSoundness_of_rbrKnowledgeSoundness (init := world.init)
        (impl := world.impl)
        (Spec.oracleVerifier_rbrKnowledgeSoundness R deg D n ambient)))
  have hc := OracleVerifier.soundness_cast
    (T := fun _ => Spec.StatementRound R n (Fin.last n))
    (inputs := family (Spec.OracleStatement R n deg))
    (outputs := fun _ => family (Spec.OracleStatement R n deg)) (protocol_eq R deg n).symm
    (embedOracleVerifier (Spec.oracleVerifier R deg D n ambient))
    (world.prod (.ofStateless (oracleChallengeImpl ProtocolSpec.challengeQueryImpl)))
    (legacyLang (Spec.relationRound R n deg D 0).language)
    ((legacyLang (Spec.relationRound R n deg D (Fin.last n)).language).const _)
    ((∑ _ : (Spec.pSpec R deg n).ChallengeIdx, (deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)
  have hproblem := OracleVerifier.legacyLang_cast (protocol_eq R deg n)
    (Spec.relationRound R n deg D (Fin.last n)).language
  rw [eqRec_eq_cast] at hproblem
  have hsource := hc.mpr (by simpa only [hproblem] using hs)
  have hcast := OracleVerifier.cast_const
    (inputs := family (Spec.OracleStatement R n deg))
    (outputs := family (Spec.OracleStatement R n deg)) (protocol_eq R deg n).symm
    (embedOracleVerifier (Spec.oracleVerifier R deg D n ambient))
  rw [hcast] at hsource
  simp only [statefulOracle_prod_cast] at hsource
  dsimp only [legacyVerifier]
  convert hsource using 1

omit [DecidableEq R] [SampleableType R] in
/-- The legacy Sumcheck specification has one challenge per round. -/
theorem card_challengeIdx : Fintype.card (Spec.pSpec R deg n).ChallengeIdx = n := by
  let e : (Spec.pSpec R deg n).ChallengeIdx ≃ Fin n :=
    { toFun := fun k => (Fin.splitSum k.1).1
      invFun := fun i => ⟨Fin.embedSum i 1, by
        change Fin.vflatten _ _ = _
        rw [Fin.vflatten_embedSum]
        rfl⟩
      left_inv := fun k => by
        obtain ⟨k, hk⟩ := k
        apply Subtype.ext
        change Fin.embedSum _ 1 = k
        have hsplit := Fin.embedSum_splitSum k
        change Fin.vflatten (fun _ => (Spec.SingleRound.pSpec R deg).dir) k = _ at hk
        rw [← hsplit, Fin.vflatten_embedSum] at hk
        have h1 : (Fin.splitSum k).2 = 1 := by
          revert hk
          generalize (Fin.splitSum k).2 = j
          fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue]
            exact fun h => absurd h (by decide)
          · simp
        conv_rhs => rw [← hsplit]
        rw [h1]
      right_inv := fun i => by
        change (Fin.splitSum (Fin.embedSum i 1)).1 = i
        rw [Fin.splitSum_embedSum] }
  exact (Fintype.card_congr e).trans (Fintype.card_fin n)

/-- Soundness of the compatibility `verifier`, transferred from the legacy verifier, with error
`n * (deg / |R|)`. -/
theorem verifier_soundness_rounds_of_legacy [Fintype R] [IsDomain R] :
    ∀ Out : Transcript oracleSig (protocol R deg n) → Type,
      letI : MeasurableSpace (Outcome oracleSig (protocol R deg n) Out
        (fun _ => Spec.StatementRound R n (Fin.last n) × (∀ i, Spec.OracleStatement R n deg i))) :=
          ⊤
      letI : MeasurableSpace (Spec.StatementRound R n 0 × ∀ i, Spec.OracleStatement R n deg i) := ⊤
      soundness ((verifier R deg n D ambient).classicalModel (Out := Out)
        (world.prod (.ofStateless (challengeQueryImpl oracleSig (protocol R deg n)))))
        (legacyLang (Spec.relationRound R n deg D 0).language)
        ((legacyLang (Spec.relationRound R n deg D (Fin.last n)).language).const _)
        (fun obs => Transcript.path obs.1) (fun obs => obs.2.2)
        ((n * ((deg : ℝ≥0) / Fintype.card R) : ℝ≥0) : ℝ≥0∞) := by
  have h := verifier_soundness_of_legacy R deg n D ambient world
  rwa [Finset.sum_const, Finset.card_univ, card_challengeIdx, nsmul_eq_mul] at h

end Sumcheck
