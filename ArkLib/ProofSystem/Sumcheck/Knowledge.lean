/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.LegacyEquivalence
public import ArkLib.Interactive.Legacy.OracleKnowledge

/-!
# Knowledge soundness of Sumcheck in the interaction layer

The compatibility `verifier` of `Execution` over an injective domain is knowledge sound for the
Sumcheck relations. The guarded round-by-round certificate gives a straight-line extractor with
error `deg / |R|` summed over the challenges. `LegacyEquivalence` and
`oracleKnowledgeSoundness_iff` transfer the result to the interaction layer. The game orders the
slots as private coins, world queries and challenges. The verifier uses the identity world
embedding and the model samples challenges uniformly.
-/

@[expose] public section

namespace Sumcheck
open scoped ENNReal NNReal
open Polynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens Interactive.Oracle
  OracleComp OracleSpec ProtocolSpec Interactive.Legacy

variable (R : Type) [CommSemiring R] [DecidableEq R] [SampleableType R] (deg n : ℕ)
  {d : ℕ} (D : Fin d ↪ R) {ι : Type} (ambient : OracleSpec ι)
  (world : StatefulOracle ambient)

private theorem seqCompose_liftOracles {m : ℕ} {S : Fin (m + 1) → Type}
    {len : Fin m → ℕ} {specs : (i : Fin m) → ProtocolSpec (len i)}
    (V : (i : Fin m) → _root_.Verifier ambient (S i.castSucc) (S i.succ) (specs i)) :
    _root_.Verifier.seqCompose S (fun i => (V i).liftOracles
        (targetSpec := unifSpec + ambient)) =
      (_root_.Verifier.seqCompose S V).liftOracles (targetSpec := unifSpec + ambient) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [_root_.Verifier.seqCompose_succ, _root_.Verifier.seqCompose_succ, ih]
    ext stmt tr
    apply OptionT.ext
    simp only [_root_.Verifier.append, _root_.Verifier.liftOracles, OptionT.run_bind,
      OptionT.run_mk, Option.elimM, liftComp_bind]
    apply bind_congr
    intro r
    cases r <;> simp [Option.elim]

omit [SampleableType R] in
private theorem oracleVerifier_toVerifier_liftOracles :
    (Spec.oracleVerifier R deg D n (unifSpec + ambient)).toVerifier =
      (Spec.oracleVerifier R deg D n ambient).toVerifier.liftOracles
        (targetSpec := unifSpec + ambient) := by
  simp only [Spec.oracleVerifier_toVerifier_eq_seqCompose,
    _root_.OracleVerifier.seqCompose_toVerifier, Spec.SingleRound.oracleVerifier_eq_verifier]
  rw [← seqCompose_liftOracles]
  congr 1
  funext i
  rw [Spec.SingleRound.verifier_eq_unfolded, Spec.SingleRound.verifier_eq_unfolded]
  ext ⟨stmt, data⟩ tr
  apply OptionT.ext
  rcases hq : tr 0 with ⟨p, hp⟩
  simp only [Spec.SingleRound.Unfolded.verifier, _root_.Verifier.liftOracles,
    OptionT.run_mk, hq, guard_eq]
  split <;> rfl

/-- Knowledge soundness of the compatibility `verifier`, with the error of the legacy Sumcheck:
`deg / |R|` for each challenge. -/
theorem verifier_knowledgeSoundness [Fintype R] [IsDomain R] :
    letI : MeasurableSpace (Outcome oracleSig (protocol R deg n)
      (fun _ => (Spec.StatementRound R n (Fin.last n) × (∀ i, Spec.OracleStatement R n deg i)) ×
        Unit) (fun _ => Spec.StatementRound R n (Fin.last n) × (∀ i, Spec.OracleStatement R n deg
          i))) := ⊤
    letI : MeasurableSpace Unit := ⊤
    letI : MeasurableSpace (Spec.StatementRound R n 0 × ∀ i, Spec.OracleStatement R n deg i) := ⊤
    let oracle := world.prod (.ofStateless (challengeQueryImpl oracleSig (protocol R deg n)))
    let interface := (verifier R deg n D ambient).classicalStraightLine
      (Out := fun _ => (Spec.StatementRound R n (Fin.last n) ×
        (∀ i, Spec.OracleStatement R n deg i)) × Unit) (Wout := fun _ => Unit)
      (fun _ => Unit) oracle (fun _ o => o.2)
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _) Function.injective_id
    knowledgeSoundness _ (legacyRel (Spec.relationRound R n deg D 0))
      ((legacyRel (Spec.relationRound R n deg D (Fin.last n))).const _)
      (knowledgeJudgementOn (protocol R deg n) (Spec.relationRound R n deg D (Fin.last n)))
      interface
      ((∑ _ : (Spec.pSpec R deg n).ChallengeIdx, (deg : ℝ≥0) / Fintype.card R : ℝ≥0) :
        ℝ≥0∞) := by
  let : MeasurableSpace (Spec.StatementRound R n 0 × ∀ i, Spec.OracleStatement R n deg i) := ⊤
  let : ∀ t, Inhabited (ambient.Range t) := fun t => ⟨supportedAnswer world.init world.impl t⟩
  rw [challengeQueryImpl_eq_legacy]
  refine ((verifier_agrees R deg n D ambient).knowledgeSoundness_iff (mObs := ⊤)
    (mWit := fun _ => (⊤ : MeasurableSpace Unit)) _ _
    (legacyRel (Spec.relationRound R n deg D 0)) _ _ _).mpr ?_
  obtain ⟨_, E, K, hK⟩ :=
    Spec.oracleVerifier_rbrKnowledgeSoundness R deg D n (unifSpec + ambient)
      (init := world.init) (impl := world.withCoins.impl)
  have hLegacy := _root_.Verifier.GuardedForm.knowledgeSoundnessWith_of_rbrKnowledgeSoundnessWith
    (Spec.oracleVerifierGuardedForm R deg D n (unifSpec + ambient)) K hK
  change (Spec.oracleVerifier R deg D n (unifSpec + ambient)).toVerifier.knowledgeSoundnessWith
    _ _ _ _ _ _ at hLegacy
  rw [oracleVerifier_toVerifier_liftOracles] at hLegacy
  let extract : _root_.Extractor.StraightlineWithCoins ambient
      (Spec.StatementRound R n 0 × ∀ i, Spec.OracleStatement R n deg i) Unit Unit
      (Spec.pSpec R deg n) :=
    fun stmt w tr _ _ => E.foldExtractor stmt w tr [] []
  have h := (oracleKnowledgeSoundness_iff world (Spec.oracleVerifier R deg D n ambient) _ _ _).mpr
    ⟨extract, hLegacy⟩
  rw [← statefulOracle_prod_cast (protocol_eq R deg n).symm world
    (oracleChallengeImpl ProtocolSpec.challengeQueryImpl)]
  exact (knowledgeSoundness_cast (protocol_eq R deg n).symm _ _ _ _ _).mpr h

end Sumcheck
