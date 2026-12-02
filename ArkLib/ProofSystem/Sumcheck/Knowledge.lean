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
Sumcheck relations. The legacy knowledge-soundness theorem gives error `deg / |R|` summed
over the challenges. `LegacyEquivalence` and `oracleKnowledgeSoundness_of_legacy` transfer
that bound to the interaction layer. The game orders the slots as private coins, world queries
and challenges. The verifier uses the identity world embedding and the model samples challenges
uniformly.
-/

@[expose] public section

namespace Sumcheck
open scoped ENNReal NNReal
open Polynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens Interactive.Oracle
  OracleComp OracleSpec ProtocolSpec Interactive.Legacy

variable (R : Type) [CommSemiring R] [DecidableEq R] [SampleableType R] (deg n : ℕ)
  {d : ℕ} (D : Fin d ↪ R) {ι : Type} (ambient : OracleSpec ι)
  (world : StatefulOracle unifSpec ambient)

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
    ((verifier R deg n D ambient).classicalModel
      (Out := fun _ => (Spec.StatementRound R n (Fin.last n) ×
      (∀ i, Spec.OracleStatement R n deg i)) × Unit) oracle
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _)
      Function.injective_id).knowledgeSoundness
      (legacyRel (Spec.relationRound R n deg D 0))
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
  have h := oracleKnowledgeSoundness_of_legacy world (Spec.oracleVerifier R deg D n ambient) _ _ _
    (Spec.oracleVerifier_knowledgeSoundness R deg D n ambient
      (init := world.init) (impl := world.impl))
  rw [← statefulOracle_prod_cast (protocol_eq R deg n).symm world
    (oracleChallengeImpl ProtocolSpec.challengeQueryImpl)]
  exact (knowledgeSoundness_cast (protocol_eq R deg n).symm _ _ _ _ _).mpr h

end Sumcheck
