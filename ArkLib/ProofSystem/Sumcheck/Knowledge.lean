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
Sumcheck relations, against every prover, with the legacy error: the sum over the challenges of
`deg / |R|`. The result is transferred from the legacy `Spec.oracleVerifier_knowledgeSoundness`
through the equivalence of `LegacyEquivalence` and the oracle knowledge transfer
`oracleKnowledgeSoundness_iff`, with no loss. The model samples challenges uniformly and the
straight-line extractor reads the prover's output witness.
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
    ((verifier R deg n D ambient).classicalModel
      (world.prod
        (.ofStateless (challengeQueryImpl oracleSig (protocol R deg n))))).knowledgeSoundness
      (legacyRel (Spec.relationRound R n deg D 0))
      ((legacyRel (Spec.relationRound R n deg D (Fin.last n))).const _)
      (knowledgeJudgementOn (protocol R deg n) (Spec.relationRound R n deg D (Fin.last n)))
      ((verifier R deg n D ambient).classicalStraightLine (fun _ => Unit) (world.prod (.ofStateless
        (challengeQueryImpl oracleSig (protocol R deg n))))
        (fun _ (o : (Spec.StatementRound R n (Fin.last n) ×
          (∀ i, Spec.OracleStatement R n deg i)) × Unit) => o.2))
      ((∑ _ : (Spec.pSpec R deg n).ChallengeIdx, (deg : ℝ≥0) / Fintype.card R : ℝ≥0) :
        ℝ≥0∞) := by
  let : MeasurableSpace (Spec.StatementRound R n 0 × ∀ i, Spec.OracleStatement R n deg i) := ⊤
  let : ∀ t, Inhabited (ambient.Range t) := fun t => ⟨supportedAnswer world.init world.impl t⟩
  rw [challengeQueryImpl_eq_legacy]
  refine ((verifier_agrees R deg n D ambient).knowledgeSoundness_iff (mObs := ⊤)
    (mWit := fun _ => (⊤ : MeasurableSpace Unit)) _ _
    (legacyRel (Spec.relationRound R n deg D 0)) _ _ _).mpr ?_
  have h := (oracleKnowledgeSoundness_iff world (Spec.oracleVerifier R deg D n ambient) _ _ _).mpr
    (Spec.oracleVerifier_knowledgeSoundness R deg D n ambient)
  rw [← statefulOracle_prod_cast (protocol_eq R deg n).symm world
    (oracleChallengeImpl ProtocolSpec.challengeQueryImpl)]
  exact (knowledgeSoundness_cast (protocol_eq R deg n).symm _ _ _ _ _).mpr h

end Sumcheck
