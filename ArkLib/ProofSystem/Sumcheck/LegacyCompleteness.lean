/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.LegacyEquivalence
public import ArkLib.Interactive.Legacy.OracleSecurity

/-!
# Perfect completeness of the embedded legacy honest Sumcheck prover

The embedded legacy honest Sumcheck prover, `legacyProver`, is accepted by the interaction-layer
Sumcheck verifier with probability one on every input in the round-`0` relation, with uniformly
sampled challenges. The prover's output statement equals the accepted statement, and the prover's
output statement and witness lie in the final relation.

The result is transferred from the legacy `Spec.oracleReduction_perfectCompleteness` through the
equivalence of `LegacyEquivalence` and `oracleCompleteness_iff`. It differs from
`perfectCompleteness`, which is proved directly for the interaction-layer honest prover
`honestProver`, for every challenge implementation, and judges only the accepted statement; this
file concerns the legacy honest prover and judges the output witness as well.
-/

@[expose] public section

namespace Sumcheck
open scoped ENNReal NNReal
open Polynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens Interactive.Oracle
  OracleComp OracleSpec ProtocolSpec Interactive.Legacy

variable (R : Type) [CommSemiring R] [DecidableEq R] [SampleableType R] (deg n : ℕ)
  {d : ℕ} (D : Fin d ↪ R) {ι : Type} (ambient : OracleSpec ι)
  (world : StatefulOracle unifSpec ambient)

/-- Perfect completeness of the embedded legacy honest Sumcheck prover against the
interaction-layer Sumcheck verifier, with uniformly sampled challenges. -/
theorem legacyProver_perfectCompleteness :
    letI : MeasurableSpace (Outcome oracleRoles (protocol R deg n)
      (fun _ => (Spec.StatementRound R n (Fin.last n) × (∀ i, Spec.OracleStatement R n deg i)) ×
        Unit) (fun _ => Spec.StatementRound R n (Fin.last n) × (∀ i, Spec.OracleStatement R n deg
          i))) := ⊤
    Interactive.completeness (legacyRel (Spec.relationRound R n deg D 0))
      ((legacyRel (Spec.relationRound R n deg D (Fin.last n))).const _)
      (knowledgeOutputDecoderOn (protocol R deg n)
        (Spec.relationRound R n deg D (Fin.last n))).judgement
      (fun x w => 𝒟[
        (world.prod (.ofStateless (challengeQueryImpl oracleRoles (protocol R deg n)))).experiment
          ((verifier R deg n D ambient).runWithCoins x.1 x.2
          (legacyProver R deg n D ambient x w).withCoins)]) ((0 : ℝ≥0) : ℝ≥0∞) := by
  let : ∀ t, Inhabited (ambient.Range t) := fun t => ⟨supportedAnswer world.init world.impl t⟩
  rw [challengeQueryImpl_eq_legacy]
  refine ((verifier_agrees R deg n D ambient).completeness_iff (mObs := ⊤) _ _ _ _ _
    _).mpr ?_
  have h := (oracleCompleteness_iff world (Spec.oracleReduction R deg D n ambient) _ _ _).mpr
    (Spec.oracleReduction_perfectCompleteness R deg D n ambient)
  rw [← statefulOracle_prod_cast (protocol_eq R deg n).symm world
    (oracleChallengeImpl ProtocolSpec.challengeQueryImpl)]
  have transport {a b : OracleProtocol} (e : a = b) {O : Type}
      (p : Generic.Prover oracleRoles ambient a (fun _ => O)) :
      (e ▸ p.withCoins : Generic.Prover oracleRoles (unifSpec + ambient) b (fun _ => O)) =
        (e ▸ p : Generic.Prover oracleRoles ambient b (fun _ => O)).withCoins := by
    subst e
    rfl
  have hc := (completeness_cast (protocol_eq R deg n).symm _ _ _ _
    (fun stmt wit => (embedOracleProver (Spec.oracleReduction R deg D n ambient).prover
      stmt.1 stmt.2 wit).withCoins) _).mpr h
  simp only [transport, legacyProver, legacyVerifier] at hc ⊢
  exact hc

end Sumcheck
