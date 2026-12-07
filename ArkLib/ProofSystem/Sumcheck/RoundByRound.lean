/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Sumcheck.LegacyEquivalence
public import ArkLib.Interactive.Legacy.OracleSecurity

/-!
# Round-by-round soundness of Sumcheck in the interaction layer

The compatibility `verifier` of `Execution` over an injective domain is round-by-round knowledge
sound and round-by-round sound for the Sumcheck relations, with error `deg / |R|` at every
challenge node. Both statements are local certificates: each provides a state function and
bounds, for every statement, every receiver prefix and its history, the probability over the
challenge that the state flips. Neither quantifies over provers. The bound for every prover's
actual run is a soundness theorem: `verifier_soundness_of_legacy` for this verifier and
`indexedVerifier_soundness` for the interaction-layer `indexedVerifier`, whose own round-by-round
theorem is `indexedVerifier_rbrSoundness`.

Both results are transferred from the legacy `Spec.oracleVerifier_rbrKnowledgeSoundness` (and,
for soundness, its legacy consequence `Verifier.rbrSoundness_of_rbrKnowledgeSoundness`) through
the equivalence of `LegacyEquivalence` and the round-by-round transfers
`embedOracleVerifier_rbrKnowledgeSoundness` and `embedOracleVerifier_rbrSoundness`, with no loss.

A round-by-round transfer into the interaction layer needs a terminal certificate for every state
function. For soundness, on a full transcript where the state function is false, the legacy
verifier accepts into no output of the output language. For knowledge soundness, if the legacy
verifier can accept an output related to an output witness, then the knowledge state function
holds at the full transcript of the extracted witness. Neither certificate asks the verifier to
reject every false state at a leaf. The legacy Sumcheck verifier has a guarded form,
`Spec.oracleVerifierGuardedForm`, so the certificates are the guarded ones,
`StateTerminalCertificate.of_guarded` and `KnowledgeTerminalCertificate.of_guarded`.

The legacy verifier queries no oracle, so the proofs run the legacy theorems with the stateless
empty implementation `StatefulOracle.ofStateless QueryImpl.empty`.
-/

@[expose] public section

namespace Sumcheck
open scoped ENNReal NNReal
open Polynomial PFunctor FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec ProtocolSpec Interactive.Legacy

variable (R : Type) [CommSemiring R] [DecidableEq R] [SampleableType R] (deg n : ℕ)
  {d : ℕ} (D : Fin d ↪ R)

/-- Round-by-round knowledge soundness of the compatibility `verifier`, with error `deg / |R|` at
every challenge node. This is a local certificate with `Unit` input and output witnesses: a
knowledge state function and, for every statement, every receiver prefix and its history, a
bound on the probability over the challenge that extraction fails. It does not quantify over
provers. -/
theorem verifier_rbrKnowledgeSoundness [Fintype R] [IsDomain R] :
    (verifier R deg n D).rbrKnowledgeSoundnessOfNodes
      (fun stmt w => (stmt, w) ∈ Spec.relationRound R n deg D 0)
      (fun _ _ t w => (t, w) ∈ Spec.relationRound R n deg D (Fin.last n))
      (challengeQueryImpl oracleRoles (protocol R deg n))
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  let world : StatefulOracle unifSpec emptySpec0 :=
    .ofStateless (QueryImpl.empty (m := ProbComp))
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff, challengeQueryImpl_eq_legacy,
    ← OracleVerifier.eqRec_const (protocol_eq R deg n).symm,
    (verifier_agrees R deg n D).rbrKnowledgeSoundness_iff]
  have hk := embedOracleVerifier_rbrKnowledgeSoundness world.init world.impl
    (Spec.oracleVerifier R deg D n emptySpec0) _ _ _ (fun _ _ K =>
      KnowledgeTerminalCertificate.of_guarded
        (Spec.oracleVerifierGuardedForm R deg D n emptySpec0) K)
    (Spec.oracleVerifier_rbrKnowledgeSoundness R deg D n emptySpec0)
  rw [OracleVerifier.rbrKnowledgeSoundnessOfNodes_iff] at hk
  have hc := OracleVerifier.rbrKnowledgeSoundness_cast
    (StmtOut := Spec.StatementRound R n (Fin.last n))
    (inputOracles := family (Spec.OracleStatement R n deg))
    (outputOracles := family (Spec.OracleStatement R n deg))
    (W := fun _ _ => Unit) (protocol_eq R deg n).symm
    (embedOracleVerifier (Spec.oracleVerifier R deg D n emptySpec0))
    (fun stmt w => (stmt, w) ∈ Spec.relationRound R n deg D 0)
    (fun _ _ t w => (t, w) ∈ Spec.relationRound R n deg D (Fin.last n))
    (PrefixDraw.ofNodesView (oracleChallengeImpl ProtocolSpec.challengeQueryImpl))
    (PrefixError.ofNodes oracleRoles
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)))
  have hsource := hc.mpr (by simpa only [cast_eq] using hk)
  have hcast := OracleVerifier.cast_eq_eqRec
    (inputOracles := family (Spec.OracleStatement R n deg))
    (outputOracles := family (Spec.OracleStatement R n deg)) (protocol_eq R deg n).symm
    (embedOracleVerifier (Spec.oracleVerifier R deg D n emptySpec0))
  rw [hcast] at hsource
  simp only [OracleVerifier.prefixDraw_ofNodesView_cast,
    OracleVerifier.prefixError_ofNodes_cast] at hsource
  dsimp only [legacyVerifier]
  convert hsource using 1

/-- Round-by-round soundness of the compatibility `verifier`, with error `deg / |R|` at every
challenge node. This is a local certificate: a state function and, for every statement outside
the input language,
every receiver prefix and its history, a bound on the probability over the challenge that the
state flips to true. It does not quantify over provers. -/
theorem verifier_rbrSoundness [Fintype R] [IsDomain R] :
    (verifier R deg n D).rbrSoundness
      (Spec.relationRound R n deg D 0).language
      (Spec.relationRound R n deg D (Fin.last n)).language
      (challengeQueryImpl oracleRoles (protocol R deg n))
      (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  let world : StatefulOracle unifSpec emptySpec0 :=
    .ofStateless (QueryImpl.empty (m := ProbComp))
  rw [challengeQueryImpl_eq_legacy, ← OracleVerifier.eqRec_const (protocol_eq R deg n).symm,
    (verifier_agrees R deg n D).rbrSoundness_iff]
  have hs := embedOracleVerifier_rbrSoundness world.init world.impl
    (Spec.oracleVerifier R deg D n emptySpec0) _ _ _
    (fun S => StateTerminalCertificate.of_guarded
      (Spec.oracleVerifierGuardedForm R deg D n emptySpec0) S)
    (_root_.Verifier.rbrSoundness_of_rbrKnowledgeSoundness (init := world.init)
      (impl := world.impl) (Spec.oracleVerifier_rbrKnowledgeSoundness R deg D n emptySpec0))
  have hc := OracleVerifier.rbrSoundness_cast
    (StmtOut := Spec.StatementRound R n (Fin.last n))
    (inputOracles := family (Spec.OracleStatement R n deg))
    (outputOracles := family (Spec.OracleStatement R n deg)) (protocol_eq R deg n).symm
    (embedOracleVerifier (Spec.oracleVerifier R deg D n emptySpec0))
    (Spec.relationRound R n deg D 0).language
    (Spec.relationRound R n deg D (Fin.last n)).language
    (oracleChallengeImpl ProtocolSpec.challengeQueryImpl)
    (fun _ => (((deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞))
  have hsource := hc.mpr hs
  have hcast := OracleVerifier.cast_eq_eqRec
    (inputOracles := family (Spec.OracleStatement R n deg))
    (outputOracles := family (Spec.OracleStatement R n deg)) (protocol_eq R deg n).symm
    (embedOracleVerifier (Spec.oracleVerifier R deg D n emptySpec0))
  rw [hcast] at hsource
  dsimp only [legacyVerifier]
  convert hsource using 1

end Sumcheck
