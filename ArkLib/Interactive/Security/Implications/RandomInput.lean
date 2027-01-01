/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.KnowledgeSoundness
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Oracle provers that choose their input with private coins

In [ChiesaYogev2024, Theorem 24.3.1 and Lemma 24.3.2] the reduction chooses an input before
playing the oracle protocol. The chooser may also save state for the prover. Fixing both the
input and the state leaves an ordinary prover on a fixed input, since the chooser has no access
to the challenge oracle.

`experiment_withRandomInput` distributes the challenge experiment over this choice. Averaging
the fixed-input bounds gives `soundness_of_randomInput` and `knowledgeSoundness_of_randomInput`
with the original error. The latter uses the same decoder and extractor on every branch.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.OracleVerifier

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

variable {protocol : OracleProtocolSpec} {StmtIn StmtOut State Result : Type}
  {inputOracles outputOracles : OracleBundle} {ProverOut : OracleTranscript protocol → Type}
  (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
  (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
  (chooser : ProbComp ((StmtIn × inputOracles.Data) × State))
  (prover : StmtIn × inputOracles.Data → State →
    OracleProverStrategy unifSpec protocol ProverOut)

/-- Sample an input and private state, then run the fixed-input game with the resulting prover.
Tagging the result with the input lets the event test the chosen statement and oracle data. -/
def withRandomInput
    (game : StmtIn × inputOracles.Data → OracleProverStrategy unifSpec protocol ProverOut →
      OracleComp (unifSpec + challengeSpec oracleRoles protocol) Result) :
    OracleComp (unifSpec + challengeSpec oracleRoles protocol)
      ((StmtIn × inputOracles.Data) × Result) := do
  let (input, state) ← liftComp chooser (unifSpec + challengeSpec oracleRoles protocol)
  Prod.mk input <$> game input (prover input state)

/-- The experiment is the mixture of fixed-input experiments. Only the second stage can draw
challenges, so the first stage has exactly the distribution of `chooser`. -/
theorem experiment_withRandomInput
    (game : StmtIn × inputOracles.Data → OracleProverStrategy unifSpec protocol ProverOut →
      OracleComp (unifSpec + challengeSpec oracleRoles protocol) Result) :
    (StatefulOracle.ofStateless draw).experiment (withRandomInput chooser prover game) =
      (do
        let (input, state) ← chooser
        Prod.mk input <$> (StatefulOracle.ofStateless draw).experiment
          (game input (prover input state))) := by
  simp only [withRandomInput, experiment_ofStateless, simulateQ_bind,
    QueryImpl.simulateQ_add_liftComp_left, simulateQ_id', simulateQ_map]

/-- In particular, the chosen-input verification experiment first samples the input and state,
then runs `V.run` with those fixed values and fresh draws. -/
theorem runWithRandomInput_eq :
    (StatefulOracle.ofStateless draw).experiment
      (withRandomInput chooser prover (fun input => V.run input.1 input.2)) =
      (do
        let (input, state) ← chooser
        Prod.mk input <$> (StatefulOracle.ofStateless draw).experiment
          (V.run input.1 input.2 (prover input state))) :=
  experiment_withRandomInput draw chooser prover _

variable {ε : ℝ≥0∞}

/-- If each false input has soundness error at most `ε`, the joint probability of choosing a
false input and accepting an output in the language is at most `ε`. True inputs contribute zero. -/
theorem soundness_of_randomInput
    {inputLanguage : Set (StmtIn × inputOracles.Data)}
    {outputLanguage : Set (Output StmtOut outputOracles)}
    (h : V.nonAdaptiveSoundnessUsing draw inputLanguage outputLanguage ε) :
    Pr{let (input, obs) ← ((StatefulOracle.ofStateless draw).experiment
          (withRandomInput chooser prover (fun input => V.run input.1 input.2)))}[
      input ∉ inputLanguage ∧ ∃ out, obs.2.2 = some out ∧ out ∈ outputLanguage] ≤ ε := by
  rw [V.runWithRandomInput_eq draw chooser prover]
  refine prEvent_bind_le_of_forall_le _ _ _ fun ⟨input, state⟩ => ?_
  rw [prEvent_map]
  by_cases hin : input ∈ inputLanguage
  · simp [hin]
  · let : MeasurableSpace (Outcome oracleRoles protocol ProverOut
      (Output StmtOut outputOracles)) := ⊤
    have bound := (V.nonAdaptiveSoundness_iff (.ofStateless draw) _ _ _).mp h
      ProverOut input hin (prover input state)
    rw [← prEvent_eq_evalDist_of_discrete] at bound
    simpa only [hin, not_false_eq_true, true_and] using bound

/-- A uniform fixed-input knowledge bound survives random input choice. The bad event requires
a valid decoded output and no extracted witness related to the sampled input. -/
theorem knowledgeSoundness_of_randomInput {WitIn DecodedWit : Type}
    {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
    {outputRelation : Set (Output StmtOut outputOracles × DecodedWit)}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit)
    (E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn DecodedWit)
    (h : V.nonAdaptiveKnowledgeSoundnessWithExtractorUsing draw inputRelation outputRelation
      D E ε) :
    Pr{let (input, obs, extracted) ← ((StatefulOracle.ofStateless draw).experiment
          (withRandomInput chooser prover (V.extractionGame D.witness E)))}[
      D.judgement.valid outputRelation obs ∧
        ∀ wit ∈ extracted, (input, wit) ∉ inputRelation] ≤ ε := by
  rw [experiment_withRandomInput]
  refine prEvent_bind_le_of_forall_le _ _ _ fun ⟨input, state⟩ => ?_
  rw [prEvent_map]
  rw [nonAdaptiveKnowledgeSoundnessWithExtractorUsing,
    nonAdaptiveKnowledgeSoundnessWithExtractor_iff] at h
  simp only [nonAdaptiveStraightLine, nonAdaptiveModel,
    AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff] at h
  let : MeasurableSpace (Outcome oracleRoles protocol ProverOut
    (Output StmtOut outputOracles) × Option WitIn) := ⊤
  have bound := (h input (prover input state)).2.2
  rw [← prEvent_eq_evalDist_of_discrete] at bound
  exact bound

end Interactive.OracleVerifier
