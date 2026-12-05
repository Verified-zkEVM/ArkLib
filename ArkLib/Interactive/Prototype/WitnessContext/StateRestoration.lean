/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Security
public import ArkLib.Interactive.Security.StateRestoration.Notions

/-!
# State restoration with direct witnesses

A state-restoration prover chooses the input statement and a path of prover messages. While it
does so, it may query the random oracle that answers the challenges as often as it likes. The game
then completes the transcript along the chosen path from the same oracle and runs the verifier.

Knowledge soundness runs an explicit extraction experiment and bounds the probability of its bad
event with `Pr{let x ← game}[event]`. The lemma `srKnowledgeSoundnessWith_iff` shows that the
definition agrees with the library's definition, which reads the submitted witness through a
decoder and states the bound with an adversary model and an extraction interface.
-/

@[expose] public section

namespace Interactive.WitnessContext

open PFunctor FreeM Oracle OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι StmtIn WitIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {StmtOut : Path protocol → Type} (outputRelation : IndexedRelation (Path protocol) StmtOut)

/-- A state-restoration prover submits a path together with its witness at that path, before the
game completes the transcript. -/
abbrev SRSubmitted (_ : StmtIn) (path : Path protocol) := outputRelation.Witness path

local notation "SRWorld" => unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)
local notation "RunOutcome" =>
  SROutcome ambient StmtIn protocol (SRSubmitted outputRelation) StmtOut

/-- The state-restoration extraction experiment. The prover chooses the input statement, a path
and its witness at that path. The game completes the transcript along the path and runs the
verifier. If the verifier accepts, the extractor receives the input statement, the path, the
completed transcript, the submitted witness and the query logs of both parties. The experiment
returns the outcome of the run and the extracted witness, if any. -/
def srExtractionExperiment (V : Verifier ambient protocol StmtIn StmtOut)
    (E : SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation))
    (prover : SRProver ambient StmtIn protocol (SRSubmitted outputRelation)) :
    OracleComp SRWorld (RunOutcome × Option WitIn) := do
  let outcome ← srGame V prover
  let extracted ← match outcome.verdict with
    | none => pure none
    | some _ => (E.extract outcome.stmt outcome.path outcome.view outcome.proverOut
        outcome.adversaryLog outcome.verifierLog).run
  return (outcome, extracted)

/-- The library's extraction game, which reads the submitted witness directly, is the extraction
experiment with the input statement repeated in front. -/
theorem srExtractionGame_eq (V : Verifier ambient protocol StmtIn StmtOut)
    (E : SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation))
    (prover : SRProver ambient StmtIn protocol (SRSubmitted outputRelation)) :
    Interactive.srExtractionGame V (outputRelation := outputRelation.toFamily)
        (fun _ _ _ _ wit => some wit) (fun _ _ _ wit => wit) E prover =
      (fun z => ⟨z.1.stmt, z.1, z.2⟩) <$> srExtractionExperiment outputRelation V E prover := by
  simp only [Interactive.srExtractionGame, srExtractionExperiment, _root_.map_bind]
  refine bind_congr fun outcome => ?_
  cases h : outcome.verdict <;> simp [SROutcome.extractWith, h]

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop) [DecidablePred counts]
  (inputRelation : StmtIn → WitIn → Prop)

/-- State-restoration knowledge soundness for a given extractor. For every state-restoration
prover that makes at most `queryBound` counted queries, the probability that the verifier accepts
an output statement, the submitted witness satisfies the output relation with it, and the
extractor finds no witness for the chosen input statement is at most `ε`. -/
def srKnowledgeSoundnessWith
    (E : SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation))
    (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ prover : SRProver ambient StmtIn protocol (SRSubmitted outputRelation),
    IsQueryBoundP prover counts queryBound →
    Pr{let ⟨outcome, extracted⟩ ←
        (world.prod (.cached _)).experiment (srExtractionExperiment outputRelation V E prover)}[
      (∃ stmtOut, outcome.verdict = some stmtOut ∧
          outputRelation.rel outcome.path stmtOut outcome.proverOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation outcome.stmt wit] ≤ ε

/-- The probability of the knowledge soundness event is the library's measure of its bad event. -/
private theorem srKnowledgeEvent_eq
    (E : SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation))
    (prover : SRProver ambient StmtIn protocol (SRSubmitted outputRelation)) :
    Pr{let ⟨outcome, extracted⟩ ←
        (world.prod (.cached _)).experiment (srExtractionExperiment outputRelation V E prover)}[
      (∃ stmtOut, outcome.verdict = some stmtOut ∧
          outputRelation.rel outcome.path stmtOut outcome.proverOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation outcome.stmt wit] =
      letI : MeasurableSpace StmtIn := ⊤
      letI : MeasurableSpace RunOutcome := ⊤
      letI : ∀ stmt, MeasurableSpace ((Relation.ofRel inputRelation).Witness stmt) := fun _ => ⊤
      𝒟[(world.prod (.cached _)).experiment (Interactive.srExtractionGame V
          (outputRelation := outputRelation.toFamily) (fun _ _ _ _ wit => some wit)
          (fun _ _ _ wit => wit) E prover)]
        {⟨stmt, outcome, extracted⟩ : Σ stmt, RunOutcome ×
            Option ((Relation.ofRel inputRelation).Witness stmt) |
          (SROutcome.outputJudgement outputRelation.toFamily SROutcome.verdict
            (fun _ _ _ _ wit => some wit)).valid outcome ∧
          ∀ wit ∈ extracted, ¬ (Relation.ofRel inputRelation).rel stmt wit} := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  let : ∀ stmt, MeasurableSpace ((Relation.ofRel inputRelation).Witness stmt) := fun _ => ⊤
  rw [← prEvent_eq_evalDist _ _ ?measurable, srExtractionGame_eq, StatefulOracle.experiment_map,
    prEvent_map]
  case measurable =>
    refine measurableSet_setOfPred.mp ((MeasurableSpace.measurableSet_iInf (ι := StmtIn)
      (m := fun stmt => MeasurableSpace.map
        (Sigma.mk (β := fun stmt => RunOutcome ×
          Option ((Relation.ofRel inputRelation).Witness stmt)) stmt) inferInstance)).mpr
      fun stmt => ?_)
    change MeasurableSet (Sigma.mk (β := fun stmt => RunOutcome ×
      Option ((Relation.ofRel inputRelation).Witness stmt)) stmt ⁻¹' _)
    convert (MeasurableSet.of_discrete (s := {outcome : RunOutcome |
        ∃ stmtOut, outcome.verdict = some stmtOut ∧
          outputRelation.rel outcome.path stmtOut outcome.proverOut})).prod
      (MeasurableSet.of_discrete (s := {extracted :
        Option ((Relation.ofRel inputRelation).Witness stmt) |
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit})) using 1
    ext ⟨outcome, extracted⟩
    simp [SROutcome.outputJudgement, OutputJudgement.valid, Relation.ofRel]
  refine prEvent_congr _ _ _ fun ⟨outcome, extracted⟩ => ?_
  simp [SROutcome.outputJudgement, OutputJudgement.valid, Relation.ofRel]

/-- State-restoration knowledge soundness agrees with the library's definition when that
definition reads the submitted witness directly. The library definition also requires the
extraction experiment to leave the run's distribution unchanged, which holds for every
state-restoration extractor. -/
theorem srKnowledgeSoundnessWith_iff
    (E : SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation))
    (queryBound : ℕ) (ε : ℝ≥0∞) :
    srKnowledgeSoundnessWith outputRelation V world counts inputRelation E queryBound ε ↔
      V.srKnowledgeSoundnessWith world counts (Relation.ofRel inputRelation)
        outputRelation.toFamily SROutcome.verdict (fun _ _ _ _ wit => some wit)
        (fun _ _ _ wit => wit) E queryBound ε := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  let : ∀ stmt, MeasurableSpace ((Relation.ofRel inputRelation).Witness stmt) := fun _ => ⊤
  constructor
  · intro h adv
    refine ⟨Verifier.srExtractionInterface_marginal
      (WitIn := (Relation.ofRel inputRelation).Witness) V world counts queryBound _ _ E adv,
      le_rfl, ?_⟩
    convert h adv.val adv.property using 1
    exact (srKnowledgeEvent_eq outputRelation V world inputRelation E adv.val).symm
  · intro h prover hbound
    convert (h ⟨prover, hbound⟩).2.2 using 1
    exact srKnowledgeEvent_eq outputRelation V world inputRelation E prover

end Interactive.WitnessContext
