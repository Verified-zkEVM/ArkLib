/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Security
public import ArkLib.Interactive.Security.StateRestoration.Notions

/-! # State restoration with direct witnesses -/

@[expose] public section

namespace Interactive.WitnessContext

open PFunctor FreeM Oracle OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι StmtIn WitIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {StmtOut : Path protocol → Type} (outputRelation : IndexedRelation (Path protocol) StmtOut)

/-- A state-restoration prover submits a path together with its witness at that path, before the
game completes the transcript. -/
abbrev SRSubmitted (_ : StmtIn) (path : Path protocol) := outputRelation.Witness path

/-- The verifier accepts an output statement, and the submitted witness satisfies the output
relation with it. -/
def srValid (outcome : SROutcome ambient StmtIn protocol (SRSubmitted outputRelation) StmtOut) :
    Prop :=
  ∃ stmtOut, outcome.verdict = some stmtOut ∧
    outputRelation.rel outcome.path stmtOut outcome.proverOut

/-- Run the state-restoration game, then the extractor on the submitted witness. -/
def srExtractionGame (V : Verifier ambient protocol StmtIn StmtOut)
    (E : SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation))
    (adv : SRProver ambient StmtIn protocol (SRSubmitted outputRelation)) :=
  Interactive.srExtractionGame V (outputRelation := outputRelation.toFamily)
    (fun _ _ _ _ wit => some wit) (fun _ _ _ wit => wit) E adv

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop) [DecidablePred counts]
  (inputRelation : StmtIn → WitIn → Prop)

/-- State-restoration knowledge soundness for a given extractor: against every prover that makes at
most `queryBound` counted queries and submits its witness directly. -/
abbrev srKnowledgeSoundnessWith
    (E : SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation))
    (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (SROutcome ambient StmtIn protocol (SRSubmitted outputRelation) StmtOut) :=
    ⊤
  let model := V.srModel world counts (Out := SRSubmitted outputRelation) queryBound
  let interface := V.srExtractionInterface world counts queryBound
    (outputRelation := outputRelation.toFamily)
    (fun _ _ _ _ (wit : outputRelation.Witness _) => some wit) (fun _ _ _ wit => wit)
  knowledgeSoundnessWith inputRelation model interface (srValid outputRelation) E ε

/-- State-restoration knowledge soundness agrees with the existing definition when that definition
reads the submitted witness directly. -/
theorem srKnowledgeSoundnessWith_iff
    (E : SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation))
    (queryBound : ℕ) (ε : ℝ≥0∞) :
    srKnowledgeSoundnessWith outputRelation V world counts inputRelation E queryBound ε ↔
      V.srKnowledgeSoundnessWith world counts (Relation.ofRel inputRelation)
        outputRelation.toFamily SROutcome.verdict (fun _ _ _ _ wit => some wit)
        (fun _ _ _ wit => wit) E queryBound ε := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (SROutcome ambient StmtIn protocol (SRSubmitted outputRelation) StmtOut) :=
    ⊤
  apply knowledgeSoundnessWith_iff
  intro outcome
  simp [SROutcome.outputJudgement, OutputJudgement.valid, srValid]

end Interactive.WitnessContext
