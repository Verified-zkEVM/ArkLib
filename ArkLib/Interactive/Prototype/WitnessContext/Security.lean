/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Basic
public import ArkLib.Interactive.Security.Completeness
public import ArkLib.Interactive.Security.KnowledgeSoundness
public import ArkLib.Interactive.Security.Soundness

/-!
# Security with direct output witnesses

Completeness and straight-line knowledge soundness for reductions whose prover outputs its witness
directly. Each definition states its bound with VCVio's notation `Pr{let x ← game}[event]` and
writes the event out.

Knowledge soundness runs an explicit extraction experiment. The prover runs against the verifier,
and the experiment logs the world queries of both parties. If the verifier accepts, the extractor
receives the input statement, the transcript, the prover's output and both logs, and returns an
input witness or fails.

Each `_iff` lemma shows that a definition agrees with the existing library definition. The library
reads the prover's output through a decoder, and it states knowledge soundness with an adversary
model and an extraction interface.
-/

@[expose] public section

namespace Interactive.WitnessContext

open Interaction Oracle OracleSpec OracleComp MeasureTheory PFunctor FreeM
open scoped ENNReal

variable {StmtIn WitIn : Type} (inputRelation : StmtIn → WitIn → Prop)
  {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}

namespace Plain

variable {protocol : Protocol} {StmtOut : Path protocol → Type}
local notation "World" => StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)

/-- Completeness: for every related input, with probability at least `1 - ε` the verifier accepts
the output statement that the honest prover expects, and the honest prover's witness satisfies the
output relation with it. -/
def completeness (outputRelation : IndexedRelation (Path protocol) StmtOut)
    (reduction : Reduction ambient protocol StmtIn (fun _ => WitIn) StmtOut
      (HonestOut outputRelation))
    (oracle : World) (ε : ℝ≥0∞) : Prop :=
  ∀ stmt wit, inputRelation stmt wit →
    1 - ε ≤ Pr{let ⟨transcript, (expected, witOut), verdict⟩ ←
        oracle.experiment (reduction.runOutcome stmt wit)}[
      ∃ stmtOut, verdict = some stmtOut ∧ expected = some stmtOut ∧
        outputRelation.rel transcript.path stmtOut witOut]

/-- Completeness agrees with the existing completeness game when that game reads the honest
prover's expected statement and witness. -/
theorem completeness_iff (outputRelation : IndexedRelation (Path protocol) StmtOut)
    (reduction : Reduction ambient protocol StmtIn (fun _ => WitIn) StmtOut
      (HonestOut outputRelation))
    (oracle : World) (ε : ℝ≥0∞) :
    completeness inputRelation outputRelation reduction oracle ε ↔
      reduction.completeness oracle (Relation.ofRel inputRelation) outputRelation.toFamily
        (fun _ out => out.1) (fun outcome _ _ => some outcome.2.1.2) (fun _ wit => wit) ε := by
  let : MeasurableSpace (Outcome plainRoles protocol (HonestOut outputRelation) StmtOut) := ⊤
  have : DiscreteMeasurableSpace (Outcome plainRoles protocol (HonestOut outputRelation)
    StmtOut) := ⟨fun _ => trivial⟩
  simp only [completeness, Reduction.completeness, Interactive.completeness]
  refine forall₂_congr fun stmt wit => imp_congr_right fun _ => ?_
  rw [prEvent_eq_evalDist_of_discrete]
  refine iff_of_eq (congrArg₂ (· ≤ ·) (by simp) (congrArg _ ?_))
  ext ⟨transcript, ⟨expected, witOut⟩, verdict⟩
  simp [OutputJudgement.honest, OutputJudgement.ofOutcome, and_left_comm]

/-- The straight-line extraction experiment at the input statement `stmt`. The prover runs
against the verifier, and the experiment logs the world queries of both parties. If the verifier
accepts, the extractor receives the input statement, the transcript, the prover's output and both
logs. The experiment returns the outcome of the run and the extracted witness, if any. -/
def extractionExperiment {ProverOut : Transcript plainRoles protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn) ProverOut)
    (stmt : StmtIn) (prover : Prover plainRoles (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := do
  let ⟨⟨transcript, proverOut, verdict⟩, proverLog, verifierLog⟩ ←
    (V.liftWorld embedding).runWithLog stmt prover
  let extracted ← match verdict with
    | none => pure none
    | some _ => liftComp (E stmt transcript proverOut proverLog verifierLog).run _
  return (⟨transcript, proverOut, verdict⟩, extracted)

/-- The extraction experiment is the library's extraction game whose output reader converts the
prover's output to the extractor's input. -/
theorem extractionExperiment_eq_extractionGame {ProverOut WitOut : Transcript plainRoles protocol →
      Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (readOut : Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := StmtOut))
    (convert : ∀ transcript, ProverOut transcript → WitOut transcript)
    (hread : ∀ transcript proverOut stmtOut h,
      readOut ⟨transcript, proverOut, some stmtOut⟩ stmtOut h = some (convert transcript proverOut))
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn) WitOut)
    (stmt : StmtIn) (prover : Prover plainRoles (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient) :
    extractionExperiment V (fun stmt transcript proverOut => E stmt transcript
        (convert transcript proverOut)) stmt prover embedding =
      extractionGame V readOut E stmt prover embedding := by
  simp only [extractionExperiment, extractionGame]
  refine bind_congr fun ⟨⟨transcript, proverOut, verdict⟩, proverLog, verifierLog⟩ => ?_
  cases verdict with
  | none => simp
  | some stmtOut => simp [hread]

/-- The extractor runs after the outcome of the run is fixed. Hence the outcome of the extraction
experiment has the distribution of the run alone. -/
theorem extractionExperiment_marginal {ProverOut : Transcript plainRoles protocol → Type}
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn) ProverOut)
    (stmt : StmtIn) (prover : Prover plainRoles (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient) (oracle : World) :
    Prod.fst <$> oracle.experiment (extractionExperiment V E stmt prover embedding) =ᵈ
      oracle.experiment ((V.liftWorld embedding).runWithCoins stmt prover) := by
  let extract (r : Outcome plainRoles protocol ProverOut StmtOut × QueryLog ambient ×
      QueryLog ambient) :
      OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)) (Option WitIn) :=
    match r.1.2.2 with
    | none => pure none
    | some _ => liftComp (E stmt r.1.1 r.1.2.1 r.2.1 r.2.2).run _
  have hgame : Prod.fst <$> extractionExperiment V E stmt prover embedding =
      (V.liftWorld embedding).runWithLog stmt prover >>= fun r => (fun _ => r.1) <$> extract r := by
    simp only [extractionExperiment, extract, _root_.map_bind]
    refine bind_congr fun ⟨⟨transcript, proverOut, verdict⟩, proverLog, verifierLog⟩ => ?_
    cases verdict <;> simp
  rw [← StatefulOracle.experiment_map, hgame, ← Verifier.runWithLog_fst]
  simp only [StatefulOracle.experiment, StatefulOracle.runGame]
  exact EvalDistEq.bind_right (m := ProbComp) _ fun initial =>
    run'_bind_map_const oracle.withImports.impl _ extract _ initial

/-- Straight-line knowledge soundness for a given extractor. For every input statement and every
prover that outputs a witness, the probability that the verifier accepts an output statement, the
prover's witness satisfies the output relation with it, and the extractor finds no witness for
the input statement is at most `ε`. -/
def classicalKnowledgeSoundnessWith (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : World) (outputRelation : IndexedRelation (Path protocol) StmtOut)
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn)
      (Submitted outputRelation))
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact SubSpec.identity _ | infer_instance) : Prop :=
  ∀ stmt (prover : Prover plainRoles (unifSpec + ambient) protocol (Submitted outputRelation)),
    Pr{let ⟨⟨transcript, witOut, verdict⟩, extracted⟩ ←
        oracle.experiment (extractionExperiment V E stmt prover embedding)}[
      (∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut witOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit] ≤ ε

/-- Straight-line knowledge soundness: one extractor works for every input and every prover. -/
def classicalKnowledgeSoundness (V : Verifier ambient protocol StmtIn StmtOut) (oracle : World)
    (outputRelation : IndexedRelation (Path protocol) StmtOut) (ε : ℝ≥0∞) : Prop :=
  ∃ E, classicalKnowledgeSoundnessWith inputRelation V oracle outputRelation E ε

/-- The probability of the knowledge soundness event is the library's measure of its bad event:
the decoded output is valid and the extractor finds no input witness. -/
private theorem knowledgeEvent_eq (inputRelation : StmtIn → WitIn → Prop)
    (V : Verifier verifierSpec protocol StmtIn StmtOut) (oracle : World)
    (outputRelation : IndexedRelation (Path protocol) StmtOut)
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn)
      (Submitted outputRelation))
    (stmt : StmtIn)
    (prover : Prover plainRoles (unifSpec + ambient) protocol (Submitted outputRelation))
    (embedding : verifierSpec ⊂ₒ ambient) :
    Pr{let ⟨⟨transcript, witOut, verdict⟩, extracted⟩ ←
        oracle.experiment (extractionExperiment V E stmt prover embedding)}[
      (∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut witOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit] =
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome plainRoles protocol (Submitted outputRelation) StmtOut) := ⊤
      𝒟[oracle.experiment
          (extractionGame V (directDecoder outputRelation).reader E stmt prover embedding)]
        {(outcome, extracted) | (directDecoder outputRelation).judgement.valid outcome ∧
          ∀ wit ∈ extracted, ¬ inputRelation stmt wit} := by
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol (Submitted outputRelation) StmtOut) := ⊤
  rw [prEvent_eq_evalDist _ _ ?measurable, ← extractionExperiment_eq_extractionGame (WitIn := WitIn)
    V (directDecoder outputRelation).reader (fun _ wit => wit) (fun _ _ _ _ => rfl)]
  case measurable =>
    apply measurableSet_setOfPred.mp
    convert (MeasurableSet.of_discrete
      (s := {outcome : Outcome plainRoles protocol (Submitted outputRelation) StmtOut |
        valid outputRelation outcome})).prod
      (MeasurableSet.of_discrete
        (s := {extracted : Option WitIn | ∀ wit ∈ extracted, ¬ inputRelation stmt wit})) using 1
    ext ⟨⟨transcript, witOut, verdict⟩, extracted⟩
    simp [valid]
  refine congrArg _ ?_
  ext ⟨⟨transcript, witOut, verdict⟩, extracted⟩
  simp [valid]

/-- Knowledge soundness agrees with the existing decoder-based definition at `directDecoder`. The
library definition also requires the extraction experiment to leave the run's distribution
unchanged, which holds for every straight-line extractor. -/
theorem classicalKnowledgeSoundnessWith_iff (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : World) (outputRelation : IndexedRelation (Path protocol) StmtOut)
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn)
      (Submitted outputRelation))
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    classicalKnowledgeSoundnessWith inputRelation V oracle outputRelation E ε embedding ↔
      let : MeasurableSpace StmtIn := ⊤
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome plainRoles protocol (Submitted outputRelation) StmtOut) := ⊤
      V.classicalKnowledgeSoundnessWith oracle (Relation.ofRel inputRelation)
        outputRelation.toFamily (directDecoder outputRelation) E ε embedding lawful injective := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol (Submitted outputRelation) StmtOut) := ⊤
  dsimp only
  unfold Verifier.classicalKnowledgeSoundnessWith classicalStraightLine Verifier.classicalModel
  rw [AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  refine forall₂_congr fun stmt prover => ?_
  rw [knowledgeEvent_eq]
  exact ⟨fun h => ⟨classicalStraightLine_marginal (fun _ : StmtIn => WitIn) V oracle
      (directDecoder outputRelation).reader E stmt prover embedding, le_rfl, h⟩, fun h => h.2.2⟩

end Plain

namespace OracleReduction

variable {protocol : OracleProtocol} {StmtOut : Path protocol → Type}
  {inputOracles : OracleBundle} {outputOracles : Path protocol → OracleBundle}
/-- The verifier's output: a statement together with its output oracles. -/
local notation "OutputClaim" => OracleVerifier.Output StmtOut outputOracles
local notation "World" => StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol)

/-- Oracle completeness: as `Plain.completeness`, where the input relation also reads the input
oracles and the output statements include their output oracles. -/
def completeness (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (outputRelation : IndexedRelation (Path protocol) OutputClaim)
    (reduction : Interactive.OracleReduction ambient protocol StmtIn inputOracles
      (fun _ => WitIn) StmtOut outputOracles (HonestOut outputRelation))
    (oracle : World) (ε : ℝ≥0∞) : Prop :=
  ∀ stmt wit, inputRelation stmt wit →
    1 - ε ≤ Pr{let ⟨transcript, (expected, witOut), verdict⟩ ←
        oracle.experiment (reduction.runOutcome stmt.1 stmt.2 wit)}[
      ∃ stmtOut, verdict = some stmtOut ∧ expected = some stmtOut ∧
        outputRelation.rel transcript.path stmtOut witOut]

/-- Oracle completeness agrees with the existing oracle completeness game when that game reads the
honest prover's expected statement and witness. -/
theorem completeness_iff (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (outputRelation : IndexedRelation (Path protocol) OutputClaim)
    (reduction : Interactive.OracleReduction ambient protocol StmtIn inputOracles
      (fun _ => WitIn) StmtOut outputOracles (HonestOut outputRelation))
    (oracle : World) (ε : ℝ≥0∞) :
    completeness inputRelation outputRelation reduction oracle ε ↔
      reduction.completeness oracle (Relation.ofRel inputRelation) outputRelation.toFamily
        (fun _ out => out.1) (fun outcome _ _ => some outcome.2.1.2) (fun _ wit => wit) ε := by
  let : MeasurableSpace (Outcome oracleRoles protocol (HonestOut outputRelation) OutputClaim) := ⊤
  have : DiscreteMeasurableSpace (Outcome oracleRoles protocol (HonestOut outputRelation)
    OutputClaim) := ⟨fun _ => trivial⟩
  simp only [completeness, Interactive.OracleReduction.completeness, Interactive.completeness]
  refine forall₂_congr fun stmt wit => imp_congr_right fun _ => ?_
  rw [prEvent_eq_evalDist_of_discrete]
  refine iff_of_eq (congrArg₂ (· ≤ ·) (by simp) (congrArg _ ?_))
  ext ⟨transcript, ⟨expected, witOut⟩, verdict⟩
  simp [OutputJudgement.honest, OutputJudgement.ofOutcome, and_left_comm]

/-- The straight-line extraction experiment for an oracle verifier at the input `stmt`, a
statement together with its input oracle data. As `Plain.extractionExperiment`, where the logs
record only world queries: the extractor already sees the oracle messages and the input oracle
data. -/
def extractionExperiment {ProverOut : Transcript oracleRoles protocol → Type}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (E : Extractor.OracleStraightLine ambient protocol
      (fun _ : StmtIn × inputOracles.Data => WitIn) ProverOut)
    (stmt : StmtIn × inputOracles.Data)
    (prover : Prover oracleRoles (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec oracleRoles protocol))
      (Outcome oracleRoles protocol ProverOut OutputClaim × Option WitIn) := do
  let ⟨⟨transcript, proverOut, verdict⟩, proverLog, verifierLog⟩ ←
    (V.liftWorld embedding).runWithAmbientLog stmt.1 stmt.2 prover
  let extracted ← match verdict with
    | none => pure none
    | some _ => liftComp (E stmt transcript proverOut proverLog verifierLog).run _
  return (⟨transcript, proverOut, verdict⟩, extracted)

/-- The oracle extraction experiment is the library's oracle extraction game whose output reader
converts the prover's output to the extractor's input. -/
theorem extractionExperiment_eq_extractionGame {ProverOut WitOut : Transcript oracleRoles protocol →
      Type}
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (readOut : Extractor.OutputReader (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := OutputClaim))
    (convert : ∀ transcript, ProverOut transcript → WitOut transcript)
    (hread : ∀ transcript proverOut stmtOut h,
      readOut ⟨transcript, proverOut, some stmtOut⟩ stmtOut h = some (convert transcript proverOut))
    (E : Extractor.OracleStraightLine ambient protocol
      (fun _ : StmtIn × inputOracles.Data => WitIn) WitOut)
    (stmt : StmtIn × inputOracles.Data)
    (prover : Prover oracleRoles (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient) :
    extractionExperiment V (fun stmt transcript proverOut => E stmt transcript
        (convert transcript proverOut)) stmt prover embedding =
      V.extractionGame readOut E stmt prover embedding := by
  simp only [extractionExperiment, OracleVerifier.extractionGame]
  refine bind_congr fun ⟨⟨transcript, proverOut, verdict⟩, proverLog, verifierLog⟩ => ?_
  cases verdict with
  | none => simp
  | some stmtOut => simp [hread]

/-- Oracle knowledge soundness for a given extractor: as `Plain.classicalKnowledgeSoundnessWith`,
where the input relation also reads the input oracles and the verifier's accepted output includes
its output oracles. -/
def classicalKnowledgeSoundnessWith (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : World) (outputRelation : IndexedRelation (Path protocol) OutputClaim)
    (E : Extractor.OracleStraightLine ambient protocol
      (fun _ : StmtIn × inputOracles.Data => WitIn) (Submitted outputRelation))
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact SubSpec.identity _ | infer_instance) : Prop :=
  ∀ stmt (prover : Prover oracleRoles (unifSpec + ambient) protocol (Submitted outputRelation)),
    Pr{let ⟨⟨transcript, witOut, verdict⟩, extracted⟩ ←
        oracle.experiment (extractionExperiment V E stmt prover embedding)}[
      (∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut witOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit] ≤ ε

/-- Oracle knowledge soundness: one extractor works for every input and every prover. -/
def classicalKnowledgeSoundness (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : World) (outputRelation : IndexedRelation (Path protocol) OutputClaim)
    (ε : ℝ≥0∞) : Prop :=
  ∃ E, classicalKnowledgeSoundnessWith inputRelation V oracle outputRelation E ε

/-- The probability of the knowledge soundness event is the library's measure of its bad event:
the decoded output is valid and the extractor finds no input witness. -/
private theorem knowledgeEvent_eq (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : World)
    (outputRelation : IndexedRelation (Path protocol) OutputClaim)
    (E : Extractor.OracleStraightLine ambient protocol
      (fun _ : StmtIn × inputOracles.Data => WitIn) (Submitted outputRelation))
    (stmt : StmtIn × inputOracles.Data)
    (prover : Prover oracleRoles (unifSpec + ambient) protocol (Submitted outputRelation))
    (embedding : verifierSpec ⊂ₒ ambient) :
    Pr{let ⟨⟨transcript, witOut, verdict⟩, extracted⟩ ←
        oracle.experiment (extractionExperiment V E stmt prover embedding)}[
      (∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut witOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit] =
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome oracleRoles protocol (Submitted outputRelation)
        OutputClaim) := ⊤
      𝒟[oracle.experiment
          (V.extractionGame (directDecoder outputRelation).reader E stmt prover embedding)]
        {(outcome, extracted) | (directDecoder outputRelation).judgement.valid outcome ∧
          ∀ wit ∈ extracted, ¬ inputRelation stmt wit} := by
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol (Submitted outputRelation) OutputClaim) := ⊤
  rw [prEvent_eq_evalDist _ _ ?measurable, ← extractionExperiment_eq_extractionGame (WitIn := WitIn)
    V (directDecoder outputRelation).reader (fun _ wit => wit) (fun _ _ _ _ => rfl)]
  case measurable =>
    apply measurableSet_setOfPred.mp
    convert (MeasurableSet.of_discrete
      (s := {outcome : Outcome oracleRoles protocol (Submitted outputRelation) OutputClaim |
        valid outputRelation outcome})).prod
      (MeasurableSet.of_discrete
        (s := {extracted : Option WitIn | ∀ wit ∈ extracted, ¬ inputRelation stmt wit})) using 1
    ext ⟨⟨transcript, witOut, verdict⟩, extracted⟩
    simp [valid]
  refine congrArg _ ?_
  ext ⟨⟨transcript, witOut, verdict⟩, extracted⟩
  simp [valid]

/-- Oracle knowledge soundness agrees with the existing decoder-based definition at
`directDecoder`. -/
theorem classicalKnowledgeSoundnessWith_iff
    (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (V : OracleVerifier verifierSpec protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : World) (outputRelation : IndexedRelation (Path protocol) OutputClaim)
    (E : Extractor.OracleStraightLine ambient protocol
      (fun _ : StmtIn × inputOracles.Data => WitIn) (Submitted outputRelation))
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    classicalKnowledgeSoundnessWith inputRelation V oracle outputRelation E ε embedding ↔
      let : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome oracleRoles protocol (Submitted outputRelation)
        OutputClaim) := ⊤
      V.classicalKnowledgeSoundnessWith oracle (Relation.ofRel inputRelation)
        outputRelation.toFamily (directDecoder outputRelation) E ε embedding lawful injective := by
  let : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol (Submitted outputRelation) OutputClaim) := ⊤
  dsimp only
  unfold OracleVerifier.classicalKnowledgeSoundnessWith OracleVerifier.classicalStraightLine
    OracleVerifier.classicalModel
  rw [AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  refine forall₂_congr fun stmt prover => ?_
  rw [knowledgeEvent_eq]
  exact ⟨fun h => ⟨OracleVerifier.classicalStraightLine_marginal
      (fun _ : StmtIn × inputOracles.Data => WitIn) V oracle (directDecoder outputRelation).reader E
      stmt prover embedding, le_rfl, h⟩, fun h => h.2.2⟩

end OracleReduction
end Interactive.WitnessContext
