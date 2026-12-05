/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Security
public import ArkLib.Interactive.Legacy.Security
public import ArkLib.ProofSystem.Sumcheck.Knowledge

/-!
# Compatibility with legacy output pairs and Sumcheck

A legacy prover outputs a pair: an output statement it claims and its witness. Knowledge soundness
reads the witness from the second component, so these games are the direct games with an extra
claimed statement that the games ignore.
-/

@[expose] public section

namespace Interactive.WitnessContext.Compat

open PFunctor FreeM Oracle OracleComp OracleSpec MeasureTheory
open scoped ENNReal NNReal

section Pair

variable {P : PFunctor.{1, 0}} {roles : PFunctor.Lens P rolePoly0}
  {protocol : FreeM P PUnit} {StmtOut : Path protocol → Type}
  (outputRelation : IndexedRelation (Path protocol) StmtOut)

/-- A legacy prover outputs a claimed output statement together with its witness. -/
abbrev PairOut (transcript : Transcript roles protocol) :=
  StmtOut transcript.path × Submitted outputRelation transcript

/-- Forget the legacy prover's claimed output statement and keep its witness. -/
def project : Outcome roles protocol (PairOut outputRelation) StmtOut →
    Outcome roles protocol (Submitted outputRelation) StmtOut
  | ⟨transcript, ⟨_, wit⟩, verdict⟩ => ⟨transcript, wit, verdict⟩

/-- The decoder that reads the witness from the second component of the legacy pair. -/
def pairDecoder :
    Extractor.OutputDecoder (roles := roles) (ProverOut := PairOut outputRelation)
      (WitOut := Submitted outputRelation) outputRelation.toFamily :=
  ⟨fun _ out => some out.1, fun outcome _ _ => some outcome.2.1.2, fun _ _ wit => wit⟩

private theorem pairDecoder_valid
    (outcome : Outcome roles protocol (PairOut outputRelation) StmtOut) :
    (pairDecoder outputRelation).judgement.valid outcome ↔
      valid outputRelation (project outputRelation outcome) := by
  obtain ⟨transcript, ⟨claimed, wit⟩, verdict⟩ := outcome
  simp [pairDecoder, project, Extractor.OutputDecoder.judgement, OutputJudgement.ofOutcome,
    OutputJudgement.valid, valid]

end Pair

section Plain

variable {ι StmtIn WitIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {StmtOut : Path protocol → Type} (outputRelation : IndexedRelation (Path protocol) StmtOut)

/-- Knowledge soundness for a given extractor, when the prover outputs the legacy pair. For every
input statement and every prover, the probability that the verifier accepts an output statement,
the witness in the prover's pair satisfies the output relation with it, and the extractor finds no
witness for the input statement is at most `ε`. The extractor reads only the witness. -/
def plainKnowledgeSoundnessWith (inputRelation : StmtIn → WitIn → Prop)
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn)
      (Submitted outputRelation))
    (ε : ℝ≥0∞) : Prop :=
  ∀ stmt (prover : Prover plainRoles (unifSpec + ambient) protocol
      (PairOut (roles := plainRoles) outputRelation)),
    Pr{let ⟨⟨transcript, (_, witOut), verdict⟩, extracted⟩ ←
        oracle.experiment (Plain.extractionExperiment V
          (fun stmt transcript proverOut => E stmt transcript proverOut.2) stmt prover)}[
      (∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut witOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit] ≤ ε

/-- The probability of the knowledge soundness event is the library's measure of its bad event at
`pairDecoder`. -/
private theorem plainKnowledgeEvent_eq (inputRelation : StmtIn → WitIn → Prop)
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn)
      (Submitted outputRelation))
    (stmt : StmtIn)
    (prover : Prover plainRoles (unifSpec + ambient) protocol
      (PairOut (roles := plainRoles) outputRelation)) :
    Pr{let ⟨⟨transcript, (_, witOut), verdict⟩, extracted⟩ ←
        oracle.experiment (Plain.extractionExperiment V
          (fun stmt transcript proverOut => E stmt transcript proverOut.2) stmt prover)}[
      (∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut witOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit] =
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome plainRoles protocol (PairOut outputRelation) StmtOut) := ⊤
      𝒟[oracle.experiment (extractionGame V
          (pairDecoder (roles := plainRoles) outputRelation).reader E stmt prover)]
        {(outcome, extracted) | (pairDecoder outputRelation).judgement.valid outcome ∧
          ∀ wit ∈ extracted, ¬ inputRelation stmt wit} := by
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol (PairOut outputRelation) StmtOut) := ⊤
  rw [prEvent_eq_evalDist _ _ ?measurable, ← Plain.extractionExperiment_eq_extractionGame
    (WitIn := WitIn) V (pairDecoder outputRelation).reader (fun _ out => out.2)
    (fun _ _ _ _ => rfl)]
  case measurable =>
    apply measurableSet_setOfPred.mp
    convert (MeasurableSet.of_discrete
      (s := {outcome : Outcome plainRoles protocol (PairOut outputRelation) StmtOut |
        valid outputRelation (project outputRelation outcome)})).prod
      (MeasurableSet.of_discrete
        (s := {extracted : Option WitIn | ∀ wit ∈ extracted, ¬ inputRelation stmt wit})) using 1
    ext ⟨⟨transcript, ⟨claimed, witOut⟩, verdict⟩, extracted⟩
    simp [valid, project]
  refine congrArg _ ?_
  ext ⟨⟨transcript, ⟨claimed, witOut⟩, verdict⟩, extracted⟩
  simp [pairDecoder_valid, valid, project]

/-- Knowledge soundness with the legacy output pair agrees with the library's definition at
`pairDecoder`. -/
theorem plainKnowledgeSoundnessWith_iff (inputRelation : StmtIn → WitIn → Prop)
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn)
      (Submitted outputRelation))
    (ε : ℝ≥0∞) :
    plainKnowledgeSoundnessWith outputRelation inputRelation V oracle E ε ↔
      let : MeasurableSpace StmtIn := ⊤
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome plainRoles protocol (PairOut outputRelation) StmtOut) := ⊤
      V.classicalKnowledgeSoundnessWith (ProverOut := PairOut (roles := plainRoles) outputRelation)
        (WitOut := Submitted (roles := plainRoles) outputRelation) oracle
        (Relation.ofRel inputRelation) outputRelation.toFamily
        (pairDecoder (roles := plainRoles) outputRelation) E ε := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol (PairOut outputRelation) StmtOut) := ⊤
  dsimp only
  unfold Verifier.classicalKnowledgeSoundnessWith classicalStraightLine Verifier.classicalModel
  rw [AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  refine forall₂_congr fun stmt prover => ?_
  rw [plainKnowledgeEvent_eq]
  refine ⟨fun h => ⟨?_, le_rfl, h⟩, fun h => h.2.2⟩
  have hm := classicalStraightLine_marginal (fun _ : StmtIn => WitIn) V oracle
    (pairDecoder outputRelation).reader E stmt prover
  convert hm using 1

end Plain

section Oracle

variable {ι StmtIn WitIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}
  (outputRelation : IndexedRelation (Path protocol) (OracleVerifier.Output StmtOut outputOracles))

local notation "OutputClaim" => OracleVerifier.Output StmtOut outputOracles

/-- Oracle knowledge soundness for a given extractor, when the prover outputs the legacy pair: as
`plainKnowledgeSoundnessWith`, where the input relation also reads the input oracles and the
verifier's accepted output includes its output oracles. -/
def oracleKnowledgeSoundnessWith (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (E : Extractor.OracleStraightLine ambient protocol
      (fun _ : StmtIn × inputOracles.Data => WitIn) (Submitted outputRelation))
    (ε : ℝ≥0∞) : Prop :=
  ∀ stmt (prover : Prover oracleRoles (unifSpec + ambient) protocol
      (PairOut (roles := oracleRoles) outputRelation)),
    Pr{let ⟨⟨transcript, (_, witOut), verdict⟩, extracted⟩ ←
        oracle.experiment (OracleReduction.extractionExperiment V
          (fun stmt transcript proverOut => E stmt transcript proverOut.2) stmt prover)}[
      (∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut witOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit] ≤ ε

/-- The probability of the oracle knowledge soundness event is the library's measure of its bad
event at `pairDecoder`. -/
private theorem oracleKnowledgeEvent_eq
    (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (E : Extractor.OracleStraightLine ambient protocol
      (fun _ : StmtIn × inputOracles.Data => WitIn) (Submitted outputRelation))
    (stmt : StmtIn × inputOracles.Data)
    (prover : Prover oracleRoles (unifSpec + ambient) protocol
      (PairOut (roles := oracleRoles) outputRelation)) :
    Pr{let ⟨⟨transcript, (_, witOut), verdict⟩, extracted⟩ ←
        oracle.experiment (OracleReduction.extractionExperiment V
          (fun stmt transcript proverOut => E stmt transcript proverOut.2) stmt prover)}[
      (∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut witOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit] =
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome oracleRoles protocol (PairOut outputRelation) OutputClaim) :=
        ⊤
      𝒟[oracle.experiment (V.extractionGame (pairDecoder (roles := oracleRoles)
          outputRelation).reader E stmt prover)]
        {(outcome, extracted) | (pairDecoder outputRelation).judgement.valid outcome ∧
          ∀ wit ∈ extracted, ¬ inputRelation stmt wit} := by
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol (PairOut outputRelation) OutputClaim) := ⊤
  rw [prEvent_eq_evalDist _ _ ?measurable, ← OracleReduction.extractionExperiment_eq_extractionGame
    (WitIn := WitIn) V (pairDecoder outputRelation).reader (fun _ out => out.2)
    (fun _ _ _ _ => rfl)]
  case measurable =>
    apply measurableSet_setOfPred.mp
    convert (MeasurableSet.of_discrete
      (s := {outcome : Outcome oracleRoles protocol (PairOut outputRelation) OutputClaim |
        valid outputRelation (project outputRelation outcome)})).prod
      (MeasurableSet.of_discrete
        (s := {extracted : Option WitIn | ∀ wit ∈ extracted, ¬ inputRelation stmt wit})) using 1
    ext ⟨⟨transcript, ⟨claimed, witOut⟩, verdict⟩, extracted⟩
    simp [valid, project]
  refine congrArg _ ?_
  ext ⟨⟨transcript, ⟨claimed, witOut⟩, verdict⟩, extracted⟩
  simp [pairDecoder_valid, valid, project]

/-- Oracle knowledge soundness with the legacy output pair agrees with the library's definition at
`pairDecoder`. -/
theorem oracleKnowledgeSoundnessWith_iff
    (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (E : Extractor.OracleStraightLine ambient protocol
      (fun _ : StmtIn × inputOracles.Data => WitIn) (Submitted outputRelation))
    (ε : ℝ≥0∞) :
    oracleKnowledgeSoundnessWith outputRelation inputRelation V oracle E ε ↔
      let : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome oracleRoles protocol (PairOut outputRelation) OutputClaim) :=
        ⊤
      V.classicalKnowledgeSoundnessWith (ProverOut := PairOut (roles := oracleRoles) outputRelation)
        (WitOut := Submitted (roles := oracleRoles) outputRelation) oracle
        (Relation.ofRel inputRelation) outputRelation.toFamily
        (pairDecoder (roles := oracleRoles) outputRelation) E ε := by
  let : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol (PairOut outputRelation) OutputClaim) := ⊤
  dsimp only
  unfold OracleVerifier.classicalKnowledgeSoundnessWith OracleVerifier.classicalStraightLine
    OracleVerifier.classicalModel
  rw [AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  refine forall₂_congr fun stmt prover => ?_
  rw [oracleKnowledgeEvent_eq]
  refine ⟨fun h => ⟨?_, le_rfl, h⟩, fun h => h.2.2⟩
  have hm := OracleVerifier.classicalStraightLine_marginal
    (fun _ : StmtIn × inputOracles.Data => WitIn) V oracle (pairDecoder outputRelation).reader E
    stmt prover
  convert hm using 1

end Oracle

open Legacy

section Legacy

variable {ι StmtIn WitIn StmtOut WitOut : Type} {oSpec : OracleSpec ι} {rounds : ℕ}
  {pSpec : ProtocolSpec rounds} [∀ i, SampleableType (pSpec.Challenge i)]

/-- A legacy relation, a set of statement and witness pairs, as an indexed relation whose witness
type is the same at every index. -/
abbrev ofSet {Index Stmt Witness : Type} (relation : Set (Stmt × Witness)) :
    IndexedRelation Index (fun _ => Stmt) :=
  ⟨fun _ => Witness, fun _ stmt wit => (stmt, wit) ∈ relation⟩

/-- Knowledge soundness with the legacy output pair agrees with legacy knowledge soundness, with
the legacy coin and log routing. -/
theorem legacy_knowledgeSoundnessWith_iff (world : StatefulOracle unifSpec oSpec)
    (V : _root_.Verifier oSpec StmtIn StmtOut pSpec) (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × WitOut))
    (E : _root_.Extractor.StraightlineWithCoins oSpec StmtIn WitIn WitOut pSpec) (ε : ℝ≥0) :
    plainKnowledgeSoundnessWith (ofSet outputRelation) (legacyRel inputRelation).rel
      (embedVerifier V)
      (world.prod (.ofStateless (plainChallengeImpl
        (ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))) (liftExtractor E) ε ↔
    (V.liftOracles (targetSpec := unifSpec + oSpec)).knowledgeSoundnessWith
      world.init world.withImports.impl inputRelation outputRelation (combinedExtractor E) ε :=
  (plainKnowledgeSoundnessWith_iff ..).trans
    (Legacy.knowledgeSoundnessWith_iff world V inputRelation outputRelation E ε)

variable {InputOracleIndex OutputOracleIndex : Type} {InputOracle : InputOracleIndex → Type}
  {OutputOracle : OutputOracleIndex → Type}
  [∀ i, OracleInterface (pSpec.Message i)] [∀ i, OracleInterface (InputOracle i)]
  [∀ i, OracleInterface (OutputOracle i)] [∀ t, Inhabited (oSpec.Range t)]

/-- Oracle knowledge soundness with the legacy output pair agrees with legacy oracle knowledge
soundness. -/
theorem legacy_oracleKnowledgeSoundnessWith_iff (world : StatefulOracle unifSpec oSpec)
    (V : _root_.OracleVerifier oSpec StmtIn InputOracle StmtOut OutputOracle pSpec)
    (inputRelation : Set ((StmtIn × ∀ i, InputOracle i) × WitIn))
    (outputRelation : Set ((StmtOut × ∀ i, OutputOracle i) × WitOut))
    (E : _root_.Extractor.StraightlineWithCoins oSpec (StmtIn × ∀ i, InputOracle i) WitIn WitOut
      pSpec)
    (ε : ℝ≥0) :
    oracleKnowledgeSoundnessWith (ofSet outputRelation) (legacyRel inputRelation).rel
      (embedOracleVerifier V)
      (world.prod (.ofStateless (oracleChallengeImpl ProtocolSpec.challengeQueryImpl)))
      (liftOracleExtractor E) ε ↔
    (V.toVerifier.liftOracles (targetSpec := unifSpec + oSpec)).knowledgeSoundnessWith
      world.init world.withImports.impl inputRelation outputRelation (combinedExtractor E) ε :=
  (oracleKnowledgeSoundnessWith_iff ..).trans
    (Legacy.oracleKnowledgeSoundnessWith_iff world V inputRelation outputRelation E ε)

end Legacy

namespace Sumcheck

open _root_.Sumcheck
open scoped BigOperators

variable (R : Type) [CommSemiring R] [DecidableEq R] [SampleableType R] (deg n : ℕ)
  {d : ℕ} (D : Fin d ↪ R) {ι : Type} (ambient : OracleSpec ι)
  (world : StatefulOracle unifSpec ambient)

/-- Sumcheck is knowledge sound with the legacy error `∑ deg / |R|` over its challenges, with the
unit witness read from the prover's output pair. -/
theorem verifier_knowledgeSoundness [Fintype R] [IsDomain R] :
    ∃ E, oracleKnowledgeSoundnessWith (ofSet (Spec.relationRound R n deg D (Fin.last n)))
      (legacyRel (Spec.relationRound R n deg D 0)).rel (verifier R deg n D ambient)
      (world.prod (.ofStateless (challengeQueryImpl oracleRoles (protocol R deg n)))) E
      ((∑ _ : (Spec.pSpec R deg n).ChallengeIdx, (deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨E, h⟩ := _root_.Sumcheck.verifier_knowledgeSoundness R deg n D ambient world
  exact ⟨E, (oracleKnowledgeSoundnessWith_iff ..).mpr h⟩

end Sumcheck
end Interactive.WitnessContext.Compat
