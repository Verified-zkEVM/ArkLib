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

/-- Knowledge soundness for a given extractor, when the prover outputs the legacy pair. -/
abbrev plainKnowledgeSoundnessWith (inputRelation : StmtIn → WitIn → Prop)
    (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn)
      (Submitted outputRelation))
    (ε : ℝ≥0∞) : Prop :=
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol (PairOut outputRelation) StmtOut) := ⊤
  V.classicalKnowledgeSoundnessWith (ProverOut := PairOut (roles := plainRoles) outputRelation)
    (WitOut := Submitted (roles := plainRoles) outputRelation) oracle
    (Relation.ofRel inputRelation) outputRelation.toFamily
    (pairDecoder (roles := plainRoles) outputRelation) E ε

end Plain

section Oracle

variable {ι StmtIn WitIn : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {StmtOut : Path protocol → Type} {inputOracles : OracleBundle}
  {outputOracles : Path protocol → OracleBundle}
  (outputRelation : IndexedRelation (Path protocol) (OracleVerifier.Output StmtOut outputOracles))

/-- Oracle knowledge soundness for a given extractor, when the prover outputs the legacy pair. -/
abbrev oracleKnowledgeSoundnessWith (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (E : Extractor.OracleStraightLine ambient protocol
      (fun _ : StmtIn × inputOracles.Data => WitIn) (Submitted outputRelation))
    (ε : ℝ≥0∞) : Prop :=
  let : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol (PairOut outputRelation)
    (OracleVerifier.Output StmtOut outputOracles)) := ⊤
  V.classicalKnowledgeSoundnessWith (ProverOut := PairOut (roles := oracleRoles) outputRelation)
    (WitOut := Submitted (roles := oracleRoles) outputRelation) oracle
    (Relation.ofRel inputRelation) outputRelation.toFamily
    (pairDecoder (roles := oracleRoles) outputRelation) E ε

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
  Legacy.knowledgeSoundnessWith_iff world V inputRelation outputRelation E ε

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
  Legacy.oracleKnowledgeSoundnessWith_iff world V inputRelation outputRelation E ε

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
  exact ⟨E, h⟩

end Sumcheck
end Interactive.WitnessContext.Compat
