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
directly. Neither definition takes a decoder: the games check the prover's witness against the
verifier's accepted output statement. Each `_iff` lemma shows that the definition agrees with the
existing decoder-based definition at `directDecoder`.
-/

@[expose] public section

namespace Interactive.WitnessContext

open Interaction Oracle OracleSpec OracleComp MeasureTheory PFunctor FreeM
open scoped ENNReal

universe u
variable {StmtIn WitIn RunOutcome : Type} (inputRelation : StmtIn → WitIn → Prop)

/-- Straight-line knowledge soundness in a given adversary model. For every adversary, the
extraction experiment leaves the distribution of the run unchanged, the extractor stays within
`budget`, and the probability that the output is valid while no extracted witness satisfies the
input relation is at most `ε`. -/
def knowledgeSoundnessWith [MeasurableSpace StmtIn] [MeasurableSpace RunOutcome]
    [MeasurableSpace WitIn]
    (model : AdversaryModel.{u} StmtIn RunOutcome)
    (interface : ExtractionInterface model (fun _ => WitIn))
    (validOutput : RunOutcome → Prop) (E : interface.Ext) (ε : ℝ≥0∞) (budget : ℝ≥0∞ := 0) :
    Prop :=
  ∀ adv,
    (interface.experiment E adv).map ExtractionInterface.observation = model.outcome adv ∧
    interface.cost E adv ≤ budget ∧
    interface.experiment E adv
      {⟨stmt, outcome, extracted⟩ |
        validOutput outcome ∧ ∀ wit ∈ extracted, ¬ inputRelation stmt wit} ≤ ε

/-- Knowledge soundness with a validity predicate agrees with the existing definition for any
output judgement whose validity is the same predicate. -/
theorem knowledgeSoundnessWith_iff [MeasurableSpace StmtIn] [DiscreteMeasurableSpace StmtIn]
    [MeasurableSpace RunOutcome] [DiscreteMeasurableSpace RunOutcome] [MeasurableSpace WitIn]
    [DiscreteMeasurableSpace WitIn] {Index : Type} {StmtOut : Index → Type}
    (model : AdversaryModel.{u} StmtIn RunOutcome)
    (interface : ExtractionInterface model (fun _ => WitIn))
    (outputRelation : IndexedRelation Index StmtOut)
    (judgement : OutputJudgement RunOutcome outputRelation.toFamily)
    (validOutput : RunOutcome → Prop)
    (hvalid : ∀ outcome, judgement.valid outcome ↔ validOutput outcome) (E : interface.Ext)
    (ε budget : ℝ≥0∞) :
    knowledgeSoundnessWith inputRelation model interface validOutput E ε budget ↔
      model.knowledgeSoundnessWith (Relation.ofRel inputRelation) outputRelation.toFamily
        (fun _ => judgement) interface E ε budget := by
  simp only [knowledgeSoundnessWith, AdversaryModel.knowledgeSoundnessWith, hvalid]

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}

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
  let : MeasurableSpace (Outcome plainRoles protocol (HonestOut outputRelation) StmtOut) := ⊤
  ∀ stmt wit, inputRelation stmt wit →
    1 - ε ≤ 𝒟[oracle.experiment (reduction.runOutcome stmt wit)]
      {outcome | honest outputRelation outcome}

/-- Completeness agrees with the existing completeness game when that game reads the honest
prover's expected statement and witness. -/
theorem completeness_iff (outputRelation : IndexedRelation (Path protocol) StmtOut)
    (reduction : Reduction ambient protocol StmtIn (fun _ => WitIn) StmtOut
      (HonestOut outputRelation))
    (oracle : World) (ε : ℝ≥0∞) :
    completeness inputRelation outputRelation reduction oracle ε ↔
      reduction.completeness oracle (Relation.ofRel inputRelation) outputRelation.toFamily
        (fun _ out => out.1) (fun outcome _ _ => some outcome.2.1.2) (fun _ wit => wit) ε := by
  simp only [completeness, Reduction.completeness, Interactive.completeness]
  let : MeasurableSpace (Outcome plainRoles protocol (HonestOut outputRelation) StmtOut) := ⊤
  change (∀ stmt wit, inputRelation stmt wit → 1 - ε ≤ _) ↔
    ∀ stmt wit, inputRelation stmt wit →
      1 - ε ≤ 𝒟[oracle.experiment (reduction.runOutcome stmt wit)]
        {outcome | (honestJudgement outputRelation).honest outcome}
  simp

/-- Straight-line knowledge soundness for a given extractor. The prover outputs its witness, and
the game checks that witness against the verifier's accepted output statement. -/
abbrev classicalKnowledgeSoundnessWith (V : Verifier verifierSpec protocol StmtIn StmtOut)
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
    Prop :=
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol (Submitted outputRelation) StmtOut) := ⊤
  let model := V.classicalModel (ProverOut := Submitted outputRelation) oracle embedding lawful
    injective
  let interface := classicalStraightLine (fun _ : StmtIn => WitIn) V oracle
    (directDecoder outputRelation) embedding lawful injective
  knowledgeSoundnessWith inputRelation model interface (valid outputRelation) E ε

/-- Straight-line knowledge soundness: one extractor works for every input and every prover. -/
abbrev classicalKnowledgeSoundness (V : Verifier ambient protocol StmtIn StmtOut) (oracle : World)
    (outputRelation : IndexedRelation (Path protocol) StmtOut) (ε : ℝ≥0∞) : Prop :=
  ∃ E, classicalKnowledgeSoundnessWith inputRelation V oracle outputRelation E ε

/-- Knowledge soundness agrees with the existing decoder-based definition at `directDecoder`. -/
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
    classicalKnowledgeSoundnessWith inputRelation V oracle outputRelation E ε embedding lawful
        injective ↔
      let : MeasurableSpace StmtIn := ⊤
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome plainRoles protocol (Submitted outputRelation) StmtOut) := ⊤
      V.classicalKnowledgeSoundnessWith oracle (Relation.ofRel inputRelation)
        outputRelation.toFamily (directDecoder outputRelation) E ε embedding lawful injective := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol (Submitted outputRelation) StmtOut) := ⊤
  apply knowledgeSoundnessWith_iff inputRelation _ _ outputRelation _ _
    (directDecoder_valid outputRelation)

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
  let : MeasurableSpace (Outcome oracleRoles protocol (HonestOut outputRelation) OutputClaim) := ⊤
  ∀ stmt wit, inputRelation stmt wit →
    1 - ε ≤ 𝒟[oracle.experiment (reduction.runOutcome stmt.1 stmt.2 wit)]
      {outcome | honest outputRelation outcome}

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
  simp only [completeness, Interactive.OracleReduction.completeness, Interactive.completeness]
  let : MeasurableSpace (Outcome oracleRoles protocol (HonestOut outputRelation) OutputClaim) := ⊤
  change (∀ stmt wit, inputRelation stmt wit → 1 - ε ≤ _) ↔
    ∀ stmt wit, inputRelation stmt wit →
      1 - ε ≤ 𝒟[oracle.experiment (reduction.runOutcome stmt.1 stmt.2 wit)]
        {outcome | (honestJudgement outputRelation).honest outcome}
  simp

/-- Oracle knowledge soundness for a given extractor: as `Plain.classicalKnowledgeSoundnessWith`,
where the verifier's accepted output includes its output oracles. -/
abbrev classicalKnowledgeSoundnessWith (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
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
    Prop :=
  let : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol (Submitted outputRelation) OutputClaim) := ⊤
  let model := V.classicalModel (ProverOut := Submitted outputRelation) oracle embedding lawful
    injective
  let interface := V.classicalStraightLine (fun _ : StmtIn × inputOracles.Data => WitIn) oracle
    (directDecoder outputRelation) embedding lawful injective
  knowledgeSoundnessWith inputRelation model interface (valid outputRelation) E ε

/-- Oracle knowledge soundness: one extractor works for every input and every prover. -/
abbrev classicalKnowledgeSoundness (inputRelation : StmtIn × inputOracles.Data → WitIn → Prop)
    (V : OracleVerifier ambient protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : World) (outputRelation : IndexedRelation (Path protocol) OutputClaim)
    (ε : ℝ≥0∞) : Prop :=
  ∃ E, classicalKnowledgeSoundnessWith inputRelation V oracle outputRelation E ε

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
    classicalKnowledgeSoundnessWith inputRelation V oracle outputRelation E ε embedding lawful
        injective ↔
      let : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome oracleRoles protocol (Submitted outputRelation)
        OutputClaim) := ⊤
      V.classicalKnowledgeSoundnessWith oracle (Relation.ofRel inputRelation)
        outputRelation.toFamily (directDecoder outputRelation) E ε embedding lawful injective := by
  let : MeasurableSpace (StmtIn × inputOracles.Data) := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol (Submitted outputRelation) OutputClaim) := ⊤
  apply knowledgeSoundnessWith_iff inputRelation _ _ outputRelation _ _
    (directDecoder_valid outputRelation)

end OracleReduction
end Interactive.WitnessContext
