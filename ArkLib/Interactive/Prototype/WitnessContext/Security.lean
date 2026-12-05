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

/-! # Security with direct output witnesses -/

@[expose] public section

namespace Interactive.WitnessContext

open Interaction Oracle OracleSpec OracleComp MeasureTheory PFunctor FreeM
open scoped ENNReal

universe u
variable {X A Ω : Type} (rin : X → A → Prop)

/-- The joint extraction experiment preserves the run, meets the budget and bounds the bad event. -/
def knowledgeSoundnessWith [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace A]
    (M : AdversaryModel.{u} X Ω) (I : ExtractionInterface M (fun _ => A))
    (validOutput : Ω → Prop) (E : I.Ext) (ε : ℝ≥0∞) (budget : ℝ≥0∞ := 0) : Prop :=
  ∀ adv,
    (I.experiment E adv).map ExtractionInterface.observation = M.outcome adv ∧
    I.cost E adv ≤ budget ∧
    I.experiment E adv
      {⟨x, obs, extracted⟩ | validOutput obs ∧ ∀ w ∈ extracted, ¬ rin x w} ≤ ε

/-- A pointwise equivalent output event gives the same knowledge soundness bound. -/
theorem knowledgeSoundnessWith_iff [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {C : Type} {T : C → Type}
    (M : AdversaryModel.{u} X Ω) (I : ExtractionInterface M (fun _ => A))
    (O : CtxRelation C T) (J : OutputJudgement Ω O.toFamily) (accepts : Ω → Prop)
    (h : ∀ obs, J.valid obs ↔ accepts obs) (E : I.Ext) (ε budget : ℝ≥0∞) :
    knowledgeSoundnessWith rin M I accepts E ε budget ↔
      M.knowledgeSoundnessWith (Relation.ofRel rin) O.toFamily (fun _ => J) I E ε budget := by
  simp only [knowledgeSoundnessWith, AdversaryModel.knowledgeSoundnessWith, h]

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}

namespace Plain

variable {s : Protocol} {T : Path s → Type}
local notation "World" => StatefulOracle unifSpec (ambient + challengeSpec plainRoles s)

/-- Completeness checks the honest claim and the witness output by the prover. -/
def completeness (O : CtxRelation (Path s) T)
    (R : Reduction ambient s X (fun _ => A) T (HonestOut O)) (oracle : World)
    (ε : ℝ≥0∞) : Prop :=
  let : MeasurableSpace (Outcome plainRoles s (HonestOut O) T) := ⊤
  ∀ x w, rin x w → 1 - ε ≤ 𝒟[oracle.experiment (R.runOutcome x w)] {obs | honest O obs}

/-- The existing completeness game agrees with the direct honest event. -/
theorem completeness_iff (O : CtxRelation (Path s) T)
    (R : Reduction ambient s X (fun _ => A) T (HonestOut O)) (oracle : World)
    (ε : ℝ≥0∞) :
    completeness rin O R oracle ε ↔
      R.completeness oracle (Relation.ofRel rin) O.toFamily
        (fun _ out => out.1) (fun obs _ _ => some obs.2.1.2) (fun _ w => w) ε := by
  simp only [completeness, Reduction.completeness, Interactive.completeness]
  let : MeasurableSpace (Outcome plainRoles s (HonestOut O) T) := ⊤
  change (∀ x w, rin x w → 1 - ε ≤ _) ↔
    ∀ x w, rin x w → 1 - ε ≤ 𝒟[oracle.experiment (R.runOutcome x w)]
      {obs | (honestJudgement O).honest obs}
  simp

/-- Classical knowledge soundness for an extractor that receives the submitted witness. -/
abbrev classicalKnowledgeSoundnessWith (V : Verifier verifierSpec s X T) (oracle : World)
    (O : CtxRelation (Path s) T)
    (E : Extractor.StraightLine ambient s (fun _ : X => A) (Submitted O)) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (Outcome plainRoles s (Submitted O) T) := ⊤
  let M := V.classicalModel (ProverOut := Submitted O) oracle embedding lawful injective
  let I := classicalStraightLine (fun _ : X => A) V oracle (directDecoder O)
    embedding lawful injective
  knowledgeSoundnessWith rin M I (valid O) E ε

/-- A single straight-line extractor works for every input and prover. -/
abbrev classicalKnowledgeSoundness (V : Verifier ambient s X T) (oracle : World)
    (O : CtxRelation (Path s) T) (ε : ℝ≥0∞) : Prop :=
  ∃ E, classicalKnowledgeSoundnessWith rin V oracle O E ε

/-- The direct and decoder games have the same bound at the fixed direct decoder. -/
theorem classicalKnowledgeSoundnessWith_iff (V : Verifier verifierSpec s X T) (oracle : World)
    (O : CtxRelation (Path s) T)
    (E : Extractor.StraightLine ambient s (fun _ : X => A) (Submitted O)) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    classicalKnowledgeSoundnessWith rin V oracle O E ε embedding lawful injective ↔
      let : MeasurableSpace X := ⊤
      let : MeasurableSpace A := ⊤
      let : MeasurableSpace (Outcome plainRoles s (Submitted O) T) := ⊤
      V.classicalKnowledgeSoundnessWith oracle (Relation.ofRel rin) O.toFamily
        (directDecoder O) E ε embedding lawful injective := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (Outcome plainRoles s (Submitted O) T) := ⊤
  apply knowledgeSoundnessWith_iff rin _ _ O _ _ (directDecoder_valid O)

end Plain

namespace OracleReduction

variable {s : OracleProtocol} {T : Path s → Type} {B : OracleBundle} {D : Path s → OracleBundle}
local notation "Claim" => OracleVerifier.Output T D
local notation "World" => StatefulOracle unifSpec (ambient + challengeSpec oracleRoles s)

/-- Oracle completeness compares the complete claims, including their materialized oracle data. -/
def completeness (input : X × B.Data → A → Prop) (O : CtxRelation (Path s) Claim)
    (R : Interactive.OracleReduction ambient s X B (fun _ => A) T D (HonestOut O))
    (oracle : World) (ε : ℝ≥0∞) : Prop :=
  let : MeasurableSpace (Outcome oracleRoles s (HonestOut O) Claim) := ⊤
  ∀ x w, input x w →
    1 - ε ≤ 𝒟[oracle.experiment (R.runOutcome x.1 x.2 w)] {obs | honest O obs}

/-- The existing oracle completeness game agrees with the direct honest event. -/
theorem completeness_iff (input : X × B.Data → A → Prop) (O : CtxRelation (Path s) Claim)
    (R : Interactive.OracleReduction ambient s X B (fun _ => A) T D (HonestOut O))
    (oracle : World) (ε : ℝ≥0∞) :
    completeness input O R oracle ε ↔
      R.completeness oracle (Relation.ofRel input) O.toFamily
        (fun _ out => out.1) (fun obs _ _ => some obs.2.1.2) (fun _ w => w) ε := by
  simp only [completeness, Interactive.OracleReduction.completeness, Interactive.completeness]
  let : MeasurableSpace (Outcome oracleRoles s (HonestOut O) Claim) := ⊤
  change (∀ x w, input x w → 1 - ε ≤ _) ↔
    ∀ x w, input x w → 1 - ε ≤ 𝒟[oracle.experiment (R.runOutcome x.1 x.2 w)]
      {obs | (honestJudgement O).honest obs}
  simp

/-- Oracle knowledge soundness checks the submitted witness against the materialized verdict. -/
abbrev classicalKnowledgeSoundnessWith (input : X × B.Data → A → Prop)
    (V : OracleVerifier verifierSpec s X T B D) (oracle : World)
    (O : CtxRelation (Path s) Claim)
    (E : Extractor.OracleStraightLine ambient s (fun _ : X × B.Data => A) (Submitted O))
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    Prop :=
  let : MeasurableSpace (X × B.Data) := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (Outcome oracleRoles s (Submitted O) Claim) := ⊤
  let M := V.classicalModel (ProverOut := Submitted O) oracle embedding lawful injective
  let I := V.classicalStraightLine (fun _ : X × B.Data => A) oracle (directDecoder O)
    embedding lawful injective
  knowledgeSoundnessWith input M I (valid O) E ε

/-- A single oracle extractor works for every input and prover. -/
abbrev classicalKnowledgeSoundness (input : X × B.Data → A → Prop)
    (V : OracleVerifier ambient s X T B D) (oracle : World)
    (O : CtxRelation (Path s) Claim) (ε : ℝ≥0∞) : Prop :=
  ∃ E, classicalKnowledgeSoundnessWith input V oracle O E ε

/-- Oracle knowledge soundness agrees with the decoder game at the fixed direct decoder. -/
theorem classicalKnowledgeSoundnessWith_iff (input : X × B.Data → A → Prop)
    (V : OracleVerifier verifierSpec s X T B D) (oracle : World)
    (O : CtxRelation (Path s) Claim)
    (E : Extractor.OracleStraightLine ambient s (fun _ : X × B.Data => A) (Submitted O))
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    classicalKnowledgeSoundnessWith input V oracle O E ε embedding lawful injective ↔
      let : MeasurableSpace (X × B.Data) := ⊤
      let : MeasurableSpace A := ⊤
      let : MeasurableSpace (Outcome oracleRoles s (Submitted O) Claim) := ⊤
      V.classicalKnowledgeSoundnessWith oracle (Relation.ofRel input) O.toFamily
        (directDecoder O) E ε embedding lawful injective := by
  let : MeasurableSpace (X × B.Data) := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (Outcome oracleRoles s (Submitted O) Claim) := ⊤
  apply knowledgeSoundnessWith_iff input _ _ O _ _ (directDecoder_valid O)

end OracleReduction
end Interactive.WitnessContext
