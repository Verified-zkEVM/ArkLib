/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
import ArkLib.Interactive.Security.MeasuredKnowledgeSoundness
import ArkLib.Interactive.Security.UnboundedExtraction

/-!
# The measured straight-line contract at budget zero

Relation soundness gives the whole measured contract
(`Verifier.nonAdaptiveKnowledgeSoundnessWithResources`) at budget `0`, for the extractor
`Extractor.StraightLine.choose` and a program without operations. The contract is evidence only for
a named extractor and program with a reviewed instruction set. It does not by itself establish
efficient extraction.
-/

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

namespace Interactive.UnboundedExtractionTests

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {protocol : ProtocolSpec} {StmtIn WitIn StmtOut DecodedWit Kind : Type}
  {ProverOut WitOut : Transcript protocol → Type}

/-- The classical choice extractor as a program without operations. -/
noncomputable def chooseProgram (inputRelation : Set (StmtIn × WitIn)) :
    Extractor.StraightLineProgram plainRoles protocol StmtIn WitIn WitOut (Kind → ℕ) :=
  fun stmt _ => MeasuredProgram.ofFun fun _ => inputRelation.chooseWitness stmt

/-- Relation soundness gives the measured contract at budget `0`. -/
theorem nonAdaptiveKnowledgeSoundnessWithResources_choose_of_relationSoundness
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit) {ε : ℝ≥0∞} (embedding : verifierSpec ⊂ₒ ambient)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding)
    (injective : Function.Injective embedding.onQuery)
    (h : (V.nonAdaptiveModel (ProverOut := ProverOut) oracle embedding lawful
      injective).relationSoundness inputRelation outputRelation (fun _ => D.judgement) ε) :
    V.nonAdaptiveKnowledgeSoundnessWithResources oracle inputRelation outputRelation D
      (Extractor.StraightLine.choose inputRelation) ε
      (chooseProgram (Kind := Kind) inputRelation) (fun _ _ => 0) embedding lawful injective :=
  ⟨V.nonAdaptiveKnowledgeSoundnessWith_choose_of_relationSoundness oracle D embedding lawful
    injective h, fun _ _ _ _ _ => rfl, fun _ _ => MeasuredProgram.costAtMost_ofFun _⟩

/--
info: 'Interactive.Verifier.nonAdaptiveKnowledgeSoundness_iff_relationSoundness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Verifier.nonAdaptiveKnowledgeSoundness_iff_relationSoundness

/--
info: 'Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundness_iff_relationSoundness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OracleVerifier.nonAdaptiveKnowledgeSoundness_iff_relationSoundness

end Interactive.UnboundedExtractionTests
