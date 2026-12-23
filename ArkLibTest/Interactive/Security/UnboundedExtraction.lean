/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
import ArkLib.Interactive.Security.MeasuredKnowledgeSoundness
import ArkLib.Interactive.Security.UnboundedExtraction

/-!
# Knowledge soundness without extractor cost

## The measured contract at budget zero

Relation soundness gives the whole measured contract
(`Verifier.nonAdaptiveKnowledgeSoundnessWithResources`) at budget `0`, for the extractor
`Extractor.StraightLine.choose` and a program without operations. The contract is evidence only for
a named extractor and program with a reviewed instruction set. It does not by itself establish
efficient extraction.

## A concrete game

The second part fixes one game: no moves, a verifier that always accepts, and a decoder that returns
a constant witness. It checks both sides of the equivalence and what the equivalence does not say.

* On an input without a witness, an accepted run with a valid decoded witness makes knowledge
  soundness false for every error below one. A missing or invalid decoded witness makes it true at
  error `0`.
* Soundness for the output language is stronger than relation soundness.
* On an input with a witness, the choice extractor meets the measured contract at error and budget
  `0`. An extractor that always fails is not a knowledge extractor at error `0` for the same game.
  A named extractor is therefore constrained without any cost bound.

Parts of this file were produced with Claude Code (Anthropic).
-/

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
  MeasureTheory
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

/--
info: 'Interactive.Verifier.nonAdaptiveTranscriptOnly_knowledgeSoundness_iff_relationSoundness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Verifier.nonAdaptiveTranscriptOnly_knowledgeSoundness_iff_relationSoundness

/-! ## A concrete game -/

section Concrete

/-- The outcome of the game: no moves, a prover output in `Bool` and a verdict in `Unit`. -/
abbrev Obs := Outcome plainRoles ProtocolSpec.done (fun _ => Bool) Unit

local instance (node : ChallengeNode plainRoles ProtocolSpec.done) :
    SampleableType (challengeSpec plainRoles ProtocolSpec.done node) :=
  node.val.elim

/-- No ambient oracle, and no challenges to draw. -/
def oracle : StatefulOracle unifSpec
    (([]ₒ : OracleSpec PEmpty) + challengeSpec plainRoles ProtocolSpec.done) :=
  (StatefulOracle.ofStateless ⟨fun query => query.elim⟩).prod
    (.fresh (challengeSpec plainRoles ProtocolSpec.done))

/-- The verifier that always accepts. -/
def acceptAll : Verifier ([]ₒ : OracleSpec PEmpty) ProtocolSpec.done Unit Unit where
  verify _ _ := pure ()

/-- The decoder that returns the constant `decoded`. -/
def constDecoder (decoded : Option Bool) : Extractor.OutputDecoder (roles := plainRoles)
    (protocol := ProtocolSpec.done) (ProverOut := fun _ => Bool) (WitOut := fun _ => Unit)
    Unit Bool where
  claim _ _ := none
  witness _ _ _ := decoded
  convert _ _ _ := ()

/-- The relation whose only witness is `true`. It is used for the input and for the output. -/
def onlyTrue : Set (Unit × Bool) := {pair | pair.2 = true}

noncomputable abbrev model :=
  acceptAll.nonAdaptiveModel (ProverOut := fun _ => Bool) oracle

/-- The outcome of the prover that returns `false`. The verifier accepts it. -/
def accepted : Obs := ⟨⟨⟩, false, some ()⟩

def constProver : Σ _ : Unit, ProverStrategy (unifSpec + ([]ₒ : OracleSpec PEmpty))
    ProtocolSpec.done (fun _ => Bool) := ⟨(), pure false⟩

theorem model_outcome_constProver {event : Set (Unit × Obs)} (h : ((), accepted) ∈ event) :
    model.outcome constProver event = 1 := by
  let : MeasurableSpace Obs := ⊤
  unfold model Verifier.nonAdaptiveModel constProver
  rw [AdversaryModel.ofFamily_outcome_apply]
  change 𝒟[(pure accepted : ProbComp Obs)] _ = 1
  rw [evalDist_pure]
  exact Measure.dirac_apply_of_mem h

/-- **Rejected case.** The input has no witness, the verifier accepts and the decoded witness is
valid. No extractor gives knowledge soundness with an error below one. -/
theorem not_knowledgeSoundness_of_valid {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ acceptAll.nonAdaptiveKnowledgeSoundness oracle (∅ : Set (Unit × Empty)) onlyTrue
      (constDecoder (some true)) ε := by
  intro h
  have hle := (acceptAll.nonAdaptiveKnowledgeSoundness_iff_relationSoundness oracle _ _ _ _).mp h
    constProver
  refine not_le_of_gt hε (Eq.trans_le (model_outcome_constProver ?_).symm hle)
  exact ⟨(Set.not_mem_language_iff _ _).mpr fun wit => wit.elim, (), rfl, true, rfl, rfl⟩

/-- **Accepted case.** The game is the same, but the decoded witness is missing or invalid.
Knowledge soundness then holds with error `0`. -/
theorem knowledgeSoundness_of_not_valid {decoded : Option Bool} (hdecoded : decoded ≠ some true) :
    acceptAll.nonAdaptiveKnowledgeSoundness oracle (∅ : Set (Unit × Empty)) onlyTrue
      (constDecoder decoded) 0 := by
  refine (acceptAll.nonAdaptiveKnowledgeSoundness_iff_relationSoundness oracle _ _ _ _).mpr
    fun adv => le_of_eq ?_
  convert measure_empty (μ := model.outcome adv) using 2
  refine Set.eq_empty_of_forall_notMem ?_
  rintro ⟨stmt, obs⟩ ⟨_, _, _, wit, hwit, hvalid⟩
  exact hdecoded ((show decoded = some wit from hwit).trans
    (congrArg some (show wit = true from hvalid)))

example := knowledgeSoundness_of_not_valid (decoded := none) (by decide)
example := knowledgeSoundness_of_not_valid (decoded := some false) (by decide)

/-- Relation soundness does not give soundness for the output language. Without a decoded witness
the game has relation soundness with error `0`. The output statement is in the output language, so
language soundness fails. -/
theorem not_soundness_of_language :
    ¬ model.soundness (∅ : Set (Unit × Empty)).language onlyTrue.language
      (constDecoder none).judgement.verdict 0 := by
  intro h
  refine not_le_of_gt (zero_lt_one (α := ℝ≥0∞))
    (Eq.trans_le (model_outcome_constProver ?_).symm (h constProver))
  exact ⟨(Set.not_mem_language_iff _ _).mpr fun wit => wit.elim, (), rfl,
    (Set.mem_language_iff _ _).mpr ⟨true, rfl⟩⟩

/-- A rejected run is not valid, whatever the decoder returns. -/
example (output : Bool) :
    ¬ (constDecoder (some true)).judgement.valid onlyTrue (⟨⟨⟩, output, none⟩ : Obs) := by
  rintro ⟨_, h, _⟩
  nomatch h

/-- Every input has a witness, so relation soundness holds with error `0`. -/
theorem relationSoundness_onlyTrue : model.relationSoundness onlyTrue onlyTrue
    (fun _ => (constDecoder (some true)).judgement) 0 := by
  refine fun adv => le_of_eq ?_
  convert measure_empty (μ := model.outcome adv) using 2
  refine Set.eq_empty_of_forall_notMem ?_
  rintro ⟨stmt, obs⟩ ⟨hfalse, -⟩
  exact hfalse ((Set.mem_language_iff _ _).mpr ⟨true, rfl⟩)

/-- The choice extractor meets the measured contract at error and budget `0`. -/
example : acceptAll.nonAdaptiveKnowledgeSoundnessWithResources oracle onlyTrue onlyTrue
    (constDecoder (some true)) (Extractor.StraightLine.choose onlyTrue) 0
    (chooseProgram (Kind := Unit) onlyTrue) (fun _ _ => 0) :=
  nonAdaptiveKnowledgeSoundnessWithResources_choose_of_relationSoundness acceptAll oracle _ _ _ _
    relationSoundness_onlyTrue

/-- The extractor that always fails. -/
def failing : Extractor.StraightLine ([]ₒ : OracleSpec PEmpty) ProtocolSpec.done Unit Bool
    (fun _ => Unit) := fun _ _ _ _ _ => OptionT.mk (pure none)

/-- **A named extractor is constrained without a cost bound.** For the same game, relations and
error, the extractor that always fails is not a knowledge extractor. -/
theorem not_knowledgeSoundnessWith_failing :
    ¬ acceptAll.nonAdaptiveKnowledgeSoundnessWith oracle onlyTrue onlyTrue
      (constDecoder (some true)) failing 0 := by
  intro h
  let : MeasurableSpace (Obs × Option Bool) := ⊤
  have hbad := (AdversaryModel.knowledgeSoundnessWith_ofFamily_iff.mp h () (pure false)).2.2
  change 𝒟[(pure (accepted, none) : ProbComp (Obs × Option Bool))] _ ≤ 0 at hbad
  rw [evalDist_pure, Measure.dirac_apply_of_mem] at hbad
  · exact not_le_of_gt (zero_lt_one (α := ℝ≥0∞)) hbad
  · exact ⟨⟨(), rfl, true, rfl, rfl⟩, fun _ h => nomatch h⟩

end Concrete

end Interactive.UnboundedExtractionTests
