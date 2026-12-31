/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Interactive.Security.KnowledgeSoundness
public import ArkLib.Interactive.Security.Soundness

/-!
# Straight-line knowledge soundness without extractor cost

Non-adaptive knowledge soundness (`Verifier.nonAdaptiveKnowledgeSoundness`) asks for some
straight-line extractor. Its interface assigns every extractor cost `0`, and the extractor may be
noncomputable. This file shows that the existence of such an extractor is equivalent to *relation
soundness* with the same error. Relation soundness bounds the probability that the verifier accepts
an input without a witness while the decoder returns a valid witness for the verifier's accepted
output statement.

The extractor `Extractor.StraightLine.choose` ignores the run. It returns some witness for every
statement that has one, by classical choice, and fails otherwise. On a statement with a witness it
never fails. On a statement without a witness, its bad event is the event that the run is valid.

The equivalence concerns the existential quantifier over extractors. A theorem for a named
extractor (`Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor`) still constrains what that
extractor returns, without any cost bound. Efficiency is a separate matter: it needs an account of
the computation that the named extractor performs. The measured notion
`Verifier.nonAdaptiveKnowledgeSoundnessWithResources` names an extractor and a program, but it does
not by itself establish efficient extraction. Relation soundness also gives that notion at budget
`0`, for `Extractor.StraightLine.choose` and a program without operations.
`ArkLibTest/Interactive/Security/UnboundedExtraction.lean` checks these points.

## Main definitions

* `AdversaryModel.relationSoundness`: every adversary makes the output valid on an input without a
  witness with probability at most the error.
* `Extractor.StraightLine.choose`: the extractor that selects a witness by classical choice.

## Main statements

* `AdversaryModel.relationSoundness_of_knowledgeSoundnessWithExtractor`: knowledge soundness gives
  relation soundness with the same error, for every extraction interface.
* `AdversaryModel.relationSoundness_of_soundness`: soundness for the languages of the two relations
  gives relation soundness.
* `Verifier.nonAdaptiveKnowledgeSoundness_iff_relationSoundness` and
  `OracleVerifier.nonAdaptiveKnowledgeSoundness_iff_relationSoundness`: the equivalence.
* `Verifier.nonAdaptiveTranscriptOnly_knowledgeSoundness_iff_relationSoundness`: the same for
  extractors that do not receive the query logs.

## Implementation notes

The equivalence covers the non-adaptive straight-line and transcript-only interfaces. It does not
cover the adaptive (`Security/Adaptive.lean`), state-restoration or non-interactive interfaces.
The `WithOracle` forms allow arbitrary joint oracles for the world and the challenges. For a
verifier over a smaller specification, use `V.liftWorld embedding`. The oracle verifier theorem
states relation soundness for the plain verifier `V.toPlain`.

Parts of this file were produced with Claude Code (Anthropic).
-/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

section General

variable {StmtIn WitIn Outcome StmtOut WitOut : Type} {M : AdversaryModel StmtIn Outcome}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
  {J : StmtIn → OutputJudgement Outcome StmtOut WitOut} {ε budget : ℝ≥0∞}

/-- Relation soundness with error `ε`. For every adversary, the probability that the outcome has a
valid output and the input statement is not in the language of `inputRelation` is at most `ε`. -/
def AdversaryModel.relationSoundness (M : AdversaryModel StmtIn Outcome)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × WitOut))
    (J : StmtIn → OutputJudgement Outcome StmtOut WitOut) (ε : ℝ≥0∞) : Prop :=
  ∀ adv, M.outcome adv {(stmt, obs) : StmtIn × Outcome |
    stmt ∉ inputRelation.language ∧ (J stmt).valid outputRelation obs} ≤ ε

/-- Knowledge soundness for any extractor, over any extraction interface, gives relation soundness
with the same error. The experiment preserves the distribution of the outcome, and on an input
without a witness every valid output is a bad event. -/
theorem AdversaryModel.relationSoundness_of_knowledgeSoundnessWithExtractor
    {I : ExtractionInterface M WitIn} {E : I.Ext}
    (h : M.knowledgeSoundnessWithExtractor inputRelation outputRelation J I E ε budget) :
    M.relationSoundness inputRelation outputRelation J ε := by
  intro adv
  obtain ⟨hmarginal, -, hbad⟩ := h adv
  let : MeasurableSpace (StmtIn × Outcome) := ⊤
  let : MeasurableSpace (StmtIn × Outcome × Option WitIn) := ⊤
  rw [← hmarginal, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
  refine (measure_mono ?_).trans hbad
  rintro ⟨stmt, obs, extracted⟩ ⟨hfalse, hvalid⟩
  exact ⟨hvalid, fun wit _ => (Set.not_mem_language_iff _ _).mp hfalse wit⟩

/-- Soundness for the languages of the two relations gives relation soundness with the same
error, because a valid output statement is in the language of the output relation. -/
theorem AdversaryModel.relationSoundness_of_soundness {verdict : Outcome → Option StmtOut}
    (hverdict : ∀ stmt, (J stmt).verdict = verdict)
    (h : M.soundness inputRelation.language outputRelation.language verdict ε) :
    M.relationSoundness inputRelation outputRelation J ε := by
  intro adv
  let : MeasurableSpace (StmtIn × Outcome) := ⊤
  refine (measure_mono ?_).trans (h adv)
  rintro ⟨stmt, obs⟩ ⟨hfalse, stmtOut, haccept, wit, -, hrel⟩
  exact ⟨hfalse, stmtOut, by rw [← hverdict stmt, haccept],
    (Set.mem_language_iff _ _).mpr ⟨wit, hrel⟩⟩

end General

section Plain

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {protocol : ProtocolSpec} {StmtIn WitIn : Type} {StmtOut DecodedWit : Type}
  {ProverOut : Transcript protocol → Type}

/-- The straight-line extractor that returns `Set.chooseWitness`: some witness of the input
statement when it has one, and `none` otherwise. It ignores the transcript, the output witness and
the logs. It is noncomputable and serves only to prove the equivalence with relation soundness. -/
noncomputable def Extractor.StraightLine.choose (inputRelation : Set (StmtIn × WitIn)) :
    Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit := fun stmt _ _ _ _ =>
  OptionT.mk (pure (inputRelation.chooseWitness stmt))

section Embedded

variable (V : Verifier verifierSpec protocol StmtIn StmtOut)
  (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) StmtOut DecodedWit)
  {ε : ℝ≥0∞} (embedding : verifierSpec ⊂ₒ ambient)
  (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding)
  (injective : Function.Injective embedding.onQuery)

private theorem Verifier.choose_of_relationSoundness
    (h : (V.nonAdaptiveModel (ProverOut := ProverOut) oracle embedding lawful
      injective).relationSoundness inputRelation outputRelation (fun _ => D.judgement) ε) :
    AdversaryModel.knowledgeSoundnessWithExtractor _ inputRelation outputRelation
      (fun _ => D.judgement) (nonAdaptiveStraightLine WitIn V oracle D embedding lawful injective)
      (Extractor.StraightLine.choose inputRelation) ε := by
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
  refine AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff.mpr fun stmt prover => ?_
  have hmarginal := nonAdaptiveStraightLine_marginal WitIn V oracle D.witness
    (Extractor.StraightLine.choose inputRelation) stmt prover embedding
  refine ⟨hmarginal, le_rfl, ?_⟩
  by_cases hstmt : stmt ∈ inputRelation.language
  · -- The statement has a witness, and the extractor returns one on every valid run.
    refine (evalDist.apply_eq_zero_of_disjoint_support _ MeasurableSpace.measurableSet_top
      ?_).trans_le bot_le
    rintro ⟨obs, extracted⟩ hz ⟨⟨stmtOut, haccept, wit, hwit, -⟩, hbad⟩
    obtain ⟨-, -, hextract⟩ := mem_support_extractionGame V D.witness _ stmt prover embedding
      (oracle.support_experiment_subset _ hz)
    obtain ⟨_, _, hE⟩ := (hextract stmtOut haccept).2 wit hwit
    simp only [Extractor.StraightLine.choose, OptionT.run_mk, support_pure,
      Set.mem_singleton_iff] at hE
    exact (Set.forall_mem_chooseWitness_notMem_iff _ _).mp (hE ▸ hbad) hstmt
  · -- The statement has no witness, and the bad event implies that the run is valid.
    have hsound := h (⟨stmt, prover⟩ : Σ _ : StmtIn, ProverStrategy _ _ _)
    change (AdversaryModel.ofFamily (fun _ => ProverStrategy (unifSpec + ambient) protocol
      ProverOut) _ _).outcome ⟨stmt, prover⟩ _ ≤ ε at hsound
    rw [AdversaryModel.ofFamily_outcome_apply] at hsound
    rw [← hmarginal, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]
      at hsound
    refine (measure_mono ?_).trans hsound
    rintro ⟨obs, extracted⟩ ⟨hvalid, -⟩
    exact ⟨hstmt, hvalid⟩

/-- `Verifier.nonAdaptiveKnowledgeSoundness_iff_relationSoundness` for transcript-only extractors:
the classical choice extractor ignores the query logs. -/
theorem Verifier.nonAdaptiveTranscriptOnly_knowledgeSoundness_iff_relationSoundness :
    AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
        (nonAdaptiveTranscriptOnly WitIn V oracle D embedding lawful injective) ε ↔
      (V.nonAdaptiveModel (ProverOut := ProverOut) oracle embedding lawful
        injective).relationSoundness inputRelation outputRelation (fun _ => D.judgement) ε :=
  ⟨fun ⟨_, h⟩ => AdversaryModel.relationSoundness_of_knowledgeSoundnessWithExtractor h, fun h =>
    ⟨fun stmt _ _ => OptionT.mk (pure (inputRelation.chooseWitness stmt)),
      V.choose_of_relationSoundness oracle D embedding lawful injective h⟩⟩

end Embedded

variable (V : Verifier ambient protocol StmtIn StmtOut)
  (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) StmtOut DecodedWit)
  {ε : ℝ≥0∞}

/-- Relation soundness makes `Extractor.StraightLine.choose` a knowledge extractor with the same
error. -/
theorem Verifier.nonAdaptiveKnowledgeSoundnessWithExtractor_choose_of_relationSoundness
    (h : (V.nonAdaptiveModel (ProverOut := ProverOut) oracle).relationSoundness
      inputRelation outputRelation (fun _ => D.judgement) ε) :
    V.nonAdaptiveKnowledgeSoundnessWithExtractorWithOracle oracle inputRelation outputRelation D
      (Extractor.StraightLine.choose inputRelation) ε :=
  V.choose_of_relationSoundness oracle D (OracleSpec.SubSpec.identity _)
    (OracleSpec.SubSpec.identity_lawful _) Function.injective_id h

/-- **Knowledge soundness without extractor cost is relation soundness.** Some straight-line
extractor, with no bound on its cost, makes `V` non-adaptively knowledge sound with error `ε`
if and only if `V` has relation soundness with error `ε`. This does not hold for an arbitrary
fixed extractor. -/
theorem Verifier.nonAdaptiveKnowledgeSoundness_iff_relationSoundness :
    V.nonAdaptiveKnowledgeSoundnessWithOracle oracle inputRelation outputRelation D ε ↔
      (V.nonAdaptiveModel (ProverOut := ProverOut) oracle).relationSoundness inputRelation
        outputRelation (fun _ => D.judgement) ε :=
  ⟨fun ⟨_, h⟩ => AdversaryModel.relationSoundness_of_knowledgeSoundnessWithExtractor h,
    fun h => ⟨_, V.nonAdaptiveKnowledgeSoundnessWithExtractor_choose_of_relationSoundness
      oracle D h⟩⟩

end Plain

/-- For an oracle verifier, non-adaptive knowledge soundness for some straight-line extractor, with
no bound on its cost, is equivalent to relation soundness of its plain verifier with the same
error. -/
theorem OracleVerifier.nonAdaptiveKnowledgeSoundness_iff_relationSoundness
    {protocol : OracleProtocolSpec} {StmtIn WitIn StmtOut DecodedWit : Type}
    {inputOracles outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol))
    {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
    {outputRelation : Set (Output StmtOut outputOracles × DecodedWit)}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (Output StmtOut outputOracles) DecodedWit) {ε : ℝ≥0∞} :
    V.nonAdaptiveKnowledgeSoundnessWithOracle oracle inputRelation outputRelation D ε ↔
      (V.toPlain.nonAdaptiveModel
        (oracle.route (OracleProtocolSpec.routeChallenges protocol))).relationSoundness
          inputRelation outputRelation (fun _ => D.toPlain.judgement) ε :=
  V.toPlain.nonAdaptiveKnowledgeSoundness_iff_relationSoundness _ D.toPlain

end Interactive
