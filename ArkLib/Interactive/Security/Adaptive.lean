/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.KnowledgeSoundness

/-!
# Adaptive soundness and knowledge soundness

An adaptive prover queries its private coins and the world to choose the input statement, then
interacts with the verifier. The two stages use the same world state. Straight-line extraction also
sees the chooser's world queries.

The unqualified security notions of a plain verifier are the adaptive ones:

* `Verifier.soundness` is `AdversaryModel.soundness` in `Verifier.adaptiveModel`, for every prover
  output type.
* `Verifier.knowledgeSoundnessWithExtractor` and `Verifier.knowledgeSoundness` state straight-line
  knowledge soundness for a class of adaptive provers (`Verifier.adaptiveStraightLineOn`).

The textbook definitions fix the statement before the prover runs. ArkLib states soundness of an
interactive proof [ChiesaYogev2024, Definition 13.1.2] as `Verifier.nonAdaptiveSoundness`
(`Security/Soundness.lean`). `Verifier.nonAdaptiveKnowledgeSoundness`
(`Security/KnowledgeSoundness.lean`) is the unmeasured analogue of straight-line knowledge
soundness [ChiesaYogev2024, Definition 23.1.6]. It omits that definition's bound on extraction
time, and its extractor also receives the prover's output witness and the query logs.

The restriction to pure choosers recovers the tagged non-adaptive model and extraction interface.
Through it, each adaptive notion implies its non-adaptive counterpart, under these conditions:

* both implications keep the error `ε` and pair the world oracle `world` with fresh uniform
  challenges on the non-adaptive side;
* `Verifier.nonAdaptiveSoundness_of_soundness` uses the identity embedding of the verifier's
  oracles;
* `Verifier.nonAdaptiveKnowledgeSoundness_of_knowledgeSoundness` assumes the adaptive notion for
  every adaptive prover and a decoder that does not depend on the statement, and needs a lawful,
  injective embedding.

Under these conditions the adaptive notion is at least as strong. ArkLib proves no converse.

ArkLib has no adaptive model for oracle verifiers. `OracleVerifier.soundness` and
`OracleVerifier.knowledgeSoundness` are therefore not defined. The oracle notions are the
non-adaptive ones, `OracleVerifier.nonAdaptiveSoundness` and
`OracleVerifier.nonAdaptiveKnowledgeSoundness`.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
-/

@[expose] public section

universe w

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- A prover that chooses the input statement before interacting. -/
structure AdaptiveProver {ι : Type} (ambient : OracleSpec ι) (StmtIn : Type)
    (protocol : ProtocolSpec) (ProverOut : Transcript protocol → Type) where
  /-- The prover's private state after choosing a statement. -/
  State : Type
  /-- Choose a statement and an initial prover state using private coins and world queries. -/
  choose : OracleComp (unifSpec + ambient) (StmtIn × State)
  /-- Interact on the chosen statement using the state returned by `choose`. -/
  prover : StmtIn → State → ProverStrategy (unifSpec + ambient) protocol ProverOut

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {StmtIn : Type} {protocol : ProtocolSpec} {StmtOut : Type} {ProverOut WitOut :
    Transcript protocol → Type}
  {WitIn DecodedWit : Type}

/-- Interpret a prover strategy tagged with its statement as an adaptive prover with a pure
chooser. -/
def AdaptiveProver.ofProverStrategy
    (adv : Σ _ : StmtIn, ProverStrategy (unifSpec + ambient) protocol ProverOut) :
    AdaptiveProver ambient StmtIn protocol ProverOut where
  State := Unit
  choose := pure (adv.1, ())
  prover := fun _ _ => adv.2

namespace Verifier

variable (V : Verifier verifierSpec protocol StmtIn StmtOut)

/-- Choose the input statement and then play the protocol, preserving the chooser's world state. -/
def adaptiveRun (adv : AdaptiveProver ambient StmtIn protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (StmtIn × Outcome plainRoles protocol ProverOut StmtOut) := do
  let (stmt, state) ← simulateQ QueryImpl.proverWithCoins adv.choose
  Prod.mk stmt <$> V.runWithCoins stmt (adv.prover stmt state) embedding

/-- A pure chooser makes no queries and gives the tagged run on its chosen statement. -/
theorem adaptiveRun_of_choose_eq_pure (adv : AdaptiveProver ambient StmtIn protocol ProverOut)
    (stmt : StmtIn) (state : adv.State) (h : adv.choose = pure (stmt, state))
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.adaptiveRun adv embedding = Prod.mk stmt <$> V.runWithCoins stmt (adv.prover stmt state)
      embedding := by
  simp only [adaptiveRun, h, simulateQ_pure]
  rfl

/-- Run the adversary's chooser, the interaction and extraction. The game selects the output
reader at the chosen statement and prepends the chooser's world-query log to the prover's log
for the extractor. -/
def adaptiveExtractionGame
    (readOut : StmtIn → Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn WitOut)
    (adv : AdaptiveProver ambient StmtIn protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (StmtIn × Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := do
  let ((stmt, state), chooseLog) ←
    (simulateQ QueryImpl.proverWithCoins adv.choose).withWorldQueryLog
  let ext : Extractor.StraightLine ambient protocol StmtIn WitIn WitOut :=
    fun x tr out proveLog verifyLog => E x tr out (chooseLog ++ proveLog) verifyLog
  Prod.mk stmt <$> extractionGame V (readOut stmt) ext stmt (adv.prover stmt state) embedding

/-- A pure chooser adds no entries to the extractor's logs. The game is the tagged non-adaptive
extraction game. -/
theorem adaptiveExtractionGame_of_choose_eq_pure
    (readOut : StmtIn → Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn WitOut)
    (adv : AdaptiveProver ambient StmtIn protocol ProverOut)
    (stmt : StmtIn) (state : adv.State) (h : adv.choose = pure (stmt, state))
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.adaptiveExtractionGame readOut E adv embedding = Prod.mk stmt <$>
      extractionGame V (readOut stmt) E stmt (adv.prover stmt state) embedding := by
  simp only [adaptiveExtractionGame, h, simulateQ_pure, OracleComp.withWorldQueryLog_eq,
    OracleComp.withQueryLog_pure, LawfulApplicative.map_pure]
  rfl

section Model

variable [∀ q, SampleableType (challengeSpec plainRoles protocol q)]

/-- The adaptive model on an indexed class of provers. The chooser and the interaction share the
world state. The challenge oracle samples each challenge independently. -/
noncomputable def adaptiveModelOn {Adv : Type w}
    (world : StatefulOracle unifSpec ambient) (prover : Adv → AdaptiveProver ambient StmtIn
      protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    AdversaryModel StmtIn (Outcome plainRoles protocol ProverOut StmtOut) where
  Adv := Adv
  outcome a :=
    letI : MeasurableSpace (StmtIn × Outcome plainRoles protocol ProverOut StmtOut) := ⊤
    𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun (prover a) embedding)]
  mass_le_one _ :=
    letI : MeasurableSpace (StmtIn × Outcome plainRoles protocol ProverOut StmtOut) := ⊤
    evalDist_apply_univ_le_one _

/-- The model of all adaptive provers with fresh challenges. -/
noncomputable def adaptiveModel (world : StatefulOracle unifSpec ambient)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    AdversaryModel StmtIn (Outcome plainRoles protocol ProverOut StmtOut) :=
  V.adaptiveModelOn world (fun a : AdaptiveProver ambient StmtIn protocol ProverOut => a) embedding

/-- The outcome distribution of an adaptive prover is the distribution of its adaptive run, with
the world oracle `world` and fresh challenges. -/
theorem adaptiveModel_outcome (world : StatefulOracle unifSpec ambient)
    (embedding : verifierSpec ⊂ₒ ambient) (a : AdaptiveProver ambient StmtIn protocol ProverOut) :
    (V.adaptiveModel world embedding).outcome a =
      letI : MeasurableSpace (StmtIn × Outcome plainRoles protocol ProverOut StmtOut) := ⊤
      𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun a embedding)] :=
  rfl

private theorem adaptiveModelOn_ofProverStrategy_outcome (world : StatefulOracle unifSpec ambient)
    (adv : Σ _ : StmtIn, ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient) :
    (V.adaptiveModelOn world AdaptiveProver.ofProverStrategy embedding).outcome adv =
      @Measure.map _ _ ⊤ ⊤ (Prod.mk adv.1)
        (letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤;
          𝒟[(world.prod (.fresh _)).experiment (V.runWithCoins adv.1 adv.2 embedding)]) := by
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  let : MeasurableSpace (StmtIn × Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  change 𝒟[(world.prod (.fresh _)).experiment
    (V.adaptiveRun (AdaptiveProver.ofProverStrategy adv) embedding)] = _
  rw [V.adaptiveRun_of_choose_eq_pure _ adv.1 () rfl embedding, StatefulOracle.experiment_map,
    evalDist_map _ measurable_from_top]
  rfl

/-- The adaptive model restricted to tagged provers that choose their input purely equals
the non-adaptive model with the same world oracle and fresh challenges. -/
theorem adaptiveModelOn_ofProverStrategy_eq_nonAdaptiveModel
    (world : StatefulOracle unifSpec ambient)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    (V.adaptiveModelOn world (AdaptiveProver.ofProverStrategy (ProverOut := ProverOut)) embedding) =
      V.nonAdaptiveModel (world.prod (.fresh _)) embedding lawful injective := by
  unfold adaptiveModelOn nonAdaptiveModel AdversaryModel.ofFamily
  congr 1
  exact funext fun adv => V.adaptiveModelOn_ofProverStrategy_outcome world adv embedding

/-- Soundness against tagged pure choosers is non-adaptive soundness at the given prover output
type. -/
theorem soundness_adaptiveModelOn_ofProverStrategy_iff_nonAdaptiveModel
    (world : StatefulOracle unifSpec ambient)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    AdversaryModel.soundness
      (V.adaptiveModelOn world (AdaptiveProver.ofProverStrategy (ProverOut := ProverOut)) embedding)
        inputLanguage outputLanguage (fun obs => obs.2.2) ε ↔
      AdversaryModel.soundness
        (V.nonAdaptiveModel (ProverOut := ProverOut) (world.prod (.fresh _)) embedding lawful
          injective) inputLanguage outputLanguage (fun obs => obs.2.2) ε := by
  rw [V.adaptiveModelOn_ofProverStrategy_eq_nonAdaptiveModel world embedding lawful injective]

/-- Soundness of a plain verifier against every adaptive prover: `AdversaryModel.soundness` for
the adaptive model `V.adaptiveModel world`, for every prover output type `ProverOut`.

Each prover chooses the input statement with private coins and world queries before it
interacts. The world oracle `world` answers world queries in both stages, and each challenge is
drawn fresh and uniform. The probability that the chosen statement is outside `inputLanguage` and
the verifier accepts with an output in `outputLanguage` is at most `ε`.

The textbook definition for interactive proofs [ChiesaYogev2024, Definition 13.1.2] fixes the
statement. ArkLib states it as `Verifier.nonAdaptiveSoundness`.
`Verifier.nonAdaptiveSoundness_of_soundness` shows that, with the identity embedding, this notion
implies the textbook one with the same error and with `world` paired with fresh uniform
challenges. In that sense the adaptive notion is at least as strong. -/
abbrev soundness (world : StatefulOracle unifSpec ambient)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) : Prop :=
  ∀ ProverOut : Transcript protocol → Type,
    (V.adaptiveModel (ProverOut := ProverOut) world embedding).soundness inputLanguage
      outputLanguage (fun obs => obs.2.2) ε

/-- Straight-line extraction for the adaptive model on an indexed class of provers. The extractor
uses the world state after the chooser, interaction and verification. -/
noncomputable def adaptiveStraightLineOn {Adv : Type w}
    (world : StatefulOracle unifSpec ambient) (prover : Adv → AdaptiveProver ambient StmtIn
      protocol ProverOut)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    ExtractionInterface (V.adaptiveModelOn world prover embedding) WitIn where
  Ext := ULift.{w} (Extractor.StraightLine ambient protocol StmtIn WitIn WitOut)
  experiment E a :=
    letI : MeasurableSpace
      (StmtIn × Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
    𝒟[(world.prod (.fresh _)).experiment
      (V.adaptiveExtractionGame (fun stmt => (D stmt).reader) E.down (prover a) embedding)]
  cost _ _ := 0

/-- Straight-line extraction for all adaptive provers with fresh challenges. -/
noncomputable def adaptiveStraightLine (world : StatefulOracle unifSpec ambient)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    ExtractionInterface (V.adaptiveModel (ProverOut := ProverOut) world embedding) WitIn :=
  V.adaptiveStraightLineOn world id D embedding

/-- For a tagged prover that chooses its input purely, the joint distribution of the statement,
outcome and extraction result equals the non-adaptive extraction distribution tagged with that
statement. -/
theorem adaptiveStraightLineOn_ofProverStrategy_experiment (world : StatefulOracle unifSpec ambient)
    (readOut : StmtIn → Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn WitOut)
    (adv : Σ _ : StmtIn, ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    letI : MeasurableSpace
      (StmtIn × Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
    letI : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
    𝒟[(world.prod (.fresh _)).experiment
      (V.adaptiveExtractionGame readOut E (AdaptiveProver.ofProverStrategy adv) embedding)] =
      (𝒟[(world.prod (.fresh _)).experiment
        (extractionGame V (readOut adv.1) E adv.1 adv.2 embedding)]).map (Prod.mk adv.1) := by
  let : MeasurableSpace
    (StmtIn × Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
  rw [V.adaptiveExtractionGame_of_choose_eq_pure _ _ _ adv.1 () rfl embedding,
    StatefulOracle.experiment_map,
    evalDist_map _ measurable_from_top]
  rfl

/-- A fixed straight-line extractor preserves the joint distribution of statement and outcome for
the given class of adaptive provers. The probability of a valid decoded
output witness and no valid extracted input witness is at most `ε`. Both the validity judgement and
the extraction game select the decoder at the chosen statement. -/
abbrev knowledgeSoundnessWithExtractor {Adv : Type w}
    (world : StatefulOracle unifSpec ambient) (prover : Adv → AdaptiveProver ambient StmtIn
      protocol ProverOut)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn WitOut) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    Prop :=
  AdversaryModel.knowledgeSoundnessWithExtractor _ inputRelation outputRelation (fun stmt =>
    (D stmt).judgement)
    (V.adaptiveStraightLineOn world prover D embedding) ⟨E⟩ ε

/-- One straight-line extractor achieves error at most `ε` for every prover in the given adaptive
class, preserving the joint distribution of statement and outcome. Both the validity judgement and
the extraction game select the decoder at the chosen statement. -/
abbrev knowledgeSoundness {Adv : Type w}
    (world : StatefulOracle unifSpec ambient) (prover : Adv → AdaptiveProver ambient StmtIn
      protocol ProverOut)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    Prop :=
  AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun stmt => (D stmt).judgement)
    (V.adaptiveStraightLineOn world prover D embedding) ε

/-- Knowledge soundness against tagged pure choosers is non-adaptive straight-line knowledge
soundness at the given prover output type. Both notions choose an extractor before the prover. -/
theorem knowledgeSoundness_ofProverStrategy_iff_nonAdaptiveKnowledgeSoundness
    (world : StatefulOracle unifSpec ambient) (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.knowledgeSoundness world AdaptiveProver.ofProverStrategy inputRelation outputRelation
        (fun _ => D) ε embedding ↔
      V.nonAdaptiveKnowledgeSoundness (world.prod (.fresh _)) inputRelation outputRelation D ε
        embedding lawful injective := by
  let adaptive := V.adaptiveStraightLineOn (WitIn := WitIn) world
    AdaptiveProver.ofProverStrategy (fun _ => D) embedding
  let nonAdaptive := nonAdaptiveStraightLine WitIn V (world.prod (.fresh _)) D
    embedding lawful injective
  let Ext := Extractor.StraightLine ambient protocol StmtIn WitIn WitOut
  change (∃ E : ULift Ext,
      AdversaryModel.knowledgeSoundnessWithExtractor _ inputRelation outputRelation
        (fun _ => D.judgement) adaptive E ε) ↔
    (∃ E : Ext,
      AdversaryModel.knowledgeSoundnessWithExtractor _ inputRelation outputRelation
        (fun _ => D.judgement) nonAdaptive E ε)
  rw [ULift.exists]
  apply exists_congr
  intro E
  unfold AdversaryModel.knowledgeSoundnessWithExtractor
  apply forall_congr'
  intro adv
  dsimp only [adaptive, nonAdaptive, adaptiveStraightLineOn, nonAdaptiveStraightLine,
    ExtractionInterface.ofFamily]
  rw [V.adaptiveStraightLineOn_ofProverStrategy_experiment world (fun _ => D.reader) E adv
    embedding]
  rw [V.adaptiveModelOn_ofProverStrategy_outcome world adv embedding]
  rfl

/-- Knowledge soundness against every adaptive prover, with a decoder that does not depend on the
statement, implies non-adaptive straight-line knowledge soundness with the same error. The
non-adaptive side pairs the world oracle `world` with fresh uniform challenges, and the embedding
must be lawful and injective.

The statement only relates two existential predicates. The proof reuses the adaptive extractor:
a prover for a fixed statement is an adaptive prover whose chooser returns that statement without
a query, and the extractor then sees an empty chooser log. -/
theorem nonAdaptiveKnowledgeSoundness_of_knowledgeSoundness
    {world : StatefulOracle unifSpec ambient} {inputRelation : Set (StmtIn × WitIn)}
    {outputRelation : Set (StmtOut × DecodedWit)}
    {D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      StmtOut DecodedWit}
    {ε : ℝ≥0∞} {embedding : verifierSpec ⊂ₒ ambient}
    (h : V.knowledgeSoundness world (fun a : AdaptiveProver ambient StmtIn protocol ProverOut => a)
      inputRelation outputRelation (fun _ => D) ε embedding)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.nonAdaptiveKnowledgeSoundness (world.prod (.fresh _)) inputRelation outputRelation D ε
      embedding lawful injective := by
  obtain ⟨⟨E⟩, hE⟩ := h
  exact (V.knowledgeSoundness_ofProverStrategy_iff_nonAdaptiveKnowledgeSoundness world
    inputRelation outputRelation D ε embedding lawful injective).mp
      ⟨⟨E⟩, fun adv => hE (AdaptiveProver.ofProverStrategy adv)⟩

end Model

end Verifier

/-- Adaptive soundness with the identity embedding of the verifier's oracles implies non-adaptive
soundness with the same error for the oracle `world.prod (.fresh _)`, which pairs the world oracle
`world` with fresh uniform challenges. A prover for a fixed statement is an adaptive prover whose
chooser returns that statement without a query. -/
theorem Verifier.nonAdaptiveSoundness_of_soundness
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    {V : Verifier ambient protocol StmtIn StmtOut}
    {world : StatefulOracle unifSpec ambient} {inputLanguage : Set StmtIn}
    {outputLanguage : Set StmtOut} {ε : ℝ≥0∞}
    (h : V.soundness world inputLanguage outputLanguage ε) :
    V.nonAdaptiveSoundness (world.prod (.fresh _)) inputLanguage outputLanguage ε := by
  rw [Verifier.nonAdaptiveSoundness_iff]
  intro ProverOut stmt hstmt prover
  let : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  let : MeasurableSpace (StmtIn × Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  have bound := h ProverOut (AdaptiveProver.ofProverStrategy ⟨stmt, prover⟩)
  have hrun := V.adaptiveRun_of_choose_eq_pure (ProverOut := ProverOut)
    (AdaptiveProver.ofProverStrategy ⟨stmt, prover⟩) stmt () rfl (OracleSpec.SubSpec.identity _)
  rw [adaptiveModel_outcome, hrun, StatefulOracle.experiment_map,
    evalDist_map _ measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top] at bound
  refine le_trans (le_of_eq ?_) bound
  congr 1
  ext ⟨tr, out, decision⟩
  simp [hstmt]

end Interactive
