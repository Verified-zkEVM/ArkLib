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

For query-bounded security, `AdaptiveProver.program` combines the chooser and the interaction.
`BoundedAdaptiveProver` charges only selected world queries. `Verifier.boundedSoundness` fixes
a budget, while `Verifier.boundedKnowledgeSoundness` requires one extractor across budgets.
[ChiesaYogev2024, §24.3] proves adaptive soundness by reduction to the oracle protocol.
The extension to knowledge soundness is part of ArkLib #1876.

Each adaptive notion implies its non-adaptive counterpart with the same world, fresh uniform
challenges and error `ε`. The knowledge implication assumes security against every adaptive prover
and a decoder independent of the statement. A prover for a fixed statement can choose it without
any query. ArkLib proves no converse.

For a verifier over a smaller oracle specification, apply the notions to `V.liftWorld embedding`.
Lifting preserves the adaptive run and the extraction game, including the chooser's queries.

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
  {StmtIn : Type} {protocol : ProtocolSpec} {StmtOut : Type} {ProverOut :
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

/-- Run the chooser and all prover moves against the challenge sampler. Stopping before the
decision separates the prover's query budget from the verifier's cost. -/
def AdaptiveProver.program (adv : AdaptiveProver ambient StmtIn protocol ProverOut) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (StmtIn × (tr : Transcript protocol) × ProverOut tr) := do
  let (stmt, state) ← simulateQ QueryImpl.proverWithCoins adv.choose
  let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocol
    ((adv.prover stmt state).simulate QueryImpl.proverWithCoins)
    (sampler plainRoles protocol QueryImpl.challengeWithCoins)
  return (stmt, ⟨tr, out⟩)

/-- Extend a world query selector to the three slots of the interaction. Neither private
coins nor challenges consume the prover's budget. -/
def AdaptiveProver.worldSelector (counts : ι → Prop) : ℕ ⊕ (ι ⊕ κ) → Prop
  | .inr (.inl query) => counts query
  | _ => False

/-- A decidable world selector lets the query counter classify every interaction query. -/
instance (counts : ι → Prop) [DecidablePred counts] :
    DecidablePred (AdaptiveProver.worldSelector (κ := κ) counts)
  | .inl _ => isFalse id
  | .inr (.inl query) => inferInstanceAs (Decidable (counts query))
  | .inr (.inr _) => isFalse id

/-- Adaptive provers that make at most `queryBound` selected world queries on every execution,
including queries used to choose the statement or compute the final output. -/
abbrev BoundedAdaptiveProver (ambient : OracleSpec ι) (StmtIn : Type) (protocol : ProtocolSpec)
    (ProverOut : Transcript protocol → Type) (counts : ι → Prop) [DecidablePred counts]
    (queryBound : ℕ) :=
  {adv : AdaptiveProver ambient StmtIn protocol ProverOut //
    IsQueryBoundP adv.program (AdaptiveProver.worldSelector counts) queryBound}

namespace Verifier

section Embedded

variable (V : Verifier verifierSpec protocol StmtIn StmtOut)

/-- Choose the input statement and then play the protocol, preserving the chooser's world state. -/
def adaptiveRun (adv : AdaptiveProver ambient StmtIn protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (StmtIn × Outcome plainRoles protocol ProverOut StmtOut) := do
  let (stmt, state) ← simulateQ QueryImpl.proverWithCoins adv.choose
  Prod.mk stmt <$> V.runWithCoins stmt (adv.prover stmt state) embedding

/-- The adaptive run first executes the entire budgeted prover program, then answers the
verifier's decision queries in the same world. -/
theorem adaptiveRun_eq_program (adv : AdaptiveProver ambient StmtIn protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.adaptiveRun adv embedding = (do
      let (stmt, ⟨tr, out⟩) ← adv.program
      let verdict ← simulateQ QueryImpl.verifierWithCoins
        ((V.liftWorld embedding).verify stmt tr).run
      pure (stmt, ⟨tr, out, verdict⟩)) := by
  simp only [adaptiveRun, runWithCoins, AdaptiveProver.program, _root_.map_bind,
    LawfulApplicative.map_pure, bind_assoc, LawfulMonad.pure_bind]

/-- Lifting the verifier leaves the chooser and its state unchanged. -/
theorem adaptiveRun_liftWorld (embedding : verifierSpec ⊂ₒ ambient)
    (adv : AdaptiveProver ambient StmtIn protocol ProverOut) :
    (V.liftWorld embedding).adaptiveRun adv = V.adaptiveRun adv embedding := by
  simp only [adaptiveRun, runWithCoins_liftWorld]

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
      (DecodedWit := DecodedWit) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (adv : AdaptiveProver ambient StmtIn protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (StmtIn × Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := do
  let ((stmt, state), chooseLog) ←
    (simulateQ QueryImpl.proverWithCoins adv.choose).withWorldQueryLog
  let ext : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit :=
    fun x tr out proveLog verifyLog => E x tr out (chooseLog ++ proveLog) verifyLog
  Prod.mk stmt <$> extractionGame V (readOut stmt) ext stmt (adv.prover stmt state) embedding

/-- The adaptive extractor sees the chooser log once, followed by the successive message
segments and the final remainder. The verifier log stays unchanged. -/
theorem adaptiveExtractionGame_eq_segments
    (readOut : StmtIn → Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (DecodedWit := DecodedWit) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (adv : AdaptiveProver ambient StmtIn protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.adaptiveExtractionGame readOut E adv embedding = (do
      let ((stmt, state), chooseLog) ←
        (simulateQ QueryImpl.proverWithCoins adv.choose).withWorldQueryLog
      Prod.mk stmt <$> (do
        let (obs, segments, verifyLog) ←
          (V.liftWorld embedding).runWithProverLogSegments stmt (adv.prover stmt state)
        Prod.mk obs <$> (match h : obs.2.2 with
          | none => pure none
          | some t => (readOut stmt obs t h).elim (pure none) (fun out =>
              OracleComp.liftComp (E stmt obs.1 out (chooseLog ++ segments.concat) verifyLog).run
                (unifSpec + (ambient + challengeSpec plainRoles protocol)))))) := by
  simp only [adaptiveExtractionGame, extractionGame, ← runWithProverLogSegments_concat,
    bind_map_left]
  rfl

/-- Lifting the verifier preserves the adaptive extraction game, including the chooser's log
and the verifier's log. -/
theorem adaptiveExtractionGame_liftWorld (embedding : verifierSpec ⊂ₒ ambient)
    (readOut : StmtIn → Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (DecodedWit := DecodedWit) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (adv : AdaptiveProver ambient StmtIn protocol ProverOut) :
    (V.liftWorld embedding).adaptiveExtractionGame readOut E adv =
      V.adaptiveExtractionGame readOut E adv embedding := by
  simp only [adaptiveExtractionGame, extractionGame_liftWorld]

/-- A pure chooser adds no entries to the extractor's logs. The game is the tagged non-adaptive
extraction game. -/
theorem adaptiveExtractionGame_of_choose_eq_pure
    (readOut : StmtIn → Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (DecodedWit := DecodedWit) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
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

/-- Straight-line extraction for the adaptive model on an indexed class of provers. The extractor
uses the world state after the chooser, interaction and verification. -/
noncomputable def adaptiveStraightLineOn {Adv : Type w}
    (world : StatefulOracle unifSpec ambient) (prover : Adv → AdaptiveProver ambient StmtIn
      protocol ProverOut)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    ExtractionInterface (V.adaptiveModelOn world prover embedding) WitIn where
  Ext := ULift.{w} (Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
  experiment E a :=
    letI : MeasurableSpace
      (StmtIn × Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := ⊤
    𝒟[(world.prod (.fresh _)).experiment
      (V.adaptiveExtractionGame (fun stmt => (D stmt).witness) E.down (prover a) embedding)]
  cost _ _ := 0

/-- Straight-line extraction for all adaptive provers with fresh challenges. -/
noncomputable def adaptiveStraightLine (world : StatefulOracle unifSpec ambient)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    ExtractionInterface (V.adaptiveModel (ProverOut := ProverOut) world embedding) WitIn :=
  V.adaptiveStraightLineOn world id D embedding

/-- For a tagged prover that chooses its input purely, the joint distribution of the statement,
outcome and extraction result equals the non-adaptive extraction distribution tagged with that
statement. -/
theorem adaptiveStraightLineOn_ofProverStrategy_experiment (world : StatefulOracle unifSpec ambient)
    (readOut : StmtIn → Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (DecodedWit := DecodedWit) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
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

private theorem taggedKnowledge_iff
    (world : StatefulOracle unifSpec ambient) (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (ε : ℝ≥0∞) (embedding : verifierSpec ⊂ₒ ambient)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding)
    (injective : Function.Injective embedding.onQuery) :
    AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
        (V.adaptiveStraightLineOn world AdaptiveProver.ofProverStrategy (fun _ => D) embedding)
        ε ↔
      AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
        (nonAdaptiveStraightLine WitIn V (world.prod (.fresh _)) D embedding lawful injective)
        ε := by
  let adaptive := V.adaptiveStraightLineOn (WitIn := WitIn) world
    AdaptiveProver.ofProverStrategy (fun _ => D) embedding
  let nonAdaptive := nonAdaptiveStraightLine WitIn V (world.prod (.fresh _)) D
    embedding lawful injective
  let Ext := Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit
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
  rw [V.adaptiveStraightLineOn_ofProverStrategy_experiment world (fun _ => D.witness) E adv
    embedding]
  rw [V.adaptiveModelOn_ofProverStrategy_outcome world adv embedding]
  rfl

private theorem nonAdaptiveKnowledge_of_adaptive
    {world : StatefulOracle unifSpec ambient} {inputRelation : Set (StmtIn × WitIn)}
    {outputRelation : Set (StmtOut × DecodedWit)}
    {D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit}
    {ε : ℝ≥0∞} (embedding : verifierSpec ⊂ₒ ambient)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding)
    (injective : Function.Injective embedding.onQuery)
    (h : AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
      (V.adaptiveStraightLineOn world (fun a : AdaptiveProver ambient StmtIn protocol ProverOut =>
        a) (fun _ => D) embedding) ε) :
    AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun _ => D.judgement)
      (nonAdaptiveStraightLine WitIn V (world.prod (.fresh _)) D embedding lawful injective)
      ε := by
  obtain ⟨⟨E⟩, hE⟩ := h
  exact (V.taggedKnowledge_iff world
    inputRelation outputRelation D ε embedding lawful injective).mp
      ⟨⟨E⟩, fun adv => hE (AdaptiveProver.ofProverStrategy adv)⟩

end Model

end Embedded

variable (V : Verifier ambient protocol StmtIn StmtOut)
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]

/-- Soundness of a plain verifier against every adaptive prover: `AdversaryModel.soundness` for
the adaptive model `V.adaptiveModel world`, for every prover output type `ProverOut`.

Each prover chooses the input statement with private coins and world queries before it
interacts. The world oracle `world` answers world queries in both stages, and each challenge is
drawn fresh and uniform. The probability that the chosen statement is outside `inputLanguage` and
the verifier accepts with an output in `outputLanguage` is at most `ε`.

The textbook definition for interactive proofs [ChiesaYogev2024, Definition 13.1.2] fixes the
statement. ArkLib states it as `Verifier.nonAdaptiveSoundness`.
`Verifier.nonAdaptiveSoundness_of_soundness` gives this bound with the same world, fresh uniform
challenges and the same error. -/
abbrev soundness (world : StatefulOracle unifSpec ambient)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut) (ε : ℝ≥0∞) : Prop :=
  ∀ ProverOut : Transcript protocol → Type,
    (V.adaptiveModel (ProverOut := ProverOut) world).soundness inputLanguage
      outputLanguage (fun obs => obs.2.2) ε

/-- A fixed straight-line extractor preserves the joint distribution of statement and outcome for
the given class of adaptive provers. The probability of a valid decoded
output witness and no valid extracted input witness is at most `ε`. Both the validity judgement and
the extraction game select the decoder at the chosen statement. -/
abbrev knowledgeSoundnessWithExtractor {Adv : Type w}
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (prover : Adv → AdaptiveProver ambient StmtIn protocol ProverOut)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  AdversaryModel.knowledgeSoundnessWithExtractor _ inputRelation outputRelation (fun stmt =>
    (D stmt).judgement)
    (V.adaptiveStraightLineOn world prover D) ⟨E⟩ ε

/-- One straight-line extractor achieves error at most `ε` for every prover in the given adaptive
class, preserving the joint distribution of statement and outcome. Both the validity judgement and
the extraction game select the decoder at the chosen statement. -/
abbrev knowledgeSoundness {Adv : Type w}
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (prover : Adv → AdaptiveProver ambient StmtIn protocol ProverOut)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (ε : ℝ≥0∞) : Prop :=
  AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun stmt => (D stmt).judgement)
    (V.adaptiveStraightLineOn world prover D) ε

section Bounded

variable (world : StatefulOracle unifSpec ambient) (counts : ι → Prop) [DecidablePred counts]

/-- For every output family and every adaptive prover within budget, the probability of choosing
a false input and receiving an accepted output in the language is at most `ε`. -/
def boundedSoundness (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ ProverOut : Transcript protocol → Type,
    AdversaryModel.soundness
      (V.adaptiveModelOn world (fun adv : BoundedAdaptiveProver ambient StmtIn protocol
        ProverOut counts queryBound => adv.val))
      inputLanguage outputLanguage (fun obs => obs.2.2) ε

/-- For every adaptive prover within budget, `E` preserves the statement and outcome distribution.
The probability of a valid decoded output without a valid extracted input witness is at most
`ε`. The decoder can depend on the chosen statement. -/
def boundedKnowledgeSoundnessWithExtractor (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × DecodedWit)) (queryBound : ℕ)
    (decoder : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞) : Prop :=
  V.knowledgeSoundnessWithExtractor world inputRelation outputRelation
    (fun adv : BoundedAdaptiveProver ambient StmtIn protocol ProverOut counts queryBound => adv.val)
    decoder E ε

/-- A single extractor achieves `error queryBound` at every prover budget. The query restriction
applies to the prover alone. -/
def boundedKnowledgeSoundness (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × DecodedWit))
    (decoder : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (error : ℕ → ℝ≥0∞) : Prop :=
  ∃ E, ∀ queryBound, V.boundedKnowledgeSoundnessWithExtractor world counts inputRelation
    outputRelation queryBound decoder E (error queryBound)

variable {V world counts} {inputLanguage : Set StmtIn} {outputLanguage : Set StmtOut}
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {decoder : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
    StmtOut DecodedWit}
  {E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit}
  {bound smaller : ℕ} {ε δ : ℝ≥0∞}

/-- A smaller query budget and a larger error preserve adaptive soundness. -/
theorem boundedSoundness.mono
    (h : V.boundedSoundness world counts inputLanguage outputLanguage bound ε)
    (hbound : smaller ≤ bound) (herr : ε ≤ δ) :
    V.boundedSoundness world counts inputLanguage outputLanguage smaller δ := by
  intro Out adv
  exact (h Out ⟨adv.val, adv.property.mono hbound⟩).trans herr

/-- Restricting the prover budget preserves the extractor and allows any larger error. -/
theorem boundedKnowledgeSoundnessWithExtractor.mono
    (h : V.boundedKnowledgeSoundnessWithExtractor world counts inputRelation outputRelation
      bound decoder E ε) (hbound : smaller ≤ bound) (herr : ε ≤ δ) :
    V.boundedKnowledgeSoundnessWithExtractor world counts inputRelation outputRelation
      smaller decoder E δ := by
  intro adv
  obtain ⟨hm, hc, hb⟩ := h ⟨adv.val, adv.property.mono hbound⟩
  exact ⟨hm, hc, hb.trans herr⟩

/-- Increasing the error pointwise preserves the single extractor for all budgets. -/
theorem boundedKnowledgeSoundness.mono {error larger : ℕ → ℝ≥0∞}
    (h : V.boundedKnowledgeSoundness world counts inputRelation outputRelation decoder error)
    (herr : ∀ budget, error budget ≤ larger budget) :
    V.boundedKnowledgeSoundness world counts inputRelation outputRelation decoder larger := by
  obtain ⟨extractor, hex⟩ := h
  exact ⟨extractor, fun budget =>
    boundedKnowledgeSoundnessWithExtractor.mono (hex budget) le_rfl (herr budget)⟩

variable (V counts)

/-- Soundness for all adaptive provers applies at every query budget with unchanged error. -/
theorem boundedSoundness_of_soundness (queryBound : ℕ)
    (h : V.soundness world inputLanguage outputLanguage ε) :
    V.boundedSoundness world counts inputLanguage outputLanguage queryBound ε :=
  fun Out adv => h Out adv.val

/-- A fixed extractor for all adaptive provers works at every selected query budget. -/
theorem boundedKnowledgeSoundnessWithExtractor_of_knowledgeSoundnessWithExtractor
    (queryBound : ℕ)
    (h : V.knowledgeSoundnessWithExtractor world inputRelation outputRelation
      (fun adv : AdaptiveProver ambient StmtIn protocol ProverOut => adv) decoder E ε) :
    V.boundedKnowledgeSoundnessWithExtractor world counts inputRelation outputRelation
      queryBound decoder E ε :=
  fun adv => h adv.val

/-- Unrestricted knowledge soundness gives a constant error function. The same extractor
works simultaneously for all bounded provers. -/
theorem boundedKnowledgeSoundness_of_knowledgeSoundness
    (h : V.knowledgeSoundness world inputRelation outputRelation
      (fun adv : AdaptiveProver ambient StmtIn protocol ProverOut => adv) decoder ε) :
    V.boundedKnowledgeSoundness world counts inputRelation outputRelation decoder (fun _ => ε) := by
  obtain ⟨⟨extractor⟩, hex⟩ := h
  exact ⟨extractor, fun _ adv => hex adv.val⟩

end Bounded

/-- Knowledge soundness against tagged pure choosers is non-adaptive straight-line knowledge
soundness at the given prover output type. Both notions choose an extractor before the prover. -/
theorem knowledgeSoundness_ofProverStrategy_iff_nonAdaptiveKnowledgeSoundness
    (world : StatefulOracle unifSpec ambient) (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × DecodedWit))
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (ε : ℝ≥0∞) :
    V.knowledgeSoundness world inputRelation outputRelation AdaptiveProver.ofProverStrategy
        (fun _ => D) ε ↔
      V.nonAdaptiveKnowledgeSoundness world inputRelation outputRelation D ε :=
  V.taggedKnowledge_iff world inputRelation outputRelation D ε
    (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _) Function.injective_id

/-- Knowledge soundness against every adaptive prover, with a decoder independent of the
statement, implies non-adaptive straight-line knowledge soundness with the same error. The
extractor sees an empty chooser log when the prover chooses a fixed statement without queries. -/
theorem nonAdaptiveKnowledgeSoundness_of_knowledgeSoundness
    {world : StatefulOracle unifSpec ambient} {inputRelation : Set (StmtIn × WitIn)}
    {outputRelation : Set (StmtOut × DecodedWit)}
    {D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit}
    {ε : ℝ≥0∞}
    (h : V.knowledgeSoundness world inputRelation outputRelation
      (fun a : AdaptiveProver ambient StmtIn protocol ProverOut => a) (fun _ => D) ε) :
    V.nonAdaptiveKnowledgeSoundness world inputRelation outputRelation D ε :=
  V.nonAdaptiveKnowledge_of_adaptive (OracleSpec.SubSpec.identity _)
    (OracleSpec.SubSpec.identity_lawful _) Function.injective_id h

end Verifier

/-- Lifting the verifier preserves the adaptive outcome and extraction distributions for each
prover, including the marginal on the statement and outcome. -/
theorem Verifier.knowledgeSoundnessWithExtractor_liftWorld_iff
    (V : Verifier verifierSpec protocol StmtIn StmtOut)
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)] {Adv : Type w}
    (world : StatefulOracle unifSpec ambient) (embedding : verifierSpec ⊂ₒ ambient)
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    (prover : Adv → AdaptiveProver ambient StmtIn protocol ProverOut)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine ambient protocol StmtIn WitIn DecodedWit) (ε : ℝ≥0∞) :
    (V.liftWorld embedding).knowledgeSoundnessWithExtractor world inputRelation outputRelation
        prover D E ε ↔
      AdversaryModel.knowledgeSoundnessWithExtractor _ inputRelation outputRelation
        (fun stmt => (D stmt).judgement) (V.adaptiveStraightLineOn world prover D embedding)
        ⟨E⟩ ε := by
  unfold Verifier.knowledgeSoundnessWithExtractor AdversaryModel.knowledgeSoundnessWithExtractor
  apply forall_congr'
  intro adv
  dsimp only [Verifier.adaptiveStraightLineOn, Verifier.adaptiveModelOn]
  rw [Verifier.adaptiveExtractionGame_liftWorld, Verifier.adaptiveRun_liftWorld]

/-- Adaptive soundness implies non-adaptive soundness with the same world, fresh uniform
challenges and error. A prover for a fixed statement can choose it without a query. -/
theorem Verifier.nonAdaptiveSoundness_of_soundness
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    {V : Verifier ambient protocol StmtIn StmtOut}
    {world : StatefulOracle unifSpec ambient} {inputLanguage : Set StmtIn}
    {outputLanguage : Set StmtOut} {ε : ℝ≥0∞}
    (h : V.soundness world inputLanguage outputLanguage ε) :
    V.nonAdaptiveSoundness world inputLanguage outputLanguage ε := by
  change V.nonAdaptiveSoundnessWithOracle (world.prod (.fresh _)) inputLanguage outputLanguage ε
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
