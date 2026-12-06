/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.KnowledgeSoundness
public import ArkLib.Interactive.Security.Soundness

/-!
# Adaptive provers with fresh challenges

An adaptive prover queries its private coins and the world to choose the input statement, then
interacts with the verifier. The two stages use the same world state. Straight-line extraction also
sees the chooser's world queries.

The restriction to pure choosers recovers the tagged classical model and extraction interface.
-/

@[expose] public section

universe w

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec MeasureTheory
open scoped ENNReal

/-- A prover that chooses the input statement before interacting. -/
structure AdaptiveProver {ι : Type} (ambient : OracleSpec ι) (StmtIn : Type)
    (protocol : Protocol) (ProverOut : Transcript protocol → Type) where
  /-- The prover's private state after choosing a statement. -/
  State : Type
  /-- Choose a statement and an initial prover state using private coins and world queries. -/
  choose : OracleComp (unifSpec + ambient) (StmtIn × State)
  /-- Interact on the chosen statement using the state returned by `choose`. -/
  prover : StmtIn → State → ProverStrategy (unifSpec + ambient) protocol ProverOut

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {StmtIn : Type} {protocol : Protocol} {StmtOut : Path protocol → Type} {ProverOut WitOut :
    Transcript protocol → Type}
  {WitIn : StmtIn → Type}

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
    (readWitness : StmtIn → Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol WitIn WitOut) (adv : AdaptiveProver ambient StmtIn
      protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (Σ stmt, Outcome plainRoles protocol ProverOut StmtOut × Option (WitIn stmt)) := do
  let ((stmt, state), chooseLog) ←
    (simulateQ QueryImpl.proverWithCoins adv.choose).withWorldQueryLog
  let ext : Extractor.StraightLine ambient protocol WitIn WitOut :=
    fun x tr out proveLog verifyLog => E x tr out (chooseLog ++ proveLog) verifyLog
  Sigma.mk stmt <$> extractionGame V (readWitness stmt) ext stmt (adv.prover stmt state) embedding

/-- A pure chooser adds no entries to the extractor's logs. The game is the tagged classical
extraction game. -/
theorem adaptiveExtractionGame_of_choose_eq_pure
    (readWitness : StmtIn → Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol WitIn WitOut) (adv : AdaptiveProver ambient StmtIn
      protocol ProverOut)
    (stmt : StmtIn) (state : adv.State) (h : adv.choose = pure (stmt, state))
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.adaptiveExtractionGame readWitness E adv embedding = Sigma.mk stmt <$>
      extractionGame V (readWitness stmt) E stmt (adv.prover stmt state) embedding := by
  simp only [adaptiveExtractionGame, h, simulateQ_pure, OracleComp.withWorldQueryLog_eq,
    OracleComp.withQueryLog_pure, LawfulApplicative.map_pure]
  rfl

section Model

variable [MeasurableSpace StmtIn] [MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]

/-- The adaptive model on an indexed class of provers. The chooser and the interaction share the
world state. The challenge oracle samples each challenge independently. -/
noncomputable def adaptiveModelOn {Adv : Type w}
    (world : StatefulOracle unifSpec ambient) (prover : Adv → AdaptiveProver ambient StmtIn
      protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    AdversaryModel StmtIn (Outcome plainRoles protocol ProverOut StmtOut) where
  Adv := Adv
  outcome a := 𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun (prover a) embedding)]
  mass_le_one _ := evalDist_apply_univ_le_one _

/-- The model of all adaptive provers with fresh challenges. -/
noncomputable def adaptiveModel (world : StatefulOracle unifSpec ambient)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    AdversaryModel StmtIn (Outcome plainRoles protocol ProverOut StmtOut) :=
  V.adaptiveModelOn world (fun a : AdaptiveProver ambient StmtIn protocol ProverOut => a) embedding

private theorem adaptiveModelOn_ofProverStrategy_outcome (world : StatefulOracle unifSpec ambient)
    (adv : Σ _ : StmtIn, ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient) :
    (V.adaptiveModelOn world AdaptiveProver.ofProverStrategy embedding).outcome adv =
      (𝒟[(world.prod (.fresh _)).experiment
        (V.runWithCoins adv.1 adv.2 embedding)]).map (Prod.mk adv.1) := by
  change 𝒟[(world.prod (.fresh _)).experiment
    (V.adaptiveRun (AdaptiveProver.ofProverStrategy adv) embedding)] = _
  rw [V.adaptiveRun_of_choose_eq_pure _ adv.1 () rfl embedding, StatefulOracle.experiment_map,
    evalDist_map _ measurable_prodMk_left]
  rfl

/-- The adaptive model restricted to tagged provers that choose their input purely equals
the classical model with the same world oracle and fresh challenges. -/
theorem adaptiveModelOn_ofProverStrategy_eq_classicalModel (world : StatefulOracle unifSpec ambient)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    (V.adaptiveModelOn world (AdaptiveProver.ofProverStrategy (ProverOut := ProverOut)) embedding) =
      V.classicalModel (world.prod (.fresh _)) embedding lawful injective := by
  unfold adaptiveModelOn classicalModel AdversaryModel.ofFamily
  congr 1
  exact funext fun adv => V.adaptiveModelOn_ofProverStrategy_outcome world adv embedding

/-- Soundness against tagged pure choosers is classical soundness at the given prover output
type. -/
theorem soundness_adaptiveModelOn_ofProverStrategy_iff [DiscreteMeasurableSpace StmtIn]
    [DiscreteMeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut)]
    (world : StatefulOracle unifSpec ambient)
    (inputLanguage : Set StmtIn) (outputLanguage : (path : Path protocol) → Set (StmtOut path))
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    AdversaryModel.soundness
      (V.adaptiveModelOn world (AdaptiveProver.ofProverStrategy (ProverOut := ProverOut)) embedding)
        inputLanguage outputLanguage (fun obs => Generic.Transcript.path obs.1)
          (fun obs => obs.2.2) ε ↔
      AdversaryModel.soundness (V.classicalModel (ProverOut := ProverOut) (world.prod (.fresh _))
        embedding lawful injective) inputLanguage outputLanguage
          (fun obs => Generic.Transcript.path obs.1)
        (fun obs => obs.2.2) ε := by
  rw [V.adaptiveModelOn_ofProverStrategy_eq_classicalModel world embedding lawful injective]

variable [∀ stmt, MeasurableSpace (WitIn stmt)]

/-- Straight-line extraction for the adaptive model on an indexed class of provers. The extractor
uses the world state after the chooser, interaction and verification. -/
noncomputable def adaptiveStraightLineOn {Adv : Type w}
    (world : StatefulOracle unifSpec ambient) (prover : Adv → AdaptiveProver ambient StmtIn
      protocol ProverOut)
    {outputRelation : Relation.Family (Path protocol) StmtOut}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) outputRelation)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    ExtractionInterface (V.adaptiveModelOn world prover embedding) WitIn where
  Ext := ULift.{w} (Extractor.StraightLine ambient protocol WitIn WitOut)
  experiment E a := 𝒟[(world.prod (.fresh _)).experiment
    (V.adaptiveExtractionGame (fun stmt => (D stmt).reader) E.down (prover a) embedding)]
  cost _ _ := 0

/-- Straight-line extraction for all adaptive provers with fresh challenges. -/
noncomputable def adaptiveStraightLine (world : StatefulOracle unifSpec ambient)
    {outputRelation : Relation.Family (Path protocol) StmtOut}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) outputRelation)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    ExtractionInterface (V.adaptiveModel (ProverOut := ProverOut) world embedding) WitIn :=
  V.adaptiveStraightLineOn world id D embedding

omit [MeasurableSpace StmtIn] in
/-- For a tagged prover that chooses its input purely, the joint distribution of the statement,
outcome and extraction result equals the classical extraction distribution tagged with that
statement. -/
theorem adaptiveStraightLineOn_ofProverStrategy_experiment (world : StatefulOracle unifSpec ambient)
    (readWitness : StmtIn → Extractor.OutputReader (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (StmtOut := StmtOut))
    (E : Extractor.StraightLine ambient protocol WitIn WitOut)
    (adv : Σ _ : StmtIn, ProverStrategy (unifSpec + ambient) protocol ProverOut)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    𝒟[(world.prod (.fresh _)).experiment
      (V.adaptiveExtractionGame readWitness E (AdaptiveProver.ofProverStrategy adv) embedding)] =
      (𝒟[(world.prod (.fresh _)).experiment
        (extractionGame V (readWitness adv.1) E adv.1 adv.2 embedding)]).map (Sigma.mk adv.1) := by
  rw [V.adaptiveExtractionGame_of_choose_eq_pure _ _ _ adv.1 () rfl embedding,
    StatefulOracle.experiment_map,
    evalDist_map _ (ExtractionInterface.measurableEmbedding_sigmaMk _).measurable]
  rfl

/-- A fixed straight-line extractor preserves the joint distribution of statement and outcome for
the given class of adaptive provers. The probability of a valid decoded
output witness and no valid extracted input witness is at most `ε`. Both the validity judgement and
the extraction game select the decoder at the chosen statement. -/
abbrev adaptiveKnowledgeSoundnessWith {Adv : Type w} [DiscreteMeasurableSpace StmtIn]
    [DiscreteMeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut)]
    (world : StatefulOracle unifSpec ambient) (prover : Adv → AdaptiveProver ambient StmtIn
      protocol ProverOut)
    (inputRelation : Relation StmtIn) (outputRelation : Relation.Family
      (Path protocol) StmtOut)
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) outputRelation)
    (E : Extractor.StraightLine ambient protocol inputRelation.Witness WitOut) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    Prop :=
  AdversaryModel.knowledgeSoundnessWith _ inputRelation outputRelation (fun stmt =>
    (D stmt).judgement)
    (V.adaptiveStraightLineOn world prover D embedding) ⟨E⟩ ε

/-- One straight-line extractor achieves error at most `ε` for every prover in the given adaptive
class, preserving the joint distribution of statement and outcome. Both the validity judgement and
the extraction game select the decoder at the chosen statement. -/
abbrev adaptiveKnowledgeSoundness {Adv : Type w} [DiscreteMeasurableSpace StmtIn]
    [DiscreteMeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut)]
    (world : StatefulOracle unifSpec ambient) (prover : Adv → AdaptiveProver ambient StmtIn
      protocol ProverOut)
    (inputRelation : Relation StmtIn) (outputRelation : Relation.Family
      (Path protocol) StmtOut)
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) outputRelation)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    Prop :=
  AdversaryModel.knowledgeSoundness _ inputRelation outputRelation (fun stmt => (D stmt).judgement)
    (V.adaptiveStraightLineOn world prover D embedding) ε

/-- Knowledge soundness against tagged pure choosers is classical straight-line knowledge
soundness at the given prover output type. Both notions choose an extractor before the prover. -/
theorem knowledgeSoundness_adaptiveStraightLineOn_ofProverStrategy_iff
    [DiscreteMeasurableSpace StmtIn]
    [DiscreteMeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut)]
    (world : StatefulOracle unifSpec ambient) (inputRelation : Relation StmtIn)
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)]
    (outputRelation : Relation.Family (Path protocol) StmtOut)
    (D : Extractor.OutputDecoder (roles := plainRoles) (ProverOut := ProverOut) (WitOut := WitOut)
      outputRelation)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec ambient embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.adaptiveKnowledgeSoundness world AdaptiveProver.ofProverStrategy inputRelation outputRelation
        (fun _ => D) ε embedding ↔
      V.classicalKnowledgeSoundness (world.prod (.fresh _)) inputRelation outputRelation D ε
        embedding lawful injective := by
  let adaptive := V.adaptiveStraightLineOn (WitIn := inputRelation.Witness) world
    AdaptiveProver.ofProverStrategy (fun _ => D) embedding
  let classical := classicalStraightLine inputRelation.Witness V (world.prod (.fresh _)) D
    embedding lawful injective
  let Ext := Extractor.StraightLine ambient protocol inputRelation.Witness WitOut
  change (∃ E : ULift Ext,
      AdversaryModel.knowledgeSoundnessWith _ inputRelation outputRelation (fun _ => D.judgement)
        adaptive E ε) ↔
    (∃ E : Ext,
      AdversaryModel.knowledgeSoundnessWith _ inputRelation outputRelation (fun _ => D.judgement)
        classical E ε)
  rw [ULift.exists]
  apply exists_congr
  intro E
  unfold AdversaryModel.knowledgeSoundnessWith
  apply forall_congr'
  intro adv
  dsimp only [adaptive, classical, adaptiveStraightLineOn, classicalStraightLine,
    ExtractionInterface.ofFamily]
  rw [V.adaptiveStraightLineOn_ofProverStrategy_experiment world (fun _ => D.reader) E adv
    embedding]
  rw [V.adaptiveModelOn_ofProverStrategy_outcome world adv embedding]
  rfl

end Model

end Verifier

end Interactive
