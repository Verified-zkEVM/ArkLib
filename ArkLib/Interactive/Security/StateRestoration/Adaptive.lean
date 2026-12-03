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
structure AdaptiveProver {ι : Type} (worldSpec : OracleSpec ι) (StmtIn : Type)
    (protocol : Protocol) (ProverOut : Transcript plainRoles protocol → Type) where
  /-- The prover's private state after choosing a statement. -/
  State : Type
  /-- Choose a statement and an initial prover state using private coins and world queries. -/
  choose : OracleComp (unifSpec + worldSpec) (StmtIn × State)
  /-- Interact on the chosen statement using the state returned by `choose`. -/
  prover : StmtIn → State → Prover plainRoles (unifSpec + worldSpec) protocol ProverOut

variable {ι κ : Type} {worldSpec : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {S : Type} {s : Protocol} {T : Path s → Type} {Out Wout : Transcript plainRoles s → Type}
  {Witness : S → Type}

/-- Interpret a tagged classical prover as an adaptive prover with a pure chooser. -/
def AdaptiveProver.ofProver
    (adv : Σ _ : S, Prover plainRoles (unifSpec + worldSpec) s Out) :
    AdaptiveProver worldSpec S s Out where
  State := Unit
  choose := pure (adv.1, ())
  prover := fun _ _ => adv.2

namespace Verifier

variable (V : Verifier verifierSpec s S T)

/-- Choose the input statement and then play the protocol, preserving the chooser's world state. -/
def adaptiveRun (adv : AdaptiveProver worldSpec S s Out)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (worldSpec + challengeSpec plainRoles s))
      (S × Outcome plainRoles s Out T) := do
  let (stmt, state) ← simulateQ QueryImpl.proverWithCoins adv.choose
  Prod.mk stmt <$> V.runWithCoins stmt (adv.prover stmt state) embedding

/-- A pure chooser makes no queries and gives the tagged run on its chosen statement. -/
theorem adaptiveRun_of_choose_eq_pure (adv : AdaptiveProver worldSpec S s Out)
    (stmt : S) (state : adv.State) (h : adv.choose = pure (stmt, state))
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.adaptiveRun adv embedding = Prod.mk stmt <$> V.runWithCoins stmt (adv.prover stmt state)
      embedding := by
  simp only [adaptiveRun, h, simulateQ_pure]
  rfl

/-- Run the adversary's chooser, the interaction and extraction. The game selects the output
reader at the chosen statement and prepends the chooser's world-query log to the prover's log
for the extractor. -/
def adaptiveExtractionGame
    (readOut : S → Extractor.OutputReader (l := plainRoles) (Out := Out) (Wout := Wout) (T := T))
    (E : Extractor.StraightLine worldSpec s Witness Wout) (adv : AdaptiveProver worldSpec S s Out)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    OracleComp (unifSpec + (worldSpec + challengeSpec plainRoles s))
      (Σ stmt, Outcome plainRoles s Out T × Option (Witness stmt)) := do
  let ((stmt, state), chooseLog) ←
    (simulateQ QueryImpl.proverWithCoins adv.choose).withWorldQueryLog
  let ext : Extractor.StraightLine worldSpec s Witness Wout :=
    fun x tr out proveLog verifyLog => E x tr out (chooseLog ++ proveLog) verifyLog
  Sigma.mk stmt <$> extractionGame V (readOut stmt) ext stmt (adv.prover stmt state) embedding

/-- A pure chooser adds no entries to the extractor's logs. The game is the tagged classical
extraction game. -/
theorem adaptiveExtractionGame_of_choose_eq_pure
    (readOut : S → Extractor.OutputReader (l := plainRoles) (Out := Out) (Wout := Wout) (T := T))
    (E : Extractor.StraightLine worldSpec s Witness Wout) (adv : AdaptiveProver worldSpec S s Out)
    (stmt : S) (state : adv.State) (h : adv.choose = pure (stmt, state))
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    V.adaptiveExtractionGame readOut E adv embedding = Sigma.mk stmt <$>
      extractionGame V (readOut stmt) E stmt (adv.prover stmt state) embedding := by
  simp only [adaptiveExtractionGame, h, simulateQ_pure, OracleComp.withWorldQueryLog_eq,
    OracleComp.withQueryLog_pure, LawfulApplicative.map_pure]
  rfl

section Model

variable [MeasurableSpace S] [MeasurableSpace (Outcome plainRoles s Out T)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)]

/-- The adaptive model on an indexed class of provers. The chooser and the interaction share the
world state. The challenge oracle samples each challenge independently. -/
noncomputable def adaptiveModelOn {Adv : Type w}
    (world : StatefulOracle unifSpec worldSpec) (prover : Adv → AdaptiveProver worldSpec S s Out)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    AdversaryModel S (Outcome plainRoles s Out T) where
  Adv := Adv
  outcome a := 𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun (prover a) embedding)]
  mass_le_one _ := evalDist_apply_univ_le_one _

/-- The model of all adaptive provers with fresh challenges. -/
noncomputable def adaptiveModel (world : StatefulOracle unifSpec worldSpec)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    AdversaryModel S (Outcome plainRoles s Out T) :=
  V.adaptiveModelOn world (fun a : AdaptiveProver worldSpec S s Out => a) embedding

private theorem adaptiveModelOn_ofProver_outcome (world : StatefulOracle unifSpec worldSpec)
    (adv : Σ _ : S, Prover plainRoles (unifSpec + worldSpec) s Out)
    (embedding : verifierSpec ⊂ₒ worldSpec) :
    (V.adaptiveModelOn world AdaptiveProver.ofProver embedding).outcome adv =
      (𝒟[(world.prod (.fresh _)).experiment
        (V.runWithCoins adv.1 adv.2 embedding)]).map (Prod.mk adv.1) := by
  change 𝒟[(world.prod (.fresh _)).experiment
    (V.adaptiveRun (AdaptiveProver.ofProver adv) embedding)] = _
  rw [V.adaptiveRun_of_choose_eq_pure _ adv.1 () rfl embedding, StatefulOracle.experiment_map,
    evalDist_map _ measurable_prodMk_left]
  rfl

/-- The adaptive model restricted to tagged provers that choose their input purely equals
the classical model with the same world oracle and fresh challenges. -/
theorem adaptiveModelOn_ofProver_eq_classicalModel (world : StatefulOracle unifSpec worldSpec)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec worldSpec embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    (V.adaptiveModelOn world (AdaptiveProver.ofProver (Out := Out)) embedding) =
      V.classicalModel (world.prod (.fresh _)) embedding lawful injective := by
  unfold adaptiveModelOn classicalModel AdversaryModel.ofFamily
  congr 1
  exact funext fun adv => V.adaptiveModelOn_ofProver_outcome world adv embedding

/-- Soundness against tagged pure choosers is classical soundness at the given prover output
type. -/
theorem soundness_adaptiveModelOn_ofProver_iff (world : StatefulOracle unifSpec worldSpec)
    (input : PromiseRelation S) (output : PromiseRelation.Family (Path s) T) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec worldSpec embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    AdversaryModel.soundness
      (V.adaptiveModelOn world (AdaptiveProver.ofProver (Out := Out)) embedding)
        input output (fun obs => Transcript.path obs.1) (fun obs => obs.2.2) ε ↔
      AdversaryModel.soundness (V.classicalModel (Out := Out) (world.prod (.fresh _))
        embedding lawful injective) input output (fun obs => Transcript.path obs.1)
        (fun obs => obs.2.2) ε := by
  rw [V.adaptiveModelOn_ofProver_eq_classicalModel world embedding lawful injective]

variable [∀ stmt, MeasurableSpace (Witness stmt)]

/-- Straight-line extraction for the adaptive model on an indexed class of provers. The extractor
uses the world state after the chooser, interaction and verification. -/
noncomputable def adaptiveStraightLineOn {Adv : Type w}
    (world : StatefulOracle unifSpec worldSpec) (prover : Adv → AdaptiveProver worldSpec S s Out)
    {output : PromiseRelation.Family (Path s) T}
    (D : S → Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout) output)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    ExtractionInterface (V.adaptiveModelOn world prover embedding) Witness where
  Ext := ULift.{w} (Extractor.StraightLine worldSpec s Witness Wout)
  experiment E a := 𝒟[(world.prod (.fresh _)).experiment
    (V.adaptiveExtractionGame (fun stmt => (D stmt).reader) E.down (prover a) embedding)]
  cost _ _ := 0

/-- Straight-line extraction for all adaptive provers with fresh challenges. -/
noncomputable def adaptiveStraightLine (world : StatefulOracle unifSpec worldSpec)
    {output : PromiseRelation.Family (Path s) T}
    (D : S → Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout) output)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    ExtractionInterface (V.adaptiveModel (Out := Out) world embedding) Witness :=
  V.adaptiveStraightLineOn world id D embedding

omit [MeasurableSpace S] in
/-- For a tagged prover that chooses its input purely, the joint law of the statement, outcome
and extraction result equals the classical extraction law tagged with that statement. -/
theorem adaptiveStraightLineOn_ofProver_experiment (world : StatefulOracle unifSpec worldSpec)
    (readOut : S → Extractor.OutputReader (l := plainRoles) (Out := Out) (Wout := Wout) (T := T))
    (E : Extractor.StraightLine worldSpec s Witness Wout)
    (adv : Σ _ : S, Prover plainRoles (unifSpec + worldSpec) s Out)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    𝒟[(world.prod (.fresh _)).experiment
      (V.adaptiveExtractionGame readOut E (AdaptiveProver.ofProver adv) embedding)] =
      (𝒟[(world.prod (.fresh _)).experiment
        (extractionGame V (readOut adv.1) E adv.1 adv.2 embedding)]).map (Sigma.mk adv.1) := by
  rw [V.adaptiveExtractionGame_of_choose_eq_pure _ _ _ adv.1 () rfl embedding,
    StatefulOracle.experiment_map,
    evalDist_map _ (ExtractionInterface.measurableEmbedding_sigmaMk _).measurable]
  rfl

/-- A fixed straight-line extractor preserves the joint law of statement and outcome for the given
class of adaptive provers. The probability of an admissible statement, a valid decoded output
witness and no valid extracted input witness is at most `ε`. Both the validity judgement and the
extraction game select the decoder at the chosen statement. -/
abbrev adaptiveKnowledgeSoundnessWith {Adv : Type w} [DiscreteMeasurableSpace S]
    (world : StatefulOracle unifSpec worldSpec) (prover : Adv → AdaptiveProver worldSpec S s Out)
    (input : PromiseRelation S) (output : PromiseRelation.Family (Path s) T)
    [∀ stmt, MeasurableSpace (input.Witness stmt)]
    (D : S → Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout) output)
    (E : Extractor.StraightLine worldSpec s input.Witness Wout) (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    Prop :=
  AdversaryModel.knowledgeSoundnessWith _ input output (fun stmt => (D stmt).judgement)
    (V.adaptiveStraightLineOn world prover D embedding) ⟨E⟩ ε

/-- One straight-line extractor achieves error at most `ε` for every prover in the given adaptive
class, preserving the joint law of statement and outcome. Both the validity judgement and the
extraction game select the decoder at the chosen statement. -/
abbrev adaptiveKnowledgeSoundness {Adv : Type w} [DiscreteMeasurableSpace S]
    (world : StatefulOracle unifSpec worldSpec) (prover : Adv → AdaptiveProver worldSpec S s Out)
    (input : PromiseRelation S) (output : PromiseRelation.Family (Path s) T)
    [∀ stmt, MeasurableSpace (input.Witness stmt)]
    (D : S → Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout) output)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    Prop :=
  AdversaryModel.knowledgeSoundness _ input output (fun stmt => (D stmt).judgement)
    (V.adaptiveStraightLineOn world prover D embedding) ε

/-- Knowledge soundness against tagged pure choosers is classical straight-line knowledge
soundness at the given prover output type. Both notions choose an extractor before the prover. -/
theorem knowledgeSoundness_adaptiveStraightLineOn_ofProver_iff [DiscreteMeasurableSpace S]
    (world : StatefulOracle unifSpec worldSpec) (input : PromiseRelation S)
    [∀ stmt, MeasurableSpace (input.Witness stmt)]
    (output : PromiseRelation.Family (Path s) T)
    (D : Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout) output)
    (ε : ℝ≥0∞)
    (embedding : verifierSpec ⊂ₒ worldSpec := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance)
    (lawful : @LawfulSubSpec _ _ verifierSpec worldSpec embedding := by
      first | exact OracleSpec.SubSpec.identity_lawful _ | infer_instance)
    (injective : Function.Injective embedding.onQuery := by
      first | exact Function.injective_id | exact Sum.inl_injective | exact Sum.inr_injective) :
    V.adaptiveKnowledgeSoundness world AdaptiveProver.ofProver input output
        (fun _ => D) ε embedding ↔
      V.classicalKnowledgeSoundness (world.prod (.fresh _)) input output D ε
        embedding lawful injective := by
  let adaptive := V.adaptiveStraightLineOn (Witness := input.Witness) world
    AdaptiveProver.ofProver (fun _ => D) embedding
  let classical := classicalStraightLine input.Witness V (world.prod (.fresh _)) D
    embedding lawful injective
  let Ext := Extractor.StraightLine worldSpec s input.Witness Wout
  change (∃ E : ULift Ext,
      AdversaryModel.knowledgeSoundnessWith _ input output (fun _ => D.judgement) adaptive E ε) ↔
    (∃ E : Ext,
      AdversaryModel.knowledgeSoundnessWith _ input output (fun _ => D.judgement) classical E ε)
  rw [ULift.exists]
  apply exists_congr
  intro E
  unfold AdversaryModel.knowledgeSoundnessWith
  apply forall_congr'
  intro adv
  dsimp only [adaptive, classical, adaptiveStraightLineOn, classicalStraightLine,
    ExtractionInterface.ofFamily]
  rw [V.adaptiveStraightLineOn_ofProver_experiment world (fun _ => D.reader) E adv embedding]
  rw [V.adaptiveModelOn_ofProver_outcome world adv embedding]
  rfl

end Model

end Verifier

end Interactive
