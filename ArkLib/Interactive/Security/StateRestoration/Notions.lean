/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Plain
public import ArkLib.Interactive.Security.Soundness
public import ArkLib.Interactive.Security.KnowledgeSoundness
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# State-restoration soundness and knowledge soundness for plain protocols

The adaptive model restricts the prover by its query budget. Completion and verification run
after the prover, and extraction continues from the state left by verification.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Path protocol
    → Type}
  {Out WitOut : StmtIn → Path protocol → Type} {WitIn : StmtIn → Type}

local notation "RunOutcome" => SROutcome ambient StmtIn protocol Out StmtOut

/-- Read the prover's optional claim on acceptance. The judgement decodes the output witness
from the chosen statement, path, completed view, accepted verdict and prover payload. -/
def SROutcome.outputJudgement (outputRelation : PromiseRelation.Family (Path protocol) StmtOut)
    (statement : (obs : RunOutcome) → Option (StmtOut obs.path))
    (witness : ∀ stmt path, PlainView protocol path → ∀ t,
      Out stmt path → Option ((outputRelation path).Witness t)) :
    OutputJudgement RunOutcome outputRelation where
  context := SROutcome.path
  verdict := SROutcome.verdict
  proverStatement obs := obs.verdict.bind fun _ => statement obs
  witness obs t _ := witness obs.stmt obs.path obs.view t obs.proverOut

/-- Run the extractor on the decoded output witness, the completed view and both query logs.
Return `none` if the verifier rejects or the payload fails to decode at the completed view and
accepted verdict. -/
def SROutcome.extractWith (obs : RunOutcome) {outputRelation : PromiseRelation.Family
    (Path protocol) StmtOut}
    (witness : ∀ stmt path, PlainView protocol path → ∀ t,
      Out stmt path → Option ((outputRelation path).Witness t))
    (readWitness : ∀ stmt path t, (outputRelation path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient StmtIn protocol WitIn WitOut) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) (Option
      (WitIn obs.stmt)) := do
  let some t := obs.verdict | return none
  let some w := witness obs.stmt obs.path obs.view t obs.proverOut | return none
  (E.extract obs.stmt obs.path obs.view (readWitness _ _ t w) obs.adversaryLog obs.verifierLog).run

/-- Extract from the decoded prover payload using the cache and world left by verification. -/
def srExtractionGame (V : Verifier ambient protocol StmtIn StmtOut)
    {outputRelation : PromiseRelation.Family (Path protocol) StmtOut}
    (witness : ∀ stmt path, PlainView protocol path → ∀ t,
      Out stmt path → Option ((outputRelation path).Witness t))
    (readWitness : ∀ stmt path t, (outputRelation path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient StmtIn protocol WitIn WitOut) (adv : SRProver ambient StmtIn protocol
      Out) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
      ((stmt : StmtIn) × RunOutcome × Option (WitIn stmt)) := do
  let obs ← srGame V adv
  (fun w => ⟨obs.stmt, obs, w⟩) <$> obs.extractWith witness readWitness E

/-- Every function of the statement and outcome has the same distribution in the extraction
experiment and in the experiment without extraction. -/
theorem srExtractionGame_marginal {α : Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + keyedChallengeSpec StmtIn protocol))
    {outputRelation : PromiseRelation.Family (Path protocol) StmtOut}
    (witness : ∀ stmt path, PlainView protocol path → ∀ t,
      Out stmt path → Option ((outputRelation path).Witness t))
    (readWitness : ∀ stmt path t, (outputRelation path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient StmtIn protocol WitIn WitOut) (adv : SRProver ambient StmtIn protocol
      Out)
    (project : StmtIn → RunOutcome → α) :
    (fun z => project z.1 z.2.1) <$>
        oracle.experiment (srExtractionGame V witness readWitness E adv) =ᵈ
      (fun obs => project obs.stmt obs) <$> oracle.experiment (srGame V adv) := by
  rw [← StatefulOracle.experiment_map oracle _ (srExtractionGame V witness readWitness E adv),
    ← StatefulOracle.experiment_map oracle _ (srGame V adv (OracleSpec.SubSpec.identity ambient))]
  simp only [srExtractionGame, _root_.map_bind, Functor.map_map, StatefulOracle.experiment,
    StatefulOracle.runGame]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun initial => ?_
  let impl := oracle.withImports.impl
  have marginal := run'_bind_map_const (β := fun obs : RunOutcome => Option (WitIn obs.stmt)) impl
    (srGame V adv) (fun obs => obs.extractWith witness readWitness E)
    (fun obs => project obs.stmt obs) initial
  with_reducible exact marginal

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop) [DecidablePred counts]

/-- The adaptive SR model bounds only queries in the prover's own program. The experiment
initializes the keyed cache once for the whole game. -/
noncomputable def Verifier.srModel [MeasurableSpace StmtIn] [MeasurableSpace RunOutcome]
    (queryBound : ℕ) :
    AdversaryModel StmtIn RunOutcome where
  Adv := {adv : SRProver ambient StmtIn protocol Out // IsQueryBoundP adv counts queryBound}
  outcome adv := 𝒟[(world.prod (.cached _)).experiment
    ((fun obs => (obs.stmt, obs)) <$> srGame V adv.val)]
  mass_le_one _ := evalDist_apply_univ_le_one _

/-- For every prover output family and every state-restoration prover within `queryBound`, the
probability that the prover chooses an admissible false input and the verifier accepts a true
output is at most `ε`. The prover chooses both the input statement and the path. -/
def Verifier.srSoundness (inputRelation : PromiseRelation StmtIn) (outputRelation :
    PromiseRelation.Family (Path protocol) StmtOut)
    (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ Out : StmtIn → Path protocol → Type,
    letI : MeasurableSpace StmtIn := ⊤
    letI : MeasurableSpace (SROutcome ambient StmtIn protocol Out StmtOut) := ⊤
    AdversaryModel.soundness (V.srModel world counts (Out := Out) queryBound) inputRelation
      outputRelation
      SROutcome.path SROutcome.verdict ε

/-- The soundness bound still holds for fewer prover queries and a larger error. -/
theorem Verifier.srSoundness_mono {inputRelation : PromiseRelation StmtIn}
    {outputRelation : PromiseRelation.Family (Path protocol) StmtOut} {q q' : ℕ} {ε ε' : ℝ≥0∞}
    (h : V.srSoundness world counts inputRelation outputRelation q ε) (hq : q' ≤ q) (hε : ε ≤ ε') :
    V.srSoundness world counts inputRelation outputRelation q' ε' := by
  intro Out adv
  exact (h Out ⟨adv.val, adv.property.mono hq⟩).trans hε

/-- The straight-line extraction interface shares the world's state and the keyed cache with the
game. Its extractor makes zero reruns of the adversary. -/
noncomputable def Verifier.srExtractionInterface [MeasurableSpace StmtIn] [MeasurableSpace
    RunOutcome]
    [∀ stmt, MeasurableSpace (WitIn stmt)] (queryBound : ℕ)
    {outputRelation : PromiseRelation.Family (Path protocol) StmtOut}
    (witness : ∀ stmt path, PlainView protocol path → ∀ t,
      Out stmt path → Option ((outputRelation path).Witness t))
    (readWitness : ∀ stmt path t, (outputRelation path).Witness t → WitOut stmt path) :
    ExtractionInterface (V.srModel world counts (Out := Out) queryBound) WitIn where
  Ext := SRExtractor ambient StmtIn protocol WitIn WitOut
  experiment E adv := 𝒟[(world.prod (.cached _)).experiment
    (srExtractionGame V witness readWitness E adv.val)]
  cost _ _ := 0

/-- Discarding the extracted witness recovers the joint distribution of the input and the SR
outcome. -/
theorem Verifier.srExtractionInterface_marginal [MeasurableSpace StmtIn] [MeasurableSpace
    RunOutcome]
    [∀ stmt, MeasurableSpace (WitIn stmt)] (queryBound : ℕ)
    {outputRelation : PromiseRelation.Family (Path protocol) StmtOut}
    (witness : ∀ stmt path, PlainView protocol path → ∀ t,
      Out stmt path → Option ((outputRelation path).Witness t))
    (readWitness : ∀ stmt path t, (outputRelation path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient StmtIn protocol WitIn WitOut) (adv : (V.srModel world counts
      queryBound).Adv) :
    ((V.srExtractionInterface world counts queryBound witness readWitness).experiment E adv).map
      ExtractionInterface.observation = (V.srModel world counts queryBound).outcome adv := by
  unfold srExtractionInterface srModel
  rw [← evalDist_map _ ExtractionInterface.measurable_observation]
  dsimp only
  rw [StatefulOracle.experiment_map]
  exact (srExtractionGame_marginal V _ witness readWitness E adv.val Prod.mk).evalDist_eq

/-- For every state-restoration prover within `queryBound`, extraction with `E` must preserve the
joint distribution of the statement and outcome. The probability of an admissible input, an
accepted output with a valid decoded witness and no valid extracted witness is at most `ε`. The
definition places no time bound on `E`. -/
def Verifier.srKnowledgeSoundnessWith (inputRelation : PromiseRelation StmtIn)
    (outputRelation : PromiseRelation.Family (Path protocol) StmtOut)
    (statement : (obs : RunOutcome) → Option (StmtOut obs.path))
    (witness : ∀ stmt path, PlainView protocol path → ∀ t,
      Out stmt path → Option ((outputRelation path).Witness t))
    (readWitness : ∀ stmt path t, (outputRelation path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient StmtIn protocol inputRelation.Witness WitOut) (queryBound : ℕ)
      (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace StmtIn := ⊤
  letI : MeasurableSpace RunOutcome := ⊤
  letI : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt) := fun _ => ⊤
  AdversaryModel.knowledgeSoundnessWith (V.srModel world counts queryBound) inputRelation
    outputRelation
    (fun _ => SROutcome.outputJudgement outputRelation statement witness)
    (V.srExtractionInterface world counts queryBound witness readWitness) E ε

/-- At the supplied query budget, there is one straight-line extractor that works for every
prover. Its extraction experiment preserves the joint distribution of statement and outcome. The
probability of an admissible input, an accepted output with a valid decoded witness and no valid
extracted witness is at most `ε`. The definition places no time bound on the extractor and permits
a different extractor at each budget. -/
def Verifier.srKnowledgeSoundness (inputRelation : PromiseRelation StmtIn)
    (outputRelation : PromiseRelation.Family (Path protocol) StmtOut)
    (statement : (obs : RunOutcome) → Option (StmtOut obs.path))
    (witness : ∀ stmt path, PlainView protocol path → ∀ t,
      Out stmt path → Option ((outputRelation path).Witness t))
    (readWitness : ∀ stmt path t, (outputRelation path).Witness t → WitOut stmt path)
    (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace StmtIn := ⊤
  letI : MeasurableSpace RunOutcome := ⊤
  letI : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt) := fun _ => ⊤
  AdversaryModel.knowledgeSoundness (V.srModel world counts queryBound) inputRelation outputRelation
    (fun _ => SROutcome.outputJudgement outputRelation statement witness)
    (V.srExtractionInterface world counts queryBound witness readWitness) ε

variable {inputRelation : PromiseRelation StmtIn} {outputRelation : PromiseRelation.Family
    (Path protocol) StmtOut}
  {statement : (obs : SROutcome ambient StmtIn protocol Out StmtOut) → Option (StmtOut obs.path)}
  {witness : ∀ stmt path, PlainView protocol path → ∀ t,
      Out stmt path → Option ((outputRelation path).Witness t)}
  {readWitness : ∀ stmt path t, (outputRelation path).Witness t → WitOut stmt path}
  {q q' : ℕ} {ε ε' : ℝ≥0∞}

/-- The same extractor works for a smaller prover budget and a larger knowledge error. -/
theorem Verifier.srKnowledgeSoundnessWith_mono {E : SRExtractor ambient StmtIn protocol
    inputRelation.Witness WitOut}
    (h : V.srKnowledgeSoundnessWith world counts inputRelation outputRelation statement witness
      readWitness E q ε)
    (hq : q' ≤ q) (hε : ε ≤ ε') :
    V.srKnowledgeSoundnessWith world counts inputRelation outputRelation statement witness
      readWitness E q' ε' := by
  intro adv
  obtain ⟨hm, hc, hb⟩ := h ⟨adv.val, adv.property.mono hq⟩
  exact ⟨hm, hc, hb.trans hε⟩

/-- SR knowledge soundness persists when the prover budget decreases and the error increases. -/
theorem Verifier.srKnowledgeSoundness_mono
    (h : V.srKnowledgeSoundness world counts inputRelation outputRelation statement witness
      readWitness q ε)
    (hq : q' ≤ q) (hε : ε ≤ ε') :
    V.srKnowledgeSoundness world counts inputRelation outputRelation statement witness readWitness
      q' ε' := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, V.srKnowledgeSoundnessWith_mono world counts hE hq hε⟩

end Interactive
