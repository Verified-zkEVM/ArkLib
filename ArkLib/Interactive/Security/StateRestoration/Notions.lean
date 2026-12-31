/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Game
public import ArkLib.Interactive.Security.KnowledgeSoundness

/-!
# State-restoration soundness and knowledge soundness for plain protocols

This is the second file in the reading order of the `StateRestoration` folder, after `Game` and
before `OfRoundByRound`. It states soundness (`Verifier.srSoundness`) and knowledge soundness
(`Verifier.srKnowledgeSoundness` and `Verifier.srKnowledgeSoundnessWithExtractor`) for the game of
`Game`.

The adaptive model restricts the prover by its query budget. Completion and verification run
after the prover, and extraction continues from the state left by verification.

The notions here bound probabilities only: they place no resource bound on the extractor, and
`Verifier.srKnowledgeSoundness` permits a different extractor at each query budget. `Measured`
defines `Verifier.srKnowledgeSoundnessWithResources`, in which one extractor serves every budget
and runs a measured program within a cost bound.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
  {Out : StmtIn → Path protocol → Type} {WitIn DecodedWit : Type}

local notation "RunOutcome" => SROutcome ambient StmtIn protocol Out StmtOut

/-- Read the prover's optional claim on acceptance. The judgement decodes the output witness
from the chosen statement, path, completed view, accepted verdict and prover payload. -/
def SROutcome.outputJudgement
    (statement : (obs : RunOutcome) → Option StmtOut)
    (witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
      Out stmt path → Option DecodedWit) :
    OutputJudgement RunOutcome StmtOut DecodedWit where
  verdict := SROutcome.verdict
  proverStatement obs := obs.verdict.bind fun _ => statement obs
  witness obs t _ := witness obs.stmt obs.path obs.view t obs.proverOut

/-- The extractor receives the decoded output witness, the completed view and both query logs.
The game returns `none` if the verifier rejects or the payload reader fails. -/
def SROutcome.extractWith (obs : RunOutcome)
    (witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
      Out stmt path → Option DecodedWit)
    (E : SRExtractor ambient StmtIn protocol WitIn DecodedWit) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) (Option WitIn) := do
  let some t := obs.verdict | return none
  let some w := witness obs.stmt obs.path obs.view t obs.proverOut | return none
  (E.extract obs.stmt obs.path obs.view w obs.adversaryLog obs.verifierLog).run

/-- Extract from the decoded prover payload using the cache and world left by verification. -/
def srExtractionGame (V : Verifier ambient protocol StmtIn StmtOut)
    (witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
      Out stmt path → Option DecodedWit)
    (E : SRExtractor ambient StmtIn protocol WitIn DecodedWit)
    (adv : SRProver ambient StmtIn protocol Out) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
      (StmtIn × RunOutcome × Option WitIn) := do
  let obs ← srGame V adv
  (fun w => (obs.stmt, obs, w)) <$> obs.extractWith witness E

/-- Every function of the statement and outcome has the same distribution in the extraction
experiment and in the experiment without extraction. -/
theorem srExtractionGame_marginal {α : Type} (V : Verifier ambient protocol StmtIn StmtOut)
    (oracle : StatefulOracle unifSpec (ambient + keyedChallengeSpec StmtIn protocol))
    (witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
      Out stmt path → Option DecodedWit)
    (E : SRExtractor ambient StmtIn protocol WitIn DecodedWit)
    (adv : SRProver ambient StmtIn protocol Out)
    (project : StmtIn → RunOutcome → α) :
    (fun z => project z.1 z.2.1) <$>
        oracle.experiment (srExtractionGame V witness E adv) =ᵈ
      (fun obs => project obs.stmt obs) <$> oracle.experiment (srGame V adv) := by
  rw [← StatefulOracle.experiment_map oracle _ (srExtractionGame V witness E adv),
    ← StatefulOracle.experiment_map oracle _ (srGame V adv (OracleSpec.SubSpec.identity ambient))]
  simp only [srExtractionGame, _root_.map_bind, Functor.map_map, StatefulOracle.experiment,
    StatefulOracle.runGame]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun initial => ?_
  let impl := oracle.withImports.impl
  have marginal := run'_bind_map_const (β := fun _ : RunOutcome => Option WitIn) impl
    (srGame V adv) (fun obs => obs.extractWith witness E)
    (fun obs => project obs.stmt obs) initial
  with_reducible exact marginal

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]

section

variable
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
  [DecidablePred counts]

/-- The adaptive SR model bounds only queries in the prover's own program. The experiment
initializes the keyed cache once for the whole game. -/
noncomputable def Verifier.srModel (queryBound : ℕ) :
    AdversaryModel StmtIn RunOutcome where
  Adv := {adv : SRProver ambient StmtIn protocol Out // IsQueryBoundP adv counts queryBound}
  outcome adv := letI : MeasurableSpace (StmtIn × RunOutcome) := ⊤
    𝒟[(world.prod (.cached _)).experiment ((fun obs => (obs.stmt, obs)) <$> srGame V adv.val)]
  mass_le_one _ := letI : MeasurableSpace (StmtIn × RunOutcome) := ⊤
    evalDist_apply_univ_le_one _

end

/-- For every prover output family and every state-restoration prover within `queryBound`, the
probability that the prover chooses a statement `stmt ∉ inputLanguage` and the verifier accepts
an output in `outputLanguage` is at most `ε`. The prover chooses both the input statement and the
path. -/
def Verifier.srSoundness
    (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
    (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
    [DecidablePred counts]
    (inputLanguage : Set StmtIn)
    (outputLanguage : Set StmtOut)
    (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ Out : StmtIn → Path protocol → Type,
    AdversaryModel.soundness (V.srModel world counts (Out := Out) queryBound) inputLanguage
      outputLanguage SROutcome.verdict ε

section

variable
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
  [DecidablePred counts]

/-- The soundness bound still holds for fewer prover queries and a larger error. -/
theorem Verifier.srSoundness_mono {inputLanguage : Set StmtIn}
    {outputLanguage : Set StmtOut} {q q' : ℕ} {ε ε' : ℝ≥0∞}
    (h : V.srSoundness world counts inputLanguage outputLanguage q ε) (hq : q' ≤ q) (hε : ε ≤ ε') :
    V.srSoundness world counts inputLanguage outputLanguage q' ε' := by
  intro Out adv
  exact (h Out ⟨adv.val, adv.property.mono hq⟩).trans hε

/-- The straight-line extraction interface shares the world's state and the keyed cache with the
game. Its extractor makes zero reruns of the adversary. -/
noncomputable def Verifier.srExtractionInterface (queryBound : ℕ)
    (witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
      Out stmt path → Option DecodedWit) :
    ExtractionInterface (V.srModel world counts (Out := Out) queryBound) WitIn where
  Ext := SRExtractor ambient StmtIn protocol WitIn DecodedWit
  experiment E adv := letI : MeasurableSpace (StmtIn × RunOutcome × Option WitIn) := ⊤
    𝒟[(world.prod (.cached _)).experiment (srExtractionGame V witness E adv.val)]
  cost _ _ := 0

/-- Discarding the extracted witness recovers the joint distribution of the input and the SR
outcome. -/
theorem Verifier.srExtractionInterface_marginal (queryBound : ℕ)
    (witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
      Out stmt path → Option DecodedWit)
    (E : SRExtractor ambient StmtIn protocol WitIn DecodedWit) (adv : (V.srModel world counts
      queryBound).Adv) :
    @Measure.map _ _ ⊤ ⊤ ExtractionInterface.observation
        ((V.srExtractionInterface world counts queryBound witness).experiment E adv) =
      (V.srModel world counts queryBound).outcome adv := by
  unfold srExtractionInterface srModel
  let : MeasurableSpace (StmtIn × RunOutcome) := ⊤
  let : MeasurableSpace (StmtIn × RunOutcome × Option WitIn) := ⊤
  rw [← evalDist_map _ measurable_from_top]
  dsimp only
  rw [StatefulOracle.experiment_map]
  exact (srExtractionGame_marginal V _ witness E adv.val Prod.mk).evalDist_eq

end

/-- For every state-restoration prover within `queryBound`, extraction with `E` must preserve the
joint distribution of the statement and outcome. The probability of an
accepted output with a valid decoded witness and no valid extracted witness is at most `ε`. The
definition places no resource bound on `E`. `Verifier.srKnowledgeSoundnessWithResources` bounds
the declared operations of a program that `E` realizes. That bound is not a running-time bound. -/
def Verifier.srKnowledgeSoundnessWithExtractor
    (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
    (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
    [DecidablePred counts]
    (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × DecodedWit))
    (statement : (obs : RunOutcome) → Option StmtOut)
    (witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
      Out stmt path → Option DecodedWit)
    (E : SRExtractor ambient StmtIn protocol WitIn DecodedWit) (queryBound : ℕ)
      (ε : ℝ≥0∞) : Prop :=
  AdversaryModel.knowledgeSoundnessWithExtractor (V.srModel world counts queryBound) inputRelation
    outputRelation
    (fun _ => SROutcome.outputJudgement statement witness)
    (V.srExtractionInterface world counts queryBound witness) E ε

/-- At the supplied query budget, there is one straight-line extractor that works for every
prover. Its extraction experiment preserves the joint distribution of statement and outcome. The
probability of an accepted output with a valid decoded witness and no valid
extracted witness is at most `ε`. The definition places no resource bound on the extractor and
permits a different extractor at each budget. `Verifier.srKnowledgeSoundnessWithResources` fixes
one extractor for every budget and bounds the declared operations of a program that it realizes.
-/
def Verifier.srKnowledgeSoundness
    (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
    (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
    [DecidablePred counts]
    (inputRelation : Set (StmtIn × WitIn))
    (outputRelation : Set (StmtOut × DecodedWit))
    (statement : (obs : RunOutcome) → Option StmtOut)
    (witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
      Out stmt path → Option DecodedWit)
    (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  AdversaryModel.knowledgeSoundness (V.srModel world counts queryBound) inputRelation outputRelation
    (fun _ => SROutcome.outputJudgement statement witness)
    (V.srExtractionInterface world counts queryBound witness) ε

variable
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop)
  [DecidablePred counts]
  {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × DecodedWit)}
  {statement : (obs : SROutcome ambient StmtIn protocol Out StmtOut) → Option StmtOut}
  {witness : ∀ stmt path, TranscriptAt plainRoles protocol path → StmtOut →
      Out stmt path → Option DecodedWit}
  {q q' : ℕ} {ε ε' : ℝ≥0∞}

/-- The same extractor works for a smaller prover budget and a larger knowledge error. -/
theorem Verifier.srKnowledgeSoundnessWithExtractor_mono {E : SRExtractor ambient StmtIn protocol
    WitIn DecodedWit}
    (h : V.srKnowledgeSoundnessWithExtractor world counts inputRelation outputRelation statement
      witness E q ε)
    (hq : q' ≤ q) (hε : ε ≤ ε') :
    V.srKnowledgeSoundnessWithExtractor world counts inputRelation outputRelation statement witness
      E q' ε' := by
  intro adv
  obtain ⟨hm, hc, hb⟩ := h ⟨adv.val, adv.property.mono hq⟩
  exact ⟨hm, hc, hb.trans hε⟩

/-- SR knowledge soundness persists when the prover budget decreases and the error increases. -/
theorem Verifier.srKnowledgeSoundness_mono
    (h : V.srKnowledgeSoundness world counts inputRelation outputRelation statement witness
      q ε)
    (hq : q' ≤ q) (hε : ε ≤ ε') :
    V.srKnowledgeSoundness world counts inputRelation outputRelation statement witness
      q' ε' := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, V.srKnowledgeSoundnessWithExtractor_mono world counts hE hq hε⟩

end Interactive
