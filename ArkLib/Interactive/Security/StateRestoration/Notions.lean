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

variable {ι S : Type} {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
  {Out WitOut : S → Path s → Type} {WitIn : S → Type}

local notation "Obs" => SROutcome ambient S s Out T

/-- Read the prover's optional claim on acceptance. The judgement decodes the output witness
from the chosen statement, path, completed view, accepted verdict and prover payload. -/
def SROutcome.outputJudgement (output : PromiseRelation.Family (Path s) T)
    (statement : (obs : Obs) → Option (T obs.path))
    (witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t)) :
    OutputJudgement Obs output where
  context := SROutcome.path
  verdict := SROutcome.verdict
  proverStatement obs := obs.verdict.bind fun _ => statement obs
  witness obs t _ := witness obs.stmt obs.path obs.view t obs.proverOut

/-- Run the extractor on the decoded output witness, the completed view and both query logs.
Return `none` if the verifier rejects or the payload fails to decode at the completed view and
accepted verdict. -/
def SROutcome.extractWith (obs : Obs) {output : PromiseRelation.Family (Path s) T}
    (witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t))
    (readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient S s WitIn WitOut) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec S s)) (Option (WitIn obs.stmt)) := do
  let some t := obs.verdict | return none
  let some w := witness obs.stmt obs.path obs.view t obs.proverOut | return none
  (E.extract obs.stmt obs.path obs.view (readOut _ _ t w) obs.adversaryLog obs.verifierLog).run

/-- Extract from the decoded prover payload using the cache and world left by verification. -/
def srExtractionGame (V : Verifier ambient s S T)
    {output : PromiseRelation.Family (Path s) T}
    (witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t))
    (readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient S s WitIn WitOut) (adv : SRProver ambient S s Out) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec S s))
      ((stmt : S) × Obs × Option (WitIn stmt)) := do
  let obs ← srGame V adv
  (fun w => ⟨obs.stmt, obs, w⟩) <$> obs.extractWith witness readOut E

/-- Every function of the statement and outcome has the same law in the extraction experiment
and in the experiment without extraction. -/
theorem srExtractionGame_marginal {α : Type} (V : Verifier ambient s S T)
    (oracle : StatefulOracle unifSpec (ambient + keyedChallengeSpec S s))
    {output : PromiseRelation.Family (Path s) T}
    (witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t))
    (readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient S s WitIn WitOut) (adv : SRProver ambient S s Out)
    (project : S → Obs → α) :
    (fun z => project z.1 z.2.1) <$>
        oracle.experiment (srExtractionGame V witness readOut E adv) =ᵈ
      (fun obs => project obs.stmt obs) <$> oracle.experiment (srGame V adv) := by
  rw [← StatefulOracle.experiment_map oracle _ (srExtractionGame V witness readOut E adv),
    ← StatefulOracle.experiment_map oracle _ (srGame V adv (OracleSpec.SubSpec.identity ambient))]
  simp only [srExtractionGame, _root_.map_bind, Functor.map_map, StatefulOracle.experiment,
    StatefulOracle.runGame]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun initial => ?_
  let impl := oracle.withImports.impl
  have marginal := run'_bind_map_const (β := fun obs : Obs => Option (WitIn obs.stmt)) impl
    (srGame V adv) (fun obs => obs.extractWith witness readOut E)
    (fun obs => project obs.stmt obs) initial
  with_reducible exact marginal

variable [DecidableEq S] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)]
  (V : Verifier ambient s S T) (world : StatefulOracle unifSpec ambient)
  (counts : ℕ ⊕ (ι ⊕ (S × ChallengeNode plainRoles s)) → Prop) [DecidablePred counts]

/-- The adaptive SR model bounds only queries in the prover's own program. The experiment
initializes the keyed cache once for the whole game. -/
noncomputable def Verifier.srModel [MeasurableSpace S] [MeasurableSpace Obs] (queryBound : ℕ) :
    AdversaryModel S Obs where
  Adv := {adv : SRProver ambient S s Out // IsQueryBoundP adv counts queryBound}
  outcome adv := 𝒟[(world.prod (.cached _)).experiment
    ((fun obs => (obs.stmt, obs)) <$> srGame V adv.val)]
  mass_le_one _ := evalDist_apply_univ_le_one _

/-- For every prover output family and every state-restoration prover within `queryBound`, the
probability that the prover chooses an admissible false input and the verifier accepts a true
output is at most `ε`. The prover chooses both the input statement and the path. -/
def Verifier.srSoundness (input : PromiseRelation S) (output : PromiseRelation.Family (Path s) T)
    (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ Out : S → Path s → Type,
    letI : MeasurableSpace S := ⊤
    letI : MeasurableSpace (SROutcome ambient S s Out T) := ⊤
    AdversaryModel.soundness (V.srModel world counts (Out := Out) queryBound) input output
      SROutcome.path SROutcome.verdict ε

/-- The soundness bound still holds for fewer prover queries and a larger error. -/
theorem Verifier.srSoundness_mono {input : PromiseRelation S}
    {output : PromiseRelation.Family (Path s) T} {q q' : ℕ} {ε ε' : ℝ≥0∞}
    (h : V.srSoundness world counts input output q ε) (hq : q' ≤ q) (hε : ε ≤ ε') :
    V.srSoundness world counts input output q' ε' := by
  intro Out adv
  exact (h Out ⟨adv.val, adv.property.mono hq⟩).trans hε

/-- The straight-line extraction interface shares the world's state and the keyed cache with the
game. Its extractor makes zero reruns of the adversary. -/
noncomputable def Verifier.srExtractionInterface [MeasurableSpace S] [MeasurableSpace Obs]
    [∀ stmt, MeasurableSpace (WitIn stmt)] (queryBound : ℕ)
    {output : PromiseRelation.Family (Path s) T}
    (witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t))
    (readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path) :
    ExtractionInterface (V.srModel world counts (Out := Out) queryBound) WitIn where
  Ext := SRExtractor ambient S s WitIn WitOut
  experiment E adv := 𝒟[(world.prod (.cached _)).experiment
    (srExtractionGame V witness readOut E adv.val)]
  cost _ _ := 0

/-- Discarding the extracted witness recovers the joint law of the input and the SR outcome. -/
theorem Verifier.srExtractionInterface_marginal [MeasurableSpace S] [MeasurableSpace Obs]
    [∀ stmt, MeasurableSpace (WitIn stmt)] (queryBound : ℕ)
    {output : PromiseRelation.Family (Path s) T}
    (witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t))
    (readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient S s WitIn WitOut) (adv : (V.srModel world counts queryBound).Adv) :
    ((V.srExtractionInterface world counts queryBound witness readOut).experiment E adv).map
      ExtractionInterface.observation = (V.srModel world counts queryBound).outcome adv := by
  unfold srExtractionInterface srModel
  rw [← evalDist_map _ ExtractionInterface.measurable_observation]
  dsimp only
  rw [StatefulOracle.experiment_map]
  exact (srExtractionGame_marginal V _ witness readOut E adv.val Prod.mk).evalDist_eq

/-- For every state-restoration prover within `queryBound`, extraction with `E` must preserve the
joint law of the statement and outcome. The probability of an admissible input, an accepted
output with a valid decoded witness and no valid extracted witness is at most `ε`. The definition
places no time bound on `E`. -/
def Verifier.srKnowledgeSoundnessWith (input : PromiseRelation S)
    (output : PromiseRelation.Family (Path s) T)
    (statement : (obs : Obs) → Option (T obs.path))
    (witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t))
    (readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient S s input.Witness WitOut) (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSpace Obs := ⊤
  letI : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  AdversaryModel.knowledgeSoundnessWith (V.srModel world counts queryBound) input output
    (fun _ => SROutcome.outputJudgement output statement witness)
    (V.srExtractionInterface world counts queryBound witness readOut) E ε

/-- At the supplied query budget, there is one straight-line extractor that works for every
prover. Its extraction experiment preserves the joint law of statement and outcome. The
probability of an admissible input, an accepted output with a valid decoded witness and no valid
extracted witness is at most `ε`. The definition places no time bound on the extractor and permits
a different extractor at each budget. -/
def Verifier.srKnowledgeSoundness (input : PromiseRelation S)
    (output : PromiseRelation.Family (Path s) T)
    (statement : (obs : Obs) → Option (T obs.path))
    (witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t))
    (readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path)
    (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSpace Obs := ⊤
  letI : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  AdversaryModel.knowledgeSoundness (V.srModel world counts queryBound) input output
    (fun _ => SROutcome.outputJudgement output statement witness)
    (V.srExtractionInterface world counts queryBound witness readOut) ε

variable {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
  {statement : (obs : SROutcome ambient S s Out T) → Option (T obs.path)}
  {witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t)}
  {readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path}
  {q q' : ℕ} {ε ε' : ℝ≥0∞}

/-- The same extractor works for a smaller prover budget and a larger knowledge error. -/
theorem Verifier.srKnowledgeSoundnessWith_mono {E : SRExtractor ambient S s input.Witness WitOut}
    (h : V.srKnowledgeSoundnessWith world counts input output statement witness readOut E q ε)
    (hq : q' ≤ q) (hε : ε ≤ ε') :
    V.srKnowledgeSoundnessWith world counts input output statement witness readOut E q' ε' := by
  intro adv
  obtain ⟨hm, hc, hb⟩ := h ⟨adv.val, adv.property.mono hq⟩
  exact ⟨hm, hc, hb.trans hε⟩

/-- SR knowledge soundness persists when the prover budget decreases and the error increases. -/
theorem Verifier.srKnowledgeSoundness_mono
    (h : V.srKnowledgeSoundness world counts input output statement witness readOut q ε)
    (hq : q' ≤ q) (hε : ε ≤ ε') :
    V.srKnowledgeSoundness world counts input output statement witness readOut q' ε' := by
  obtain ⟨E, hE⟩ := h
  exact ⟨E, V.srKnowledgeSoundnessWith_mono world counts hE hq hε⟩

end Interactive
