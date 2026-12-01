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

`Legacy/SRTransfer.lean` transfers legacy single-salt plain IP guarantees to these notions.
The transfer preserves both the prover's query budget and the error.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM Interaction.TwoParty.Lens OracleSpec OracleComp Oracle MeasureTheory
open scoped ENNReal

variable {ι S : Type} {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
  {Out WitOut : S → Path s → Type} {WitIn : S → Type}

local notation "Obs" => SROutcome ambient S s Out T

/-- On acceptance, read the prover's optional claim and decode its payload using the completed
view and the verifier's verdict. On rejection, the judgement records no claim. -/
def SROutcome.outputJudgement (output : PromiseRelation.Family (Path s) T)
    (statement : (obs : Obs) → Option (T obs.path))
    (witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t)) :
    OutputJudgement Obs output where
  context := SROutcome.path
  verdict := SROutcome.verdict
  proverStatement obs := obs.verdict.bind fun _ => statement obs
  witness obs t _ := witness obs.stmt obs.path obs.view t obs.proverOut

/-- Resume extraction when the verifier accepts and the payload decodes using the completed view. -/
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

/-- Projecting the statement and outcome after extraction gives the same law as projecting
them before extraction. The extractor resumes from the state left by the verifier. -/
theorem srExtractionGame_marginal {α : Type} (V : Verifier ambient s S T)
    (oracle : StatefulOracle (ambient + keyedChallengeSpec S s))
    {output : PromiseRelation.Family (Path s) T}
    (witness : ∀ stmt path, PlainView s path → ∀ t,
      Out stmt path → Option ((output path).Witness t))
    (readOut : ∀ stmt path t, (output path).Witness t → WitOut stmt path)
    (E : SRExtractor ambient S s WitIn WitOut) (adv : SRProver ambient S s Out)
    (project : S → Obs → α) :
    (fun z => project z.1 z.2.1) <$>
        experiment oracle (srExtractionGame V witness readOut E adv) =ᵈ
      (fun obs => project obs.stmt obs) <$> experiment oracle (srGame V adv) := by
  rw [← experiment_map, ← experiment_map]
  simp only [srExtractionGame, _root_.map_bind, Functor.map_map, experiment, StatefulOracle.runGame]
  apply EvalDistEq.bind_right
  intro initial
  let impl := (QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp) + oracle.impl
  dsimp only [StatefulOracle.runStage]
  have marginal := run'_bind_map_const (β := fun obs : Obs => Option (WitIn obs.stmt)) impl
    (srGame V adv) (fun obs => obs.extractWith witness readOut E)
    (fun obs => project obs.stmt obs) initial
  with_reducible exact marginal

variable [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
  [∀ q, SampleableType (challengeSpec plainSig s q)]
  (V : Verifier ambient s S T) (world : StatefulOracle ambient)
  (counts : ℕ ⊕ (ι ⊕ (S × ChallengeNode plainSig s)) → Prop) [DecidablePred counts]

/-- The adaptive SR model bounds only queries in the prover's own program. The experiment
initializes the keyed cache once for the whole game. -/
noncomputable def Verifier.srModel [MeasurableSpace S] [MeasurableSpace Obs] (queryBound : ℕ) :
    AdversaryModel S Obs where
  Adv := {adv : SRProver ambient S s Out // IsQueryBoundP adv counts queryBound}
  outcome adv := 𝒟[experiment (world.prod (.cached _))
    ((fun obs => (obs.stmt, obs)) <$> srGame V adv.val)]
  mass_le_one _ := evalDist_apply_univ_le_one _

/-- State-restoration soundness for reductions, following [ChiesaYogev2024, v1.2, Definition 13.2.2]
and [CO25, Definition 3.13]. The prover chooses the statement and the path. -/
def Verifier.srSoundness (input : PromiseRelation S) (output : PromiseRelation.Family (Path s) T)
    (queryBound : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ Out : S → Path s → Type,
    letI : MeasurableSpace S := ⊤
    letI : MeasurableSpace (SROutcome ambient S s Out T) := ⊤
    Interactive.soundness (V.srModel world counts (Out := Out) queryBound) input output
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
  experiment E adv := 𝒟[Interactive.experiment (world.prod (.cached _))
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
  rw [experiment_map]
  exact (srExtractionGame_marginal V _ witness readOut E adv.val Prod.mk).evalDist_eq

/-- State-restoration knowledge soundness for a fixed extractor. On an admissible input, the bad
event requires a valid decoded output witness and no valid extracted input witness.
The extractor is resource-unbounded. To state a guarantee uniform in the query budget, fix
`E` and then quantify over budgets, as in [ChiesaYogev2024, Definition 13.2.3] and
[CO25, Definition 3.14]. The papers also bound extraction time. -/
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
  knowledgeSoundnessWith (V.srModel world counts queryBound) input output
    (fun _ => SROutcome.outputJudgement output statement witness)
    (V.srExtractionInterface world counts queryBound witness readOut) E ε

/-- One resource-unbounded extractor works against every prover at the supplied query budget.
Classical choice can select a valid witness on every true input, leaving only admissible false
inputs in the bad event for that extractor. For proofs with a valid output witness on every
acceptance, this gives the ordinary SR soundness event.

[ChiesaYogev2024, Definition 13.2.3] and [CO25, Definition 3.14] choose a time-bounded extractor
before quantifying over query budgets. This existential permits a different extractor at each
budget. Use `srKnowledgeSoundnessWith` with a fixed extractor for a uniform bound. -/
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
  knowledgeSoundness (V.srModel world counts queryBound) input output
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
