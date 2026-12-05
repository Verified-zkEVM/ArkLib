/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Security
public import ArkLib.Interactive.NonInteractive.Logged
public import ArkLib.Interactive.NonInteractive.Security

/-!
# Adaptive and noninteractive games with direct witnesses

An adaptive prover chooses its input statement before the interaction. Knowledge soundness runs an
explicit extraction experiment: the chooser runs with its world queries logged, then the
extraction experiment of `Security.lean` runs at the chosen statement. The extractor's log of the
prover's queries starts with the queries the prover made while choosing. Each bound is stated with
`Pr{let x ← game}[event]`, and each `_iff` lemma shows agreement with the library's definition.

A noninteractive argument (NARG) is the one-message protocol that sends a proof. Its knowledge
soundness is adaptive knowledge soundness against query-bounded provers.
-/

@[expose] public section

namespace Interactive.WitnessContext

open PFunctor FreeM Oracle OracleSpec OracleComp MeasureTheory
open scoped ENNReal

universe u
variable {ι StmtIn WitIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {StmtOut : Path protocol → Type}

local notation "World" => unifSpec + (ambient + challengeSpec plainRoles protocol)

/-- The adaptive extraction experiment. The prover chooses its input statement, and the experiment
logs the chooser's world queries. Then the extraction experiment runs at the chosen statement,
and the extractor receives the chooser's log followed by the prover's log. The experiment returns
the chosen statement, the outcome of the run and the extracted witness, if any. -/
def adaptiveExtractionExperiment {ProverOut : Transcript plainRoles protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn) ProverOut)
    (prover : AdaptiveProver ambient StmtIn protocol ProverOut) :
    OracleComp World (StmtIn × Outcome plainRoles protocol ProverOut StmtOut × Option WitIn) := do
  let ⟨(stmt, state), chooserLog⟩ ←
    (simulateQ QueryImpl.proverWithCoins prover.choose).withWorldQueryLog
  let ⟨outcome, extracted⟩ ← Plain.extractionExperiment V
    (fun stmt transcript proverOut proverLog verifierLog =>
      E stmt transcript proverOut (chooserLog ++ proverLog) verifierLog)
    stmt (prover.prover stmt state)
  return (stmt, outcome, extracted)

/-- Discarding the extracted witness from the adaptive extraction experiment leaves the
distribution of the adaptive run: the extractor runs after the outcome is fixed. -/
theorem adaptiveExtractionExperiment_marginal {ProverOut : Transcript plainRoles protocol → Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn) ProverOut)
    (prover : AdaptiveProver ambient StmtIn protocol ProverOut)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol)) :
    (fun z => (z.1, z.2.1)) <$> oracle.experiment (adaptiveExtractionExperiment V E prover) =ᵈ
      oracle.experiment (V.adaptiveRun prover) := by
  let Chosen := (StmtIn × prover.State) × QueryLog ambient
  let Ran := Chosen × (Outcome plainRoles protocol ProverOut StmtOut ×
    QueryLog ambient × QueryLog ambient)
  let run : OracleComp World Ran := do
    let chosen ← (simulateQ QueryImpl.proverWithCoins prover.choose).withWorldQueryLog
    let ran ← V.runWithLog chosen.1.1 (prover.prover chosen.1.1 chosen.1.2)
    return (chosen, ran)
  let extract (r : Ran) : OracleComp World (Option WitIn) :=
    match r.2.1.2.2 with
    | none => pure none
    | some _ => liftComp (E r.1.1.1 r.2.1.1 r.2.1.2.1 (r.1.2 ++ r.2.2.1) r.2.2.2).run _
  have hgame : (fun z => (z.1, z.2.1)) <$> adaptiveExtractionExperiment V E prover =
      run >>= fun r => (fun _ => (r.1.1.1, r.2.1)) <$> extract r := by
    simp only [adaptiveExtractionExperiment, Plain.extractionExperiment, run, extract,
      _root_.map_bind, bind_assoc, LawfulMonad.pure_bind, LawfulApplicative.map_pure,
      Verifier.liftWorld_self]
    refine bind_congr fun ⟨⟨stmt, state⟩, chooserLog⟩ => bind_congr fun
      ⟨⟨transcript, proverOut, verdict⟩, proverLog, verifierLog⟩ => ?_
    cases verdict <;> simp
  have hrun : (fun r : Ran => (r.1.1.1, r.2.1)) <$> run = V.adaptiveRun prover := by
    simp only [run, Verifier.adaptiveRun, _root_.map_bind, LawfulApplicative.map_pure]
    conv_rhs => rw [← OracleComp.fst_map_withWorldQueryLog
      (simulateQ QueryImpl.proverWithCoins prover.choose), bind_map_left]
    refine bind_congr fun chosen => ?_
    rw [← Verifier.runWithLog_fst, Functor.map_map, map_eq_bind_pure_comp]
    rfl
  rw [← StatefulOracle.experiment_map, hgame, ← hrun]
  simp only [StatefulOracle.experiment, StatefulOracle.runGame]
  exact EvalDistEq.bind_right (m := ProbComp) _ fun initial =>
    run'_bind_map_const oracle.withImports.impl run extract _ initial

variable (inputRelation : StmtIn → WitIn → Prop)
  (outputRelation : IndexedRelation (Path protocol) StmtOut)
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  {Adversary : Type u}
  (toProver : Adversary → AdaptiveProver ambient StmtIn protocol (Submitted outputRelation))
  (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn)
    (Submitted outputRelation))
  (ε : ℝ≥0∞)

/-- Adaptive knowledge soundness for a given extractor, against a class of adaptive provers that
`toProver` describes. For every adversary in the class, the probability that the verifier accepts
an output statement, the prover's witness satisfies the output relation with it, and the
extractor finds no witness for the chosen input statement is at most `ε`. Every challenge is
sampled fresh. -/
def adaptiveKnowledgeSoundnessWith : Prop :=
  ∀ adversary : Adversary,
    Pr{let ⟨stmt, ⟨transcript, witOut, verdict⟩, extracted⟩ ←
        (world.prod (.fresh _)).experiment (adaptiveExtractionExperiment V E (toProver adversary))}[
      (∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut witOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit] ≤ ε

omit [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- The library's adaptive extraction game at `directDecoder` is the adaptive extraction
experiment, with the chosen statement as the tag of a dependent pair. -/
theorem adaptiveExtractionGame_eq
    (prover : AdaptiveProver ambient StmtIn protocol (Submitted outputRelation)) :
    V.adaptiveExtractionGame (WitIn := fun _ : StmtIn => WitIn)
        (fun _ => (directDecoder outputRelation).reader) E prover =
      (fun z => ⟨z.1, z.2.1, z.2.2⟩) <$> adaptiveExtractionExperiment V E prover := by
  simp only [Verifier.adaptiveExtractionGame, adaptiveExtractionExperiment, _root_.map_bind]
  refine bind_congr fun ⟨⟨stmt, state⟩, chooserLog⟩ => ?_
  rw [← Plain.extractionExperiment_eq_extractionGame V (directDecoder outputRelation).reader
    (fun _ wit => wit) (fun _ _ _ _ => rfl)]
  simp [map_eq_bind_pure_comp]

local notation "RunOutcome" => Outcome plainRoles protocol (Submitted outputRelation) StmtOut

/-- The probability of the adaptive knowledge soundness event is the library's measure of its bad
event. -/
private theorem adaptiveKnowledgeEvent_eq
    (prover : AdaptiveProver ambient StmtIn protocol (Submitted outputRelation)) :
    Pr{let ⟨stmt, ⟨transcript, witOut, verdict⟩, extracted⟩ ←
        (world.prod (.fresh _)).experiment (adaptiveExtractionExperiment V E prover)}[
      (∃ stmtOut, verdict = some stmtOut ∧ outputRelation.rel transcript.path stmtOut witOut) ∧
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit] =
      let : MeasurableSpace StmtIn := ⊤
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace RunOutcome := ⊤
      𝒟[(world.prod (.fresh _)).experiment (V.adaptiveExtractionGame
          (WitIn := fun _ : StmtIn => WitIn) (fun _ => (directDecoder outputRelation).reader) E
          prover)]
        {⟨stmt, outcome, extracted⟩ : Σ _ : StmtIn, RunOutcome × Option WitIn |
          (directDecoder outputRelation).judgement.valid outcome ∧
          ∀ wit ∈ extracted, ¬ inputRelation stmt wit} := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  rw [← prEvent_eq_evalDist _ _ ?measurable, adaptiveExtractionGame_eq,
    StatefulOracle.experiment_map, prEvent_map]
  case measurable =>
    refine measurableSet_setOfPred.mp ((MeasurableSpace.measurableSet_iInf (ι := StmtIn)
      (m := fun stmt => MeasurableSpace.map
        (Sigma.mk (β := fun _ : StmtIn => RunOutcome × Option WitIn) stmt) inferInstance)).mpr
      fun stmt => ?_)
    change MeasurableSet (Sigma.mk (β := fun _ : StmtIn => RunOutcome × Option WitIn) stmt ⁻¹' _)
    convert (MeasurableSet.of_discrete
      (s := {outcome : RunOutcome | valid outputRelation outcome})).prod
      (MeasurableSet.of_discrete (s := {extracted : Option WitIn |
        ∀ wit ∈ extracted, ¬ inputRelation stmt wit})) using 1
    ext ⟨⟨transcript, witOut, verdict⟩, extracted⟩
    simp [valid]
  refine prEvent_congr _ _ _ fun ⟨stmt, ⟨transcript, witOut, verdict⟩, extracted⟩ => ?_
  simp [valid]

/-- Adaptive knowledge soundness agrees with the library's definition at `directDecoder`. The
library definition also requires the extraction experiment to leave the distribution of the
adaptive run unchanged, which `adaptiveExtractionExperiment_marginal` proves. -/
theorem adaptiveKnowledgeSoundnessWith_iff :
    adaptiveKnowledgeSoundnessWith inputRelation outputRelation V world toProver E ε ↔
      let : MeasurableSpace StmtIn := ⊤
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace RunOutcome := ⊤
      V.adaptiveKnowledgeSoundnessWith world toProver (Relation.ofRel inputRelation)
        outputRelation.toFamily (fun _ => directDecoder outputRelation) E ε := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  have marginal (adversary : Adversary) :
      (𝒟[(world.prod (.fresh _)).experiment (V.adaptiveExtractionGame
        (WitIn := fun _ : StmtIn => WitIn) (fun _ => (directDecoder outputRelation).reader) E
        (toProver adversary))]).map ExtractionInterface.observation =
        𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun (toProver adversary))] := by
    rw [← evalDist_map _ ExtractionInterface.measurable_observation,
      ← StatefulOracle.experiment_map, adaptiveExtractionGame_eq, Functor.map_map,
      StatefulOracle.experiment_map]
    exact (adaptiveExtractionExperiment_marginal V E (toProver adversary) _).evalDist_eq
  dsimp only
  constructor
  · intro h adversary
    refine ⟨marginal adversary, le_rfl, ?_⟩
    convert h adversary using 1
    exact (adaptiveKnowledgeEvent_eq inputRelation outputRelation V world E _).symm
  · intro h adversary
    convert (h adversary).2.2 using 1
    exact adaptiveKnowledgeEvent_eq inputRelation outputRelation V world E _

namespace NARG

variable {Proof : Type} {StmtOut : Proof → Type}

/-- An output relation indexed by proofs, read at the path of the one-message protocol that sends
the proof. -/
abbrev atPath (outputRelation : IndexedRelation Proof StmtOut) :
    IndexedRelation (Path (Protocol.narg Proof))
      (fun path => StmtOut (Protocol.narg.pathEquiv path)) :=
  ⟨fun path => outputRelation.Witness (Protocol.narg.pathEquiv path),
    fun path => outputRelation.rel (Protocol.narg.pathEquiv path)⟩

variable (V : Interactive.NARG.Verifier ambient StmtIn Proof StmtOut)
  (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (outputRelation : IndexedRelation Proof StmtOut)

/-- NARG knowledge soundness for a given extractor, against provers that make at most
`queryBound` counted queries. -/
abbrev knowledgeSoundnessWith (queryBound : ℕ)
    (E : Extractor.StraightLine ambient (Protocol.narg Proof) (fun _ : StmtIn => WitIn)
      (Submitted (atPath outputRelation))) (ε : ℝ≥0∞) : Prop :=
  adaptiveKnowledgeSoundnessWith inputRelation (atPath outputRelation) V world
    (fun adv : Interactive.NARG.BoundedProver ambient StmtIn Proof
        (Submitted (atPath outputRelation)) counts queryBound => adv.val) E ε

/-- NARG knowledge soundness: one extractor achieves `error queryBound` at every query bound. -/
abbrev knowledgeSoundness (error : ℕ → ℝ≥0∞) : Prop :=
  ∃ E, ∀ queryBound,
    NARG.knowledgeSoundnessWith inputRelation world V counts outputRelation queryBound E
      (error queryBound)

/-- NARG knowledge soundness agrees with the existing definition at `directDecoder`, at every
input statement and query bound. -/
theorem knowledgeSoundnessWith_iff (queryBound : ℕ)
    (E : Extractor.StraightLine ambient (Protocol.narg Proof) (fun _ : StmtIn => WitIn)
      (Submitted (atPath outputRelation))) (ε : ℝ≥0∞) :
    NARG.knowledgeSoundnessWith inputRelation world V counts outputRelation queryBound E ε ↔
      Interactive.NARG.Verifier.knowledgeSoundnessWith V world counts
        (Relation.ofRel inputRelation) outputRelation.toFamily queryBound
        (fun _ => directDecoder (atPath outputRelation)) E ε :=
  adaptiveKnowledgeSoundnessWith_iff inputRelation (atPath outputRelation) V world _ E ε

end NARG
end Interactive.WitnessContext

namespace Interactive.WitnessContext.NARG

open PFunctor FreeM Oracle OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι StmtIn WitIn Proof : Type} {ambient : OracleSpec ι}
  {ProverOut : Transcript plainRoles (Protocol.narg Proof) → Type}

/-- The output relation of a proof, whose output statement is the unit acceptance: every
accepted proof has the unit witness. -/
abbrev proofOutputRelation : IndexedRelation Proof (fun _ => Unit) :=
  ⟨fun _ => Unit, fun _ _ _ => True⟩

/-- Run the prover's choice of input and its proof, and discard its private output. -/
def withUnit (prover : AdaptiveProver ambient StmtIn (Protocol.narg Proof) ProverOut) :
    AdaptiveProver ambient StmtIn (Protocol.narg Proof) (fun _ => Unit) where
  State := prover.State
  choose := prover.choose
  prover stmt state := do
    let ⟨proof, finish⟩ ← prover.prover stmt state
    let run : OracleComp (unifSpec + ambient) (ProverOut ⟨proof, ()⟩) := finish
    pure ⟨proof, (fun _ => ()) <$> run⟩

/-- Discarding the private output changes the prover's program only by a projection. -/
theorem withUnit_nargProgram
    (prover : AdaptiveProver ambient StmtIn (Protocol.narg Proof) ProverOut) :
    (withUnit prover).nargProgram =
      (fun z => ((z.1, ⟨z.2.1, ()⟩) : StmtIn × (_ : Proof) × Unit)) <$> prover.nargProgram := by
  simp only [AdaptiveProver.nargProgram, withUnit, _root_.map_bind]
  apply bind_congr
  rintro ⟨stmt, state⟩
  simp only [bind_assoc]
  apply bind_congr
  rintro ⟨proof, finish⟩
  simp

/-- Discarding the private output leaves the input statement, the proof and the verdict
unchanged. -/
theorem withUnit_adaptiveRun (V : Interactive.NARG.Verifier ambient StmtIn Proof (fun _ => Unit))
    (prover : AdaptiveProver ambient StmtIn (Protocol.narg Proof) ProverOut) :
    V.adaptiveRun (withUnit prover) =
      (fun z => (z.1, (⟨z.2.1, (), z.2.2.2⟩ :
        Outcome plainRoles (Protocol.narg Proof) (fun _ => Unit) (fun _ => Unit)))) <$>
        V.adaptiveRun prover := by
  rw [Interactive.NARG.adaptiveRun_eq, Interactive.NARG.adaptiveRun_eq, withUnit_nargProgram,
    bind_map_left, ← simulateQ_map, _root_.map_bind]
  apply congrArg (simulateQ QueryImpl.proverWithCoins)
  apply bind_congr
  rintro ⟨stmt, proof, out⟩
  simp only [_root_.map_bind, LawfulApplicative.map_pure]

private theorem unit_narg_acceptance_le
    (V : Interactive.NARG.Verifier ambient StmtIn Proof (fun _ => Unit))
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (inputRelation : StmtIn → WitIn → Prop) (queryBound : ℕ) (ε : ℝ≥0∞)
    (E : Extractor.StraightLine ambient (Protocol.narg Proof) (fun _ : StmtIn => WitIn)
      (fun _ => Unit))
    (h : knowledgeSoundnessWith inputRelation world V counts proofOutputRelation queryBound E ε)
    (prover : Interactive.NARG.BoundedProver ambient StmtIn Proof (fun _ => Unit) counts
      queryBound) :
    let : MeasurableSpace StmtIn := ⊤
    let : MeasurableSpace (Outcome plainRoles (Protocol.narg Proof) (fun _ => Unit)
      (fun _ => Unit)) := ⊤
    𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun prover.val)]
      {z | z.1 ∉ (Relation.ofRel inputRelation).language ∧ z.2.2.2 = some ()} ≤ ε := by
  let RunOutcome := Outcome plainRoles (Protocol.narg Proof) (fun _ => Unit) (fun _ => Unit)
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  have hset : MeasurableSet {z : StmtIn × RunOutcome |
      z.1 ∉ (Relation.ofRel inputRelation).language ∧ z.2.2.2 = some ()} :=
    (MeasurableSet.of_discrete
      (s := {stmt : StmtIn | stmt ∉ (Relation.ofRel inputRelation).language})).prod
      (MeasurableSet.of_discrete (s := {outcome : RunOutcome | outcome.2.2 = some ()}))
  dsimp only
  rw [← prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp hset),
    ← (adaptiveExtractionExperiment_marginal V E prover.val _).prEvent_eq, prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans (h prover)
  rintro ⟨stmt, ⟨transcript, ⟨⟩, verdict⟩, extracted⟩ ⟨hstmt, hverdict⟩
  exact ⟨⟨(), hverdict, trivial⟩, fun wit _ hwit => hstmt ⟨wit, hwit⟩⟩

/-- For proofs, whose output statement is the unit acceptance, knowledge soundness implies
soundness against provers with the same query bound and the same error. -/
theorem proofSoundness_of_knowledgeSoundness
    (V : Interactive.NARG.Verifier ambient StmtIn Proof (fun _ => Unit))
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (inputRelation : StmtIn → WitIn → Prop) (queryBound : ℕ) (ε : ℝ≥0∞)
    (h : ∃ E, knowledgeSoundnessWith inputRelation world V counts proofOutputRelation queryBound
      E ε) :
    Interactive.NARG.Verifier.soundness V world counts (Relation.ofRel inputRelation).language
      (proofOutputRelation (Proof := Proof)).language queryBound ε := by
  obtain ⟨E, hE⟩ := h
  intro ProverOut prover
  change Interactive.NARG.BoundedProver ambient StmtIn Proof ProverOut counts queryBound at prover
  let RunOutcome := Outcome plainRoles (Protocol.narg Proof) ProverOut (fun _ => Unit)
  let UnitOutcome := Outcome plainRoles (Protocol.narg Proof) (fun _ => Unit) (fun _ => Unit)
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  let : MeasurableSpace UnitOutcome := ⊤
  have hbound : IsQueryBoundP (withUnit prover.val).nargProgram counts queryBound := by
    rw [withUnit_nargProgram]
    exact (isQueryBoundP_map_iff ..).mpr prover.property
  have hle := unit_narg_acceptance_le V world counts inputRelation queryBound ε E hE
    ⟨withUnit prover.val, hbound⟩
  dsimp only at hle
  have hout : Measurable (fun outcome : RunOutcome =>
      (⟨outcome.1, (), outcome.2.2⟩ : UnitOutcome)) :=
    measurable_from_top
  have hmap : Measurable (fun z : StmtIn × RunOutcome =>
      (z.1, (⟨z.2.1, (), z.2.2.2⟩ : UnitOutcome))) :=
    measurable_fst.prodMk (hout.comp measurable_snd)
  let falseStmts := {stmt : StmtIn | stmt ∉ (Relation.ofRel inputRelation).language}
  have hset : MeasurableSet {z : StmtIn × UnitOutcome |
      z.1 ∉ (Relation.ofRel inputRelation).language ∧ z.2.2.2 = some ()} :=
    (MeasurableSet.of_discrete (s := falseStmts)).prod
      (MeasurableSet.of_discrete (s := {outcome : UnitOutcome | outcome.2.2 = some ()}))
  rw [withUnit_adaptiveRun, StatefulOracle.experiment_map, evalDist_map _ hmap,
    Measure.map_apply hmap hset] at hle
  refine le_trans (measure_mono ?_) hle
  rintro z ⟨hstmt, ⟨⟨⟩, hverdict, _⟩⟩
  exact ⟨hstmt, hverdict⟩

end Interactive.WitnessContext.NARG
