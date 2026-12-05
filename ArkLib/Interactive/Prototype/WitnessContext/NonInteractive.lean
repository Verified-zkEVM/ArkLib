/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Security
public import ArkLib.Interactive.NonInteractive.Logged
public import ArkLib.Interactive.NonInteractive.Security

/-! # Adaptive and noninteractive games with direct witnesses -/

@[expose] public section

namespace Interactive.WitnessContext

open PFunctor FreeM Oracle OracleSpec OracleComp MeasureTheory
open scoped ENNReal

universe u
variable {ι StmtIn WitIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {StmtOut : Path protocol → Type}
  (inputRelation : StmtIn → WitIn → Prop) (outputRelation : IndexedRelation (Path protocol) StmtOut)
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
  (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  {Adversary : Type u}
  (toProver : Adversary → AdaptiveProver ambient StmtIn protocol (Submitted outputRelation))
  (E : Extractor.StraightLine ambient protocol (fun _ : StmtIn => WitIn)
    (Submitted outputRelation))
  (ε : ℝ≥0∞)

/-- Knowledge soundness for a given extractor against a class of adaptive provers, each of which
chooses its input statement before the run. -/
abbrev adaptiveKnowledgeSoundnessWith : Prop :=
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol (Submitted outputRelation) StmtOut) := ⊤
  let embedding := SubSpec.identity ambient
  knowledgeSoundnessWith inputRelation (V.adaptiveModelOn world toProver embedding)
    (V.adaptiveStraightLineOn (WitIn := fun _ : StmtIn => WitIn) world toProver
      (fun _ => directDecoder outputRelation) embedding) (valid outputRelation) ⟨E⟩ ε

/-- Adaptive knowledge soundness agrees with the existing definition at `directDecoder` for every
input statement. -/
theorem adaptiveKnowledgeSoundnessWith_iff :
    adaptiveKnowledgeSoundnessWith inputRelation outputRelation V world toProver E ε ↔
      let : MeasurableSpace StmtIn := ⊤
      let : MeasurableSpace WitIn := ⊤
      let : MeasurableSpace (Outcome plainRoles protocol (Submitted outputRelation) StmtOut) := ⊤
      V.adaptiveKnowledgeSoundnessWith world toProver (Relation.ofRel inputRelation)
        outputRelation.toFamily (fun _ => directDecoder outputRelation) E ε := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol (Submitted outputRelation) StmtOut) := ⊤
  apply knowledgeSoundnessWith_iff inputRelation _ _ outputRelation _ _
    (directDecoder_valid outputRelation)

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

private theorem unit_acceptance_le {RunOutcome : Type} [MeasurableSpace StmtIn]
    [MeasurableSpace RunOutcome] [MeasurableSpace WitIn] (inputRelation : StmtIn → WitIn → Prop)
    (accepts : RunOutcome → Prop) (model : AdversaryModel StmtIn RunOutcome)
    (interface : ExtractionInterface model (fun _ => WitIn)) (E : interface.Ext) (ε : ℝ≥0∞)
    (h : WitnessContext.knowledgeSoundnessWith inputRelation model interface accepts E ε)
    (adv : model.Adv)
    (hset : MeasurableSet {z : StmtIn × RunOutcome |
      z.1 ∉ (Relation.ofRel inputRelation).language ∧ accepts z.2}) :
    model.outcome adv {z | z.1 ∉ (Relation.ofRel inputRelation).language ∧ accepts z.2} ≤ ε := by
  obtain ⟨hm, _, hb⟩ := h adv
  rw [← hm, Measure.map_apply ExtractionInterface.measurable_observation hset]
  refine (measure_mono ?_).trans hb
  intro z hz
  have hz' : z.1 ∉ (Relation.ofRel inputRelation).language ∧ accepts z.2.1 := hz
  exact ⟨hz'.2, fun wit _ hwit => hz'.1 ⟨wit, hwit⟩⟩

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
  let : MeasurableSpace WitIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  let falseStmts := {stmt : StmtIn | stmt ∉ (Relation.ofRel inputRelation).language}
  have hset : MeasurableSet {z : StmtIn × RunOutcome |
      z.1 ∉ (Relation.ofRel inputRelation).language ∧ valid (atPath proofOutputRelation) z.2} :=
    (MeasurableSet.of_discrete (s := falseStmts)).prod
      (MeasurableSet.of_discrete
        (s := {outcome : RunOutcome | valid (atPath proofOutputRelation) outcome}))
  let toProver (adv : Interactive.NARG.BoundedProver ambient StmtIn Proof (fun _ => Unit)
      counts queryBound) := adv.val
  let model := V.adaptiveModelOn world toProver (SubSpec.identity ambient)
  let interface := V.adaptiveStraightLineOn (WitIn := fun _ : StmtIn => WitIn) world toProver
    (fun _ => directDecoder (atPath proofOutputRelation)) (SubSpec.identity ambient)
  have hb := unit_acceptance_le inputRelation (valid (atPath proofOutputRelation)) model interface
    ⟨E⟩ ε h prover hset
  have hevent : {z : StmtIn × RunOutcome | z.1 ∉ (Relation.ofRel inputRelation).language ∧
      valid (atPath proofOutputRelation) z.2} =
      {z : StmtIn × RunOutcome |
        z.1 ∉ (Relation.ofRel inputRelation).language ∧ z.2.2.2 = some ()} := by
    ext ⟨stmt, transcript, wit, verdict⟩
    constructor
    · rintro ⟨hstmt, ⟨⟩, hverdict, _⟩
      exact ⟨hstmt, hverdict⟩
    · rintro ⟨hstmt, hverdict⟩
      exact ⟨hstmt, (), hverdict, trivial⟩
  rw [hevent] at hb
  exact hb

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
