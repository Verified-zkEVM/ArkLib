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
variable {ι X A : Type} {ambient : OracleSpec ι} {s : Protocol} {T : Path s → Type}
  (rin : X → A → Prop) (O : CtxRelation (Path s) T)
  [∀ q, SampleableType (challengeSpec plainRoles s q)]
  (V : Verifier ambient s X T) (world : StatefulOracle unifSpec ambient)
  {Adv : Type u} (play : Adv → AdaptiveProver ambient X s (Submitted O))
  (E : Extractor.StraightLine ambient s (fun _ : X => A) (Submitted O)) (ε : ℝ≥0∞)

/-- Knowledge soundness for a class of adaptive provers against a fixed extractor. -/
abbrev adaptiveKnowledgeSoundnessWith : Prop :=
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (Outcome plainRoles s (Submitted O) T) := ⊤
  let embedding := SubSpec.identity ambient
  knowledgeSoundnessWith rin (V.adaptiveModelOn world play embedding)
    (V.adaptiveStraightLineOn (WitIn := fun _ : X => A) world play
      (fun _ => directDecoder O) embedding) (valid O) ⟨E⟩ ε

/-- The adaptive game uses the same direct decoder at every input. -/
theorem adaptiveKnowledgeSoundnessWith_iff :
    adaptiveKnowledgeSoundnessWith rin O V world play E ε ↔
      let : MeasurableSpace X := ⊤
      let : MeasurableSpace A := ⊤
      let : MeasurableSpace (Outcome plainRoles s (Submitted O) T) := ⊤
      V.adaptiveKnowledgeSoundnessWith world play (Relation.ofRel rin) O.toFamily
        (fun _ => directDecoder O) E ε := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (Outcome plainRoles s (Submitted O) T) := ⊤
  apply knowledgeSoundnessWith_iff rin _ _ O _ _ (directDecoder_valid O)

namespace NARG

variable {Proof : Type} {U : Proof → Type}

/-- The output relation at the one-message path of the proof. -/
abbrev atPath (O : CtxRelation Proof U) :
    CtxRelation (Path (Protocol.narg Proof)) (fun p => U (Protocol.narg.pathEquiv p)) :=
  ⟨fun p => O.Witness (Protocol.narg.pathEquiv p), fun p => O.rel (Protocol.narg.pathEquiv p)⟩

variable (V : Interactive.NARG.Verifier ambient X Proof U)
  (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (O : CtxRelation Proof U)

/-- Knowledge soundness against query-bounded NARG provers with a fixed extractor. -/
abbrev knowledgeSoundnessWith (Q : ℕ)
    (E : Extractor.StraightLine ambient (Protocol.narg Proof) (fun _ : X => A)
      (Submitted (atPath O))) (ε : ℝ≥0∞) : Prop :=
  adaptiveKnowledgeSoundnessWith rin (atPath O) V world
    (fun adv : Interactive.NARG.BoundedProver ambient X Proof (Submitted (atPath O)) counts Q =>
      adv.val) E ε

/-- The same NARG extractor works at every query budget. -/
abbrev knowledgeSoundness (error : ℕ → ℝ≥0∞) : Prop :=
  ∃ E, ∀ Q, NARG.knowledgeSoundnessWith rin world V counts O Q E (error Q)

/-- The existing NARG game agrees with the direct game at every input and budget. -/
theorem knowledgeSoundnessWith_iff (Q : ℕ)
    (E : Extractor.StraightLine ambient (Protocol.narg Proof) (fun _ : X => A)
      (Submitted (atPath O))) (ε : ℝ≥0∞) :
    NARG.knowledgeSoundnessWith rin world V counts O Q E ε ↔
      Interactive.NARG.Verifier.knowledgeSoundnessWith V world counts (Relation.ofRel rin)
        O.toFamily Q (fun _ => directDecoder (atPath O)) E ε :=
  adaptiveKnowledgeSoundnessWith_iff rin (atPath O) V world _ E ε

end NARG
end Interactive.WitnessContext

namespace Interactive.WitnessContext.NARG

open PFunctor FreeM Oracle OracleSpec OracleComp MeasureTheory
open scoped ENNReal

variable {ι X A Proof : Type} {ambient : OracleSpec ι}
  {Out : Transcript plainRoles (Protocol.narg Proof) → Type}

/-- The unit verdict has a valid unit witness. -/
abbrev proofOutput : CtxRelation Proof (fun _ => Unit) :=
  ⟨fun _ => Unit, fun _ _ _ => True⟩

/-- Run the original chooser and prover, discarding only its final local output. -/
def withUnit (p : AdaptiveProver ambient X (Protocol.narg Proof) Out) :
    AdaptiveProver ambient X (Protocol.narg Proof) (fun _ => Unit) where
  State := p.State
  choose := p.choose
  prover x st := do
    let ⟨proof, finish⟩ ← p.prover x st
    let run : OracleComp (unifSpec + ambient) (Out ⟨proof, ()⟩) := finish
    pure ⟨proof, (fun _ => ()) <$> run⟩

/-- Erasing the private output from the flattened prover preserves its program up to projection. -/
theorem withUnit_nargProgram (p : AdaptiveProver ambient X (Protocol.narg Proof) Out) :
    (withUnit p).nargProgram =
      (fun z => ((z.1, ⟨z.2.1, ()⟩) : X × (_ : Proof) × Unit)) <$> p.nargProgram := by
  simp only [AdaptiveProver.nargProgram, withUnit, _root_.map_bind]
  apply bind_congr
  rintro ⟨x, st⟩
  simp only [bind_assoc]
  apply bind_congr
  rintro ⟨p, finish⟩
  simp

/-- Erasing the private output leaves the input, proof and verdict unchanged. -/
theorem withUnit_adaptiveRun (V : Interactive.NARG.Verifier ambient X Proof (fun _ => Unit))
    (p : AdaptiveProver ambient X (Protocol.narg Proof) Out) :
    V.adaptiveRun (withUnit p) =
      (fun z => (z.1, (⟨z.2.1, (), z.2.2.2⟩ :
        Outcome plainRoles (Protocol.narg Proof) (fun _ => Unit) (fun _ => Unit)))) <$>
        V.adaptiveRun p := by
  rw [Interactive.NARG.adaptiveRun_eq, Interactive.NARG.adaptiveRun_eq, withUnit_nargProgram,
    bind_map_left, ← simulateQ_map, _root_.map_bind]
  apply congrArg (simulateQ QueryImpl.proverWithCoins)
  apply bind_congr
  rintro ⟨x, proof, out⟩
  simp only [_root_.map_bind, LawfulApplicative.map_pure]

private theorem unit_acceptance_le {Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    [MeasurableSpace A] (rin : X → A → Prop) (accepts : Ω → Prop)
    (M : AdversaryModel X Ω) (I : ExtractionInterface M (fun _ => A)) (E : I.Ext)
    (ε : ℝ≥0∞) (h : WitnessContext.knowledgeSoundnessWith rin M I accepts E ε)
    (adv : M.Adv)
    (hset : MeasurableSet {z : X × Ω | z.1 ∉ (Relation.ofRel rin).language ∧ accepts z.2}) :
    M.outcome adv {z | z.1 ∉ (Relation.ofRel rin).language ∧ accepts z.2} ≤ ε := by
  let accepted : Set (X × Ω) := {z | z.1 ∉ (Relation.ofRel rin).language ∧ accepts z.2}
  obtain ⟨hm, _, hb⟩ := h adv
  rw [← hm, Measure.map_apply ExtractionInterface.measurable_observation hset]
  refine (measure_mono ?_).trans hb
  intro z hz
  have hz' : z.1 ∉ (Relation.ofRel rin).language ∧ accepts z.2.1 := hz
  exact ⟨hz'.2, fun w _ hw => hz'.1 ⟨w, hw⟩⟩

private theorem unit_narg_acceptance_le
    (V : Interactive.NARG.Verifier ambient X Proof (fun _ => Unit))
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (rin : X → A → Prop) (Q : ℕ) (ε : ℝ≥0∞)
    (E : Extractor.StraightLine ambient (Protocol.narg Proof) (fun _ : X => A) (fun _ => Unit))
    (h : knowledgeSoundnessWith rin world V counts proofOutput Q E ε)
    (p : Interactive.NARG.BoundedProver ambient X Proof (fun _ => Unit) counts Q) :
    let : MeasurableSpace X := ⊤
    let : MeasurableSpace (Outcome plainRoles (Protocol.narg Proof) (fun _ => Unit)
      (fun _ => Unit)) := ⊤
    𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun p.val)]
      {z | z.1 ∉ (Relation.ofRel rin).language ∧ z.2.2.2 = some ()} ≤ ε := by
  let Obs := Outcome plainRoles (Protocol.narg Proof) (fun _ => Unit) (fun _ => Unit)
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace Obs := ⊤
  have hset : MeasurableSet {z : X × Obs |
      z.1 ∉ (Relation.ofRel rin).language ∧ valid (atPath proofOutput) z.2} :=
    (MeasurableSet.of_discrete (s := {x : X | x ∉ (Relation.ofRel rin).language})).prod
      (MeasurableSet.of_discrete (s := {obs : Obs | valid (atPath proofOutput) obs}))
  let play (adv : Interactive.NARG.BoundedProver ambient X Proof (fun _ => Unit) counts Q) :=
    adv.val
  let M := V.adaptiveModelOn world play (SubSpec.identity ambient)
  let I := V.adaptiveStraightLineOn (WitIn := fun _ : X => A) world play
    (fun _ => directDecoder (atPath proofOutput)) (SubSpec.identity ambient)
  have hb := unit_acceptance_le rin (valid (atPath proofOutput)) M I ⟨E⟩ ε h p hset
  have hevent : {z : X × Obs | z.1 ∉ (Relation.ofRel rin).language ∧
      valid (atPath proofOutput) z.2} =
      {z : X × Obs | z.1 ∉ (Relation.ofRel rin).language ∧ z.2.2.2 = some ()} := by
    ext z
    constructor
    · rintro ⟨hx, t, ht, _⟩
      cases t
      exact ⟨hx, ht⟩
    · rintro ⟨hx, hv⟩
      exact ⟨hx, (), hv, trivial⟩
  rw [hevent] at hb
  exact hb

/-- Knowledge soundness for unit-output proofs implies soundness at the same query budget. -/
theorem proofSoundness_of_knowledgeSoundness
    (V : Interactive.NARG.Verifier ambient X Proof (fun _ => Unit))
    (world : StatefulOracle unifSpec ambient) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (rin : X → A → Prop) (Q : ℕ) (ε : ℝ≥0∞)
    (h : ∃ E, knowledgeSoundnessWith rin world V counts proofOutput Q E ε) :
    Interactive.NARG.Verifier.soundness V world counts (Relation.ofRel rin).language
      (proofOutput (Proof := Proof)).language Q ε := by
  obtain ⟨E, hE⟩ := h
  intro Out p
  change Interactive.NARG.BoundedProver ambient X Proof Out counts Q at p
  let Obs := Outcome plainRoles (Protocol.narg Proof) Out (fun _ => Unit)
  let UObs := Outcome plainRoles (Protocol.narg Proof) (fun _ => Unit) (fun _ => Unit)
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Obs := ⊤
  let : MeasurableSpace UObs := ⊤
  have hQ : IsQueryBoundP (withUnit p.val).nargProgram counts Q := by
    rw [withUnit_nargProgram]
    exact (isQueryBoundP_map_iff ..).mpr p.property
  have hle := unit_narg_acceptance_le V world counts rin Q ε E hE ⟨withUnit p.val, hQ⟩
  dsimp only at hle
  have hout : Measurable (fun obs : Obs => (⟨obs.1, (), obs.2.2⟩ : UObs)) :=
    measurable_from_top
  have hmap : Measurable (fun z : X × Obs => (z.1, (⟨z.2.1, (), z.2.2.2⟩ : UObs))) :=
    measurable_fst.prodMk (hout.comp measurable_snd)
  have hset : MeasurableSet {z : X × UObs |
      z.1 ∉ (Relation.ofRel rin).language ∧ z.2.2.2 = some ()} :=
    (MeasurableSet.of_discrete (s := {x : X | x ∉ (Relation.ofRel rin).language})).prod
      (MeasurableSet.of_discrete (s := {obs : UObs | obs.2.2 = some ()}))
  rw [withUnit_adaptiveRun, StatefulOracle.experiment_map, evalDist_map _ hmap,
    Measure.map_apply hmap hset] at hle
  refine le_trans (measure_mono ?_) hle
  rintro z ⟨hin, ⟨⟨⟩, hv, _⟩⟩
  exact ⟨hin, hv⟩

end Interactive.WitnessContext.NARG
