/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.NonInteractive
public import ArkLib.Interactive.NonInteractive.Composition
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! # Direct witness equality with a fresh verifier bit -/

@[expose] public section

open PFunctor FreeM Interactive Oracle OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Interactive.WitnessContext.Examples.FreshBit

/-- The world has one query that returns a fresh Boolean. -/
abbrev bitSpec : OracleSpec Unit := fun _ => Bool
/-- The oracle samples an independent bit on each query. -/
def bits : StatefulOracle unifSpec bitSpec where
  State := Unit
  init := pure ()
  impl := ⟨fun _ st => (fun b : Bool => (b, st)) <$> ($ᵗ Bool)⟩
/-- The input relation contains no valid pair. -/
abbrev falseInput : Relation Unit := .ofRel (fun (_ _ : Unit) => False)

/-- Every query counts toward the budget. -/
abbrev countBit (_ : ℕ ⊕ Unit) : Prop := True

/-- The verifier draws its accepted output bit after the prover submits. -/
def first : Interactive.NARG.Verifier bitSpec Unit Unit (fun _ => Bool) where
  decide _ _ _ := liftM (bitSpec.query ())

/-- The second verifier accepts both Boolean inputs. -/
def second : Interactive.NARG.Verifier bitSpec Bool Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

/-- The output statement and the submitted guess must agree. -/
abbrev output : IndexedRelation Unit (fun _ => Bool) := ⟨fun _ => Bool, fun _ b w => b = w⟩

/-- The fixed bridge reads the submitted guess. -/
abbrev guessDecoder :=
  directDecoder (roles := plainRoles) (WitnessContext.NARG.atPath output)

/-- The extractor always fails. -/
def failFirst : Extractor.StraightLine bitSpec (Protocol.narg Unit)
    falseInput.Witness (fun _ => Bool) := fun _ _ _ _ _ => failure

private theorem extraction_observation {StmtIn P StmtOut Out WitOut : Type} {WitIn : StmtIn → Type}
    (verifier : Interactive.NARG.Verifier bitSpec StmtIn P (fun _ => StmtOut))
    (reader : StmtIn → Extractor.OutputReader (protocol := Protocol.narg P) (roles := plainRoles)
      (StmtOut := fun _ => StmtOut) (ProverOut := fun _ => Out) (WitOut := fun _ => WitOut))
    (E : Extractor.StraightLine bitSpec (Protocol.narg P) WitIn (fun _ => WitOut))
    (adv : AdaptiveProver bitSpec StmtIn (Protocol.narg P) (fun _ => Out))
    (hE : ∀ stmt tr wout pl vl, ∃ w, (E stmt tr wout pl vl).run = pure w) :
    ExtractionInterface.observation <$>
        (bits.prod (.fresh _)).experiment (verifier.adaptiveExtractionGame reader E adv) =
      (bits.prod (.fresh _)).experiment (verifier.adaptiveRun adv) := by
  rw [Interactive.NARG.adaptiveExtractionGame_eq, Interactive.NARG.adaptiveRun_eq,
    Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl,
    Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl, ← StatefulOracle.experiment_map]
  congr 1
  unfold Interactive.NARG.extractionProgram
  simp only [_root_.map_bind]
  conv_rhs =>
    rw [← loggingOracle.fst_map_run_simulateQ adv.nargProgram, bind_map_left]
  apply bind_congr
  rintro ⟨⟨stmt, p, out⟩, log⟩
  let tr : Transcript plainRoles (Protocol.narg P) := ⟨p, ()⟩
  change _ = (liftComp (verifier.decide stmt tr.path (toPlainView _ tr)).run _ >>= _)
  conv_rhs =>
    rw [← loggingOracle.fst_map_run_simulateQ
      (verifier.decide stmt tr.path (toPlainView _ tr)).run, liftComp_map, bind_map_left]
  apply bind_congr
  rintro ⟨(_ | t), decision⟩
  · rfl
  · change ExtractionInterface.observation <$>
        ((reader stmt ⟨tr, out, some t⟩ t rfl).elim (pure none)
          (fun w => (E stmt tr w log.publicQueries decision).run) >>= _) = _
    cases reader stmt ⟨tr, out, some t⟩ t rfl with
    | none => rfl
    | some w =>
      obtain ⟨wit, hwit⟩ := hE stmt tr w log.publicQueries decision
      rw [Option.elim_some, hwit, LawfulMonad.pure_bind, LawfulApplicative.map_pure]
      rfl

private theorem run_bound (adv : AdaptiveProver bitSpec Unit (Protocol.narg Unit)
    (fun _ => Bool)) :
    Pr{let z ← (bits.prod (.fresh _)).experiment (first.adaptiveRun adv)}[
      z.2.2.2 = some z.2.2.1] ≤ (2 : ℝ≥0∞)⁻¹ := by
  rw [Interactive.NARG.adaptiveRun_eq,
    Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl]
  rw [StatefulOracle.experiment_bind]
  apply prEvent_bind_le_of_forall_le
  rintro ⟨⟨stmt, p, guess⟩, st⟩
  cases stmt
  cases p
  let result (b : Bool) : Unit ×
      Outcome plainRoles (Protocol.narg Unit) (fun _ => Bool) (fun _ => Bool) :=
    ((), ⟨⟨(), ()⟩, guess, some b⟩)
  let draw : OracleComp (unifSpec + bitSpec) Bool :=
    liftComp (liftM (bitSpec.query ()) : OracleComp bitSpec Bool) _
  change Pr{let z ← bits.withImports.impl.run st (result <$> draw)}[
    z.2.2.2 = some z.2.2.1] ≤ _
  simp only [QueryImpl.Stateful.run, simulateQ_map, StateT.run'_map', prEvent_map]
  have hdraw : (simulateQ bits.withImports.impl draw).run' st = $ᵗ Bool := by
    change (simulateQ (unifSpec.passthrough + bits.impl) (liftComp _ _)).run' st = _
    rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_right, simulateQ_spec_query]
    change Prod.fst <$> ((fun b : Bool => (b, st)) <$> ($ᵗ Bool)) = _
    rw [Functor.map_map]
    exact LawfulFunctor.id_map _
  rw [hdraw]
  simpa [result] using (SampleableType.prEvent_uniformSample_eq_singleton guess).le

/-- A witness submitted before the verifier draws a fresh bit matches it with probability
at most one half. -/
theorem first_bound (adv : AdaptiveProver bitSpec Unit (Protocol.narg Unit) (fun _ => Bool)) :
    Pr{let z ← bits.experiment (Interactive.NARG.extractionProgram first
      (fun _ => guessDecoder.reader) failFirst adv)}[z.2.1.2.2 = some z.2.1.2.1] ≤
      (2 : ℝ≥0∞)⁻¹ := by
  have he := extraction_observation first (fun _ => guessDecoder.reader) failFirst adv
    (fun _ _ _ _ _ => ⟨none, rfl⟩)
  rw [Interactive.NARG.adaptiveExtractionGame_eq,
    Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl] at he
  simpa only [← he, prEvent_map, ExtractionInterface.observation] using run_bound adv

/-- The fresh-bit verifier has knowledge error at most one half for the failing extractor. -/
theorem first_knowledge (Q : ℕ) :
    NARG.knowledgeSoundnessWith falseInput.rel bits first countBit output Q failFirst 2⁻¹ := by
  apply (NARG.knowledgeSoundnessWith_iff ..).mpr
  intro bounded
  let adv := bounded.val
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSpace (Outcome plainRoles (Protocol.narg Unit)
    (fun _ => Bool) (fun _ => Bool)) := ⊤
  let : ∀ s, MeasurableSpace (falseInput.Witness s) := fun _ => ⊤
  refine ⟨?_, le_rfl, ?_⟩
  · dsimp only [Verifier.adaptiveStraightLineOn, Verifier.adaptiveModelOn]
    rw [← evalDist_map _ ExtractionInterface.measurable_observation]
    exact congrArg _
      (extraction_observation first (fun _ => guessDecoder.reader) failFirst adv
        (fun _ _ _ _ _ => ⟨none, rfl⟩))
  · dsimp only [Verifier.adaptiveStraightLineOn]
    rw [Interactive.NARG.adaptiveExtractionGame_eq,
      Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl]
    let event (z : (s : Unit) ×
        Outcome plainRoles (Protocol.narg Unit) (fun _ => Bool) (fun _ => Bool) ×
          Option (falseInput.Witness s)) : Prop := z.2.1.2.2 = some z.2.1.2.1
    have hevent : {z | guessDecoder.judgement.valid z.2.1 ∧
        ∀ wit ∈ z.2.2, ¬ falseInput.rel z.1 wit} = {z | event z} := by
      ext z
      simp [event, Extractor.OutputDecoder.judgement, OutputJudgement.valid,
        OutputJudgement.ofOutcome, guessDecoder, directDecoder, falseInput, output, Relation.ofRel]
    rw [hevent, ← prEvent_eq_evalDist _ event]
    · exact first_bound adv
    · apply measurableSet_setOfPred.mp
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro stmt
      let Outcome := Outcome plainRoles (Protocol.narg Unit) (fun _ => Bool) (fun _ => Bool)
      exact measurable_fst (MeasurableSet.of_discrete (s := {obs : Outcome |
        obs.2.2 = some obs.2.1}))

private def fixedProver {StmtIn P W : Type} (s : StmtIn) (p : P) (w : W) :
    AdaptiveProver bitSpec StmtIn (Protocol.narg P) (fun _ => W) :=
  ⟨Unit, pure (s, ()), fun _ _ => pure ⟨p, pure w⟩⟩

/-- No extractor gives the fresh-bit composite knowledge soundness with error below one, even
against zero-query adversaries. -/
theorem composite_error {ε : ℝ≥0∞} (hε : ε < 1)
    (E : Extractor.StraightLine bitSpec (Protocol.narg (Unit × Unit))
      falseInput.Witness (fun _ => Unit)) :
    ¬ NARG.knowledgeSoundnessWith falseInput.rel bits (Interactive.NARG.Verifier.seq first second)
      countBit NARG.proofOutputRelation 0 E ε := by
  let adv := fixedProver () ((), ()) ()
  let Outcome := Outcome plainRoles (Protocol.narg (Unit × Unit)) (fun _ => Unit) (fun _ => Unit)
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSpace Outcome := ⊤
  let : ∀ s, MeasurableSpace (falseInput.Witness s) := fun _ => ⊤
  let accepted : Unit × Outcome := ((), ⟨⟨((), ()), ()⟩, (), some ()⟩)
  let V := Interactive.NARG.Verifier.seq first second
  intro h
  have hadv : IsQueryBoundP adv.nargProgram countBit 0 := by
    simp [adv, fixedProver, AdaptiveProver.nargProgram]
  obtain ⟨hm, _, hb⟩ := h ⟨adv, hadv⟩
  dsimp only [Verifier.adaptiveStraightLineOn, Verifier.adaptiveModelOn] at hm
  have hs : MeasurableSet ({accepted} : Set (Unit × Outcome)) := MeasurableSet.singleton _
  have hmass := congrArg (fun μ : Measure (Unit × Outcome) => μ {accepted}) hm
  rw [Measure.map_apply ExtractionInterface.measurable_observation hs] at hmass
  have hone : 𝒟[(bits.prod (.fresh _)).experiment (V.adaptiveRun adv)]
      ({accepted} : Set (Unit × Outcome)) = 1 := by
    rw [← prEvent_eq_evalDist_singleton, Interactive.NARG.adaptiveRun_eq,
      Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl]
    refine prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_
    have hz' := StatefulOracle.support_experiment_subset bits _ hz
    change z ∈ support ((liftM ((unifSpec + bitSpec).query (.inr ())) :
      OracleComp (unifSpec + bitSpec) Bool) >>= fun _ => pure accepted) at hz'
    rw [mem_support_bind_iff] at hz'
    obtain ⟨_, _, hz'⟩ := hz'
    rwa [mem_support_pure_iff] at hz'
  change _ = 𝒟[(bits.prod (.fresh _)).experiment (V.adaptiveRun adv)] {accepted} at hmass
  rw [hone] at hmass
  apply hε.not_ge
  calc
    1 = _ := hmass.symm
    _ ≤ _ := measure_mono (fun z hz => by
      have heq : ExtractionInterface.observation z = accepted := hz
      have hv : z.2.1.2.2 = some () := congrArg (fun o => o.2.2.2) heq
      exact ⟨⟨(), hv, trivial⟩, fun _ _ => id⟩)
    _ ≤ ε := hb

private abbrev BitOutcome :=
  Outcome plainRoles (Protocol.narg Unit) (fun _ => Bool) (fun _ => Bool)

private def falseAccept (z : Unit × BitOutcome) : Prop := z.1 ∉ falseInput.language ∧
  ∃ t, z.2.2.2 = some t ∧ t ∈ output.language (Protocol.narg.pathEquiv z.2.1.path)

private theorem false_input_mass :
    let : MeasurableSpace Unit := ⊤
    let : MeasurableSpace BitOutcome := ⊤
    𝒟[(bits.prod (.fresh _)).experiment (first.adaptiveRun (fixedProver () () false))]
      {z | falseAccept z} = 1 := by
  intro _ _
  have hmeas : Measurable falseAccept := by
    apply measurableSet_setOfPred.mp
    exact (MeasurableSet.of_discrete (s := {x : Unit | x ∉ falseInput.language})).prod
      (MeasurableSet.of_discrete (s := {obs : BitOutcome | ∃ t, obs.2.2 = some t ∧
        t ∈ output.language (Protocol.narg.pathEquiv obs.1.path)}))
  rw [← prEvent_eq_evalDist _ falseAccept hmeas, Interactive.NARG.adaptiveRun_eq,
    Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl]
  change Pr{let z ← bits.experiment (do
    let b ← liftM ((unifSpec + bitSpec).query (.inr ()))
    pure ((), (⟨⟨(), ()⟩, false, some b⟩ : BitOutcome)))}[falseAccept z] = 1
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  have hs := StatefulOracle.support_experiment_subset bits _ hz
  rw [mem_support_bind_iff] at hs
  obtain ⟨b, _, hs⟩ := hs
  rw [mem_support_pure_iff] at hs
  subst z
  exact ⟨fun ⟨_, h⟩ => h, b, rfl, b, rfl⟩

/-- The first verifier fails language soundness below one even for a zero-query prover. -/
theorem not_languageSound {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ Interactive.NARG.Verifier.soundness first bits countBit falseInput.language
      output.language 0 ε := by
  intro h
  have hq : IsQueryBoundP (fixedProver () () false).nargProgram countBit 0 := by
    simp [fixedProver, AdaptiveProver.nargProgram]
  have hb := h (fun _ => Bool) ⟨fixedProver () () false, hq⟩
  exact hε.not_ge (false_input_mass.symm.le.trans hb)

end Interactive.WitnessContext.Examples.FreshBit
