/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import ArkLib.Interactive.NonInteractive.Logged
import ArkLib.Interactive.NonInteractive.Composition
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.FinRatPMF

/-!
# Sequential extraction in a shared stateful world

Both decisions set a register to true. The first extractor reads the register and the second
clears it. Each extractor succeeds immediately after its own decision. Running the second
extractor before the first makes the first extractor fail. The composite admits a constant
extractor because its input relation is always true.

In the fresh-bit test both extractors are deterministic and make no queries. A valid middle
witness must equal the first verifier's fresh bit. The prover commits its witness before that
draw, while the second extractor receives the bit as its statement. The component errors are
at most one half and zero. The prescribed sequence fails even on a true input, where a constant
extractor can succeed. With an admissible false input, every extractor fails and the composite
has knowledge error one.
-/

namespace Interactive.Tests.NARGExtractionSequence

open PFunctor FreeM OracleSpec OracleComp Oracle MeasureTheory
open scoped ENNReal

private abbrev spec : OracleSpec (Option Bool) := fun _ => Bool

private def world : StatefulOracle unifSpec spec where
  State := Bool
  init := pure false
  impl := ⟨fun cmd st => pure (st, cmd.getD st)⟩

private def V : NARG.Verifier spec Unit Unit (fun _ => Unit) where
  decide _ _ _ := OptionT.mk do
    let _ ← liftM (spec.query (some true))
    return some ()

private abbrev R : PromiseRelation Unit := .ofRel (fun (_ _ : Unit) => True)

private abbrev Ext (P : Type) :=
  Extractor.StraightLine spec (Protocol.narg P) R.Witness (fun _ => Unit)

private def readBit : Ext Unit := fun _ _ _ _ _ => OptionT.mk do
  let b : Bool ← liftM ((unifSpec + spec).query (.inr none))
  return if b then some () else none

private def clearBit : Ext Unit := fun _ _ _ _ _ => OptionT.mk do
  let _ ← liftM ((unifSpec + spec).query (.inr (some false)))
  return some ()

private def extractBoth : Ext (Unit × Unit) := fun stmt tr w pl vl => do
  let middle ← clearBit () ⟨tr.1.2, ()⟩ w pl vl
  readBit stmt ⟨tr.1.1, ()⟩ middle pl vl

private abbrev decoder (P : Type) (stmt : Unit) :
    Extractor.OutputDecoder (protocol := Protocol.narg P) (roles := plainRoles) (ProverOut := fun
      _ => Unit)
      (WitOut := fun _ => Unit) (NARG.Verifier.proofOutput P ∘ Protocol.narg.pathEquiv) :=
  ⟨fun _ _ => some stmt, fun _ _ _ => some (), fun _ _ _ => ()⟩

private abbrev RunOutcome (P : Type) :=
  Outcome plainRoles (Protocol.narg P) (fun _ => Unit) (fun _ => Unit)

private abbrev Chosen (P : Type) := Unit × (_ : P) × Unit

private def accepted {P : Type} (x : Chosen P) : Unit × RunOutcome P :=
  (x.1, ⟨⟨x.2.1, ()⟩, x.2.2, some ()⟩)

private def result {P : Type} (w : Option Unit) (x : Chosen P) :
    (stmt : Unit) × RunOutcome P × Option (R.Witness stmt) := ⟨x.1, (accepted x).2, w⟩

private def afterProver {P : Type} (v : NARG.Verifier spec Unit P (fun _ => Unit))
    (e : Ext P) (x : Chosen P) (pl : QueryLog spec) :
    OracleComp (unifSpec + spec) ((stmt : Unit) × RunOutcome P × Option (R.Witness stmt)) := do
  let tr : Transcript plainRoles (Protocol.narg P) := ⟨x.2.1, ()⟩
  let (verdict, vl) ← liftComp (v.decide x.1 tr.path (toPlainView _ tr)).run.withQueryLog
    (unifSpec + spec)
  let w ← match verdict with
    | none => pure none
    | some _ => (e x.1 tr () pl vl).run
  return ⟨x.1, ⟨tr, x.2.2, verdict⟩, w⟩

private theorem collapse {A B : Type} (p : OracleComp (unifSpec + spec) A)
    (k : A → OracleComp (unifSpec + spec) B) (f : A → B)
    (h : ∀ x st, world.withImports.impl.run st (k x) = pure (f x)) :
    world.experiment (p >>= k) = f <$> world.experiment p := by
  rw [StatefulOracle.experiment_bind, StatefulOracle.experiment_eq_map_experimentWithState,
    Functor.map_map, map_eq_pure_bind]
  exact bind_congr fun x => h x.1 x.2

private theorem joint {P : Type} (v : NARG.Verifier spec Unit P (fun _ => Unit))
    (e : Ext P) (w : Option Unit) (adv : AdaptiveProver spec Unit (Protocol.narg P) (fun _ => Unit))
    (h : ∀ x pl st, world.withImports.impl.run st (afterProver v e x pl) = pure (result w x)) :
    (world.prod (.fresh _)).experiment
        (v.adaptiveExtractionGame (fun x => (decoder P x).reader) e adv) =
      result w <$> world.experiment adv.nargProgram := by
  rw [NARG.adaptiveExtractionGame_eq, Protocol.narg.experiment_prod world (.fresh _) PUnit.unit rfl]
  let k (z : Chosen P × QueryLog (unifSpec + spec)) := afterProver v e z.1 z.2.publicQueries
  have eq : NARG.extractionProgram v (fun x => (decoder P x).reader) e adv =
      adv.nargProgram.withQueryLog >>= k := by
    apply bind_congr
    rintro ⟨x, pl⟩
    apply bind_congr
    rintro ⟨(_ | t), vl⟩ <;> rfl
  rw [eq, collapse _ k (fun z => result w z.1) (fun z st => h z.1 _ st)]
  rw [← StatefulOracle.experiment_map, ← StatefulOracle.experiment_map]
  apply congrArg (world.experiment)
  have erase : Prod.fst <$> adv.nargProgram.withQueryLog = adv.nargProgram :=
    loggingOracle.fst_map_run_simulateQ _
  conv_rhs => rw [← erase, Functor.map_map]

private abbrev counts (_ : ℕ ⊕ Option Bool) : Prop := True

private theorem component (e : Ext Unit)
    (h : ∀ x pl st, world.withImports.impl.run st (afterProver V e x pl) =
      pure (result (some ()) x)) (Q : ℕ) :
    NARG.Verifier.proofKnowledgeSoundnessWith V world counts R Q e 0 := by
  intro adv
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSpace (RunOutcome Unit) := ⊤
  let : ∀ s, MeasurableSpace (R.Witness s) := fun _ => ⊤
  let a := adv.val
  have hrun : (world.prod (.fresh _)).experiment (V.adaptiveRun a) =
      accepted <$> world.experiment a.nargProgram := by
    rw [NARG.adaptiveRun_eq, Protocol.narg.experiment_prod world (.fresh _) PUnit.unit rfl]
    apply collapse
    rintro ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ st
    rfl
  have hj := joint V e (some ()) a h
  refine ⟨?_, le_rfl, ?_⟩
  · dsimp only [Verifier.adaptiveStraightLineOn, Verifier.adaptiveModelOn]
    rw [← evalDist_map _ ExtractionInterface.measurable_observation, hrun]
    erw [hj, Functor.map_map]
    rfl
  · dsimp only [Verifier.adaptiveStraightLineOn]
    erw [hj]
    let valid := (decoder Unit ()).judgement.valid
    let event (z : (stmt : Unit) × RunOutcome Unit × Option (R.Witness stmt)) :=
      R.admissible z.1 ∧ valid z.2.1 ∧ ∀ wit ∈ z.2.2, ¬ R.rel z.1 wit
    have hm : MeasurableSet {z | event z} := by
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro stmt
      change MeasurableSet {z : RunOutcome Unit × Option (R.Witness stmt) |
        True ∧ valid z.1 ∧ ∀ wit ∈ z.2, ¬ R.rel stmt wit}
      simp only [true_and]
      exact (measurable_fst (MeasurableSet.of_discrete (s := {o | valid o}))).inter
        (measurable_snd (MeasurableSet.of_discrete (s := {w | ∀ t ∈ w, ¬ R.rel stmt t})))
    change 𝒟[result (some ()) <$> world.experiment a.nargProgram] {z | event z} ≤ 0
    rw [← prEvent_eq_evalDist _ event (measurableSet_setOfPred.mp hm), prEvent_map]
    exact (prEvent_eq_zero_of_forall_not _ _ fun x hx => hx.2.2 () rfl trivial).le

example (Q : ℕ) : NARG.Verifier.proofKnowledgeSoundnessWith V world counts R Q readBit 0 :=
  component readBit (fun _ _ _ => rfl) Q

example (Q : ℕ) : NARG.Verifier.proofKnowledgeSoundnessWith V world counts R Q clearBit 0 :=
  component clearBit (fun _ _ _ => rfl) Q

/-- A zero-query adversary refutes the zero-error knowledge bound for `extractBoth` on the
shared-register composite. -/
private theorem sharedRegister_sequence_fails :
    ¬ NARG.Verifier.proofKnowledgeSoundnessWith (NARG.Verifier.seq V V) world counts
      R 0 extractBoth 0 := by
  let a : AdaptiveProver spec Unit (Protocol.narg (Unit × Unit)) (fun _ => Unit) :=
    ⟨Unit, pure ((), ()), fun _ _ => pure ⟨((), ()), pure ()⟩⟩
  let x : Chosen (Unit × Unit) := ((), ⟨((), ()), ()⟩)
  have hj := joint (NARG.Verifier.seq V V) extractBoth none a (fun _ _ _ => rfl)
  have ha : world.experiment a.nargProgram = pure x := rfl
  rw [ha, LawfulApplicative.map_pure] at hj
  intro hs
  obtain ⟨_, _, hb⟩ := hs ⟨a, by simp [AdaptiveProver.nargProgram, a]⟩
  dsimp only [Verifier.adaptiveStraightLineOn] at hb
  let : MeasurableSpace (RunOutcome (Unit × Unit)) := ⊤
  let : ∀ s, MeasurableSpace (R.Witness s) := fun _ => ⊤
  erw [hj, evalDist_pure] at hb
  have impossible : (1 : ℝ≥0∞) ≤ 0 := calc
    1 = Measure.dirac (result none x) {result none x} := by simp
    _ ≤ _ := measure_mono ?_
    _ ≤ 0 := hb
  · exact one_ne_zero (le_antisymm impossible zero_le)
  · exact Set.singleton_subset_iff.mpr
      ⟨trivial, ⟨(), rfl, (), rfl, trivial⟩, fun w hw => by cases hw⟩

namespace FreshBit

private abbrev bitSpec : OracleSpec Unit := fun _ => Bool
private def bits : StatefulOracle unifSpec bitSpec where
  State := Unit
  init := pure ()
  impl := ⟨fun _ st => (fun b : Bool => (b, st)) <$> ($ᵗ Bool)⟩
private abbrev falseInput : PromiseRelation Unit := .ofRel (fun (_ _ : Unit) => False)

private abbrev countBit (_ : ℕ ⊕ Unit) : Prop := True

private abbrev middle : PromiseRelation Bool := .ofRel (fun b w : Bool => b = w)

private def first : NARG.Verifier bitSpec Unit Unit (fun _ => Bool) where
  decide _ _ _ := liftM (bitSpec.query ())

private def second : NARG.Verifier bitSpec Bool Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

private def guessDecoder : Extractor.OutputDecoder (protocol := Protocol.narg Unit)
    (roles := plainRoles)
    (ProverOut := fun _ => Bool) (WitOut := fun _ => Bool) (fun _ => middle) where
  claim _ guess := some guess
  witness obs _ _ := some obs.2.1
  convert _ _ := id

private def failFirst : Extractor.StraightLine bitSpec (Protocol.narg Unit)
    falseInput.Witness (fun _ => Bool) := fun _ _ _ _ _ => failure

private def returnBit : Extractor.StraightLine bitSpec (Protocol.narg Unit)
    middle.Witness (fun _ => Unit) := fun b _ _ _ _ => pure b

private def seqExtract : Extractor.StraightLine bitSpec (Protocol.narg (Unit × Unit))
    falseInput.Witness (fun _ => Unit) := fun stmt tr w pl vl => do
  let some entry := vl.head? | failure
  let b ← returnBit entry.2 ⟨tr.1.2, ()⟩ w (pl ++ vl.take 1) (vl.drop 1)
  failFirst stmt ⟨tr.1.1, ()⟩ b pl (vl.take 1)

/-- In the first extraction game, the prover supplies its output witness before the decision
draws a fresh bit. The probability that the witness matches the accepted bit is at most one half. -/
private theorem first_bound (adv : AdaptiveProver bitSpec Unit (Protocol.narg Unit)
    (fun _ => Bool)) :
    Pr{let z ← bits.experiment (NARG.extractionProgram first (fun _ => guessDecoder.reader)
      failFirst adv)}[z.2.1.2.2 = some z.2.1.2.1] ≤ (2 : ℝ≥0∞)⁻¹ := by
  unfold NARG.extractionProgram
  rw [StatefulOracle.experiment_bind]
  apply prEvent_bind_le_of_forall_le
  rintro ⟨⟨⟨stmt, p, guess⟩, pl⟩, st⟩
  cases stmt
  cases p
  let result (b : Bool) : (s : Unit) ×
      Outcome plainRoles (Protocol.narg Unit) (fun _ => Bool) (fun _ => Bool) ×
        Option (falseInput.Witness s) := ⟨(), ⟨⟨(), ()⟩, guess, some b⟩, none⟩
  let draw : OracleComp (unifSpec + bitSpec) Bool :=
    liftComp (liftM (bitSpec.query ()) : OracleComp bitSpec Bool) _
  change Pr{let z ← bits.withImports.impl.run st (result <$> draw)}[
    z.2.1.2.2 = some z.2.1.2.1] ≤ _
  simp only [QueryImpl.Stateful.run, simulateQ_map, StateT.run'_map', prEvent_map]
  have hdraw : (simulateQ bits.withImports.impl draw).run' st = $ᵗ Bool := by
    change (simulateQ (unifSpec.passthrough + bits.impl) (liftComp _ _)).run' st = _
    rw [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_right, simulateQ_spec_query]
    change Prod.fst <$> ((fun b : Bool => (b, st)) <$> ($ᵗ Bool)) = _
    rw [Functor.map_map]
    exact LawfulFunctor.id_map _
  rw [hdraw]
  simpa [result] using (SampleableType.prEvent_uniformSample_eq_singleton guess).le

private theorem extraction_observation {StmtIn P StmtOut Out WitOut : Type} {WitIn : StmtIn → Type}
    (verifier : NARG.Verifier bitSpec StmtIn P (fun _ => StmtOut))
    (reader : StmtIn → Extractor.OutputReader (protocol := Protocol.narg P) (roles := plainRoles)
      (StmtOut := fun _ => StmtOut) (ProverOut := fun _ => Out) (WitOut := fun _ => WitOut))
    (E : Extractor.StraightLine bitSpec (Protocol.narg P) WitIn (fun _ => WitOut))
    (adv : AdaptiveProver bitSpec StmtIn (Protocol.narg P) (fun _ => Out))
    (hE : ∀ stmt tr wout pl vl, ∃ w, (E stmt tr wout pl vl).run = pure w) :
    ExtractionInterface.observation <$>
        (bits.prod (.fresh _)).experiment (verifier.adaptiveExtractionGame reader E adv) =
      (bits.prod (.fresh _)).experiment (verifier.adaptiveRun adv) := by
  rw [NARG.adaptiveExtractionGame_eq, NARG.adaptiveRun_eq,
    Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl,
    Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl, ← StatefulOracle.experiment_map]
  congr 1
  unfold NARG.extractionProgram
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

private theorem first_knowledge (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith first bits countBit falseInput
      (.const middle Unit) Q (fun _ => guessDecoder) failFirst 2⁻¹ := by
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
    rw [NARG.adaptiveExtractionGame_eq,
      Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl]
    let event (z : (s : Unit) ×
        Outcome plainRoles (Protocol.narg Unit) (fun _ => Bool) (fun _ => Bool) ×
          Option (falseInput.Witness s)) : Prop := z.2.1.2.2 = some z.2.1.2.1
    have hevent : {z | falseInput.admissible z.1 ∧ guessDecoder.judgement.valid z.2.1 ∧
        ∀ wit ∈ z.2.2, ¬ falseInput.rel z.1 wit} = {z | event z} := by
      ext z
      simp [event, Extractor.OutputDecoder.judgement, OutputJudgement.valid,
        OutputJudgement.ofOutcome, guessDecoder, falseInput, middle, PromiseRelation.ofRel]
    rw [hevent, ← prEvent_eq_evalDist _ event]
    · exact first_bound adv
    · apply measurableSet_setOfPred.mp
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro stmt
      let Outcome := Outcome plainRoles (Protocol.narg Unit) (fun _ => Bool) (fun _ => Bool)
      exact measurable_fst (MeasurableSet.of_discrete (s := {obs : Outcome |
        obs.2.2 = some obs.2.1}))

private theorem second_knowledge (Q : ℕ) :
    NARG.Verifier.proofKnowledgeSoundnessWith second bits countBit middle Q returnBit 0 := by
  intro bounded
  let adv := bounded.val
  let Outcome := Outcome plainRoles (Protocol.narg Unit) (fun _ => Unit) (fun _ => Unit)
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace Outcome := ⊤
  let : ∀ b, MeasurableSpace (middle.Witness b) := fun _ => ⊤
  let reader : Bool → Extractor.OutputReader (protocol := Protocol.narg Unit) (roles := plainRoles)
      (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit) (StmtOut := fun _ => Unit) :=
    fun _ _ _ _ => some ()
  refine ⟨?_, le_rfl, ?_⟩
  · dsimp only [Verifier.adaptiveStraightLineOn, Verifier.adaptiveModelOn]
    rw [← evalDist_map _ ExtractionInterface.measurable_observation]
    exact congrArg _
      (extraction_observation second reader returnBit adv (fun b _ _ _ _ => ⟨some b, rfl⟩))
  · dsimp only [Verifier.adaptiveStraightLineOn]
    rw [NARG.adaptiveExtractionGame_eq,
      Protocol.narg.experiment_prod bits (.fresh _) PUnit.unit rfl]
    let event (z : (b : Bool) × Outcome × Option (middle.Witness b)) : Prop :=
      ∀ w ∈ z.2.2, z.1 ≠ w
    have hm : MeasurableSet {z | event z} := by
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro b
      exact measurable_snd (MeasurableSet.of_discrete (s :=
        {o : Option (middle.Witness b) | ∀ w ∈ o, b ≠ w}))
    refine le_trans (measure_mono ?_) (b := 𝒟[bits.experiment
      (NARG.extractionProgram second reader returnBit adv)] {z | event z}) ?_
    · intro z hz
      exact hz.2.2
    · have h : Pr{let z ← bits.experiment (NARG.extractionProgram second reader returnBit adv)}[
          event z] = 0 := by
        apply prEvent_eq_zero_of_forall_mem_support
        intro z hz
        have hs := StatefulOracle.support_experiment_subset bits _ hz
        unfold NARG.extractionProgram at hs
        rw [mem_support_bind_iff] at hs
        obtain ⟨⟨⟨b, p, out⟩, log⟩, _, hs⟩ := hs
        have hp : z = ⟨b, ⟨⟨p, ()⟩, out, some ()⟩, some b⟩ := by
          change z ∈ support (pure ⟨b, ⟨⟨p, ()⟩, out, some ()⟩, some b⟩ :
            OracleComp (unifSpec + bitSpec) _) at hs
          rwa [mem_support_pure_iff] at hs
        subst z
        exact fun h => h b rfl rfl
      rw [prEvent_eq_evalDist _ event (measurableSet_setOfPred.mp hm)] at h
      exact h.le

private def fixedProver {StmtIn P W : Type} (s : StmtIn) (p : P) (w : W) :
    AdaptiveProver bitSpec StmtIn (Protocol.narg P) (fun _ => W) :=
  ⟨Unit, pure (s, ()), fun _ _ => pure ⟨p, pure w⟩⟩

/-- No extractor gives the fresh-bit composite knowledge soundness with error below one, even
against zero-query adversaries. -/
private theorem composite_error {ε : ℝ≥0∞} (hε : ε < 1)
    (E : Extractor.StraightLine bitSpec (Protocol.narg (Unit × Unit))
      falseInput.Witness (fun _ => Unit)) :
    ¬ NARG.Verifier.proofKnowledgeSoundnessWith (NARG.Verifier.seq first second)
      bits countBit falseInput 0 E ε := by
  let adv := fixedProver () ((), ()) ()
  let Outcome := Outcome plainRoles (Protocol.narg (Unit × Unit)) (fun _ => Unit) (fun _ => Unit)
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSpace Outcome := ⊤
  let : ∀ s, MeasurableSpace (falseInput.Witness s) := fun _ => ⊤
  let accepted : Unit × Outcome := ((), ⟨⟨((), ()), ()⟩, (), some ()⟩)
  let V := NARG.Verifier.seq first second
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
    rw [← prEvent_eq_evalDist_singleton, NARG.adaptiveRun_eq,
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
      exact ⟨trivial, ⟨(), hv, (), rfl, trivial⟩, fun _ _ => id⟩)
    _ ≤ ε := hb

example (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith first bits countBit falseInput
      (.const middle Unit) Q (fun _ => guessDecoder) failFirst 2⁻¹ ∧
    NARG.Verifier.proofKnowledgeSoundnessWith second bits countBit middle Q returnBit 0 :=
  ⟨first_knowledge Q, second_knowledge Q⟩

example {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ NARG.Verifier.proofKnowledgeSoundness (NARG.Verifier.seq first second)
      bits countBit falseInput (fun _ => ε) := by
  rintro ⟨extract, h⟩
  exact composite_error hε extract (h 0)

-- The second extractor returns the middle statement as its witness. The composite verifier
-- accepts, and the sequential extractor returns no witness.
run_cmd do
  for b in [true, false] do
    let game := NARG.extractionProgram second (fun _ _ _ _ => some ()) returnBit
      (fixedProver b () ())
    let witness := (fun z => z.2.2) <$> bits.experiment game
    unless (simulateQ FinRatPMF.finRatImpl witness).prob (some b) == 1 do
      throwError "the second extractor should return the middle statement"
  let game := NARG.extractionProgram (NARG.Verifier.seq first second)
    (fun _ _ _ _ => some ()) seqExtract (fixedProver () ((), ()) ())
  let outcome := (fun z => (z.2.1.2.2, z.2.2)) <$> bits.experiment game
  unless (simulateQ FinRatPMF.finRatImpl outcome).prob (some (), none) == 1 do
    throwError "the composite should always accept and fail extraction"

end FreshBit

end Interactive.Tests.NARGExtractionSequence
