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
extractor before the first makes the first extractor fail.

In the fresh-bit test both extractors are deterministic and make no queries. A valid middle
witness must equal the first verifier's fresh bit. The prover commits its witness before that
draw, while the second extractor receives the bit as its statement. The component errors are
at most one half and zero, but the sequential extractor fails on every acceptance.
-/

namespace Interactive.Tests.NARGExtractionSequence

open PFunctor FreeM OracleSpec OracleComp Oracle MeasureTheory
open scoped ENNReal

private abbrev spec : OracleSpec (Option Bool) := fun _ => Bool

private def world : StatefulOracle spec where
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
    Extractor.OutputDecoder (s := Protocol.narg P) (l := plainSig) (Out := fun _ => Unit)
      (Wout := fun _ => Unit) (NARG.Verifier.proofOutput P ∘ Protocol.narg.pathEquiv) :=
  ⟨fun _ _ => some stmt, fun _ _ _ => some (), fun _ _ _ => ()⟩

private abbrev Obs (P : Type) :=
  Outcome plainSig (Protocol.narg P) (fun _ => Unit) (fun _ => Unit)

private abbrev Chosen (P : Type) := Unit × (_ : P) × Unit

private def accepted {P : Type} (x : Chosen P) : Unit × Obs P :=
  (x.1, ⟨⟨x.2.1, ()⟩, x.2.2, some ()⟩)

private def result {P : Type} (w : Option Unit) (x : Chosen P) :
    (stmt : Unit) × Obs P × Option (R.Witness stmt) := ⟨x.1, (accepted x).2, w⟩

private def afterProver {P : Type} (v : NARG.Verifier spec Unit P (fun _ => Unit))
    (e : Ext P) (x : Chosen P) (pl : QueryLog spec) :
    OracleComp (unifSpec + spec) ((stmt : Unit) × Obs P × Option (R.Witness stmt)) := do
  let tr : Transcript plainSig (Protocol.narg P) := ⟨x.2.1, ()⟩
  let (verdict, vl) ← liftComp (v.decide x.1 tr.path (toPlainView _ tr)).run.withQueryLog
    (unifSpec + spec)
  let w ← match verdict with
    | none => pure none
    | some _ => (e x.1 tr () pl vl).run
  return ⟨x.1, ⟨tr, x.2.2, verdict⟩, w⟩

private theorem collapse {A B : Type} (p : OracleComp (unifSpec + spec) A)
    (k : A → OracleComp (unifSpec + spec) B) (f : A → B)
    (h : ∀ x st, (world.runStage (k x)).run' st = pure (f x)) :
    experiment world (p >>= k) = f <$> experiment world p := by
  rw [experiment, experiment_bind, StatefulOracle.runGame_bind,
    StatefulOracle.experiment_eq_map_runStage, Functor.map_map, map_eq_pure_bind]
  exact bind_congr fun x => h x.1 x.2

private theorem joint {P : Type} (v : NARG.Verifier spec Unit P (fun _ => Unit))
    (e : Ext P) (w : Option Unit) (adv : AdaptiveProver spec Unit (Protocol.narg P) (fun _ => Unit))
    (h : ∀ x pl st, (world.runStage (afterProver v e x pl)).run' st = pure (result w x)) :
    experiment (world.prod (.fresh _))
        (v.adaptiveExtractionGame (fun x => (decoder P x).reader) e adv) =
      result w <$> experiment world adv.nargProgram := by
  rw [NARG.adaptiveExtractionGame_eq, Protocol.narg.experiment_prod world (.fresh _) PUnit.unit rfl]
  let k (z : Chosen P × QueryLog (unifSpec + spec)) := afterProver v e z.1 z.2.publicQueries
  have eq : NARG.extractionProgram v (fun x => (decoder P x).reader) e adv =
      adv.nargProgram.withQueryLog >>= k := by
    apply bind_congr
    rintro ⟨x, pl⟩
    apply bind_congr
    rintro ⟨(_ | t), vl⟩ <;> rfl
  rw [eq, collapse _ k (fun z => result w z.1) (fun z st => h z.1 _ st)]
  rw [← experiment_map, ← experiment_map]
  apply congrArg (experiment world)
  have erase : Prod.fst <$> adv.nargProgram.withQueryLog = adv.nargProgram :=
    loggingOracle.fst_map_run_simulateQ _
  conv_rhs => rw [← erase, Functor.map_map]

private abbrev counts (_ : ℕ ⊕ Option Bool) : Prop := True

private theorem component (e : Ext Unit)
    (h : ∀ x pl st, (world.runStage (afterProver V e x pl)).run' st =
      pure (result (some ()) x)) (Q : ℕ) :
    NARG.Verifier.proofKnowledgeSoundnessWith V world counts R Q e 0 := by
  intro adv
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSpace (Obs Unit) := ⊤
  let : ∀ s, MeasurableSpace (R.Witness s) := fun _ => ⊤
  let a := adv.val
  have hrun : experiment (world.prod (.fresh _)) (V.adaptiveRun a) =
      accepted <$> experiment world a.nargProgram := by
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
    let event (z : (stmt : Unit) × Obs Unit × Option (R.Witness stmt)) :=
      R.admissible z.1 ∧ valid z.2.1 ∧ ∀ wit ∈ z.2.2, ¬ R.rel z.1 wit
    have hm : MeasurableSet {z | event z} := by
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro stmt
      change MeasurableSet {z : Obs Unit × Option (R.Witness stmt) |
        True ∧ valid z.1 ∧ ∀ wit ∈ z.2, ¬ R.rel stmt wit}
      simp only [true_and]
      exact (measurable_fst (MeasurableSet.of_discrete (s := {o | valid o}))).inter
        (measurable_snd (MeasurableSet.of_discrete (s := {w | ∀ t ∈ w, ¬ R.rel stmt t})))
    change 𝒟[result (some ()) <$> experiment world a.nargProgram] {z | event z} ≤ 0
    rw [← prEvent_eq_evalDist _ event (measurableSet_setOfPred.mp hm), prEvent_map]
    exact (prEvent_eq_zero_of_forall_not _ _ fun x hx => hx.2.2 () rfl trivial).le

example (Q : ℕ) : NARG.Verifier.proofKnowledgeSoundnessWith V world counts R Q readBit 0 :=
  component readBit (fun _ _ _ => rfl) Q

example (Q : ℕ) : NARG.Verifier.proofKnowledgeSoundnessWith V world counts R Q clearBit 0 :=
  component clearBit (fun _ _ _ => rfl) Q

-- Both input and middle promises are total, and the adversary makes zero queries.
example : ¬ NARG.Verifier.proofKnowledgeSoundnessWith (NARG.Verifier.seq V V) world counts
    R 0 extractBoth 0 := by
  let a : AdaptiveProver spec Unit (Protocol.narg (Unit × Unit)) (fun _ => Unit) :=
    ⟨Unit, pure ((), ()), fun _ _ => pure ⟨((), ()), pure ()⟩⟩
  let x : Chosen (Unit × Unit) := ((), ⟨((), ()), ()⟩)
  have hj := joint (NARG.Verifier.seq V V) extractBoth none a (fun _ _ _ => rfl)
  have ha : experiment world a.nargProgram = pure x := rfl
  rw [ha, LawfulApplicative.map_pure] at hj
  intro hs
  obtain ⟨_, _, hb⟩ := hs ⟨a, by simp [AdaptiveProver.nargProgram, a]⟩
  dsimp only [Verifier.adaptiveStraightLineOn] at hb
  let : MeasurableSpace (Obs (Unit × Unit)) := ⊤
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
private def bits : StatefulOracle bitSpec where
  State := Unit
  init := pure ()
  impl := ⟨fun _ st => (fun b : Bool => (b, st)) <$> ($ᵗ Bool)⟩
private abbrev middle : PromiseRelation Bool := .ofRel (fun b w : Bool => b = w)

private def first : NARG.Verifier bitSpec Unit Unit (fun _ => Bool) where
  decide _ _ _ := liftM (bitSpec.query ())

private def second : NARG.Verifier bitSpec Bool Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

private def guessDecoder : Extractor.OutputDecoder (s := Protocol.narg Unit) (l := plainSig)
    (Out := fun _ => Bool) (Wout := fun _ => Bool) (fun _ => middle) where
  claim _ guess := some guess
  witness obs _ _ := some obs.2.1
  convert _ _ := id

private def failFirst : Extractor.StraightLine bitSpec (Protocol.narg Unit)
    R.Witness (fun _ => Bool) := fun _ _ _ _ _ => failure

private def returnBit : Extractor.StraightLine bitSpec (Protocol.narg Unit)
    middle.Witness (fun _ => Unit) := fun b _ _ _ _ => pure b

private def seqExtract : Extractor.StraightLine bitSpec (Protocol.narg (Unit × Unit))
    R.Witness (fun _ => Unit) := fun stmt tr w pl vl => do
  let some entry := vl.head? | failure
  let b ← returnBit entry.2 ⟨tr.1.2, ()⟩ w (pl ++ vl.take 1) (vl.drop 1)
  failFirst stmt ⟨tr.1.1, ()⟩ b pl (vl.take 1)

/-- Every adversary commits its output witness before the fresh decision bit. Its chance of
supplying a valid middle witness is at most one half, even when the extractor always fails. -/
private theorem first_bound (adv : AdaptiveProver bitSpec Unit (Protocol.narg Unit)
    (fun _ => Bool)) :
    Pr{let z ← experiment bits (NARG.extractionProgram first (fun _ => guessDecoder.reader)
      failFirst adv)}[z.2.1.2.2 = some z.2.1.2.1] ≤ (2 : ℝ≥0∞)⁻¹ := by
  unfold NARG.extractionProgram
  rw [experiment, experiment_bind, StatefulOracle.runGame_bind]
  apply prEvent_bind_le_of_forall_le
  rintro ⟨⟨⟨stmt, p, guess⟩, pl⟩, st⟩
  cases stmt
  cases p
  let result (b : Bool) : (s : Unit) ×
      Outcome plainSig (Protocol.narg Unit) (fun _ => Bool) (fun _ => Bool) ×
        Option (R.Witness s) := ⟨(), ⟨⟨(), ()⟩, guess, some b⟩, none⟩
  let draw : OracleComp (unifSpec + bitSpec) Bool :=
    liftComp (liftM (bitSpec.query ()) : OracleComp bitSpec Bool) _
  change Pr{let z ← (bits.runStage (result <$> draw)).run' st}[
    z.2.1.2.2 = some z.2.1.2.1] ≤ _
  rw [StatefulOracle.runStage_map, prEvent_map]
  have hdraw : (bits.runStage draw).run' st = $ᵗ Bool := by
    dsimp only [draw]
    rw [StatefulOracle.runStage_liftComp, simulateQ_spec_query]
    change Prod.fst <$> ((fun b : Bool => (b, st)) <$> ($ᵗ Bool)) = _
    rw [Functor.map_map]
    exact LawfulFunctor.id_map _
  rw [hdraw]
  simpa [result] using (SampleableType.prEvent_uniformSample_eq_singleton guess).le

private def fixedProver {S P W : Type} (s : S) (p : P) (w : W) :
    AdaptiveProver bitSpec S (Protocol.narg P) (fun _ => W) :=
  ⟨Unit, pure (s, ()), fun _ _ => pure ⟨p, pure w⟩⟩

-- The second extractor always returns a valid witness. Sequential extraction always fails.
run_cmd do
  for b in [true, false] do
    let game := NARG.extractionProgram second (fun _ _ _ _ => some ()) returnBit
      (fixedProver b () ())
    let witness := (fun z => z.2.2) <$> experiment bits game
    unless (simulateQ FinRatPMF.finRatImpl witness).prob (some b) == 1 do
      throwError "the second extractor should return the middle statement"
  let game := NARG.extractionProgram (NARG.Verifier.seq first second)
    (fun _ _ _ _ => some ()) seqExtract (fixedProver () ((), ()) ())
  let outcome := (fun z => (z.2.1.2.2, z.2.2)) <$> experiment bits game
  unless (simulateQ FinRatPMF.finRatImpl outcome).prob (some (), none) == 1 do
    throwError "the composite should always accept and fail extraction"

end FreshBit

end Interactive.Tests.NARGExtractionSequence
