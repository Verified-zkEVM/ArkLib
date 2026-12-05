/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import ArkLib.Interactive.NonInteractive.Composition

/-! A zero-query prover breaks knowledge soundness of a proof that accepts a false statement. -/

namespace Interactive.Tests.NARGProof

open PFunctor FreeM Oracle OracleSpec OracleComp MeasureTheory
open scoped ENNReal

private def input : Relation Unit :=
  .ofRel (fun (_ _ : Unit) => False)

private def world : StatefulOracle unifSpec emptySpec := .ofStateless ⟨fun q => nomatch q⟩

private def verifier : NARG.Verifier emptySpec Unit Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

private abbrev counts (_ : ℕ ⊕ PEmpty) : Prop := True

private def adversary : AdaptiveProver emptySpec Unit (Protocol.narg Unit) (fun _ => Unit) where
  State := Unit
  choose := pure ((), ())
  prover _ _ := pure ⟨(), pure ()⟩

private def bounded : NARG.BoundedProver emptySpec Unit Unit (fun _ => Unit) counts 0 :=
  ⟨adversary, by simp [AdaptiveProver.nargProgram, adversary]⟩

private abbrev RunOutcome := Outcome plainRoles (Protocol.narg Unit) (fun _ => Unit) (fun _ => Unit)

private def accepted : Unit × RunOutcome := ((), ⟨⟨(), ()⟩, (), some ()⟩)

private theorem adaptive_run :
    (world.prod (.fresh _)).experiment (verifier.adaptiveRun adversary) = pure accepted := by
  rw [Interactive.Verifier.adaptiveRun_of_choose_eq_pure verifier adversary () () rfl
    (SubSpec.identity _)]
  unfold adversary
  rw [NARG.Verifier.runWithCoins_eq]
  rfl

example : ¬ NARG.Verifier.proofKnowledgeSoundness verifier world counts input (fun _ => 0) := by
  rintro ⟨E, hE⟩
  have h := hE 0
  unfold NARG.Verifier.proofKnowledgeSoundnessWith NARG.Verifier.knowledgeSoundnessWith
    Interactive.Verifier.adaptiveKnowledgeSoundnessWith AdversaryModel.knowledgeSoundnessWith at h
  obtain ⟨hmarginal, -, hbad⟩ := h bounded
  let _ : MeasurableSpace Unit := ⊤
  let _ : MeasurableSpace RunOutcome := ⊤
  let _ : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  have hsingle : MeasurableSet ({accepted} : Set (Unit × RunOutcome)) :=
    MeasurableSet.singleton _
  have hm := congrArg (fun m : Measure (Unit × RunOutcome) => m {accepted}) hmarginal
  rw [Measure.map_apply ExtractionInterface.measurable_observation hsingle] at hm
  have hone : 𝒟[(world.prod (.fresh _)).experiment (verifier.adaptiveRun adversary)]
      ({accepted} : Set (Unit × RunOutcome)) = 1 := by
    rw [adaptive_run, evalDist_pure, Measure.dirac_apply' _ hsingle]
    simp
  change _ = 𝒟[(world.prod (.fresh _)).experiment (verifier.adaptiveRun adversary)]
    ({accepted} : Set (Unit × RunOutcome)) at hm
  rw [hone] at hm
  have hle : (1 : ℝ≥0∞) ≤ 0 := calc
    1 = _ := hm.symm
    _ ≤ _ := measure_mono ?_
    _ ≤ 0 := hbad
  · exact one_ne_zero (le_antisymm hle zero_le)
  · intro z hz
    have heq : ExtractionInterface.observation z = accepted := hz
    have hverdict : z.2.1.2.2 = some () := congrArg (fun o => o.2.2.2) heq
    exact ⟨⟨(), hverdict, (), rfl, trivial⟩, fun _ _ => id⟩

private def trueBit : Relation Bool := .ofRel (fun (b : Bool) (_ : Unit) => b = true)

private def copyBit : NARG.Reduction emptySpec Bool (fun _ => Unit) Unit (fun _ => Bool)
    (fun _ => Bool) where
  prover stmt _ := pure ⟨(), pure stmt⟩
  verifier.decide stmt _ _ := pure stmt

private theorem copy_sound (Q : ℕ) :
    NARG.Verifier.soundness copyBit.verifier world counts trueBit.language
      (trueBit.const Unit).language Q 0 := by
  apply NARG.Verifier.soundness_of_decide
  intro stmt hf p t ht
  change some t ∈ support (pure (some stmt) : OracleComp emptySpec _) at ht
  rw [mem_support_pure_iff] at ht
  obtain rfl := Option.some.inj ht
  exact hf

-- Both reductions copy their input bit. The first decision adds zero queries to the second budget.
example (Q : ℕ) : NARG.Verifier.soundness
    (NARG.Reduction.seq copyBit (fun _ b => ⟨b, ()⟩) copyBit).verifier
    world counts trueBit.language (trueBit.const (Unit × Unit)).language Q 0 := by
  have h := NARG.Verifier.soundness_seq copyBit.verifier copyBit.verifier
    trueBit.language trueBit.language (trueBit.const Unit).language world counts Q 0 0 0
    (copy_sound Q) (copy_sound (Q + 0))
    (fun _ _ => isQueryBoundP_pure ..)
  rw [add_zero] at h
  exact h

private abbrev bitSpec : OracleSpec Unit := fun _ => Bool

private def cachedWorld : StatefulOracle unifSpec bitSpec := .cached _

private def middle : Relation Bool := .ofRel (fun (b : Bool) (_ : Unit) => b = true)

private def readTwiceDecision : OracleComp bitSpec (Option Bool) := do
  let a ← liftM (bitSpec.query ())
  let b ← liftM (bitSpec.query ())
  return some (a != b)

private def readTwice : NARG.Verifier bitSpec Unit Unit (fun _ => Bool) where
  decide _ _ _ := OptionT.mk readTwiceDecision

private def rejectEqual : NARG.Verifier bitSpec Bool Unit (fun _ => Unit) where
  decide b _ _ := if b then pure () else failure

private abbrev countAll (_ : ℕ ⊕ Unit) : Prop := True

/-- Raw support allows a disagreement between the two answers. -/
example : some true ∈ support readTwiceDecision := by
  rw [readTwiceDecision, mem_support_bind_iff]
  refine ⟨false, by simp, ?_⟩
  rw [mem_support_bind_iff]
  exact ⟨true, by simp, by simp⟩

/-- From any initial cache, the two reads agree and the resulting middle statement is false. -/
private theorem readTwice_false (m : Bool) (st st' : bitSpec.QueryCache)
    (h : (some m, st') ∈ support ((simulateQ cachedWorld.impl readTwiceDecision).run st)) :
    m = false := by
  simp only [readTwiceDecision, simulateQ_bind, simulateQ_spec_query, simulateQ_pure] at h
  change (some m, st') ∈ support (((uniformSampleImpl (spec := bitSpec)).withCaching ()).run st
    >>= fun x => ((uniformSampleImpl (spec := bitSpec)).withCaching ()).run x.2
      >>= fun y => pure (some (x.1 != y.1), y.2)) at h
  rw [mem_support_bind_iff] at h
  obtain ⟨⟨a, cache⟩, hread, h⟩ := h
  have hcache : cache () = some a :=
    QueryImpl.withCaching_run_caches uniformSampleImpl () st (a, cache) hread
  change (some m, st') ∈ support (((uniformSampleImpl (spec := bitSpec)).withCaching ()).run cache
    >>= fun z => pure (some (a != z.1), z.2)) at h
  rw [QueryImpl.withCaching_run_some _ hcache, LawfulMonad.pure_bind, mem_support_pure_iff] at h
  exact (Option.some.inj (Prod.mk.inj h).1).trans (by simp)

private theorem readTwice_sound (Q : ℕ) :
    NARG.Verifier.soundness readTwice cachedWorld countAll input.language
      (middle.const Unit).language Q 0 := by
  intro ProverOut adv
  let : MeasurableSpace Unit := ⊤
  let RunOutcome := Outcome plainRoles (Protocol.narg Unit) ProverOut (fun _ => Bool)
  let : MeasurableSpace RunOutcome := ⊤
  have hm : MeasurableSet {z : Unit × RunOutcome | z.1 ∉ input.language ∧
      ∃ t, z.2.2.2 = some t ∧ t ∈ middle.language} :=
    (measurable_fst (MeasurableSpace.measurableSet_top
      (s := {stmt : Unit | stmt ∉ input.language}))).inter
      (measurable_snd (MeasurableSpace.measurableSet_top
        (s := {obs : RunOutcome | ∃ t, obs.2.2 = some t ∧ t ∈ middle.language})))
  dsimp only [Interactive.Verifier.adaptiveModelOn]
  rw [← prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp hm), NARG.adaptiveRun_eq,
    Protocol.narg.experiment_prod cachedWorld (.fresh _) PUnit.unit rfl]
  apply (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le
  intro z hz hbad
  rw [StatefulOracle.experiment_eq_map_experimentWithState, _root_.support_map] at hz
  obtain ⟨⟨obs, final⟩, hobs, rfl⟩ := hz
  rw [StatefulOracle.experimentWithState, mem_support_bind_iff] at hobs
  obtain ⟨init, _, hobs⟩ := hobs
  rw [QueryImpl.Stateful.runState_bind, mem_support_bind_iff] at hobs
  obtain ⟨⟨⟨stmt, proof, out⟩, before⟩, _, hobs⟩ := hobs
  change (obs, final) ∈ support (cachedWorld.withImports.impl.runState before (do
    let verdict ← liftComp readTwiceDecision (unifSpec + bitSpec)
    return ((stmt, ⟨⟨proof, ()⟩, out, verdict⟩) : Unit × RunOutcome))) at hobs
  rw [QueryImpl.Stateful.runState_bind, mem_support_bind_iff] at hobs
  obtain ⟨⟨verdict, after⟩, hdecision, hobs⟩ := hobs
  change (obs, final) ∈ support (cachedWorld.withImports.impl.runState after
    (pure ((stmt, ⟨⟨proof, ()⟩, out, verdict⟩) : Unit × RunOutcome))) at hobs
  rw [QueryImpl.Stateful.runState_pure, mem_support_pure_iff] at hobs
  have hobs_eq := (Prod.mk.inj hobs).1
  subst obs
  obtain ⟨_, t, hv, _, ht⟩ := hbad
  change verdict = some t at hv
  rw [hv] at hdecision
  change (some t, after) ∈ support
    ((simulateQ (unifSpec.passthrough + cachedWorld.impl) (liftComp readTwiceDecision _)).run
      before) at hdecision
  simp only [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_right] at hdecision
  exact Bool.false_ne_true ((readTwice_false t before after hdecision).symm.trans ht)

private theorem rejectEqual_sound (Q : ℕ) :
    NARG.Verifier.soundness rejectEqual cachedWorld countAll middle.language
      (NARG.Verifier.proofOutput Unit).language Q 0 := by
  apply NARG.Verifier.soundness_of_decide
  intro b hf _ t h
  have hb : b = false := by cases b <;> simp_all [middle, Relation.language]
  subst b
  cases t
  change some () ∈ support (pure none : OracleComp bitSpec (Option Unit)) at h
  simp at h

private theorem readTwice_cost :
    IsQueryBoundP (liftComp readTwiceDecision (unifSpec + bitSpec)) countAll 2 := by
  change IsQueryBoundP
    ((liftM ((unifSpec + bitSpec).query (.inr ())) : OracleComp (unifSpec + bitSpec) Bool)
      >>= fun a => (liftM ((unifSpec + bitSpec).query (.inr ())) :
        OracleComp (unifSpec + bitSpec) Bool) >>= fun b => pure (some (a != b))) countAll 2
  simp [countAll]

/-- The shared cache makes the first verifier return `false`, which the second verifier
rejects. The first decision adds two queries to the second adversary's budget. -/
example (Q : ℕ) :
    NARG.Verifier.soundness (NARG.Verifier.seq readTwice rejectEqual) cachedWorld countAll
      input.language
      (NARG.Verifier.proofOutput (Unit × Unit)).language Q 0 := by
  have h := NARG.Verifier.soundness_seq readTwice rejectEqual input.language middle.language
    (NARG.Verifier.proofOutput Unit).language cachedWorld countAll Q 2 0 0
    (readTwice_sound Q) (rejectEqual_sound (Q + 2))
    (fun _ _ => readTwice_cost)
  simpa only [add_zero] using h

end Interactive.Tests.NARGProof
