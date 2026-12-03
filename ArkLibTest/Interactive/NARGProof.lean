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

private def input : PromiseRelation Unit :=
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
    exact ⟨trivial, ⟨(), hverdict, (), rfl, trivial⟩, fun _ _ => id⟩

-- The middle promise has no admissible statements. Both soundness hypotheses hold at error zero.
private def gap : PromiseRelation Unit where
  Witness _ := Unit
  rel _ _ := False
  admissible _ := False
  rel_admissible _ _ := id

private theorem mass_empty {A : Type} [MeasurableSpace A] (μ : Measure A) : μ ∅ = 0 :=
  measure_empty

example (Q : ℕ) : NARG.Verifier.soundness verifier world counts input (.const gap Unit) Q 0 := by
  intro ProverOut adv
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSpace (Outcome plainRoles (Protocol.narg Unit) ProverOut (fun _ => Unit)) := ⊤
  have empty : ∀ t, ¬ gap.language t := fun _ ⟨_, h⟩ => h
  simp only [PromiseRelation.const, empty, and_false, exists_false, Set.ofPred_false,
    nonpos_iff_eq_zero]
  exact mass_empty (A := Unit × Outcome plainRoles (Protocol.narg Unit) ProverOut (fun _ => Unit)) _

example (Q : ℕ) : NARG.Verifier.soundness verifier world counts gap
    (NARG.Verifier.proofOutput Unit) Q 0 := by
  intro ProverOut adv
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSpace (Outcome plainRoles (Protocol.narg Unit) ProverOut (fun _ => Unit)) := ⊤
  simp only [gap, false_and, Set.ofPred_false, nonpos_iff_eq_zero]
  exact mass_empty (A := Unit × Outcome plainRoles (Protocol.narg Unit) ProverOut (fun _ => Unit)) _

/-- Without compatible promises, two reductions of error zero can take an admissible false
input to a true output with probability one. -/
private theorem incompatible_promises :
    ¬ NARG.Verifier.soundness (NARG.Verifier.seq verifier verifier) world counts input
      (NARG.Verifier.proofOutput (Unit × Unit)) 0 0 := by
  let adv : AdaptiveProver emptySpec Unit (Protocol.narg (Unit × Unit)) (fun _ => Unit) :=
    ⟨Unit, pure ((), ()), fun _ _ => pure ⟨((), ()), pure ()⟩⟩
  let obs := Outcome plainRoles (Protocol.narg (Unit × Unit)) (fun _ => Unit) (fun _ => Unit)
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSpace obs := ⊤
  let point : Unit × obs := ((), ⟨⟨((), ()), ()⟩, (), some ()⟩)
  let V := NARG.Verifier.seq verifier verifier
  have run : (world.prod (.fresh _)).experiment (V.adaptiveRun adv) = pure point := by
    rw [Interactive.Verifier.adaptiveRun_of_choose_eq_pure V adv () () rfl (SubSpec.identity _)]
    rw [NARG.Verifier.runWithCoins_eq]
    rfl
  intro hs
  have hb := hs (fun _ => Unit) ⟨adv, by simp [AdaptiveProver.nargProgram, adv]⟩
  dsimp only [Interactive.Verifier.adaptiveModelOn] at hb
  rw [run, evalDist_pure] at hb
  have hmem : (1 : ℝ≥0∞) ≤ 0 := calc
    1 = Measure.dirac point {point} := by simp
    _ ≤ _ := measure_mono ?_
    _ ≤ 0 := hb
  · exact one_ne_zero (le_antisymm hmem zero_le)
  · exact Set.singleton_subset_iff.mpr ⟨trivial, fun ⟨_, h⟩ => h, (), rfl, (), trivial⟩

private def trueBit : PromiseRelation Bool := .ofRel (fun (b : Bool) (_ : Unit) => b = true)

private def copyBit : NARG.Reduction emptySpec Bool (fun _ => Unit) Unit (fun _ => Bool)
    (fun _ => Bool) where
  prover stmt _ := pure ⟨(), pure stmt⟩
  verifier.decide stmt _ _ := pure stmt

private theorem copy_sound (Q : ℕ) :
    NARG.Verifier.soundness copyBit.verifier world counts trueBit (.const trueBit Unit) Q 0 := by
  apply NARG.Verifier.soundness_of_decide
  intro stmt p t _ hf ht
  change some t ∈ support (pure (some stmt) : OracleComp emptySpec _) at ht
  rw [mem_support_pure_iff] at ht
  obtain rfl := Option.some.inj ht
  exact hf

-- Both reductions copy their input bit. The first decision adds zero queries to the second budget.
example (Q : ℕ) : NARG.Verifier.soundness
    (NARG.Reduction.seq copyBit (fun _ b => ⟨b, ()⟩) copyBit).verifier
    world counts trueBit (.const trueBit (Unit × Unit)) Q 0 := by
  have h := NARG.Verifier.soundness_seq_of_admissible copyBit.verifier copyBit.verifier
    trueBit trueBit (.const trueBit Unit) world counts Q 0 0 0
    (copy_sound Q) (copy_sound (Q + 0)) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ => isQueryBoundP_pure ..)
  rw [add_zero] at h
  exact h

private abbrev bitSpec : OracleSpec Unit := fun _ => Bool

private def cachedWorld : StatefulOracle unifSpec bitSpec := .cached _

private def middle : PromiseRelation Bool where
  Witness _ := Unit
  rel _ _ := False
  admissible b := b = false
  rel_admissible _ _ := False.elim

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

/-- From any initial cache, the two reads agree and the resulting middle statement is admissible. -/
private theorem readTwice_compatible (m : Bool) (st st' : bitSpec.QueryCache)
    (h : (some m, st') ∈ support ((simulateQ cachedWorld.impl readTwiceDecision).run st)) :
    middle.admissible m := by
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
    NARG.Verifier.soundness readTwice cachedWorld countAll input (.const middle Unit) Q 0 := by
  apply NARG.Verifier.soundness_of_decide
  rintro _ _ t _ _ _ ⟨_, ht⟩
  exact ht

private theorem rejectEqual_sound (Q : ℕ) :
    NARG.Verifier.soundness rejectEqual cachedWorld countAll middle
      (NARG.Verifier.proofOutput Unit) Q 0 := by
  apply NARG.Verifier.soundness_of_decide
  rintro _ _ _ rfl _ h
  change some () ∈ support (pure none : OracleComp bitSpec (Option Unit)) at h
  simp at h

private theorem readTwice_cost :
    IsQueryBoundP (liftComp readTwiceDecision (unifSpec + bitSpec)) countAll 2 := by
  change IsQueryBoundP
    ((liftM ((unifSpec + bitSpec).query (.inr ())) : OracleComp (unifSpec + bitSpec) Bool)
      >>= fun a => (liftM ((unifSpec + bitSpec).query (.inr ())) :
        OracleComp (unifSpec + bitSpec) Bool) >>= fun b => pure (some (a != b))) countAll 2
  simp [countAll]

/-- The shared cache gives both reads the same answer and makes every output admissible. Its
two reads add two queries to the second adversary's budget. -/
example (Q : ℕ) :
    NARG.Verifier.soundness (NARG.Verifier.seq readTwice rejectEqual) cachedWorld countAll input
      (NARG.Verifier.proofOutput (Unit × Unit)) Q 0 := by
  have h := NARG.Verifier.soundness_seq_of_admissible readTwice rejectEqual input middle
    (NARG.Verifier.proofOutput Unit) cachedWorld countAll Q 2 0 0
    (readTwice_sound Q) (rejectEqual_sound (Q + 2))
    (fun _ _ m _ st st' hs => readTwice_compatible m st st' hs) (fun _ _ => readTwice_cost)
  simpa only [add_zero] using h

end Interactive.Tests.NARGProof
