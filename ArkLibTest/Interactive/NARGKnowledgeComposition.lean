/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Onyeka Obi
-/

import ArkLib.Interactive.NonInteractive.Composition.KnowledgeSoundness

/-!
# Compile-time acceptance tests for sequential NARG knowledge soundness

This file verifies the kernel axiom footprint of
`Interactive.NARG.Verifier.knowledgeSoundness_seq` and instantiates the theorem on two clients:

* `ShiftEcho`: a witness-carrying deterministic reduction over `emptySpec` where the composed
  straight-line extractor `Verifier.seqExtractor` recovers the input witness.
* `CachedReplay`: a stateful cached-oracle composition (`readTwice` followed by `rejectEqual`)
  with non-zero verifier query budget `B = 2` and a non-trivial middle relation.
-/

/--
info: 'Interactive.NARG.Verifier.knowledgeSoundness_seq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.NARG.Verifier.knowledgeSoundness_seq

namespace Interactive.Tests.NARGKnowledgeComposition

open PFunctor FreeM OracleSpec OracleComp MeasureTheory
open scoped ENNReal

section ShiftEcho

private abbrev inputRel : Set (ℕ × ℕ) :=
  {p | p.2 = p.1 + 1}

private abbrev middleRel : Set (ℕ × ℕ) :=
  {p | p.2 = p.1}

private abbrev emptyWorld : StatefulOracle unifSpec emptySpec :=
  .ofStateless ⟨fun q ↦ nomatch q⟩

private abbrev countEmpty (_q : ℕ ⊕ PEmpty) : Prop := True

private def shiftVerifier : NARG.Verifier emptySpec ℕ Unit ℕ where
  verify stmt _tr := pure (stmt + 1)

private def echoVerifier : NARG.Verifier emptySpec ℕ ℕ Unit where
  verify m tr :=
    OptionT.mk (pure (if Protocol.narg.pathEquiv tr.path = m then some () else none))

private def shiftDecoder (_stmt : ℕ) :
    Extractor.OutputDecoder (roles := plainRoles) (protocol := Protocol.narg Unit)
      (ProverOut := fun _tr ↦ ℕ) (WitOut := fun _tr ↦ ℕ) ℕ ℕ where
  claim _tr out := some out
  witness obs _t _h := some obs.2.1
  convert _tr _t w := w

private def shiftExtractor :
    Extractor.StraightLine emptySpec (Protocol.narg Unit) ℕ ℕ (fun _tr ↦ ℕ) :=
  fun _stmt _tr w _pl _vl ↦ pure w

private def echoExtractor :
    Extractor.StraightLine emptySpec (Protocol.narg ℕ) ℕ ℕ (fun _tr ↦ Unit) :=
  fun _m tr _out _pl _vl ↦ pure tr.1

private theorem shift_knowledge (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith shiftVerifier emptyWorld countEmpty inputRel
      middleRel Q shiftDecoder shiftExtractor 0 := by
  refine (NARG.Verifier.knowledgeSoundnessWith_iff_programs inputRel shiftVerifier emptyWorld
    countEmpty middleRel Q shiftDecoder shiftExtractor 0).mpr fun adv _hadv ↦ ?_
  have hprog : NARG.ksBad inputRel middleRel shiftDecoder <$>
      NARG.extractionProgram shiftVerifier (fun stmt ↦ (shiftDecoder stmt).reader)
        shiftExtractor adv =
      (fun _z ↦ False) <$> adv.nargProgram.withQueryLog := by
    unfold NARG.extractionProgram
    rw [_root_.map_bind]
    conv_rhs => rw [← LawfulMonad.bind_pure_comp]
    refine bind_congr fun y ↦ ?_
    rcases y with ⟨⟨stmt, pf, pout⟩, _log⟩
    dsimp only
    have hdec : liftComp (shiftVerifier.verify stmt ⟨pf, ()⟩).run.withQueryLog
          (unifSpec + emptySpec) = pure (some (stmt + 1), []) := rfl
    rw [hdec, LawfulMonad.pure_bind]
    simp only [shiftDecoder, shiftExtractor, Extractor.OutputDecoder.reader, Option.map_some,
      Option.elim_some, OptionT.run_pure, LawfulMonad.pure_bind, LawfulApplicative.map_pure]
    congr 1
    refine eq_false ?_
    rintro ⟨⟨t, ht, w, hw, hrel⟩, hfail⟩
    have ht' : stmt + 1 = t := Option.some.inj ht
    have hw' : pout = w := Option.some.inj hw
    exact hfail pout rfl (hw'.trans (hrel.trans ht'.symm))
  rw [hprog, StatefulOracle.experiment_map, prEvent_false]

private theorem echo_knowledge (Q : ℕ) :
    NARG.Verifier.proofKnowledgeSoundnessWith echoVerifier emptyWorld countEmpty middleRel
      Q echoExtractor 0 := by
  refine (NARG.Verifier.knowledgeSoundnessWith_iff_programs middleRel echoVerifier emptyWorld
    countEmpty NARG.Verifier.proofOutput Q (NARG.proofDecoder ℕ) echoExtractor 0).mpr
    fun adv _hadv ↦ ?_
  have hprog : NARG.ksBad middleRel NARG.Verifier.proofOutput (NARG.proofDecoder ℕ) <$>
      NARG.extractionProgram echoVerifier (fun stmt ↦ (NARG.proofDecoder ℕ stmt).reader)
        echoExtractor adv =
      (fun _z ↦ False) <$> adv.nargProgram.withQueryLog := by
    unfold NARG.extractionProgram
    rw [_root_.map_bind]
    conv_rhs => rw [← LawfulMonad.bind_pure_comp]
    refine bind_congr fun y ↦ ?_
    rcases y with ⟨⟨m, pf, _pout⟩, _log⟩
    dsimp only
    by_cases hp : pf = m
    · have hdec : liftComp (echoVerifier.verify m ⟨pf, ()⟩).run.withQueryLog
            (unifSpec + emptySpec) = pure (some (), []) := by
        change liftComp (pure (if pf = m then some () else none) :
          OracleComp emptySpec (Option Unit)).withQueryLog (unifSpec + emptySpec) = _
        simp only [hp, ↓reduceIte, NARG.liftComp_withQueryLog_pure]
      rw [hdec, LawfulMonad.pure_bind]
      simp only [NARG.proofDecoder, echoExtractor, Extractor.OutputDecoder.reader,
        Option.map_some, Option.elim_some, OptionT.run_pure, LawfulMonad.pure_bind,
        LawfulApplicative.map_pure]
      congr 1
      refine eq_false ?_
      rintro ⟨_hval, hfail⟩
      exact hfail pf rfl hp
    · have hdec : liftComp (echoVerifier.verify m ⟨pf, ()⟩).run.withQueryLog
            (unifSpec + emptySpec) = pure (none, []) := by
        change liftComp (pure (if pf = m then some () else none) :
          OracleComp emptySpec (Option Unit)).withQueryLog (unifSpec + emptySpec) = _
        simp only [hp, ↓reduceIte, NARG.liftComp_withQueryLog_pure]
      rw [hdec, LawfulMonad.pure_bind]
      simp only [LawfulMonad.pure_bind, LawfulApplicative.map_pure]
      congr 1
      refine eq_false ?_
      rintro ⟨⟨_t, ht, _w, _hw, _hrel⟩, _hfail⟩
      change none = some _t at ht
      cases ht
  rw [hprog, StatefulOracle.experiment_map, prEvent_false]

private theorem shift_replay :
    ∀ stmt p p₂ m log st st',
      ((some m, log), st') ∈ support ((simulateQ emptyWorld.impl
        (simulateQ (QueryImpl.id' emptySpec).withLogging
          (shiftVerifier.verify stmt ⟨p, ()⟩).run).run).run st) →
      ∀ st'', (some (), st'') ∈ support ((simulateQ emptyWorld.impl
        (echoVerifier.verify m ⟨p₂, ()⟩).run).run st') →
      ∀ r st''', (r, st''') ∈ support ((simulateQ emptyWorld.impl
        (simulateQ (QueryImpl.id' emptySpec).withLogging
          (shiftVerifier.verify stmt ⟨p, ()⟩).run).run).run st'') →
      r.1 = some m ∧ r.2.length = log.length := by
  intro stmt _p _p₂ m log st st' h₁ st'' _h₂ r st''' h₃
  have h1 : ((some m, log), st') ∈
      support ((simulateQ emptyWorld.impl (pure (some (stmt + 1), []))).run st) := h₁
  have h3 : (r, st''') ∈
      support ((simulateQ emptyWorld.impl (pure (some (stmt + 1), []))).run st'') := h₃
  rw [simulateQ_pure] at h1 h3
  change ((some m, log), st') ∈ support (pure ((some (stmt + 1), []), st)) at h1
  change (r, st''') ∈ support (pure ((some (stmt + 1), []), st'')) at h3
  rw [mem_support_pure_iff] at h1 h3
  have hm : (some m, log) = (some (stmt + 1), []) := (Prod.mk.inj h1).1
  have hr : r = (some (stmt + 1), []) := (Prod.mk.inj h3).1
  rw [hr, ← hm]
  exact ⟨rfl, rfl⟩

/-- Sequential composition yields a zero-error proof-of-knowledge extractor for `shiftVerifier`
followed by `echoVerifier`. -/
example (Q : ℕ) :
    NARG.Verifier.proofKnowledgeSoundnessWith
      (NARG.Verifier.seq shiftVerifier echoVerifier) emptyWorld countEmpty inputRel Q
      (NARG.Verifier.seqExtractor shiftVerifier shiftDecoder shiftExtractor echoExtractor) 0 := by
  have h := NARG.Verifier.knowledgeSoundness_seq shiftVerifier echoVerifier
    inputRel middleRel emptyWorld countEmpty Q 0 0 0 0 0 shiftDecoder shiftExtractor
    (shift_knowledge (Q + 0 + 0 + 0)) echoExtractor (echo_knowledge (Q + 0)) shift_replay
    (fun _stmt _tr _m w ↦ ⟨w, rfl⟩)
    (fun _m _tr _out _pl _vl ↦ isQueryBoundP_pure ..)
    (fun _m _tr _out _pl _vl ↦ isQueryBoundP_pure ..)
    (fun _stmt _p ↦ isQueryBoundP_pure ..)
    (fun _stmt _p ↦ isQueryBoundP_pure ..)
  simpa only [add_zero] using h

/-- On an accepting proof pair `((), n + 1)`, the composed straight-line extractor recovers the
witness `n + 1` for statement `n`. -/
example (n : ℕ) :
    (NARG.Verifier.seqExtractor shiftVerifier shiftDecoder shiftExtractor echoExtractor
      n ⟨((), n + 1), ()⟩ () [] []).run = pure (some (n + 1)) := by
  simp only [NARG.Verifier.seqExtractor, shiftVerifier, shiftDecoder, shiftExtractor,
    echoExtractor, OptionT.run_bind, OptionT.run_pure, simulateQ_pure, LawfulMonad.pure_bind]
  rfl

end ShiftEcho

section CachedReplay

private abbrev bitSpec : OracleSpec Unit := fun _u ↦ Bool

private def cachedWorld : StatefulOracle unifSpec bitSpec := .cached _

private abbrev countAll (_q : ℕ ⊕ Unit) : Prop := True

private abbrev falseInput : Set (Unit × Unit) := ∅

private abbrev trueMiddle : Set (Bool × Unit) := {p | p.1 = true}

private def readTwiceDecision : OracleComp bitSpec (Option Bool) := do
  let a ← liftM (bitSpec.query ())
  let b ← liftM (bitSpec.query ())
  return some (a != b)

private def readTwice : NARG.Verifier bitSpec Unit Unit Bool where
  verify _stmt _tr := OptionT.mk readTwiceDecision

private def rejectEqual : NARG.Verifier bitSpec Bool Unit Unit where
  verify b _tr := OptionT.mk (pure (if b then some () else none))

private def cachedDecoder (_stmt : Unit) :
    Extractor.OutputDecoder (roles := plainRoles) (protocol := Protocol.narg Unit)
      (ProverOut := fun _tr ↦ Unit) (WitOut := fun _tr ↦ Unit) Bool Unit where
  claim _tr _out := some false
  witness _obs _t _h := some ()
  convert _tr _t _w := ()

private def constExt₁ :
    Extractor.StraightLine bitSpec (Protocol.narg Unit) Unit Unit (fun _tr ↦ Unit) :=
  fun _stmt _tr _out _pl _vl ↦ pure ()

private def constExt₂ :
    Extractor.StraightLine bitSpec (Protocol.narg Unit) Bool Unit (fun _tr ↦ Unit) :=
  fun _m _tr _out _pl _vl ↦ pure ()

private theorem readTwice_eq_false (m : Bool) (st st' : bitSpec.QueryCache)
    (h : (some m, st') ∈ support ((simulateQ cachedWorld.impl readTwiceDecision).run st)) :
    m = false := by
  simp only [readTwiceDecision, simulateQ_bind, simulateQ_spec_query, simulateQ_pure] at h
  change (some m, st') ∈ support (((uniformSampleImpl (spec := bitSpec)).withCaching ()).run st
    >>= fun x ↦ ((uniformSampleImpl (spec := bitSpec)).withCaching ()).run x.2
      >>= fun y ↦ pure (some (x.1 != y.1), y.2)) at h
  rw [mem_support_bind_iff] at h
  obtain ⟨⟨a, cache⟩, hread, h⟩ := h
  have hcache : cache () = some a :=
    QueryImpl.withCaching_run_caches uniformSampleImpl () st (a, cache) hread
  change (some m, st') ∈ support (((uniformSampleImpl (spec := bitSpec)).withCaching ()).run cache
    >>= fun z ↦ pure (some (a != z.1), z.2)) at h
  rw [QueryImpl.withCaching_run_some _ hcache, LawfulMonad.pure_bind, mem_support_pure_iff] at h
  exact (Option.some.inj (Prod.mk.inj h).1).trans (by simp)

private theorem readTwice_knowledge (Q : ℕ) :
    NARG.Verifier.knowledgeSoundnessWith readTwice cachedWorld countAll falseInput
      trueMiddle Q cachedDecoder constExt₁ 0 := by
  refine (NARG.Verifier.knowledgeSoundnessWith_iff_programs falseInput readTwice cachedWorld
    countAll trueMiddle Q cachedDecoder constExt₁ 0).mpr fun adv _hadv ↦ ?_
  let pre := adv.nargProgram.withQueryLog >>= fun x ↦
    (fun v ↦ (x, v)) <$> liftComp readTwiceDecision.withQueryLog (unifSpec + bitSpec)
  have hprog : NARG.ksBad falseInput trueMiddle cachedDecoder <$>
      NARG.extractionProgram readTwice (fun stmt ↦ (cachedDecoder stmt).reader)
        constExt₁ adv =
      pre >>= fun x ↦
        (fun wit ↦ NARG.ksBad falseInput trueMiddle cachedDecoder
          (x.1.1.1, ⟨⟨x.1.1.2.1, ()⟩, x.1.1.2.2, x.2.1⟩, wit)) <$>
          (x.2.1.elim (pure none) fun _m ↦
            (constExt₁ x.1.1.1 ⟨x.1.1.2.1, ()⟩ () x.1.2.publicQueries x.2.2).run) := by
    unfold NARG.extractionProgram pre
    refine NARG.map_bind_eq_bind_pair_bind fun p ↦ ?_
    refine NARG.map_bind_of_map fun d ↦ ?_
    rcases d with ⟨v, vl⟩
    cases v with
    | none => exact NARG.map_bind_pure_eq_map_of_eq rfl fun _w ↦ rfl
    | some _m => exact NARG.map_bind_pure_eq_map_of_eq rfl fun _w ↦ rfl
  rw [hprog]
  refine le_trans (NARG.pr_stage_le cachedWorld pre _ (fun _x ↦ pure False) ?_) ?_
  · rintro ⟨⟨z, log⟩, v, vl⟩ st hx
    cases v with
    | none =>
      simp only [Option.elim_none, LawfulApplicative.map_pure, QueryImpl.Stateful.run_pure]
      have hF : ¬ NARG.ksBad falseInput trueMiddle cachedDecoder
          (z.1, ⟨⟨z.2.1, ()⟩, z.2.2, none⟩, none) := by
        rintro ⟨⟨_t, ht, _w, _hw, _hrel⟩, _hfail⟩
        change none = some _t at ht
        cases ht
      rw [eq_false hF]
    | some m =>
      rw [StatefulOracle.experimentWithState, mem_support_bind_iff] at hx
      obtain ⟨init, -, hx⟩ := hx
      rw [QueryImpl.Stateful.runState_bind, mem_support_bind_iff] at hx
      obtain ⟨⟨x, before⟩, -, hx⟩ := hx
      simp only [simulateQ_map, StateT.run_map] at hx
      obtain ⟨⟨⟨v', vl'⟩, st₂⟩, hd, heq⟩ := mem_support_map_peel _ _ hx
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := heq
      change _ ∈ support ((simulateQ (unifSpec.passthrough + cachedWorld.impl)
        (liftComp _ _)).run before) at hd
      simp only [QueryImpl.passthrough_add, QueryImpl.simulateQ_add_liftComp_right] at hd
      have hdec : (some m, st) ∈
          support ((simulateQ cachedWorld.impl readTwiceDecision).run before) := by
        rw [← loggingOracle.fst_map_run_simulateQ readTwiceDecision, simulateQ_map,
          StateT.run_map, _root_.support_map]
        exact ⟨((some m, vl), st), hd, rfl⟩
      have hm : m = false := readTwice_eq_false m before st hdec
      subst hm
      simp only [Option.elim_some, constExt₁, OptionT.run_pure, LawfulApplicative.map_pure,
        QueryImpl.Stateful.run_pure]
      have hF : ¬ NARG.ksBad falseInput trueMiddle cachedDecoder
          (z.1, ⟨⟨z.2.1, ()⟩, z.2.2, some false⟩, some ()) := by
        rintro ⟨⟨t, ht, _w, _hw, hrel⟩, _hfail⟩
        have ht' : false = t := Option.some.inj ht
        exact Bool.noConfusion (ht'.trans hrel)
      rw [eq_false hF]
  · rw [show (pre >>= fun _x ↦ pure False) = (fun _x ↦ False) <$> pre from
        LawfulMonad.bind_pure_comp (fun _x ↦ False) pre,
      StatefulOracle.experiment_map, prEvent_false]

private theorem rejectEqual_knowledge (Q : ℕ) :
    NARG.Verifier.proofKnowledgeSoundnessWith rejectEqual cachedWorld countAll trueMiddle
      Q constExt₂ 0 := by
  refine (NARG.Verifier.knowledgeSoundnessWith_iff_programs trueMiddle rejectEqual cachedWorld
    countAll NARG.Verifier.proofOutput Q (NARG.proofDecoder Unit) constExt₂ 0).mpr
    fun adv _hadv ↦ ?_
  have hprog : NARG.ksBad trueMiddle NARG.Verifier.proofOutput (NARG.proofDecoder Unit) <$>
      NARG.extractionProgram rejectEqual (fun stmt ↦ (NARG.proofDecoder Unit stmt).reader)
        constExt₂ adv =
      (fun _z ↦ False) <$> adv.nargProgram.withQueryLog := by
    unfold NARG.extractionProgram
    rw [_root_.map_bind]
    conv_rhs => rw [← LawfulMonad.bind_pure_comp]
    refine bind_congr fun y ↦ ?_
    rcases y with ⟨⟨b, pf, pout⟩, _log⟩
    dsimp only
    cases b
    · have hdec : liftComp (rejectEqual.verify false ⟨pf, ()⟩).run.withQueryLog
            (unifSpec + bitSpec) = pure (none, []) := rfl
      rw [hdec, LawfulMonad.pure_bind]
      simp only [LawfulMonad.pure_bind, LawfulApplicative.map_pure]
      congr 1
      refine eq_false ?_
      rintro ⟨⟨_t, ht, _w, _hw, _hrel⟩, _hfail⟩
      change none = some _t at ht
      cases ht
    · have hdec : liftComp (rejectEqual.verify true ⟨pf, ()⟩).run.withQueryLog
            (unifSpec + bitSpec) = pure (some (), []) := rfl
      rw [hdec, LawfulMonad.pure_bind]
      change NARG.ksBad trueMiddle NARG.Verifier.proofOutput (NARG.proofDecoder Unit) <$>
        ((pure (some ()) : OracleComp (unifSpec + bitSpec) (Option Unit)) >>=
          fun wit ↦ pure (true, ⟨⟨pf, ()⟩, pout, some ()⟩, wit)) = pure False
      rw [LawfulMonad.pure_bind, LawfulApplicative.map_pure]
      congr 1
      refine eq_false ?_
      rintro ⟨_hval, hfail⟩
      exact hfail () rfl rfl
  rw [hprog, StatefulOracle.experiment_map, prEvent_false]

private theorem readTwice_cost :
    IsQueryBoundP (liftComp readTwiceDecision (unifSpec + bitSpec)) countAll 2 := by
  change IsQueryBoundP
    ((liftM ((unifSpec + bitSpec).query (.inr ())) : OracleComp (unifSpec + bitSpec) Bool)
      >>= fun a ↦ (liftM ((unifSpec + bitSpec).query (.inr ())) :
        OracleComp (unifSpec + bitSpec) Bool) >>= fun b ↦ pure (some (a != b))) countAll 2
  simp [countAll]

private theorem readTwice_replay :
    ∀ stmt p p₂ m log st st',
      ((some m, log), st') ∈ support ((simulateQ cachedWorld.impl
        (simulateQ (QueryImpl.id' bitSpec).withLogging
          (readTwice.verify stmt ⟨p, ()⟩).run).run).run st) →
      ∀ st'', (some (), st'') ∈ support ((simulateQ cachedWorld.impl
        (rejectEqual.verify m ⟨p₂, ()⟩).run).run st') →
      ∀ r st''', (r, st''') ∈ support ((simulateQ cachedWorld.impl
        (simulateQ (QueryImpl.id' bitSpec).withLogging
          (readTwice.verify stmt ⟨p, ()⟩).run).run).run st'') →
      r.1 = some m ∧ r.2.length = log.length := by
  intro _stmt _p _p₂ m log st st' h₁ st'' h₂ _r _st''' _h₃
  have hdec : (some m, st') ∈ support ((simulateQ cachedWorld.impl readTwiceDecision).run st) := by
    rw [← loggingOracle.fst_map_run_simulateQ readTwiceDecision, simulateQ_map, StateT.run_map,
      _root_.support_map]
    exact ⟨((some m, log), st'), h₁, rfl⟩
  have hm : m = false := readTwice_eq_false m st st' hdec
  subst hm
  change (some (), st'') ∈ support ((simulateQ cachedWorld.impl (pure none)).run st') at h₂
  rw [simulateQ_pure] at h₂
  change (some (), st'') ∈ support (pure (none, st')) at h₂
  rw [mem_support_pure_iff] at h₂
  cases (Prod.mk.inj h₂).1

/-- Under the shared cache, `readTwice` outputs only `false` (outside `trueMiddle`) and adds two
queries to the second adversary's budget. -/
example (Q : ℕ) :
    NARG.Verifier.proofKnowledgeSoundnessWith
      (NARG.Verifier.seq readTwice rejectEqual) cachedWorld countAll falseInput Q
      (NARG.Verifier.seqExtractor readTwice cachedDecoder constExt₁ constExt₂) 0 := by
  have h := NARG.Verifier.knowledgeSoundness_seq readTwice rejectEqual
    falseInput trueMiddle cachedWorld countAll Q 2 0 0 0 0 cachedDecoder constExt₁
    (readTwice_knowledge (Q + 2 + 0 + 0)) constExt₂ (rejectEqual_knowledge (Q + 2))
    readTwice_replay
    (fun _stmt _tr _m w ↦ ⟨(), PUnit.rec rfl w⟩)
    (fun _m _tr _out _pl _vl ↦ isQueryBoundP_pure ..)
    (fun _m _tr _out _pl _vl ↦ isQueryBoundP_pure ..)
    (fun _stmt _p ↦ readTwice_cost)
    (fun _stmt _p ↦ isQueryBoundP_pure ..)
  simpa only [add_zero] using h

end CachedReplay

end Interactive.Tests.NARGKnowledgeComposition
