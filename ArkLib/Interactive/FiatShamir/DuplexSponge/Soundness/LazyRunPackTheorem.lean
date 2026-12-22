/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyRunPackMain

/-!
# Soundness theorem reduction for generic protocol schedules

Completes the reduction from the ideal DSFS soundness game to `LazyRun.wordDirectProgram` on the
original verifier, codec, and adversary (with zero `ChallengesAligned` hypothesis):

* `lazyTransformTotal_cachedWordSource_evalDistEq`: identifies `LazyRun.transformTotal` run in
  the cached original word game with `cachedLazyImpl`.
* `prEvent_soundnessProgram_duplexSpongeFiatShamir_le_lazyWordDirect`: chains the `packCodec`
  ideal-to-word soundness bound with the two-hop coupling (`pack` ↔ `eagerLazy` ↔ `lazy`).
-/

@[expose] public section

namespace Interactive.DuplexSponge.LazyRun

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage TraceTransform D2SQuery
open scoped NNReal ENNReal

section MainCoupling

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- `LazyRun.transformTotal` run in the cached original word game agrees with `cachedLazyImpl`. -/
theorem lazyTransformTotal_cachedWordSource_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    {α : Type} (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
      (transformTotal codec program)).run (a, oc) =ᵈ
    (fun z => (z.1, z.2.1, z.2.2.2)) <$>
      (simulateQ (gameImpl world.impl (cachedLazyImpl codec)) program).run (a, ({}, oc)) := by
  simp only [transformTotal, simulateQ_map, StateT.run_map]
  refine ((run_simulateQ_run_evalDistEq_of_step
    (cachedWordSourceImpl codec world (wordSampler codec)) _
    (gameImpl world.impl (cachedLazyImpl codec))
    (fun s => s.2.1) (fun s => (s.1, s.2.2)) ?_ program (a, ({}, oc))).map
      (fun z => (z.1.1, z.2))).trans ?_
  · rintro (n | q | q) ⟨a', state, c⟩
    · rw [StateT.run_lift, LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run_map,
        simulateQ_HasQuery_query]
      simp only [cachedWordSourceImpl, gameImpl, StateT.run_lift,
        LawfulMonad.bind_pure_comp, Functor.map_map]
      exact EvalDistEq.rfl
    · rw [StateT.run_lift, LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run_map,
        simulateQ_HasQuery_query]
      simp only [cachedWordSourceImpl, gameImpl, StateT.run_mk,
        map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      exact EvalDistEq.rfl
    · let route : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
          (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) :=
        ⟨fun
          | Sum.inl key =>
            query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
              (Sum.inr (Sum.inr key))
          | Sum.inr n =>
            query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
              (Sum.inl n)⟩
      change (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (simulateQ route ((totalImpl codec q).run state))).run (a', c) =ᵈ _
      rw [← QueryImpl.simulateQ_compose]
      refine (OracleComp.evalDistEq_simulateQ_run_map _
        (rawCachedWordSource codec (wordSampler codec)) (a', ·) ?_
        ((totalImpl codec q).run state) c).trans ?_
      · rintro (key | n) c'
        · change (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
            (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
              (.inr (.inr key)))).run (a', c') =ᵈ _
          rw [simulateQ_HasQuery_query]; exact EvalDistEq.rfl
        · change (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
            (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
              (.inl n))).run (a', c') =ᵈ _
          rw [simulateQ_HasQuery_query]
          simp only [cachedWordSourceImpl, StateT.run_lift,
            LawfulMonad.bind_pure_comp]
          exact EvalDistEq.rfl
      · simp only [gameImpl, cachedLazyImpl, QueryImpl.mk_apply, StateT.run_mk,
          map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
        exact EvalDistEq.rfl
  · simp only [Functor.map_map]
    exact EvalDistEq.rfl

/-- `cachedEagerLazyGhostImpl` preserves `CacheDecodes codec oc`. -/
private theorem cachedEagerLazyGhostImpl_preserves_decodes (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hdec : CacheDecodes codec oc)
    {r : (duplexSpongeOracle StmtIn U).Range q ×
      (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache ×
        (challengeWordSpec StmtIn U δ codec).QueryCache)}
    (hr : r ∈ support ((cachedEagerLazyGhostImpl codec q).run (st, pc, oc))) :
    CacheDecodes codec r.2.2.2 := by
  have hrunDec : ∀ {α : Type} (prog : Run StmtIn U δ codec α) (sw : LazyState StmtIn U δ codec)
      (c : (challengeWordSpec StmtIn U δ codec).QueryCache) {z},
      CacheDecodes codec c →
      z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        ((prog.run sw).run)).run c) →
      CacheDecodes codec z.2 := by
    intro α prog sw c z hd hz
    generalize ((prog.run sw).run) = p at hz
    induction p using OracleComp.inductionOn generalizing c z with
    | pure _ =>
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      exact hz ▸ hd
    | query_bind t next ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hrest⟩ := hz
      rcases t with key | n
      · exact ih w.1 w.2 (cacheDecodes_withCaching (wordSampler_decodes codec) hd hw).1 hrest
      · simp only [rawCachedWordSource, QueryImpl.mk_apply, StateT.run_lift,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨_, _, heq⟩ := hw
        exact ih _ w.2 (by rw [heq]; exact hd) hrest
  have hfbDec : ∀ (q' : (duplexSpongeOracle StmtIn U).Domain)
      (c : (challengeWordSpec StmtIn U δ codec).QueryCache) {z},
      CacheDecodes codec c →
      z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (fallback codec q')).run c) →
      CacheDecodes codec z.2 := by
    intro q' c z hd hz
    rw [run_fallback_eq] at hz
    rw [_root_.support_map] at hz
    obtain ⟨_, _, heq⟩ := hz
    cases heq; exact hd
  have hqDec : ∀ (es : List (RunEntry codec))
      (stmt : StmtIn) (salt : Vector U δ)
      (c : (challengeWordSpec StmtIn U δ codec).QueryCache) {z},
      CacheDecodes codec c →
      z ∈ support ((queryCachedEntriesList codec (wordSampler codec) stmt salt es).run c) →
      CacheDecodes codec z.2 := by
    intro es stmt salt c z hd hz
    induction es generalizing c z with
    | nil =>
      simp only [queryCachedEntriesList, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      exact hz ▸ hd
    | cons e es ih =>
      simp only [queryCachedEntriesList, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨_, vw⟩, c₁⟩, hw, hrm⟩ := hz
      have htl' : ∃ tl, tl ∈ support
          ((queryCachedEntriesList codec (wordSampler codec) stmt salt es).run c₁) ∧
          z.2 = tl.2 := by
        dsimp only at hrm
        rw [StateT.run_bind, mem_support_bind_iff] at hrm
        obtain ⟨tl, htl, heq⟩ := hrm
        rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at heq
        exact ⟨tl, htl, by rw [heq]⟩
      obtain ⟨tl, htl, hz2⟩ := htl'
      have hd' := ih c₁ (cacheDecodes_withCaching (wordSampler_decodes codec) hd hw).1 htl
      rwa [hz2]
  cases ha : st.aborted
  · rcases q with stmt | input | output
    · simp only [cachedEagerLazyGhostImpl, QueryImpl.mk_apply, StateT.run_mk, ha,
        Bool.false_eq_true, ite_false, mem_support_bind_iff] at hr
      obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
      have hd' := hrunDec _ _ _ hdec hres
      cases res with
      | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; cases hr'; exact hd'
      | none =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
        obtain ⟨fb, hfb, rfl⟩ := hr'; exact hfbDec _ _ hd' hfb
    · simp only [cachedEagerLazyGhostImpl, QueryImpl.mk_apply, StateT.run_mk, ha,
        Bool.false_eq_true, ite_false] at hr
      cases hp : popLazyTailByInput st.wrapper.pending input with
      | some pair =>
        simp only [hp, mem_support_bind_iff] at hr
        obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
        have hd' := hrunDec _ _ _ hdec hres
        cases res with
        | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; cases hr'; exact hd'
        | none =>
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
          obtain ⟨fb, hfb, rfl⟩ := hr'; exact hfbDec _ _ hd' hfb
      | none =>
        simp only [hp] at hr
        cases hb : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
            st.wrapper.table input with
        | err =>
          simp only [hb, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          obtain ⟨fb, hfb, rfl⟩ := hr; exact hfbDec _ _ hdec hfb
        | noResult =>
          simp only [hb, mem_support_bind_iff] at hr
          obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
          have hd' := hrunDec _ _ _ hdec hres
          cases res with
          | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; cases hr'; exact hd'
          | none =>
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
            obtain ⟨fb, hfb, rfl⟩ := hr'; exact hfbDec _ _ hd' hfb
        | some key =>
          simp only [hb] at hr
          by_cases hk0 : key.block = 0
          · simp only [hk0, ite_true, mem_support_bind_iff] at hr
            obtain ⟨z0, hz0, z1, hz1, hr'⟩ := hr
            have hd2 := hqDec _ _ _ _ (hqDec _ _ _ _ hdec hz0) hz1
            cases hin : TraceTableOps.inlu st.wrapper.index.p input with
            | some _ =>
              simp only [hin, support_pure, Set.mem_singleton_iff] at hr'; cases hr'; exact hd2
            | none =>
              simp only [hin, mem_support_bind_iff] at hr'
              obtain ⟨⟨res, oc3⟩, hres, hr''⟩ := hr'
              have hd3 := hrunDec _ _ _ hd2 hres
              cases res with
              | some _ =>
                simp only [support_pure, Set.mem_singleton_iff] at hr''; cases hr''; exact hd3
              | none =>
                simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr''
                obtain ⟨fb, hfb, rfl⟩ := hr''; exact hfbDec _ _ hd3 hfb
          · simp only [hk0, ite_false, mem_support_bind_iff] at hr
            obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
            have hd' := hrunDec _ _ _ hdec hres
            cases res with
            | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; cases hr'; exact hd'
            | none =>
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
              obtain ⟨fb, hfb, rfl⟩ := hr'; exact hfbDec _ _ hd' hfb
    · simp only [cachedEagerLazyGhostImpl, QueryImpl.mk_apply, StateT.run_mk, ha,
        Bool.false_eq_true, ite_false, mem_support_bind_iff] at hr
      obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
      have hd' := hrunDec _ _ _ hdec hres
      cases res with
      | some _ => simp only [support_pure, Set.mem_singleton_iff] at hr'; cases hr'; exact hd'
      | none =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
        obtain ⟨fb, hfb, rfl⟩ := hr'; exact hfbDec _ _ hd' hfb
  · rcases q with _ | _ | _ <;>
    · simp only [cachedEagerLazyGhostImpl, QueryImpl.mk_apply, StateT.run_mk, ha, ite_true,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨fb, hfb, rfl⟩ := hr; exact hfbDec _ _ hdec hfb

private theorem simulateQ_eagerLazyGhost_preserves_invs {α : Type}
    (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hrel : GhostRel codec st pc oc) (hdec : CacheDecodes codec oc)
    {r : α × (world.State × (LazyTotalState StmtIn U δ codec ×
      (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache ×
      (challengeWordSpec StmtIn U δ codec).QueryCache))}
    (hr : r ∈ support ((simulateQ (gameImpl world.impl (cachedEagerLazyGhostImpl codec))
      program).run (a, (st, pc, oc)))) :
    GhostRel codec r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∧ CacheDecodes codec r.2.2.2.2 := by
  induction program using OracleComp.inductionOn generalizing a st pc oc with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    cases hr; exact ⟨hrel, hdec⟩
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨w, hw, hrest⟩ := hr
    rcases t with n | q | q
    · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_lift,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨_, _, heq⟩ := hw; subst heq
      exact ih _ a st pc oc hrel hdec hrest
    · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨z, _, heq⟩ := hw; subst heq
      exact ih z.1 z.2 st pc oc hrel hdec hrest
    · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨z, hz, heq⟩ := hw; subst heq
      exact ih z.1 a z.2.1 z.2.2.1 z.2.2.2
        (cachedEagerLazyGhostImpl_preserves_ghostRel codec q st pc oc hrel hz)
        (cachedEagerLazyGhostImpl_preserves_decodes codec q st pc oc hdec hz) hrest

end MainCoupling

section MainTheorem

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ H : Nat} {protocol : ProtocolSpec}
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]

/-- **Ideal-to-lazy-word soundness bound for arbitrary protocol schedules.**

Zero `ChallengesAligned` hypothesis on the original codec. -/
theorem prEvent_soundnessProgram_duplexSpongeFiatShamir_le_lazyWordDirect
    (codec : Codec protocol U)
    (hBudget : Codec.HasHonestBudget protocol codec H)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← NARG.Verifier.soundnessProgram
                (Verifier.duplexSpongeFiatShamir V codec δ)
                (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle adv}[
        event z] ≤
      Pr{let z ← playNativeWordGame codec world (wordSampler codec)
          (wordDirectProgram V codec adv)}[event z] +
        ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U := by
  let core := dsfsSoundnessCore V codec adv
  have hi := (soundnessProgram_duplexSpongeFiatShamir_eq_lazy V codec world adv).trans
    (experiment_idealWorldWith_evalDistEq_lazy world core).symm
  rw [hi.prEvent_eq event]
  let _ : ∀ n, SampleableType (Vector U n) := fun _ => inferInstance
  let _ : DecidableEq (ChallengeNode plainRoles (packSpec protocol codec)) := Classical.decEq _
  have hcoreEq : core = dsfsSoundnessCore (packVerifier codec V) (packCodec protocol codec)
      (packAdversary codec adv) := dsfsSoundnessCore_eq_pack V codec adv
  rw [hcoreEq]
  have hpackQ := packAdversary_isQueryBoundP codec adv publicQueryCounts hQ
  have hpackB := packCodec_hasHonestBudget codec hBudget
  have hhistory := prEvent_idealProgram_le_historyGame (δ := δ) (packCodec protocol codec) world
    (dsfsSoundnessCore (packVerifier codec V) (packCodec protocol codec) (packAdversary codec adv))
    (Q + verifierQueryBound U δ H)
    (Codec.isQueryBoundP_liftPublic_dsfsSoundnessCore (packCodec protocol codec) hpackB
      (packVerifier codec V) (packAdversary codec adv) hpackQ) event
  have hword := prEvent_historySoundness_le_nativeWordDirect (packCodec protocol codec)
    (packCodec_challengesAligned protocol codec) world (packVerifier codec V)
    (packAdversary codec adv) event
  have heqWord :
      playNativeWordGame (packCodec protocol codec) world
        (wordSampler (packCodec protocol codec))
        (nativeWordDirectProgram (packVerifier codec V) (packCodec protocol codec)
          (packAdversary codec adv)) =ᵈ
      playNativeWordGame codec world (wordSampler codec) (wordDirectProgram V codec adv) := by
    refine (playNativeWordGame_nativeWordDirect_eq_run (packCodec protocol codec) world
      (wordSampler (packCodec protocol codec))
      (uniformWordSource (packCodec protocol codec)) (fun _ => rfl) (fun _ => rfl)
      (packVerifier codec V) (packAdversary codec adv)).trans ?_
    have hwordOg :
        playNativeWordGame codec world (wordSampler codec) (wordDirectProgram V codec adv) =ᵈ
        (do
          let a ← world.init
          let r ← (simulateQ (gameImpl world.impl (cachedLazyImpl codec)) adv.nargProgram).run
            (a, ({}, ∅))
          let view ← (simulateQ (wordSampler codec).withCaching
            (wordViewProgram codec r.1.1 r.1.2.1)).run r.2.2.2
          let verdict ← (simulateQ world.impl (V.verify r.1.1 view.1.1).run).run' r.2.1
          pure (verdict.map (r.1.1, ·))) := by
      unfold playNativeWordGame wordDirectProgram
      exact EvalDistEq.bind_right _ fun a => by
        simp only [simulateQ_bind, StateT.run_bind, StateT.run'_eq, _root_.map_bind,
          simulateQ_pure, StateT.run_pure, LawfulApplicative.map_pure]
        refine ((lazyTransformTotal_cachedWordSource_evalDistEq codec world adv.nargProgram a ∅
          ).bind_left _).trans ?_
        simp only [bind_map_left]
        exact EvalDistEq.bind_right _ fun z => by
          have h := run_nativeDirectDecide_wordView codec world (wordSampler codec) V
            z.1.1 z.1.2.1 z.2.1 z.2.2.2
          have h' := congrArg (Option.map (z.1.1, ·) <$> ·) h
          simp only [_root_.map_bind] at h'
          simp only [StateT.run'_eq, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] at h' ⊢
          rw [h']
    refine EvalDistEq.trans ?_ hwordOg.symm
    have hImplEq : cachedTotalImpl (δ := δ) (packCodec protocol codec)
        (uniformWordSource (StmtIn := StmtIn) (U := U) (δ := δ) (packCodec protocol codec)) =
        cachedPackImpl codec := by
      have : ∀ (q : (duplexSpongeOracle StmtIn U).Domain)
          (s : TotalState StmtIn U ×
            (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache),
          (cachedTotalImpl (δ := δ) (packCodec protocol codec)
            (uniformWordSource (packCodec protocol codec)) q).run s =
          (cachedPackImpl codec q).run s := fun _ _ => by
        simp only [cachedTotalImpl, cachedPackImpl, QueryImpl.mk_apply, StateT.run_mk,
          map_eq_pure_bind]
        rfl
      exact QueryImpl.ext fun q => StateT.ext fun s => this q s
    rw [hImplEq]
    refine EvalDistEq.bind_right _ fun a => ?_
    rw [packAdversary_nargProgram]
    simp only [simulateQ_map, StateT.run_map, bind_map_left]
    have hinit : GhostRel codec ({} : LazyTotalState StmtIn U δ codec) ∅ ∅ :=
      ⟨PackCacheRel.empty codec, fun _ h => nomatch h⟩
    have hcouple := simulateQ_pack_evalDistEq_eagerLazyGhost codec world adv.nargProgram
      a ({} : LazyTotalState StmtIn U δ codec) ∅ ∅ hinit
    simp only [samplePending, LawfulMonad.pure_bind, toPackState] at hcouple
    refine (hcouple.bind_left _).trans ?_
    simp only [bind_assoc, LawfulMonad.pure_bind]
    have hview : (do
        let r ← (simulateQ (gameImpl world.impl (cachedEagerLazyGhostImpl codec))
          adv.nargProgram).run (a, ({}, ∅, ∅))
        let _ ← samplePending codec r.2.2.2.1 r.2.2.1.wrapper.pending
        let view ← (simulateQ (wordSampler (packCodec protocol codec)).withCaching
          (wordViewProgram (packCodec protocol codec) r.1.1
            ⟨r.1.2.1.1, packPathEquiv protocol codec r.1.2.1.2⟩)).run r.2.2.2.1
        let verdict ← (simulateQ world.impl
          ((packVerifier codec V).verify r.1.1 view.1.1).run).run' r.2.1
        pure (verdict.map (r.1.1, ·))) =ᵈ
      (do
        let r ← (simulateQ (gameImpl world.impl (cachedEagerLazyGhostImpl codec))
          adv.nargProgram).run (a, ({}, ∅, ∅))
        let view ← (simulateQ (wordSampler codec).withCaching
          (wordViewProgram codec r.1.1 r.1.2.1)).run r.2.2.2.2
        let verdict ← (simulateQ world.impl (V.verify r.1.1 view.1.1).run).run' r.2.1
        pure (verdict.map (r.1.1, ·))) := by
      refine EvalDistEq.bind_congr_of_support _ fun r hr => ?_
      obtain ⟨hrelR, hdecR⟩ := simulateQ_eagerLazyGhost_preserves_invs codec world
        adv.nargProgram a {} ∅ ∅ hinit (fun _ _ h => nomatch h) hr
      refine (EvalDistEq.bind_const _ _).trans ?_
      have hv := (wordViewProgram_pack_evalDistEq_og codec r.1.1 r.1.2.1.1 r.1.2.1.2
        r.2.2.2.1 r.2.2.2.2 hrelR.1 hdecR).symm.bind_left
        (fun tv => (fun verdict => verdict.map (r.1.1, ·)) <$>
          (simulateQ world.impl (V.verify r.1.1 tv.1).run).run' r.2.1)
      have hunpackEq : ∀ (v : TranscriptAt plainRoles (packSpec protocol codec)
          (packPathEquiv protocol codec r.1.2.1.2)),
          ((packVerifier codec V).verify r.1.1 v.1).run =
          (V.verify r.1.1 (unpackView protocol codec r.1.2.1.2 v).1).run := by
        rintro ⟨tr, htr⟩
        have haux : ∀ (q₁ q₂ : Path protocol) (_ : q₁ = q₂)
            (h₁ : tr.path = packPathEquiv protocol codec q₁)
            (h₂ : tr.path = packPathEquiv protocol codec q₂),
            (unpackView protocol codec q₁ ⟨tr, h₁⟩).1 =
            (unpackView protocol codec q₂ ⟨tr, h₂⟩).1 := by
          rintro q _ rfl _ _; rfl
        exact congrArg (fun t => (V.verify r.1.1 t).run)
          (haux _ _ (by rw [htr, Equiv.symm_apply_apply]) _ _)
      refine (EvalDistEq.bind_congr_of_support _ fun view _ => by
        rw [hunpackEq view.1]).trans ?_
      simpa only [bind_map_left, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using hv
    have hdrop := (simulateQ_cachedEagerLazyGhost_drop codec world adv.nargProgram
      a ({} : LazyTotalState StmtIn U δ codec) ∅ ∅).symm
    have hdrop' := congrArg (fun m => m >>= fun r => do
      let view ← (simulateQ (wordSampler codec).withCaching
        (wordViewProgram codec r.1.1 r.1.2.1)).run r.2.2.2
      let verdict ← (simulateQ world.impl (V.verify r.1.1 view.1.1).run).run' r.2.1
      pure (verdict.map (r.1.1, ·))) hdrop
    simp only [bind_map_left] at hdrop'
    refine EvalDistEq.trans hview ?_
    rw [← hdrop']
    let client := fun (x : StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
        (_ : LazyTotalState StmtIn U δ codec) => do
      let view ← liftComp (wordViewProgram codec x.1 x.2.1)
        (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
      let verdict ← liftComp (V.verify x.1 view.1).run
        (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
      pure (verdict.map (x.1, ·))
    have hcl := simulateQ_eagerLazy_client_evalDistEq codec world adv.nargProgram
      a ({} : LazyTotalState StmtIn U δ codec) ∅ client
    have hclRun : ∀ (x : StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
        (sw : LazyTotalState StmtIn U δ codec) (wa : world.State)
        (oc : (challengeWordSpec StmtIn U δ codec).QueryCache),
        (do
          let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
            (client x sw)).run (wa, oc)
          pure y.1) =
        (do
          let view ← (simulateQ (wordSampler codec).withCaching
            (wordViewProgram codec x.1 x.2.1)).run oc
          let verdict ← (simulateQ world.impl (V.verify x.1 view.1.1).run).run' wa
          pure (verdict.map (x.1, ·))) := fun x sw wa oc => by
      simp only [client, simulateQ_bind, StateT.run_bind, run_cachedWordSource_lift_word,
        run_cachedWordSource_lift_ambient, bind_map_left, simulateQ_pure, StateT.run_pure,
        StateT.run'_eq, bind_assoc, LawfulMonad.pure_bind]
    simpa only [hclRun] using hcl
  exact hhistory.trans (add_le_add (hword.trans_eq (heqWord.prEvent_eq event)) le_rfl)

end MainTheorem

end Interactive.DuplexSponge.LazyRun
