/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyRunPackView
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeVerifierCoupling
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.VerifierQueryBound

/-!
# Main soundness reduction for generic protocol schedules

Completes the distributional coupling between `D2SQuery.totalImpl (packCodec protocol codec)` and
`LazyRun.totalImpl codec`:

1. `pack_step_evalDistEq_eagerLazyGhost` and `simulateQ_pack_evalDistEq_eagerLazyGhost` couple
   every adversary query step and every program under `GhostRel` and `samplePending`.
2. `lazyTransformTotal_cachedWordSource_evalDistEq` identifies `LazyRun.transformTotal` run in
   the cached original word game with `cachedLazyImpl`.
3. `prEvent_soundnessProgram_duplexSpongeFiatShamir_le_lazyWordDirect` chains the `packCodec`
   ideal-to-word soundness bound with the two-hop coupling (`pack` ↔ `eagerLazy` ↔ `lazy`) to
   bound the ideal DSFS soundness experiment by `LazyRun.wordDirectProgram` on the original
   verifier, codec, and adversary — with zero `ChallengesAligned` hypothesis.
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

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem run_pack_sample (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (n : Nat) (st : D2SQuery.State StmtIn U)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache) :
    (simulateQ (rawCachedWordSource (packCodec protocol codec)
        (wordSampler (packCodec protocol codec)))
      (((D2SQuery.sample (δ := δ) (packCodec protocol codec) n).run st).run)).run pc =
      (fun v => (some (v, st), pc)) <$> ($ᵗ (Vector U n)) := by
  have hs : (((D2SQuery.sample (δ := δ) (packCodec protocol codec) n).run st).run) =
      (fun v => some (v, st)) <$>
        liftComp ($ᵗ (Vector U n))
          (challengeWordSpec StmtIn U δ (packCodec protocol codec) + unifSpec) := by
    change (StateT.run (StateT.lift (OptionT.lift (liftComp ($ᵗ (Vector U n)) _)) :
      D2SQuery.Run StmtIn U δ (packCodec protocol codec) (Vector U n)) st).run = _
    simp only [StateT.run_lift, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
      Option.elimM, bind_assoc, LawfulMonad.pure_bind, Option.elim_some, map_eq_pure_bind]
  rw [hs, simulateQ_map, StateT.run_map,
    QueryImpl.Stateful.simulateQ_liftComp_run_of_query _
      (fun m s => by
        change (simulateQ (rawCachedWordSource (packCodec protocol codec)
          (wordSampler (packCodec protocol codec)))
          (query (spec := challengeWordSpec StmtIn U δ (packCodec protocol codec) + unifSpec)
            (.inr m))).run s = _
        rw [simulateQ_HasQuery_query]; rfl) _ pc,
    Functor.map_map]

omit [SpongeSize U] [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem run_pack_query_word (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (k : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).Domain)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache) :
    (simulateQ (rawCachedWordSource (packCodec protocol codec)
        (wordSampler (packCodec protocol codec)))
      (query (spec := challengeWordSpec StmtIn U δ (packCodec protocol codec) + unifSpec)
        (.inl k))).run pc =
      ((wordSampler (packCodec protocol codec)).withCaching k).run pc := by
  rw [simulateQ_HasQuery_query]; rfl

omit [SpongeUnit U] [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem run_pack_fallback_eq (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache) :
    (simulateQ (rawCachedWordSource (packCodec protocol codec)
        (wordSampler (packCodec protocol codec)))
      (D2SQuery.fallback (packCodec protocol codec) q)).run pc =
      (fun ans => (ans, pc)) <$>
        (match q with
         | .inl _ => $ᵗ (Vector U (SpongeSize.C U))
         | .inr (.inl _) => $ᵗ (Vector U (SpongeSize.N U))
         | .inr (.inr _) => $ᵗ (Vector U (SpongeSize.N U))) := by
  rcases q with _ | _ | _ <;>
    exact QueryImpl.Stateful.simulateQ_liftComp_run_of_query _
      (fun n c'' => by
        change (simulateQ (rawCachedWordSource (packCodec protocol codec)
          (wordSampler (packCodec protocol codec)))
          (query (spec := challengeWordSpec StmtIn U δ (packCodec protocol codec) + unifSpec)
            (.inr n))).run c'' = _
        rw [simulateQ_HasQuery_query]; rfl) _ pc

private theorem pack_block0_body_eq (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (st : LazyTotalState StmtIn U δ codec)
    (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ (packSpec protocol codec))
    (pc1 : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (w : Vector U ((packCodec protocol codec).challengeSize key.node))
    (u0 u1 : List U)
    (happ : u0 ++ u1 = w.toList)
    (_hgeR : SpongeSize.R U < (packCodec protocol codec).challengeSize key.node →
      SpongeSize.R U ≤ u0.length)
    (hfull : u1 = [] ∨ SpongeSize.R U ≤ u0.length)
    (oc2 : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hpcW : pc1 (key.stmt, key.salt, key.node) =
      some ((packCodec protocol codec).decode key.node w, w)) :
    (do
      let pBase ← samplePending codec pc1 st.wrapper.pending
      match TraceTableOps.inlu st.wrapper.index.p input with
      | some out =>
        pure (out, ((⟨⟨.forward input out :: st.wrapper.table, pBase⟩, false⟩ :
          TotalState StmtIn U), pc1))
      | none =>
        let blocks ← sampleRates
          (Lookahead.numBlocks (U := U) ((packCodec protocol codec).challengeSize key.node))
          w.toList
        match blocks with
        | [] =>
          let (ans, _) ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
              (wordSampler (packCodec protocol codec)))
            (D2SQuery.fallback (packCodec protocol codec) (.inr (.inl input)))).run pc1
          pure (ans, ((⟨⟨st.wrapper.table, pBase⟩, true⟩ : TotalState StmtIn U), pc1))
        | rate :: rest =>
          let cap ← $ᵗ (Vector U (SpongeSize.C U))
          let out := d2sSynthesisState rate cap
          let pend := match RateOnlyTail.ofBlocks? rest with
            | none => pBase
            | some t => pBase ++ [(⟨out, t⟩ : RateOnlyCacheEntry (U := U))]
          pure (out, ((⟨⟨.forward input out :: st.wrapper.table, pend⟩, false⟩ :
            TotalState StmtIn U), pc1))) =ᵈ
    (match TraceTableOps.inlu st.wrapper.index.p input with
    | some out => do
      let pBase ← samplePending codec pc1 st.wrapper.pending
      pure (out, (toPackState ({ wrapper := { st.wrapper with
        table := .forward input out :: st.wrapper.table }, aborted := false } :
        LazyTotalState StmtIn U δ codec) pBase, pc1))
    | none => do
      let (res, _) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((emitLazyBlockZero codec input key.stmt key.salt key.node
          u0 st.wrapper.pending).run st.wrapper).run)).run oc2
      match res with
      | some (ans, wS) =>
        let p' ← samplePending codec pc1 wS.pending
        pure (ans, (toPackState ({ wrapper := wS, aborted := false } :
          LazyTotalState StmtIn U δ codec) p', pc1))
      | none => do
        let (ans, _) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (fallback codec (.inr (.inl input)))).run oc2
        let pBase ← samplePending codec pc1 st.wrapper.pending
        pure (ans, (toPackState ({ st with aborted := true } :
          LazyTotalState StmtIn U δ codec) pBase, pc1))) := by
  cases hin : TraceTableOps.inlu st.wrapper.index.p input with
  | some out => exact EvalDistEq.rfl
  | none =>
    rw [run_emitLazyBlockZero]
    simp only [bind_assoc, LawfulMonad.pure_bind]
    have hnumPos : 1 ≤ Lookahead.numBlocks (U := U)
        ((packCodec protocol codec).challengeSize key.node) := by
      have hpos := packCodec_pos protocol codec key.node
      have hR := SpongeSize.R_pos U
      unfold Lookahead.numBlocks
      exact Nat.div_pos (by omega) hR
    have hsplit := sampleRates_tail_split
      (Lookahead.numBlocks (U := U) ((packCodec protocol codec).challengeSize key.node))
      u0 u1 w.toList hnumPos happ hfull
    rw [hsplit]
    simp only [bind_assoc, LawfulMonad.pure_bind]
    refine (EvalDistEq.bind_bind_swap (samplePending codec pc1 st.wrapper.pending)
      ($ᵗ (Vector U (SpongeSize.R U - (u0.take (SpongeSize.R U)).length))) _).trans ?_
    refine EvalDistEq.bind_right _ fun pad => ?_
    refine (EvalDistEq.bind_bind_swap (samplePending codec pc1 st.wrapper.pending)
      (sampleRates (Lookahead.numBlocks (U := U)
        ((packCodec protocol codec).challengeSize key.node) - 1)
        (u0.drop (SpongeSize.R U) ++ u1)) _).trans ?_
    refine EvalDistEq.trans
      (EvalDistEq.bind_bind_swap
        (sampleRates (Lookahead.numBlocks (U := U)
          ((packCodec protocol codec).challengeSize key.node) - 1)
          (u0.drop (SpongeSize.R U) ++ u1))
        (samplePending codec pc1 st.wrapper.pending) _) ?_
    refine EvalDistEq.trans
      (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_bind_swap _ _ _) ?_
    refine EvalDistEq.trans (EvalDistEq.bind_bind_swap _ _ _) ?_
    refine EvalDistEq.bind_right ($ᵗ (Vector U (SpongeSize.C U))) fun cap => ?_
    have hdrop : u0.drop (SpongeSize.R U) ++ u1 = w.toList.drop (1 * SpongeSize.R U) := by
      rw [Nat.one_mul]
      rcases hfull with rfl | hge
      · rw [List.append_nil] at happ ⊢; rw [happ]
      · rw [← List.drop_append_of_le_length hge, happ]
    have hneIff : Lookahead.numBlocks (U := U)
        ((packCodec protocol codec).challengeSize key.node) - 1 ≠ 0 ↔
        SpongeSize.R U < (packCodec protocol codec).challengeSize key.node := by
      have h := succ_lt_numBlocks_iff (U := U)
        ((packCodec protocol codec).challengeSize key.node) 0
      simp only [Nat.zero_add, Nat.one_mul] at h
      omega
    dsimp only [mkZeroOut, mkZeroSt]
    by_cases hmore : SpongeSize.R U < (packCodec protocol codec).challengeSize key.node
    · simp only [hmore, ite_true, samplePending_append, samplePending, sampleOnePending, hpcW,
        bind_assoc, LawfulMonad.pure_bind]
      rw [hdrop]
      refine EvalDistEq.bind_right _ fun pBase => ?_
      refine EvalDistEq.bind_congr_of_support _ fun tr htr => ?_
      have hne : tr ≠ [] := fun h => by
        have hl := sampleRates_length _ _ (h ▸ htr)
        simp only [List.length_nil] at hl
        exact (hneIff.mpr hmore) hl.symm
      cases tr with
      | nil => exact absurd rfl hne
      | cons r rs =>
        simp only [RateOnlyTail.ofBlocks?, toPackState]
        exact EvalDistEq.rfl
    · simp only [hmore, ite_false]
      have hz : Lookahead.numBlocks (U := U)
          ((packCodec protocol codec).challengeSize key.node) - 1 = 0 :=
        not_not.mp (hneIff.not.mpr hmore)
      rw [hz, sampleRates]
      simp only [LawfulMonad.pure_bind, RateOnlyTail.ofBlocks?, toPackState]
      exact EvalDistEq.rfl

private theorem pack_step_forward_zero (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    {st : LazyTotalState StmtIn U δ codec}
    {pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache}
    {oc : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hrel : GhostRel codec st pc oc)
    (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ (packSpec protocol codec)) :
    (do
      let pBase ← samplePending codec pc st.wrapper.pending
      let (res, pc') ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
          (wordSampler (packCodec protocol codec)))
        (((D2SQuery.programForward (packCodec protocol codec) input key).run
          ⟨st.wrapper.table, pBase⟩).run)).run pc
      match res with
      | some (ans, w) => pure (ans, ((⟨w, false⟩ : TotalState StmtIn U), pc'))
      | none =>
        let (ans, pc'') ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
            (wordSampler (packCodec protocol codec)))
          (D2SQuery.fallback (packCodec protocol codec) (.inr (.inl input)))).run pc'
        pure (ans, ((⟨⟨st.wrapper.table, pBase⟩, true⟩ : TotalState StmtIn U), pc''))) =ᵈ
    (do
      let (u0, oc1) ← (queryCachedEntriesList codec (wordSampler codec)
        key.stmt key.salt (blockEntries codec key.node 0)).run oc
      let (u1, oc2) ← (queryCachedEntriesList codec (wordSampler codec)
        key.stmt key.salt (laterEntries codec key.node 0)).run oc1
      let pc' := ghostCacheUpdate codec pc key.stmt key.salt key.node (u0 ++ u1)
      match TraceTableOps.inlu st.wrapper.index.p input with
      | some out =>
        let pBase ← samplePending codec pc' st.wrapper.pending
        pure (out, (toPackState ({ wrapper := { st.wrapper with
          table := .forward input out :: st.wrapper.table }, aborted := false } :
          LazyTotalState StmtIn U δ codec) pBase, pc'))
      | none =>
        let (res, oc3) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (((emitLazyBlockZero codec input key.stmt key.salt key.node
            u0 st.wrapper.pending).run st.wrapper).run)).run oc2
        match res with
        | some (ans, w) =>
          let p' ← samplePending codec pc' w.pending
          pure (ans, (toPackState ({ wrapper := w, aborted := false } :
            LazyTotalState StmtIn U δ codec) p', pc'))
        | none =>
          let (ans, _) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (fallback codec (.inr (.inl input)))).run oc3
          let pBase ← samplePending codec pc' st.wrapper.pending
          pure (ans, (toPackState ({ st with aborted := true } :
            LazyTotalState StmtIn U δ codec) pBase, pc'))) := by
  have hunf : ∀ (pBase : List (RateOnlyCacheEntry (U := U))),
      (simulateQ (rawCachedWordSource (packCodec protocol codec)
          (wordSampler (packCodec protocol codec)))
        (((D2SQuery.programForward (packCodec protocol codec) input key).run
          ⟨st.wrapper.table, pBase⟩).run)).run pc =
      (do
        let z ← ((wordSampler (packCodec protocol codec)).withCaching
          (key.stmt, key.salt, key.node)).run pc
        match TraceTableOps.inlu st.wrapper.index.p input with
        | some out =>
          pure (some (out, ⟨.forward input out :: st.wrapper.table, pBase⟩), z.2)
        | none =>
          let blocks ← sampleRates
            (Lookahead.numBlocks (U := U) ((packCodec protocol codec).challengeSize key.node))
            z.1.2.toList
          match blocks with
          | [] => pure (none, z.2)
          | rate :: rest =>
            let cap ← $ᵗ (Vector U (SpongeSize.C U))
            let out := d2sSynthesisState rate cap
            let pend := match RateOnlyTail.ofBlocks? rest with
              | none => pBase
              | some t => pBase ++ [⟨out, t⟩]
            pure (some (out, ⟨.forward input out :: st.wrapper.table, pend⟩), z.2)) := by
    intro pBase
    unfold D2SQuery.programForward
    simp only [StateT.run_bind, StateT.run_lift, OptionT.run_bind,
      OptionT.run_lift, Option.elimM, bind_assoc, LawfulMonad.pure_bind, Option.elim_some,
      simulateQ_bind, run_pack_query_word]
    refine bind_congr fun z => ?_
    change (simulateQ (rawCachedWordSource (packCodec protocol codec)
        (wordSampler (packCodec protocol codec)))
      ((match TraceTableOps.inlu st.wrapper.index.p input with
        | some output =>
          set ({ table := .forward input output :: st.wrapper.table, pending := pBase } :
            D2SQuery.State StmtIn U) *> pure output
        | none => do
          let blocks ← D2SQuery.rateBlocks (packCodec protocol codec)
            (Lookahead.numBlocks (U := U) ((packCodec protocol codec).challengeSize key.node))
            z.1.2.toList
          match blocks with
          | [] => D2SQuery.abort (packCodec protocol codec)
          | rate :: rest =>
            let cap ← D2SQuery.sample (packCodec protocol codec) (SpongeSize.C U)
            let out := d2sSynthesisState rate cap
            let pend : List (RateOnlyCacheEntry (U := U)) :=
              match RateOnlyTail.ofBlocks? rest with
              | none => pBase
              | some t => pBase ++ [(⟨out, t⟩ : RateOnlyCacheEntry (U := U))]
            set ({ table := .forward input out :: st.wrapper.table, pending := pend } :
              D2SQuery.State StmtIn U)
            pure out).run ⟨st.wrapper.table, pBase⟩).run).run z.2 = _
    cases hin : TraceTableOps.inlu st.wrapper.index.p input with
    | some out =>
      simp only [seqRight_eq]
      rfl
    | none =>
      simp only [StateT.run_bind, OptionT.run_bind, Option.elimM,
        Option.elim_some, simulateQ_bind,
        simulateQ_rateBlocks_local (packCodec protocol codec)
          (rawCachedWordSource (packCodec protocol codec)
            (wordSampler (packCodec protocol codec))) (fun _ => rfl),
        bind_map_left]
      refine bind_congr fun blocks => ?_
      cases blocks with
      | nil =>
        simp only [D2SQuery.abort, simulateQ_pure,
          StateT.run_mk, OptionT.run_mk]
        rfl
      | cons rate rest =>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, OptionT.run_bind,
          OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind, Option.elim_some,
          simulateQ_bind, simulateQ_pure, run_pack_sample, bind_map_left]
  simp only [hunf, bind_assoc]
  have hmid_split : ∀ (s tot : Nat) (xs ys : List (RunEntry codec)),
      RunEntry.Contiguous s (xs ++ ys) tot →
      ∃ t, RunEntry.Contiguous s xs t ∧ RunEntry.Contiguous t ys tot := by
    intro s tot xs ys hc
    induction xs generalizing s with
    | nil => exact ⟨s, rfl, hc⟩
    | cons e es ih =>
      obtain ⟨hoff, hrest⟩ := hc
      obtain ⟨t, ht1, ht2⟩ := ih _ hrest
      exact ⟨t, ⟨hoff, ht1⟩, ht2⟩
  obtain ⟨t, ht1, ht2⟩ := hmid_split 0 _ (blockEntries codec key.node 0)
    (laterEntries codec key.node 0)
    (blockEntries_zero_append_later codec key.node ▸
      packNodeEntries_contiguous protocol codec key.node)
  have htLe : t ≤ (packCodec protocol codec).challengeSize key.node :=
    contiguous_start_le_total ht2
  have hfull_of_t : ∀ (w : Vector U ((packCodec protocol codec).challengeSize key.node)),
      laterEntries codec key.node 0 = [] ∨ SpongeSize.R U ≤ (w.toList.take t).length := by
    intro w
    cases hlat : laterEntries codec key.node 0 with
    | nil => exact Or.inl rfl
    | cons eLat esLat =>
      rw [hlat] at ht2
      have hoff : eLat.off = t := ht2.1
      have hge : SpongeSize.R U ≤ eLat.off := by
        have hm : eLat ∈ laterEntries codec key.node 0 := by rw [hlat]; simp
        have := of_decide_eq_true (List.mem_filter.mp hm).2
        simpa only [Nat.zero_add, Nat.one_mul] using this
      right
      simp only [List.length_take, Vector.length_toList]
      omega
  rcases hrel.1 key.stmt key.salt key.node with ⟨hnone, hnoneO⟩ | ⟨w, hpcW, hslices⟩
  · -- Miss case: couple `w ← $ᵗ Vector U totalLen` on both sides
    have hpendCongr : ∀ w : Vector U ((packCodec protocol codec).challengeSize key.node),
        samplePending codec
          (pc.cacheQuery (key.stmt, key.salt, key.node)
            ((packCodec protocol codec).decode key.node w, w))
          st.wrapper.pending =
        samplePending codec pc st.wrapper.pending := fun w =>
      samplePending_congr_cache codec st.wrapper.pending fun l hl => by
        obtain ⟨_, _, wl, hpcL, _⟩ := hrel.2 l hl
        have hne : (l.stmt, l.salt, l.packNode) ≠ (key.stmt, key.salt, key.node) := fun h => by
          rcases l with ⟨o, ls, lsa, lq, lb, lc⟩
          dsimp only at h hpcL
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          obtain ⟨h3, h4⟩ := Prod.mk.inj h2
          subst h1; subst h3; subst h4
          rw [hnone] at hpcL; cases hpcL
        exact QueryCache.cacheQuery_of_ne _ _ hne
    have hfreshO : (do
        let z0 ← (queryCachedEntriesList codec (wordSampler codec)
          key.stmt key.salt (blockEntries codec key.node 0)).run oc
        let z1 ← (queryCachedEntriesList codec (wordSampler codec)
          key.stmt key.salt (laterEntries codec key.node 0)).run z0.2
        pure (z0.1, z1.1, z1.2)) =ᵈ
      (fun w : Vector U ((packCodec protocol codec).challengeSize key.node) =>
        (w.toList.take t, w.toList.drop t,
          (packNodeEntries protocol codec key.node).foldl (fun c e =>
            if hle : e.off - 0 + codec.challengeSize e.node ≤
                (packCodec protocol codec).challengeSize key.node - 0 then
              let sl := (w.extract (e.off - 0)
                (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
              c.cacheQuery (key.stmt, key.salt, e.node) (codec.decode e.node sl, sl)
            else c) oc)) <$>
        ($ᵗ (Vector U ((packCodec protocol codec).challengeSize key.node))) := by
      have happ := queryCachedEntriesList_append codec (wordSampler codec)
        key.stmt key.salt (blockEntries codec key.node 0) (laterEntries codec key.node 0) oc
      rw [blockEntries_zero_append_later codec key.node] at happ
      have hlenQ : ∀ {s e : Nat} (es : List (RunEntry codec))
          (c : (challengeWordSpec StmtIn U δ codec).QueryCache) {u c'},
          RunEntry.Contiguous s es e →
          (u, c') ∈ support ((queryCachedEntriesList codec (wordSampler codec)
            key.stmt key.salt es).run c) →
          u.length = e - s := by
        intro s e es c u c' hc hm
        induction es generalizing s c u c' with
        | nil =>
          change s = e at hc; subst hc
          simp only [queryCachedEntriesList, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hm
          rw [(Prod.mk.inj hm).1]; simp
        | cons x xs ih =>
          obtain ⟨hoff, hrest⟩ := hc
          simp only [queryCachedEntriesList, StateT.run_bind, mem_support_bind_iff] at hm
          obtain ⟨⟨⟨_, ve⟩, c₁⟩, _, hrm⟩ := hm
          simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hrm
          obtain ⟨⟨tl, c₂⟩, htl, heq⟩ := hrm
          rw [(Prod.mk.inj heq).1]
          have := ih c₁ hrest htl
          have := contiguous_start_le_total hrest
          simp only [List.length_append, Vector.length_toList]; omega
      have hsplitMap : (do
          let z0 ← (queryCachedEntriesList codec (wordSampler codec)
            key.stmt key.salt (blockEntries codec key.node 0)).run oc
          let z1 ← (queryCachedEntriesList codec (wordSampler codec)
            key.stmt key.salt (laterEntries codec key.node 0)).run z0.2
          pure (z0.1, z1.1, z1.2)) =ᵈ
        ((fun z => (z.1.take t, z.1.drop t, z.2)) <$>
          (queryCachedEntriesList codec (wordSampler codec) key.stmt key.salt
            (packNodeEntries protocol codec key.node)).run oc) := by
        rw [happ, _root_.map_bind]
        refine EvalDistEq.bind_congr_of_support _ fun z0 hz0 => ?_
        have hlen0 : z0.1.length = t := by
          simpa using hlenQ _ _ ht1 hz0
        simp only [_root_.map_bind, LawfulApplicative.map_pure]
        refine EvalDistEq.bind_right _ fun z1 => ?_
        have ht0 : (z0.1 ++ z1.1).take t = z0.1 := by rw [← hlen0, List.take_left]
        have hd0 : (z0.1 ++ z1.1).drop t = z1.1 := by rw [← hlen0, List.drop_left]
        rw [ht0, hd0]
      have hfresh := queryCachedEntriesList_fresh_evalDistEq codec key.stmt key.salt
        (packNodeEntries protocol codec key.node)
        (packNodeEntries_contiguous protocol codec key.node)
        (packNodeEntries_nodup protocol codec key.node) oc hnoneO
      have hlen0 : (packCodec protocol codec).challengeSize key.node - 0 =
          (packCodec protocol codec).challengeSize key.node := Nat.sub_zero _
      have hbij : Function.Bijective
          (fun w : Vector U ((packCodec protocol codec).challengeSize key.node - 0) =>
            w.cast hlen0) :=
        ⟨fun x y h => by
          apply Vector.ext; intro i hi
          have := congrArg (fun v : Vector U ((packCodec protocol codec).challengeSize key.node) =>
            v[i]'(by omega)) h
          simpa [Vector.getElem_cast] using this,
         fun v => ⟨v.cast hlen0.symm, by simp⟩⟩
      refine hsplitMap.trans ((hfresh.map (fun z => (z.1.take t, z.1.drop t, z.2))).trans ?_)
      have hcast := (SampleableType.map_uniformSample_evalDistEq_of_bijective hbij).map
        (fun w : Vector U ((packCodec protocol codec).challengeSize key.node) =>
          (w.toList.take t, w.toList.drop t,
            (packNodeEntries protocol codec key.node).foldl
              (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache) (e : RunEntry codec) =>
                if hle : e.off - 0 + codec.challengeSize e.node ≤
                    (packCodec protocol codec).challengeSize key.node - 0 then
                  let sl := (w.extract (e.off - 0)
                    (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
                  c.cacheQuery (key.stmt, key.salt, e.node) (codec.decode e.node sl, sl)
                else c) oc))
      have hmapEq : (fun z => (List.take t z.1, List.drop t z.1, z.2)) ∘
          (fun w : Vector U ((packCodec protocol codec).challengeSize key.node - 0) =>
            (w.toList, (packNodeEntries protocol codec key.node).foldl
              (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache) (e : RunEntry codec) =>
                if hle : e.off - 0 + codec.challengeSize e.node ≤
                    (packCodec protocol codec).challengeSize key.node - 0 then
                  let sl := (w.extract (e.off - 0)
                    (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
                  c.cacheQuery (key.stmt, key.salt, e.node) (codec.decode e.node sl, sl)
                else c) oc)) =
          (fun w : Vector U ((packCodec protocol codec).challengeSize key.node) =>
            (w.toList.take t, w.toList.drop t,
              (packNodeEntries protocol codec key.node).foldl
                (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache) (e : RunEntry codec) =>
                  if hle : e.off - 0 + codec.challengeSize e.node ≤
                      (packCodec protocol codec).challengeSize key.node - 0 then
                    let sl := (w.extract (e.off - 0)
                      (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
                    c.cacheQuery (key.stmt, key.salt, e.node) (codec.decode e.node sl, sl)
                  else c) oc)) ∘ (fun w => w.cast hlen0) := by
        funext w
        dsimp only [Function.comp_def]
        have htl : (w.cast hlen0).toList = w.toList := by simp
        rw [htl]
        have hfold : ∀ (es : List (RunEntry codec))
            (acc : (challengeWordSpec StmtIn U δ codec).QueryCache),
            es.foldl
              (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache) (e : RunEntry codec) =>
                if hle : e.off - 0 + codec.challengeSize e.node ≤
                    (packCodec protocol codec).challengeSize key.node - 0 then
                  c.cacheQuery (key.stmt, key.salt, e.node)
                    (codec.decode e.node ((w.extract (e.off - 0)
                      (e.off - 0 + codec.challengeSize e.node)).cast (by
                        simp only [Nat.sub_zero] at hle ⊢; omega)),
                      (w.extract (e.off - 0)
                        (e.off - 0 + codec.challengeSize e.node)).cast (by
                          simp only [Nat.sub_zero] at hle ⊢; omega))
                else c) acc =
            es.foldl
              (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache) (e : RunEntry codec) =>
                if hle : e.off - 0 + codec.challengeSize e.node ≤
                    (packCodec protocol codec).challengeSize key.node - 0 then
                  c.cacheQuery (key.stmt, key.salt, e.node)
                    (codec.decode e.node (((w.cast hlen0).extract (e.off - 0)
                      (e.off - 0 + codec.challengeSize e.node)).cast (by
                        simp only [Nat.sub_zero] at hle ⊢; omega)),
                      ((w.cast hlen0).extract (e.off - 0)
                        (e.off - 0 + codec.challengeSize e.node)).cast (by
                          simp only [Nat.sub_zero] at hle ⊢; omega))
                else c) acc := by
          intro es
          induction es with
          | nil => intro _; rfl
          | cons e es ih =>
            intro acc
            simp only [List.foldl_cons]
            split
            · have hsl : ((w.extract (e.off - 0)
                  (e.off - 0 + codec.challengeSize e.node)).cast (by omega) :
                  Vector U (codec.challengeSize e.node)) =
                (((w.cast hlen0).extract (e.off - 0)
                  (e.off - 0 + codec.challengeSize e.node)).cast (by omega)) := by
                apply Vector.ext; intro i hi
                simp [Vector.getElem_cast, Vector.getElem_extract]
              rw [hsl]; exact ih _
            · exact ih _
        exact congrArg (fun c => (w.toList.take t, w.toList.drop t, c)) (hfold _ _)
      simp only [Functor.map_map] at hcast ⊢
      exact (congrArg
        (· <$> ($ᵗ (Vector U ((packCodec protocol codec).challengeSize key.node - 0))))
        hmapEq) ▸ hcast
    -- Rewrite LHS with `withCaching_run_none` and RHS with `hfreshO`
    simp only [QueryImpl.withCaching_run_none _ hnone, wordSampler, bind_map_left,
      bind_assoc]
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    have hR : (do
        let z0 ← (queryCachedEntriesList codec (wordSampler codec)
          key.stmt key.salt (blockEntries codec key.node 0)).run oc
        let z1 ← (queryCachedEntriesList codec (wordSampler codec)
          key.stmt key.salt (laterEntries codec key.node 0)).run z0.2
        let pc' := ghostCacheUpdate codec pc key.stmt key.salt key.node (z0.1 ++ z1.1)
        match TraceTableOps.inlu st.wrapper.index.p input with
        | some out => do
          let pBase ← samplePending codec pc' st.wrapper.pending
          pure (out, (toPackState ({ wrapper := { st.wrapper with
            table := .forward input out :: st.wrapper.table }, aborted := false } :
            LazyTotalState StmtIn U δ codec) pBase, pc'))
        | none => do
          let (res, oc3) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (((emitLazyBlockZero codec input key.stmt key.salt key.node
              z0.1 st.wrapper.pending).run st.wrapper).run)).run z1.2
          match res with
          | some (ans, wS) =>
            let p' ← samplePending codec pc' wS.pending
            pure (ans, (toPackState ({ wrapper := wS, aborted := false } :
              LazyTotalState StmtIn U δ codec) p', pc'))
          | none => do
            let (ans, _) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (fallback codec (.inr (.inl input)))).run oc3
            let pBase ← samplePending codec pc' st.wrapper.pending
            pure (ans, (toPackState ({ st with aborted := true } :
              LazyTotalState StmtIn U δ codec) pBase, pc'))) =ᵈ
      (do
        let w ← $ᵗ (Vector U ((packCodec protocol codec).challengeSize key.node))
        let pc' := pc.cacheQuery (key.stmt, key.salt, key.node)
          ((packCodec protocol codec).decode key.node w, w)
        let oc2 := (packNodeEntries protocol codec key.node).foldl
          (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache) (e : RunEntry codec) =>
            if hle : e.off - 0 + codec.challengeSize e.node ≤
                (packCodec protocol codec).challengeSize key.node - 0 then
              let sl := (w.extract (e.off - 0)
                (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
              c.cacheQuery (key.stmt, key.salt, e.node) (codec.decode e.node sl, sl)
            else c) oc
        match TraceTableOps.inlu st.wrapper.index.p input with
        | some out => do
          let pBase ← samplePending codec pc' st.wrapper.pending
          pure (out, (toPackState ({ wrapper := { st.wrapper with
            table := .forward input out :: st.wrapper.table }, aborted := false } :
            LazyTotalState StmtIn U δ codec) pBase, pc'))
        | none => do
          let (res, oc3) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (((emitLazyBlockZero codec input key.stmt key.salt key.node
              (w.toList.take t) st.wrapper.pending).run st.wrapper).run)).run oc2
          match res with
          | some (ans, wS) =>
            let p' ← samplePending codec pc' wS.pending
            pure (ans, (toPackState ({ wrapper := wS, aborted := false } :
              LazyTotalState StmtIn U δ codec) p', pc'))
          | none => do
            let (ans, _) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (fallback codec (.inr (.inl input)))).run oc3
            let pBase ← samplePending codec pc' st.wrapper.pending
            pure (ans, (toPackState ({ st with aborted := true } :
              LazyTotalState StmtIn U δ codec) pBase, pc'))) := by
      have hbind := hfreshO.bind_left (fun tup =>
        let pc' := ghostCacheUpdate codec pc key.stmt key.salt key.node (tup.1 ++ tup.2.1)
        match TraceTableOps.inlu st.wrapper.index.p input with
        | some out => do
          let pBase ← samplePending codec pc' st.wrapper.pending
          pure (out, (toPackState ({ wrapper := { st.wrapper with
            table := .forward input out :: st.wrapper.table }, aborted := false } :
            LazyTotalState StmtIn U δ codec) pBase, pc'))
        | none => do
          let (res, oc3) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (((emitLazyBlockZero codec input key.stmt key.salt key.node
              tup.1 st.wrapper.pending).run st.wrapper).run)).run tup.2.2
          match res with
          | some (ans, wS) =>
            let p' ← samplePending codec pc' wS.pending
            pure (ans, (toPackState ({ wrapper := wS, aborted := false } :
              LazyTotalState StmtIn U δ codec) p', pc'))
          | none => do
            let (ans, _) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (fallback codec (.inr (.inl input)))).run oc3
            let pBase ← samplePending codec pc' st.wrapper.pending
            pure (ans, (toPackState ({ st with aborted := true } :
              LazyTotalState StmtIn U δ codec) pBase, pc')))
      simp only [bind_assoc, bind_map_left, List.take_append_drop,
        ghostCacheUpdate_of_none codec pc key.stmt key.salt key.node _ hnone] at hbind
      exact hbind
    refine EvalDistEq.trans ?_ hR.symm
    refine EvalDistEq.bind_right _ fun w => ?_
    have hpcSelf : (pc.cacheQuery (key.stmt, key.salt, key.node)
        ((packCodec protocol codec).decode key.node w, w)) (key.stmt, key.salt, key.node) =
        some ((packCodec protocol codec).decode key.node w, w) :=
      QueryCache.cacheQuery_self _ _ _
    have hbody := pack_block0_body_eq codec st input key _ w (w.toList.take t) (w.toList.drop t)
      (List.take_append_drop t w.toList)
      (fun hlt => by
        rcases hfull_of_t w with hnil | hge
        · rw [hnil] at ht2
          have htEq : t = (packCodec protocol codec).challengeSize key.node := ht2
          simp only [List.length_take, Vector.length_toList]; omega
        · exact hge)
      (by
        rcases hfull_of_t w with hnil | hge
        · exact Or.inl (by
            rw [hnil] at ht2
            have htEq : t = (packCodec protocol codec).challengeSize key.node := ht2
            exact List.drop_of_length_le (by simp; omega))
        · exact Or.inr hge)
      ((packNodeEntries protocol codec key.node).foldl
        (fun (c : (challengeWordSpec StmtIn U δ codec).QueryCache) (e : RunEntry codec) =>
          if hle : e.off + codec.challengeSize e.node ≤
              (packCodec protocol codec).challengeSize key.node then
            c.cacheQuery (key.stmt, key.salt, e.node)
              (codec.decode e.node ((w.extract e.off
                (e.off + codec.challengeSize e.node)).cast (by
                  simp [min_eq_left hle])),
                (w.extract e.off (e.off + codec.challengeSize e.node)).cast (by
                  simp [min_eq_left hle]))
          else c) oc) hpcSelf
    rw [hpendCongr w] at hbody
    refine (EvalDistEq.trans ?_ hbody).trans ?_
    · refine EvalDistEq.bind_right (samplePending codec pc st.wrapper.pending) fun pBase => ?_
      cases TraceTableOps.inlu st.wrapper.index.p input with
      | some out =>
        simp only [LawfulMonad.pure_bind]
        exact EvalDistEq.rfl
      | none =>
        simp only [bind_assoc]
        refine EvalDistEq.bind_right
          (sampleRates (Lookahead.numBlocks (U := U)
            ((packCodec protocol codec).challengeSize key.node)) w.toList) fun blocks => ?_
        cases blocks with
        | nil =>
          simp only [
            LawfulMonad.pure_bind]
          have hfb := run_pack_fallback_eq codec (.inr (.inl input))
            (pc.cacheQuery (key.stmt, key.salt, key.node)
              ((packCodec protocol codec).decode key.node w, w))
          change (do
            let __x ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
                (wordSampler (packCodec protocol codec)))
              (D2SQuery.fallback (packCodec protocol codec) (.inr (.inl input)))).run
              (pc.cacheQuery (key.stmt, key.salt, key.node)
                ((packCodec protocol codec).decode key.node w, w))
            pure (__x.1,
              ({ wrapper := { table := st.wrapper.table, pending := pBase },
                 aborted := true } : TotalState StmtIn U), __x.2)) =ᵈ _
          rw [hfb]; simp only [bind_map_left]
          exact EvalDistEq.rfl
        | cons rate rest =>
          simp only [
            LawfulMonad.pure_bind, bind_assoc]
          exact EvalDistEq.rfl
    · rw [← hpendCongr w]
      cases hin : TraceTableOps.inlu st.wrapper.index.p input with
      | some out => simp only; exact EvalDistEq.rfl
      | none =>
        simp only
        refine EvalDistEq.bind_right _ fun x => ?_
        cases hx : x.1 with
        | some p => rcases p with ⟨_, _⟩; simp only; exact EvalDistEq.rfl
        | none =>
          simp only [run_fallback_eq codec, bind_map_left]
          exact EvalDistEq.rfl
  · -- Hit case: `w` is cached in `pc` and all slices are in `oc`
    obtain ⟨u0, u1, hu0, hu1, happ, hgeR⟩ :=
      readCached_zero_of_cached codec hrel.1 key.stmt key.salt key.node hpcW
    simp only [QueryImpl.withCaching_run_some _ hpcW, LawfulMonad.pure_bind,
      queryCachedEntriesList_of_cached codec _ _ _ _ _ hu0,
      queryCachedEntriesList_of_cached codec _ _ _ _ _ hu1,
      ghostCacheUpdate_of_some codec pc _ _ _ _ hpcW]
    have hfullHit : u1 = [] ∨ SpongeSize.R U ≤ u0.length := by
      cases hlat : laterEntries codec key.node 0 with
      | nil =>
        rw [hlat] at hu1
        simp only [readCachedEntriesList, Option.some.injEq] at hu1
        exact Or.inl hu1.symm
      | cons eLat esLat =>
        right
        have hcont' : RunEntry.Contiguous 0
            (blockEntries codec key.node 0 ++ laterEntries codec key.node 0)
            ((packCodec protocol codec).challengeSize key.node) :=
          blockEntries_zero_append_later codec key.node ▸
            packNodeEntries_contiguous protocol codec key.node
        have hge := readCachedEntriesList_prefix_ge_of_later codec oc key.stmt key.salt
          (cut := SpongeSize.R U) hcont' (fun e he => by
            simpa only [Nat.zero_add, Nat.one_mul] using
              of_decide_eq_true (List.mem_filter.mp he).2) hu0
        rcases hge with hnil | hlenGe
        · rw [hlat] at hnil; cases hnil
        · simpa only [Nat.sub_zero] using hlenGe
    have hbody := pack_block0_body_eq codec st input key pc w u0 u1 happ hgeR hfullHit oc hpcW
    refine (EvalDistEq.trans ?_ hbody).trans ?_
    · refine EvalDistEq.bind_congr_of_support _ fun pBase _ => ?_
      cases hin : TraceTableOps.inlu st.wrapper.index.p input with
      | some out =>
        simp only [LawfulMonad.pure_bind]
        exact EvalDistEq.rfl
      | none =>
        simp only [bind_assoc]
        refine EvalDistEq.bind_congr_of_support _ fun blocks _ => ?_
        cases blocks <;>
          simp only [
            LawfulMonad.pure_bind, run_pack_fallback_eq codec, bind_map_left, bind_assoc] <;>
          exact EvalDistEq.rfl
    · cases TraceTableOps.inlu st.wrapper.index.p input with
      | some _ => exact EvalDistEq.rfl
      | none =>
        refine EvalDistEq.bind_right _ fun x => ?_
        cases hx : x.1 with
        | some p => rcases p with ⟨_, _⟩; simp only [hx]; exact EvalDistEq.rfl
        | none =>
          simp only [hx, run_fallback_eq codec, bind_map_left]
          exact EvalDistEq.rfl

/-- Single-step coupling of `cachedPackImpl` with `cachedEagerLazyGhostImpl` under `GhostRel`
and `samplePending`. -/
theorem pack_step_evalDistEq_eagerLazyGhost (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hrel : GhostRel codec st pc oc) :
    (do
      let p ← samplePending codec pc st.wrapper.pending
      (cachedPackImpl codec q).run (toPackState st p, pc)) =ᵈ
    (do
      let r ← (cachedEagerLazyGhostImpl codec q).run (st, pc, oc)
      let p' ← samplePending codec r.2.2.1 r.2.1.wrapper.pending
      pure (r.1, (toPackState r.2.1 p', r.2.2.1))) := by
  have hres : ∀ {q' : (duplexSpongeOracle StmtIn U).Domain}
      (r : Option ((duplexSpongeOracle StmtIn U).Range q' × D2SQuery.State StmtIn U) ×
        (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
      (p : List (RateOnlyCacheEntry (U := U))),
      (simulateQ (rawCachedWordSource (packCodec protocol codec)
          (wordSampler (packCodec protocol codec)))
        (match r.1 with
         | some (ans, w) => pure (ans, (⟨w, false⟩ : TotalState StmtIn U))
         | none => do
           let ans ← D2SQuery.fallback (packCodec protocol codec) q'
           pure (ans, (⟨⟨st.wrapper.table, p⟩, true⟩ : TotalState StmtIn U)))).run r.2 =
      (match r.1 with
       | some (ans, w) => pure ((ans, (⟨w, false⟩ : TotalState StmtIn U)), r.2)
       | none => do
         let (ans, pc') ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
             (wordSampler (packCodec protocol codec)))
           (D2SQuery.fallback (packCodec protocol codec) q')).run r.2
         pure ((ans, (⟨⟨st.wrapper.table, p⟩, true⟩ : TotalState StmtIn U)), pc')) := by
    intro q' r p; cases r.1 with
    | none => simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
    | some pair => rcases pair with ⟨ans, w⟩; simp only [simulateQ_pure, StateT.run_pure]
  have hpush : ∀ {q' : (duplexSpongeOracle StmtIn U).Domain}
      (m : ProbComp (Option ((duplexSpongeOracle StmtIn U).Range q' ×
          LazyState StmtIn U δ codec) × (challengeWordSpec StmtIn U δ codec).QueryCache)),
      (do
        let x ← m
        let r ← match x.1 with
          | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false } :
              LazyTotalState StmtIn U δ codec), pc, x.2)
          | none => do
            let y ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (fallback codec q')).run x.2
            pure (y.1, ({ wrapper := st.wrapper, aborted := true } :
              LazyTotalState StmtIn U δ codec), pc, y.2)
        let p' ← samplePending codec r.2.2.1 r.2.1.wrapper.pending
        pure (r.1,
          (({ wrapper := { table := r.2.1.wrapper.table, pending := p' },
              aborted := r.2.1.aborted } : TotalState StmtIn U), r.2.2.1))) =
      (do
        let x ← m
        match x.1 with
        | some (ans, w) =>
          let p' ← samplePending codec pc w.pending
          pure (ans, (toPackState { wrapper := w, aborted := false } p', pc))
        | none =>
          let y ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (fallback codec q')).run x.2
          let p' ← samplePending codec pc st.wrapper.pending
          pure (y.1, (toPackState { wrapper := st.wrapper, aborted := true } p', pc))) := by
    intro q' m; refine bind_congr fun x => ?_
    cases x.1 with
    | none => simp only [LawfulMonad.pure_bind, toPackState]
    | some pair => rcases pair with ⟨_, _⟩; simp only [LawfulMonad.pure_bind, toPackState]
  cases ha : st.aborted
  · rcases q with stmt | input | output
    · simp only [cachedPackImpl, cachedEagerLazyGhostImpl, D2SQuery.totalImpl,
        D2SQuery.impl, D2SQuery.hash, hash, QueryImpl.mk_apply, StateT.run_mk, ha,
        Bool.false_eq_true, ite_false, toPackState, StateT.run_bind, StateT.run_get,
        LawfulMonad.pure_bind]
      cases hin : TraceTableOps.inlu st.wrapper.index.h stmt with
      | some cap =>
        simp only [D2SQuery.State.index, LazyState.index] at hin ⊢
        rw [hin]
        simp only [
          simulateQ_bind,
          bind_assoc]
        exact EvalDistEq.rfl
      | none =>
        simp only [D2SQuery.State.index, LazyState.index] at hin ⊢
        rw [hin]
        have hps' : ∀ p, (simulateQ (rawCachedWordSource (packCodec protocol codec)
            (wordSampler (packCodec protocol codec)))
          (((D2SQuery.sample (δ := δ) (packCodec protocol codec) (SpongeSize.C U)).run
            ⟨st.wrapper.table, p⟩).run)).run pc =
          (fun v => (some (v, ⟨st.wrapper.table, p⟩), pc)) <$> ($ᵗ (Vector U (SpongeSize.C U))) :=
          fun p => run_pack_sample codec (SpongeSize.C U) ⟨st.wrapper.table, p⟩ pc
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, OptionT.run_bind,
          OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind, Option.elim_some,
          simulateQ_bind, simulateQ_pure, hps', run_ogRoute_sample, bind_map_left, bind_assoc]
        exact EvalDistEq.bind_bind_swap (samplePending codec pc st.wrapper.pending)
          ($ᵗ (Vector U (SpongeSize.C U))) _
    · have hord : ∀ (p : List (RateOnlyCacheEntry (U := U))),
          (simulateQ (rawCachedWordSource (packCodec protocol codec)
              (wordSampler (packCodec protocol codec)))
            (((D2SQuery.ordinaryForward (packCodec protocol codec) input).run
              ⟨st.wrapper.table, p⟩).run)).run pc =
          (match TraceTableOps.inlu st.wrapper.index.p input with
           | some out =>
             pure (some (out, ⟨.forward input out :: st.wrapper.table, p⟩), pc)
           | none =>
             (fun out => (some (out, ⟨.forward input out :: st.wrapper.table, p⟩), pc)) <$>
               ($ᵗ (Vector U (SpongeSize.N U)))) := fun p => by
        unfold D2SQuery.ordinaryForward
        simp only [StateT.run_bind, StateT.run_get,
          LawfulMonad.pure_bind]
        cases hin : TraceTableOps.inlu st.wrapper.index.p input with
        | some out =>
          simp only [D2SQuery.State.index, LazyState.index] at hin ⊢
          rw [hin]
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
            OptionT.run_pure, LawfulMonad.pure_bind,
            simulateQ_pure]
        | none =>
          simp only [D2SQuery.State.index, LazyState.index] at hin ⊢
          rw [hin]
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, OptionT.run_bind,
            OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind, Option.elim_some,
            simulateQ_bind, simulateQ_pure, run_pack_sample, map_eq_pure_bind,
            bind_assoc]
      have hordOg : (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (((ordinaryForward codec input).run st.wrapper).run)).run oc =
          (match TraceTableOps.inlu st.wrapper.index.p input with
           | some out =>
             pure (some (out, { st.wrapper with table := .forward input out :: st.wrapper.table }),
               oc)
           | none =>
             (fun out =>
               (some (out, { st.wrapper with table := .forward input out :: st.wrapper.table }),
                 oc)) <$> ($ᵗ (Vector U (SpongeSize.N U)))) := by
        unfold ordinaryForward
        simp only [StateT.run_bind, StateT.run_get,
          LawfulMonad.pure_bind]
        cases hin : TraceTableOps.inlu st.wrapper.index.p input with
        | some out =>
          simp only [LazyState.index] at hin ⊢
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
            OptionT.run_pure, LawfulMonad.pure_bind,
            simulateQ_pure]
        | none =>
          simp only [LazyState.index] at hin ⊢
          simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, OptionT.run_bind,
            OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind, Option.elim_some,
            simulateQ_bind, simulateQ_pure, run_ogRoute_sample, map_eq_pure_bind,
            bind_assoc]
      have hordStep : (do
          let p ← samplePending codec pc st.wrapper.pending
          let r ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
              (wordSampler (packCodec protocol codec)))
            (((D2SQuery.ordinaryForward (packCodec protocol codec) input).run
              ⟨st.wrapper.table, p⟩).run)).run pc
          let y ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
              (wordSampler (packCodec protocol codec)))
            (match r.1 with
             | some (ans, w) => pure (ans, (⟨w, false⟩ : TotalState StmtIn U))
             | none => do
               let ans ← D2SQuery.fallback (packCodec protocol codec) (.inr (.inl input))
               pure (ans, (⟨⟨st.wrapper.table, p⟩, true⟩ : TotalState StmtIn U)))).run r.2
          pure (y.1.1, (y.1.2, y.2))) =ᵈ
        (do
          let (res, oc') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (((ordinaryForward codec input).run st.wrapper).run)).run oc
          match res with
          | some (ans, w) =>
            let p' ← samplePending codec pc w.pending
            pure (ans, (toPackState { wrapper := w, aborted := false } p', pc))
          | none => do
            let (ans, _) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (fallback codec (.inr (.inl input)))).run oc'
            let p' ← samplePending codec pc st.wrapper.pending
            pure (ans, (toPackState { st with aborted := true } p', pc))) := by
        simp only [hord, hordOg]
        cases hin : TraceTableOps.inlu st.wrapper.index.p input with
        | some out =>
          simp only [LawfulMonad.pure_bind, simulateQ_pure, StateT.run_pure, toPackState]
          exact EvalDistEq.rfl
        | none =>
          simp only [bind_map_left, LawfulMonad.pure_bind, simulateQ_pure,
            StateT.run_pure, toPackState]
          exact EvalDistEq.bind_bind_swap (samplePending codec pc st.wrapper.pending)
            ($ᵗ (Vector U (SpongeSize.N U))) _
      simp only [cachedPackImpl, cachedEagerLazyGhostImpl, D2SQuery.totalImpl,
        D2SQuery.impl, D2SQuery.forward, QueryImpl.mk_apply, StateT.run_mk, ha,
        Bool.false_eq_true, ite_false, toPackState, StateT.run_bind, StateT.run_get,
        LawfulMonad.pure_bind, simulateQ_bind, bind_assoc]
      cases hp : popLazyTailByInput st.wrapper.pending input with
      | some pair =>
        rcases pair with ⟨tail, rest⟩
        simp only
        let runCT : RateOnlyTail (U := U) → List (RateOnlyCacheEntry (U := U)) →
            ProbComp (CanonicalSpongeState U ×
              (TotalState StmtIn U ×
                (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)) :=
          fun pt pr => do
            let r ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
                (wordSampler (packCodec protocol codec)))
              (((D2SQuery.consumeTail (packCodec protocol codec) input pt pr).run
                ⟨st.wrapper.table, pr⟩).run)).run pc
            match r.1 with
            | some (ans, w) => pure (ans, ((⟨w, false⟩ : TotalState StmtIn U), r.2))
            | none => do
              let fb ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
                  (wordSampler (packCodec protocol codec)))
                (D2SQuery.fallback (packCodec protocol codec) (.inr (.inl input)))).run r.2
              pure (fb.1, ((⟨⟨st.wrapper.table, pr⟩, true⟩ : TotalState StmtIn U), fb.2))
        have hpop := (samplePending_pop codec pc st.wrapper.pending input).bind_left
          (fun
            | some (pt, pr) => runCT pt pr
            | none => pure (input, ((⟨⟨st.wrapper.table, []⟩, false⟩ : TotalState StmtIn U), pc)))
        rw [hp] at hpop
        simp only [bind_assoc, LawfulMonad.pure_bind] at hpop
        have hct : ∀ (p₁ p₂ : List (RateOnlyCacheEntry (U := U)))
            (pt : RateOnlyTail (U := U)) (pr : List (RateOnlyCacheEntry (U := U))),
            ((D2SQuery.consumeTail (δ := δ) (packCodec protocol codec) input pt pr).run
              ⟨st.wrapper.table, p₁⟩).run =
            ((D2SQuery.consumeTail (δ := δ) (packCodec protocol codec) input pt pr).run
              ⟨st.wrapper.table, p₂⟩).run := fun _ _ _ _ => by
          unfold D2SQuery.consumeTail D2SQuery.sample
          simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            StateT.run_lift, OptionT.run_bind, OptionT.run_pure,
            OptionT.run_mk, Option.elimM, bind_assoc, LawfulMonad.pure_bind, Option.elim_some,
            liftM, monadLift, MonadLift.monadLift, OptionT.lift]
        refine (EvalDistEq.bind_congr_of_support _ fun p hpMem => ?_).trans
          (hpop.trans ?_)
        · have hs := support_eq_of_evalDistEq (samplePending_pop codec pc st.wrapper.pending input)
          rw [hp] at hs
          have hm : popRateOnlyTailByInput p input ∈
              support (do let ph ← sampleOnePending codec pc tail
                          let pr ← samplePending codec pc rest
                          pure (some (ph.tail, pr))) := by
            rw [← hs]; exact (mem_support_bind_iff _ _ _).mpr ⟨p, hpMem, by simp⟩
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hm
          obtain ⟨ph, _, pr, _, hEq⟩ := hm
          rw [hEq, hct p pr ph.tail pr]
          have hct_run : ∀ (pt : RateOnlyTail (U := U)) (pr' : List (RateOnlyCacheEntry (U := U))),
              (simulateQ (rawCachedWordSource (packCodec protocol codec)
                  (wordSampler (packCodec protocol codec)))
                (((D2SQuery.consumeTail (packCodec protocol codec) input pt pr').run
                  ⟨st.wrapper.table, pr'⟩).run)).run pc =
              (fun cap =>
                let (out, pend) := materializePoppedRateOnlyTail input pt pr' cap
                (some (out, ⟨.forward input out :: st.wrapper.table, pend⟩), pc)) <$>
                ($ᵗ (Vector U (SpongeSize.C U))) := fun pt pr' => by
            unfold D2SQuery.consumeTail
            simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
              OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind,
              Option.elim_some, simulateQ_bind, simulateQ_pure, run_pack_sample,
              map_eq_pure_bind, bind_assoc]
          simp only [runCT, hct_run, bind_map_left, simulateQ_pure, StateT.run_pure,
            LawfulMonad.pure_bind]
          exact EvalDistEq.rfl
        · refine (run_cachedPack_pop_some codec hrel input tail rest hp).trans ?_
          simp only [bind_assoc]
          refine EvalDistEq.bind_right _ fun x => ?_
          cases x.1 with
          | none => simp only [bind_assoc, LawfulMonad.pure_bind, toPackState]; exact EvalDistEq.rfl
          | some pair =>
            rcases pair with ⟨_, _⟩
            simp only [LawfulMonad.pure_bind, toPackState]; exact EvalDistEq.rfl
      | none =>
        have hpn_all : ∀ p ∈ support (samplePending codec pc st.wrapper.pending),
            popRateOnlyTailByInput p input = none := fun p hpMem => by
          have hs := support_eq_of_evalDistEq (samplePending_pop codec pc st.wrapper.pending input)
          rw [hp] at hs
          have hm : popRateOnlyTailByInput p input ∈ support (pure none : ProbComp _) := by
            rw [← hs]; exact (mem_support_bind_iff _ _ _).mpr ⟨p, hpMem, by simp⟩
          simpa only [support_pure, Set.mem_singleton_iff] using hm
        cases hb : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
            st.wrapper.table input with
        | err =>
          refine (EvalDistEq.bind_congr_of_support _ fun p hpMem => ?_).trans
            (by
              simp only [run_fallback_eq codec, bind_map_left, bind_assoc, LawfulMonad.pure_bind]
              exact EvalDistEq.bind_bind_swap (samplePending codec pc st.wrapper.pending)
                ($ᵗ (Vector U (SpongeSize.N U))) _)
          simp only [hpn_all p hpMem, D2SQuery.abort,
            StateT.run_mk, OptionT.run_mk, simulateQ_bind, simulateQ_pure, StateT.run_bind,
            StateT.run_pure, LawfulMonad.pure_bind, run_pack_fallback_eq codec, bind_map_left,
            bind_assoc]
          exact EvalDistEq.rfl
        | noResult =>
          refine (EvalDistEq.bind_congr_of_support _ fun p hpMem => ?_).trans
            (hordStep.trans ?_)
          · simp only [hpn_all p hpMem]
            refine EvalDistEq.bind_right _ fun x => ?_
            cases x.1 with
            | none => exact EvalDistEq.rfl
            | some pair => rcases pair with ⟨_, _⟩; exact EvalDistEq.rfl
          · simp only [bind_assoc]
            refine EvalDistEq.bind_right _ fun x => ?_
            cases x.1 with
            | none =>
              simp only [bind_assoc, LawfulMonad.pure_bind, toPackState]
              exact EvalDistEq.rfl
            | some pair =>
              rcases pair with ⟨_, _⟩
              simp only [LawfulMonad.pure_bind, toPackState]; exact EvalDistEq.rfl
        | some key =>
          by_cases hk0 : key.block = 0
          · simp only [hk0, ite_true]
            refine (EvalDistEq.bind_congr_of_support _ fun p hpMem => ?_).trans
              ((pack_step_forward_zero codec hrel input key).trans ?_)
            · simp only [hpn_all p hpMem]
              refine EvalDistEq.bind_right
                ((simulateQ (rawCachedWordSource (packCodec protocol codec)
                    (wordSampler (packCodec protocol codec)))
                  (((D2SQuery.programForward (packCodec protocol codec) input key).run
                    ⟨st.wrapper.table, p⟩).run)).run pc) fun ⟨res, pc'⟩ => ?_
              cases res with
              | none =>
                simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
                  bind_assoc, LawfulMonad.pure_bind]
                exact EvalDistEq.rfl
              | some pair =>
                rcases pair with ⟨_, _⟩
                simp only; exact EvalDistEq.rfl
            · simp only [bind_assoc]
              refine EvalDistEq.bind_right _ fun z0 => EvalDistEq.bind_right _ fun z1 => ?_
              cases hin : TraceTableOps.inlu st.wrapper.index.p input with
              | some _ =>
                simp only [LawfulMonad.pure_bind, toPackState]
                exact EvalDistEq.rfl
              | none =>
                simp only [bind_assoc]
                refine EvalDistEq.bind_right _ fun x => ?_
                cases x.1 with
                | none =>
                  simp only [bind_assoc, LawfulMonad.pure_bind, toPackState]
                  exact EvalDistEq.rfl
                | some pair =>
                  rcases pair with ⟨_, _⟩
                  simp only [LawfulMonad.pure_bind, toPackState]
                  exact EvalDistEq.rfl
          · simp only [hk0, ite_false]
            refine (EvalDistEq.bind_congr_of_support _ fun p hpMem => ?_).trans
              (hordStep.trans ?_)
            · simp only [hpn_all p hpMem]
              refine EvalDistEq.bind_right _ fun x => ?_
              cases hx : x.1 with
              | none => simp only; exact EvalDistEq.rfl
              | some pair =>
                rcases pair with ⟨_, _⟩
                simp only
                exact EvalDistEq.rfl
            · simp only [bind_assoc]
              refine EvalDistEq.bind_right _ fun x => ?_
              cases x.1 with
              | none =>
              simp only [bind_assoc, LawfulMonad.pure_bind, toPackState]
              exact EvalDistEq.rfl
              | some pair =>
                rcases pair with ⟨_, _⟩
                simp only [LawfulMonad.pure_bind, toPackState]; exact EvalDistEq.rfl
    · simp only [cachedPackImpl, cachedEagerLazyGhostImpl, D2SQuery.totalImpl,
        D2SQuery.impl, D2SQuery.inverse, inverse, QueryImpl.mk_apply, StateT.run_mk, ha,
        Bool.false_eq_true, ite_false, toPackState, StateT.run_bind, StateT.run_get,
        LawfulMonad.pure_bind]
      cases hin : TraceTableOps.outlu st.wrapper.index.p output with
      | some inp =>
        simp only [D2SQuery.State.index, LazyState.index] at hin ⊢
        rw [hin]
        simp only [
          simulateQ_bind,
          bind_assoc]
        exact EvalDistEq.rfl
      | none =>
        simp only [D2SQuery.State.index, LazyState.index] at hin ⊢
        rw [hin]
        have hps' : ∀ p, (simulateQ (rawCachedWordSource (packCodec protocol codec)
            (wordSampler (packCodec protocol codec)))
          (((D2SQuery.sample (δ := δ) (packCodec protocol codec) (SpongeSize.N U)).run
            ⟨st.wrapper.table, p⟩).run)).run pc =
          (fun v => (some (v, ⟨st.wrapper.table, p⟩), pc)) <$> ($ᵗ (Vector U (SpongeSize.N U))) :=
          fun p => run_pack_sample codec (SpongeSize.N U) ⟨st.wrapper.table, p⟩ pc
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, OptionT.run_bind,
          OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind, Option.elim_some,
          simulateQ_bind, simulateQ_pure, hps', run_ogRoute_sample, bind_map_left, bind_assoc]
        exact EvalDistEq.bind_bind_swap (samplePending codec pc st.wrapper.pending)
          ($ᵗ (Vector U (SpongeSize.N U))) _
  · rcases q with stmt | input | output <;>
      (simp only [cachedPackImpl, cachedEagerLazyGhostImpl, D2SQuery.totalImpl,
          QueryImpl.mk_apply, StateT.run_mk, ha, ite_true, toPackState, simulateQ_bind,
          simulateQ_pure, StateT.run_bind, StateT.run_pure,
          run_pack_fallback_eq codec, run_fallback_eq codec,
          bind_map_left, bind_assoc, LawfulMonad.pure_bind];
        exact EvalDistEq.bind_bind_swap _ _ _)

/-- Program-level coupling between `cachedPackImpl` and `cachedEagerLazyGhostImpl`. -/
theorem simulateQ_pack_evalDistEq_eagerLazyGhost {α : Type}
    (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hrel : GhostRel codec st pc oc) :
    (do
      let p ← samplePending codec pc st.wrapper.pending
      (simulateQ (gameImpl world.impl (cachedPackImpl codec)) program).run
        (a, (toPackState st p, pc))) =ᵈ
    (do
      let r ← (simulateQ (gameImpl world.impl (cachedEagerLazyGhostImpl codec)) program).run
        (a, (st, pc, oc))
      let p' ← samplePending codec r.2.2.2.1 r.2.2.1.wrapper.pending
      pure (r.1, (r.2.1, (toPackState r.2.2.1 p', r.2.2.2.1)))) := by
  induction program using OracleComp.inductionOn generalizing a st pc oc with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
    exact EvalDistEq.rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rcases t with n | q | q
    · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_lift, bind_assoc,
        LawfulMonad.pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind_right _ fun v => ih v a st pc oc hrel
    · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, bind_assoc,
        LawfulMonad.pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind_right _ fun z => ih z.1 z.2 st pc oc hrel
    · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, bind_assoc,
        LawfulMonad.pure_bind]
      have hstep := (pack_step_evalDistEq_eagerLazyGhost codec q st pc oc hrel).bind_left
        (fun r => (simulateQ (gameImpl world.impl (cachedPackImpl codec)) (next r.1)).run
          (a, r.2))
      simp only [bind_assoc, LawfulMonad.pure_bind] at hstep
      refine hstep.trans ?_
      refine EvalDistEq.bind_congr_of_support _ fun r hr => ?_
      have hrel' := cachedEagerLazyGhostImpl_preserves_ghostRel codec q st pc oc hrel hr
      exact ih r.1 a r.2.1 r.2.2.1 r.2.2.2 hrel'


end MainCoupling

end Interactive.DuplexSponge.LazyRun
