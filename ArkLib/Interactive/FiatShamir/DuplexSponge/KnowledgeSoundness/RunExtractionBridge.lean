/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunExtractionClean

/-!
# Bridging `gameLazyLogImpl` with logged `LazyRun.transformTotal`

Shows that running `cachedWordSourceImpl` on `(LazyRun.transformTotal codec program).withQueryLog`
agrees in distribution with `gameLazyLogImpl` on `program`, identifying the emitted prover log
`pOcLog` with `decodedWordLog codec lazyWordLog`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.RunExtraction

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage D2SQuery TraceTransform LazyRun
open RunTraceReplay

section Bridge

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

/-- Decode the word-query entries of a raw lazy-wrapper source log. -/
def sourceLogDecode (codec : Codec protocol U)
    (log : QueryLog (challengeWordSpec StmtIn U δ codec + unifSpec)) :
    QueryLog (ambient + targetSpec StmtIn U δ protocol) :=
  log.filterMap fun
  | ⟨.inl key, ans⟩ => some ⟨.inr key, ans.1⟩
  | ⟨.inr _, _⟩ => none

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)] in
private theorem sourceLogDecode_append (codec : Codec protocol U)
    (l₁ l₂ : QueryLog (challengeWordSpec StmtIn U δ codec + unifSpec)) :
    sourceLogDecode (ambient := ambient) codec (l₁ ++ l₂) =
      sourceLogDecode codec l₁ ++ sourceLogDecode codec l₂ :=
  List.filterMap_append

omit [SpongeSize U] [SpongeUnit U] in
private theorem run_raw_liftCoins_log {α : Type} (codec : Codec protocol U)
    (p : ProbComp α) (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (liftComp p (challengeWordSpec StmtIn U δ codec + unifSpec)).withQueryLog).run oc =
    (fun x => ((x, ([] : QueryLog (ambient + targetSpec StmtIn U δ protocol))), oc)) <$> p := by
  induction p using OracleComp.inductionOn generalizing oc with
  | pure x => simp [sourceLogDecode]
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_query, withQueryLog_bind]
    have hql : withQueryLog ((OracleSpec.query n).cont <$>
        liftM (OracleSpec.query (OracleSpec.query n).input) :
        OracleComp (challengeWordSpec StmtIn U δ codec + unifSpec) _) =
      (fun a => (a, [(⟨.inr n, a⟩ :
          Sigma (challengeWordSpec StmtIn U δ codec + unifSpec))])) <$>
        query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n) := by
      simp only [OracleQuery.cont_query, OracleQuery.input_query]
      exact withQueryLog_query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n)
    simp only [hql, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
      bind_map_left, _root_.map_bind, Functor.map_map]
    have hqrun : (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n))).run oc =
        (fun v => (v, oc)) <$> query n := by
      simp [rawCachedWordSource, StateT.run_lift, LawfulMonad.bind_pure_comp]
    rw [hqrun, bind_map_left]
    refine bind_congr fun v => ?_
    simpa [sourceLogDecode, List.filterMap_cons] using ih v oc

private theorem run_raw_queryBlockEntries_log (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) (es : List (RunEntry codec))
    (st : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((queryBlockEntries codec stmt salt es).run st).run).withQueryLog).run oc =
    (fun z => ((some (z.1, st),
      blockEntriesLog (ambient := ambient) codec z.2 stmt salt es), z.2)) <$>
      (queryCachedEntriesList codec (wordSampler codec) stmt salt es).run oc := by
  induction es generalizing oc with
  | nil => simp [queryBlockEntries, queryCachedEntriesList, sourceLogDecode, blockEntriesLog]
  | cons e es ih =>
    have hstep : (((queryBlockEntries codec stmt salt (e :: es)).run st).run) =
        (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
          (.inl (stmt, salt, e.node)) >>= fun (_, word) =>
          (fun r => r.map fun (us, s') => (word.toList ++ us, s')) <$>
            (((queryBlockEntries codec stmt salt es).run st).run)) := by
      simp only [queryBlockEntries, StateT.run_bind, StateT.run_lift, OptionT.run_bind,
        OptionT.run_lift, Option.elimM, bind_assoc, LawfulMonad.pure_bind, Option.elim_some,
        map_eq_pure_bind]
      refine bind_congr fun w => ?_
      rcases w with ⟨_, word⟩
      simp only [StateT.run_bind, OptionT.run_bind, Option.elimM, StateT.run_pure,
        OptionT.run_pure]
      refine bind_congr fun a => ?_
      cases a <;> rfl
    have hqlog : withQueryLog (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
        (.inl (stmt, salt, e.node))) =
      (fun a => (a, [(⟨.inl (stmt, salt, e.node), a⟩ :
          Sigma (challengeWordSpec StmtIn U δ codec + unifSpec))])) <$>
        query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
          (.inl (stmt, salt, e.node)) :=
      withQueryLog_query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
        (.inl (stmt, salt, e.node))
    rw [hstep, withQueryLog_bind, hqlog]
    simp only [simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
      _root_.map_bind, Functor.map_map, bind_map_left]
    rw [queryCachedEntriesList, StateT.run_bind, _root_.map_bind]
    have hqrun : (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
          (.inl (stmt, salt, e.node)))).run oc =
        ((wordSampler codec).withCaching (stmt, salt, e.node)).run oc := by
      simp [rawCachedWordSource]
    rw [hqrun]
    refine bind_congr_of_forall_mem_support _ fun w hw => ?_
    have hwVal : w.2 (stmt, salt, e.node) = some w.1 := by
      have heq := QueryImpl.withCaching_run_eq_cacheQuery (wordSampler codec) hw
      cases hc : oc (stmt, salt, e.node) with
      | none =>
        rw [heq]; change (oc.cacheQuery (stmt, salt, e.node) w.1) (stmt, salt, e.node) = some w.1
        exact QueryCache.cacheQuery_self _ _ _
      | some v =>
        rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hw
        have hw1 : w.1 = v := congrArg Prod.fst hw
        have hw2 : w.2 = oc := congrArg Prod.snd hw
        rw [hw2, hw1, hc]
    rcases w with ⟨⟨fst, wv⟩, wc⟩
    have hih := ih wc
    simp only [withQueryLog_map, simulateQ_map, StateT.run_map,
      LawfulMonad.bind_pure_comp, Functor.map_map, Prod.map, id_eq]
    have hcongr : (fun z =>
        ((Option.map (fun x => (wv.toList ++ x.1, x.2)) z.1.1,
          sourceLogDecode (ambient := ambient) codec
            ([⟨.inl (stmt, salt, e.node), (fst, wv)⟩] ++ z.1.2)), z.2)) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (((queryBlockEntries codec stmt salt es).run st).run).withQueryLog).run wc =
      (fun z => ((some (wv.toList ++ z.1, st),
        [⟨.inr (stmt, salt, e.node), (fst, wv).1⟩] ++
          blockEntriesLog (ambient := ambient) codec z.2 stmt salt es), z.2)) <$>
        (queryCachedEntriesList codec (wordSampler codec) stmt salt es).run wc := by
      have h1 := congrArg (Functor.map (fun p =>
        ((p.1.1.map (fun x => (wv.toList ++ x.1, x.2)),
          [⟨.inr (stmt, salt, e.node), (fst, wv).1⟩] ++ p.1.2), p.2))) hih
      simpa only [Functor.map_map, sourceLogDecode, List.singleton_append,
        List.filterMap_cons, Option.map_some] using h1
    refine hcongr.trans ?_
    simp only [map_eq_pure_bind]
    refine bind_congr_of_forall_mem_support _ fun z hz => ?_
    have hle := (queryCachedEntriesList_mono_dom codec _ _ _ _ hz).1
    have hc2 : z.2 (stmt, salt, e.node) = some (fst, wv) := hle hwVal
    simp only [blockEntriesLog, List.filterMap_cons]
    rw [show z.2.toFn (stmt, salt, e.node) = some (fst, wv) from hc2]
    rfl

private theorem run_raw_sample_log (codec : Codec protocol U) (n : Nat)
    (s : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.sample (δ := δ) codec n).run s).run).withQueryLog).run oc =
    (fun v => ((some (v, s), ([] : QueryLog (ambient + targetSpec StmtIn U δ protocol))), oc)) <$>
      ($ᵗ (Vector U n)) := by
  have hs : (((LazyRun.sample (δ := δ) codec n).run s).run) =
      (fun v => some (v, s)) <$>
        liftComp ($ᵗ (Vector U n)) (challengeWordSpec StmtIn U δ codec + unifSpec) := by
    change (StateT.run (StateT.lift (OptionT.lift (liftComp ($ᵗ (Vector U n)) _)) :
      LazyRun.Run StmtIn U δ codec (Vector U n)) s).run = _
    simp only [StateT.run_lift, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
      Option.elimM, bind_assoc, LawfulMonad.pure_bind, Option.elim_some, map_eq_pure_bind]
  rw [hs, withQueryLog_map, simulateQ_map, StateT.run_map, Functor.map_map]
  simpa only [Functor.map_map] using congrArg
    (Functor.map fun p => ((some (p.1.1, s), p.1.2), p.2))
    (run_raw_liftCoins_log (ambient := ambient) codec ($ᵗ (Vector U n)) oc)

private theorem run_raw_lazyHash_log (codec : Codec protocol U) (stmt : StmtIn)
    (sw : LazyState StmtIn U δ codec) (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.hash codec stmt).run sw).run).withQueryLog).run oc =
    (fun z => ((z.1, ([] : QueryLog (ambient + targetSpec StmtIn U δ protocol))), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.hash codec stmt).run sw).run)).run oc := by
  unfold LazyRun.hash
  simp only [StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind]
  cases h : TraceTableOps.inlu sw.index.h stmt with
  | some cap =>
    simp [sourceLogDecode, StateT.run_set, StateT.run_pure, OptionT.run_pure,
      withQueryLog_pure, simulateQ_pure]
  | none =>
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, OptionT.run_bind,
      OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind]
    have h1 := run_raw_sample_log (ambient := ambient) codec (SpongeSize.C U) sw oc
    have hmap : ∀ {α β : Type} (f : α → β)
        (m : OGSource StmtIn U δ codec α),
        (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (f <$> m).withQueryLog).run oc =
        (fun p => ((f p.1.1, p.1.2), p.2)) <$>
          ((fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
            (simulateQ (rawCachedWordSource codec (wordSampler codec)) m.withQueryLog).run oc) := by
      intro α β f m; simp [withQueryLog_map, simulateQ_map, StateT.run_map, Functor.map_map]
    let mkS (x : Vector U (SpongeSize.C U)) : LazyState StmtIn U δ codec :=
      { table := .hash stmt x :: sw.table, pending := sw.pending }
    have hstep : (do
          let __do_lift ← (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.C U)) sw).run
          __do_lift.elim (pure none) fun x => pure (some (x.1, mkS x.1))) =
        (Option.map fun (x : Vector U (SpongeSize.C U) × LazyState StmtIn U δ codec) =>
          (x.1, mkS x.1)) <$>
          (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.C U)) sw).run := by
      simp only [map_eq_pure_bind]
      refine bind_congr fun x => ?_; rcases x with _ | ⟨cap, s⟩ <;> rfl
    rw [hstep, hmap, h1]
    simp only [run_ogRoute_sample,
      StateT.run_bind, StateT.run_pure,
      simulateQ_bind, simulateQ_pure, mkS, map_eq_pure_bind,
      bind_assoc, LawfulMonad.pure_bind]

private theorem run_raw_lazyOrdForward_log (codec : Codec protocol U)
    (input : CanonicalSpongeState U)
    (sw : LazyState StmtIn U δ codec) (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.ordinaryForward codec input).run sw).run).withQueryLog).run oc =
    (fun z => ((z.1, ([] : QueryLog (ambient + targetSpec StmtIn U δ protocol))), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.ordinaryForward codec input).run sw).run)).run oc := by
  unfold LazyRun.ordinaryForward
  simp only [StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind]
  cases h : TraceTableOps.inlu sw.index.p input with
  | some out =>
    simp [sourceLogDecode, StateT.run_set, StateT.run_pure, OptionT.run_pure,
      withQueryLog_pure, simulateQ_pure]
  | none =>
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, OptionT.run_bind,
      OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind]
    have h1 := run_raw_sample_log (ambient := ambient) codec (SpongeSize.N U) sw oc
    let mkS (x : Vector U (SpongeSize.N U)) : LazyState StmtIn U δ codec :=
      { table := .forward input x :: sw.table, pending := sw.pending }
    have hstep : (do
          let __do_lift ← (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.N U)) sw).run
          __do_lift.elim (pure none) fun x => pure (some (x.1, mkS x.1))) =
        (Option.map fun (x : Vector U (SpongeSize.N U) × LazyState StmtIn U δ codec) =>
          (x.1, mkS x.1)) <$>
          (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.N U)) sw).run := by
      simp only [map_eq_pure_bind]
      refine bind_congr fun x => ?_; rcases x with _ | ⟨out, s⟩ <;> rfl
    rw [hstep, withQueryLog_map, simulateQ_map, StateT.run_map, Functor.map_map]
    have hL := congrArg (Functor.map fun p =>
      ((p.1.1.map fun (x : Vector U (SpongeSize.N U) × LazyState StmtIn U δ codec) =>
          (x.1, mkS x.1), p.1.2), p.2)) h1
    simp only [Functor.map_map] at hL
    rw [hL]
    simp only [Option.map_some, run_ogRoute_sample,
      StateT.run_bind, StateT.run_pure,
      simulateQ_bind, simulateQ_pure, mkS, map_eq_pure_bind,
      bind_assoc, LawfulMonad.pure_bind]

private theorem run_raw_lazyInverse_log (codec : Codec protocol U)
    (output : CanonicalSpongeState U)
    (sw : LazyState StmtIn U δ codec) (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.inverse codec output).run sw).run).withQueryLog).run oc =
    (fun z => ((z.1, ([] : QueryLog (ambient + targetSpec StmtIn U δ protocol))), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.inverse codec output).run sw).run)).run oc := by
  unfold LazyRun.inverse
  simp only [StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind]
  cases h : TraceTableOps.outlu sw.index.p output with
  | some inp =>
    simp [sourceLogDecode, StateT.run_set, StateT.run_pure, OptionT.run_pure,
      withQueryLog_pure, simulateQ_pure]
  | none =>
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, OptionT.run_bind,
      OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind]
    have h1 := run_raw_sample_log (ambient := ambient) codec (SpongeSize.N U) sw oc
    let mkS (x : Vector U (SpongeSize.N U)) : LazyState StmtIn U δ codec :=
      { table := .inverse x output :: sw.table, pending := sw.pending }
    have hstep : (do
          let __do_lift ← (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.N U)) sw).run
          __do_lift.elim (pure none) fun x => pure (some (x.1, mkS x.1))) =
        (Option.map fun (x : Vector U (SpongeSize.N U) × LazyState StmtIn U δ codec) =>
          (x.1, mkS x.1)) <$>
          (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.N U)) sw).run := by
      simp only [map_eq_pure_bind]
      refine bind_congr fun x => ?_; rcases x with _ | ⟨inp, s⟩ <;> rfl
    rw [hstep, withQueryLog_map, simulateQ_map, StateT.run_map, Functor.map_map]
    have hL := congrArg (Functor.map fun p =>
      ((p.1.1.map fun (x : Vector U (SpongeSize.N U) × LazyState StmtIn U δ codec) =>
          (x.1, mkS x.1), p.1.2), p.2)) h1
    simp only [Functor.map_map] at hL
    rw [hL]
    simp only [Option.map_some, run_ogRoute_sample,
      StateT.run_bind, StateT.run_pure,
      simulateQ_bind, simulateQ_pure, mkS, map_eq_pure_bind,
      bind_assoc, LawfulMonad.pure_bind]

private theorem run_raw_emitLazyBlock_log (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (stmt : StmtIn) (salt : Vector U δ)
    (packNode : ChallengeNode plainRoles (packSpec protocol codec))
    (block : Nat) (carry : List U) (pendingBase : List (LazyTailEntry StmtIn U δ codec))
    (sw : LazyState StmtIn U δ codec) (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((emitLazyBlock codec input stmt salt packNode block carry pendingBase).run sw).run
          ).withQueryLog).run oc =
    (do
      let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt
        (blockEntries codec packNode block)).run oc
      let buf := carry ++ z.1
      let head := buf.take (SpongeSize.R U)
      let pad ← $ᵗ (Vector U (SpongeSize.R U - head.length))
      let cap ← $ᵗ (Vector U (SpongeSize.C U))
      have hlen : (head ++ pad.toList).length = SpongeSize.R U := by
        simp only [List.length_append, Vector.length_toList]
        exact Nat.add_sub_of_le (List.length_take_le _ _)
      let out := d2sSynthesisState ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩ cap
      let pend :=
        if (block + 1) * SpongeSize.R U < (packCodec protocol codec).challengeSize packNode then
          let entry : LazyTailEntry StmtIn U δ codec :=
            ⟨out, stmt, salt, packNode, block + 1, buf.drop (SpongeSize.R U)⟩
          if block = 0 then pendingBase ++ [entry] else entry :: pendingBase
        else pendingBase
      pure ((some (out, { table := .forward input out :: sw.table, pending := pend }),
        blockEntriesLog (ambient := ambient) codec z.2 stmt salt
          (blockEntries codec packNode block)), z.2)) := by
  have hqb := run_raw_queryBlockEntries_log (ambient := ambient) codec stmt salt
    (blockEntries codec packNode block) sw oc
  simp only [emitLazyBlock, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind,
    withQueryLog_bind, simulateQ_bind, _root_.map_bind]
  let mkOut (queried : List U)
      (pad : Vector U (SpongeSize.R U - ((carry ++ queried).take (SpongeSize.R U)).length))
      (cap : Vector U (SpongeSize.C U)) :
      CanonicalSpongeState U × LazyState StmtIn U δ codec :=
    let buf := carry ++ queried
    let head := buf.take (SpongeSize.R U)
    have hlen : (head ++ pad.toList).length = SpongeSize.R U := by
      simp only [List.length_append, Vector.length_toList]
      exact Nat.add_sub_of_le (List.length_take_le _ _)
    let out := d2sSynthesisState ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩ cap
    let pend :=
      if (block + 1) * SpongeSize.R U < (packCodec protocol codec).challengeSize packNode then
        let entry : LazyTailEntry StmtIn U δ codec :=
          ⟨out, stmt, salt, packNode, block + 1, buf.drop (SpongeSize.R U)⟩
        if block = 0 then pendingBase ++ [entry] else entry :: pendingBase
      else pendingBase
    (out, { table := .forward input out :: sw.table, pending := pend })
  have hq_eq : (do
      let a ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (StateT.run (queryBlockEntries codec stmt salt (blockEntries codec packNode block))
          sw).run.withQueryLog).run oc
      (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((Prod.map id (a.1.2 ++ ·)) <$>
            (a.1.1.elim (pure none) fun x => do
              let __do_lift ← (StateT.run (LazyRun.sample (δ := δ) codec
                (SpongeSize.R U - (List.take (SpongeSize.R U) (carry ++ x.1)).length)) x.2).run
              __do_lift.elim (pure none) fun x_1 => do
                let __do_lift ← (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.C U))
                  x_1.2).run
                __do_lift.elim (pure none) fun x_2 =>
                  pure (some (mkOut x.1 x_1.1 x_2.1))).withQueryLog)).run a.2) =
    (((fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (StateT.run (queryBlockEntries codec stmt salt (blockEntries codec packNode block))
          sw).run.withQueryLog).run oc) >>= fun z =>
    match z.1.1 with
    | none => pure ((none, z.1.2), z.2)
    | some (queried, _) => do
      let pad ← $ᵗ (Vector U (SpongeSize.R U - ((carry ++ queried).take (SpongeSize.R U)).length))
      let cap ← $ᵗ (Vector U (SpongeSize.C U))
      pure ((some (mkOut queried pad cap), z.1.2), z.2)) := by
    rw [bind_map_left]
    refine bind_congr fun z => ?_
    rcases z.1.1 with _ | ⟨queried, s1⟩
    · simp [withQueryLog_pure, simulateQ_pure]
    · simp only [Option.elim_some, simulateQ_map, StateT.run_map,
        Functor.map_map, withQueryLog_bind, simulateQ_bind, StateT.run_bind, _root_.map_bind,
        sourceLogDecode_append, Prod.map, id_eq]
      have hs1 := run_raw_sample_log (ambient := ambient) codec
        (SpongeSize.R U - (List.take (SpongeSize.R U) (carry ++ queried)).length) s1 z.2
      have h1 : (do
          let a ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (StateT.run (LazyRun.sample (δ := δ) codec
              (SpongeSize.R U - (List.take (SpongeSize.R U) (carry ++ queried)).length))
              s1).run.withQueryLog).run z.2
          (fun a_1 => ((a_1.1.1, sourceLogDecode (ambient := ambient) codec z.1.2 ++
              (sourceLogDecode (ambient := ambient) codec a.1.2 ++
                sourceLogDecode (ambient := ambient) codec a_1.1.2)), a_1.2)) <$>
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (a.1.1.elim (pure none) fun x_1 => do
                let __do_lift ← (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.C U))
                  x_1.2).run
                __do_lift.elim (pure none) fun x_2 =>
                  pure (some (mkOut queried x_1.1 x_2.1))).withQueryLog).run a.2) =
        (do
          let pad ← $ᵗ (Vector U (SpongeSize.R U -
            (List.take (SpongeSize.R U) (carry ++ queried)).length))
          let cap ← $ᵗ (Vector U (SpongeSize.C U))
          pure ((some (mkOut queried pad cap),
            sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) := by
        have hs1' := congrArg (fun m => m >>= fun p =>
          match p.1.1 with
          | none => pure ((none, sourceLogDecode (ambient := ambient) codec z.1.2 ++ p.1.2), p.2)
          | some (pad, s2) =>
            (fun w => ((Option.map (fun x_2 => mkOut queried pad x_2.1) w.1.1,
              sourceLogDecode (ambient := ambient) codec z.1.2 ++ (p.1.2 ++ w.1.2)), w.2)) <$>
              ((fun c => ((c.1.1, sourceLogDecode (ambient := ambient) codec c.1.2), c.2)) <$>
                (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.C U))
                    s2).run.withQueryLog).run p.2)) hs1
        simp only [bind_map_left, Functor.map_map] at hs1'
        refine Eq.trans ?_ (hs1'.trans ?_)
        · refine bind_congr fun a => ?_
          rcases a.1.1 with _ | ⟨pad, s2⟩
          · simp [withQueryLog_pure, simulateQ_pure, sourceLogDecode]
          · have hmap2 : (do
                let __do_lift ← (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.C U))
                  s2).run
                __do_lift.elim (pure none) fun x_2 => pure (some (mkOut queried pad x_2.1))) =
              (Option.map fun x_2 => mkOut queried pad x_2.1) <$>
                (StateT.run (LazyRun.sample (δ := δ) codec (SpongeSize.C U)) s2).run := by
              simp only [map_eq_pure_bind]
              refine bind_congr fun x => ?_; rcases x with _ | ⟨cap, _⟩ <;> rfl
            simp only [Option.elim_some]
            rw [hmap2, withQueryLog_map, simulateQ_map, StateT.run_map, Functor.map_map]
        · simp only [List.nil_append]
          refine bind_congr fun pad => ?_
          have hs2 := congrArg (Functor.map fun p =>
            ((Option.map (fun x_2 => mkOut queried pad x_2.1) p.1.1,
              sourceLogDecode (ambient := ambient) codec z.1.2 ++ p.1.2), p.2))
            (run_raw_sample_log (ambient := ambient) codec (SpongeSize.C U) s1 z.2)
          simpa only [Functor.map_map, Option.map_some, List.append_nil, map_eq_pure_bind,
            bind_assoc, LawfulMonad.pure_bind] using hs2
      exact h1
  rw [hq_eq, hqb, bind_map_left]

private theorem run_raw_lazy_step_log (codec : Codec protocol U)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : LazyTotalState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (pLog : QueryLog (ambient + targetSpec StmtIn U δ protocol)) :
    (fun z => ((z.1.1.1, pLog ++ sourceLogDecode (ambient := ambient) codec z.1.2),
      (z.1.1.2, z.2))) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        ((LazyRun.totalImpl codec q).run st).withQueryLog).run oc =
    (fun r => ((r.1, r.2.2.2), (r.2.1, r.2.2.1))) <$>
      (cachedLazyLogImpl codec q).run (st, oc, pLog) := by
  have hfb : ∀ c,
      (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec q).withQueryLog).run c =
      (fun z => ((z.1, ([] : QueryLog (ambient + targetSpec StmtIn U δ protocol))), z.2)) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec q)).run c := fun c => by
    rw [run_fallback_eq]
    rcases q with _ | _ | _ <;>
      simpa only [LazyRun.fallback, Functor.map_map] using
        run_raw_liftCoins_log (ambient := ambient) codec _ c
  have hwrap : ∀ (prog : LazyRun.Run StmtIn U δ codec ((duplexSpongeOracle StmtIn U).Range q))
      (logFn : (challengeWordSpec StmtIn U δ codec).QueryCache →
        QueryLog (ambient + targetSpec StmtIn U δ protocol)),
      (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((prog.run st.wrapper).run).withQueryLog).run oc =
      (fun z => ((z.1, logFn z.2), z.2)) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((prog.run st.wrapper).run)).run oc →
      (fun z => ((z.1.1.1, pLog ++ sourceLogDecode (ambient := ambient) codec z.1.2),
        (z.1.1.2, z.2))) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (do
            let r ← ((prog.run st.wrapper).run)
            match r with
            | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false } :
                LazyTotalState StmtIn U δ codec))
            | none => do
                let ans ← LazyRun.fallback codec q
                pure (ans, { st with aborted := true })).withQueryLog).run oc =
      (do
        let (res, oc') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((prog.run st.wrapper).run)).run oc
        match res with
        | some (ans, w) =>
          pure ((ans, pLog ++ logFn oc'), ({ wrapper := w, aborted := false }, oc'))
        | none => do
          let (ans, oc'') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec q)).run oc'
          pure ((ans, pLog ++ logFn oc'), ({ st with aborted := true }, oc''))) := by
    intro prog logFn hlog
    rw [withQueryLog_bind, simulateQ_bind, StateT.run_bind, _root_.map_bind]
    have h1 := congrArg (fun m => m >>= fun z =>
      match z.1.1 with
      | some (ans, w) =>
        pure ((ans, pLog ++ z.1.2), ({ wrapper := w, aborted := false }, z.2))
      | none =>
        (fun w => ((w.1.1, pLog ++ z.1.2 ++ sourceLogDecode (ambient := ambient) codec w.1.2),
          ({ st with aborted := true }, w.2))) <$>
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec q).withQueryLog).run z.2) hlog
    have h1' : (do
        let a ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (StateT.run prog st.wrapper).run.withQueryLog).run oc
        match a.1.1 with
        | some (ans, w) => pure ((ans, pLog ++ sourceLogDecode (ambient := ambient) codec a.1.2),
            ({ wrapper := w, aborted := false } : LazyTotalState StmtIn U δ codec), a.2)
        | none =>
          (fun (w : ((duplexSpongeOracle StmtIn U).Range q ×
              QueryLog (challengeWordSpec StmtIn U δ codec + unifSpec)) ×
              (challengeWordSpec StmtIn U δ codec).QueryCache) =>
            ((w.1.1, pLog ++ (sourceLogDecode (ambient := ambient) codec a.1.2 ++
              sourceLogDecode (ambient := ambient) codec w.1.2)),
            ({ wrapper := st.wrapper, aborted := true } : LazyTotalState StmtIn U δ codec),
            w.2)) <$>
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (LazyRun.fallback codec q).withQueryLog).run a.2) =
      (do
        let a ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (StateT.run prog st.wrapper).run).run oc
        match a.1 with
        | some (ans, w) => pure ((ans, pLog ++ logFn a.2),
            ({ wrapper := w, aborted := false } : LazyTotalState StmtIn U δ codec), a.2)
        | none =>
          (fun (w : ((duplexSpongeOracle StmtIn U).Range q ×
              QueryLog (challengeWordSpec StmtIn U δ codec + unifSpec)) ×
              (challengeWordSpec StmtIn U δ codec).QueryCache) =>
            ((w.1.1, pLog ++ (logFn a.2 ++
              sourceLogDecode (ambient := ambient) codec w.1.2)),
            ({ wrapper := st.wrapper, aborted := true } : LazyTotalState StmtIn U δ codec),
            w.2)) <$>
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (LazyRun.fallback codec q).withQueryLog).run a.2) := by
      simpa only [bind_map_left, sourceLogDecode_append, List.append_assoc] using h1
    refine Eq.trans ?_ (h1'.trans ?_)
    · refine bind_congr fun z => ?_
      rcases z with ⟨⟨_ | ⟨ans, w⟩, zlog⟩, zc⟩
      · simp only [withQueryLog_bind, simulateQ_bind, StateT.run_bind, _root_.map_bind,
          withQueryLog_pure, simulateQ_pure, StateT.run_pure,
          sourceLogDecode_append, Functor.map_map,
          Prod.map, id_eq, simulateQ_map, StateT.run_map]
        simp only [sourceLogDecode, List.filterMap_nil,
          List.append_nil, map_eq_pure_bind, LawfulMonad.pure_bind]
      · simp only [withQueryLog_pure,
          simulateQ_pure, StateT.run_pure,
          List.append_nil, Prod.map, id_eq,
          sourceLogDecode, LawfulApplicative.map_pure]
    · refine bind_congr fun z => ?_
      rcases z with ⟨_ | ⟨ans, w⟩, zc⟩
      · have hf := congrArg (Functor.map fun w =>
          ((w.1.1, pLog ++ (logFn zc ++ w.1.2)),
            ({ wrapper := st.wrapper, aborted := true } : LazyTotalState StmtIn U δ codec), w.2))
          (hfb zc)
        simpa only [Functor.map_map, List.append_nil, map_eq_pure_bind,
          bind_assoc, LawfulMonad.pure_bind] using hf
      · simp only
  have hwrap' : ∀ (prog : LazyRun.Run StmtIn U δ codec ((duplexSpongeOracle StmtIn U).Range q))
      (logFn : (challengeWordSpec StmtIn U δ codec).QueryCache →
        QueryLog (ambient + targetSpec StmtIn U δ protocol)),
      (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((prog.run st.wrapper).run).withQueryLog).run oc =
      (fun z => ((z.1, logFn z.2), z.2)) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((prog.run st.wrapper).run)).run oc →
      (fun z => ((z.1.1.1, pLog ++ sourceLogDecode (ambient := ambient) codec z.1.2),
        (z.1.1.2, z.2))) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (do
            let r ← ((prog.run st.wrapper).run)
            match r with
            | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false } :
                LazyTotalState StmtIn U δ codec))
            | none => do
                let ans ← LazyRun.fallback codec q
                pure (ans, { wrapper := st.wrapper, aborted := true })).withQueryLog).run oc =
      (fun r => ((r.1, r.2.2.2), (r.2.1, r.2.2.1))) <$>
      (do
        let z ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((prog.run st.wrapper).run)).run oc
        match z.1 with
        | some (ans, w) =>
          pure (ans, ({ wrapper := w, aborted := false } : LazyTotalState StmtIn U δ codec),
            z.2, pLog ++ logFn z.2)
        | none => do
          let u ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec q)).run z.2
          pure (u.1, ({ wrapper := st.wrapper, aborted := true } :
            LazyTotalState StmtIn U δ codec), u.2, pLog ++ logFn z.2)) := by
    intro prog logFn hlog
    refine (hwrap prog logFn hlog).trans ?_
    simp only [_root_.map_bind]
    refine bind_congr fun a => ?_
    rcases a with ⟨_ | ⟨ans, w⟩, c'⟩ <;>
      simp only [LawfulApplicative.map_pure, _root_.map_bind]
  have hwrap_const :
      ∀ (prog : LazyRun.Run StmtIn U δ codec ((duplexSpongeOracle StmtIn U).Range q)),
      (fun z => ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2)) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((prog.run st.wrapper).run).withQueryLog).run oc =
      (fun z => ((z.1, ([] : QueryLog (ambient + targetSpec StmtIn U δ protocol))), z.2)) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((prog.run st.wrapper).run)).run oc →
      (fun z => ((z.1.1.1, pLog ++ sourceLogDecode (ambient := ambient) codec z.1.2),
        (z.1.1.2, z.2))) <$>
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (do
            let r ← ((prog.run st.wrapper).run)
            match r with
            | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false } :
                LazyTotalState StmtIn U δ codec))
            | none => do
                let ans ← LazyRun.fallback codec q
                pure (ans, { wrapper := st.wrapper, aborted := true })).withQueryLog).run oc =
      (fun r => ((r.1, r.2.2.2), (r.2.1, r.2.2.1))) <$>
      (do
        let z ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((prog.run st.wrapper).run)).run oc
        match z.1 with
        | some (ans, w) =>
          pure (ans, ({ wrapper := w, aborted := false } : LazyTotalState StmtIn U δ codec),
            z.2, pLog)
        | none => do
          let u ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec q)).run z.2
          pure (u.1, ({ wrapper := st.wrapper, aborted := true } :
            LazyTotalState StmtIn U δ codec), u.2, pLog)) := fun prog hlog => by
    simpa only [List.append_nil] using hwrap' prog (fun _ => []) hlog
  cases ha : st.aborted
  · rcases q with stmt | input | output
    · simp only [LazyRun.totalImpl, cachedLazyLogImpl, StateT.run_mk, ha, Bool.false_eq_true,
        ite_false, LazyRun.impl]
      refine (hwrap_const (LazyRun.hash codec stmt)
        (run_raw_lazyHash_log codec stmt st.wrapper oc)).trans ?_
      refine congrArg _ (bind_congr fun z => by rcases z.1 with _ | ⟨ans, w⟩ <;> rfl)
    · simp only [LazyRun.totalImpl, cachedLazyLogImpl, StateT.run_mk, ha, Bool.false_eq_true,
        ite_false, LazyRun.impl, LazyRun.forward, StateT.run_bind, StateT.run_get,
        LawfulMonad.pure_bind]
      cases hpop : popLazyTailByInput st.wrapper.pending input with
      | some pair =>
        rcases pair with ⟨tail, rest⟩
        simp only
        refine (hwrap' (emitLazyBlock codec input tail.stmt tail.salt tail.packNode
          tail.block tail.carry rest) (fun c =>
            blockEntriesLog (ambient := ambient) codec c tail.stmt tail.salt
              (blockEntries codec tail.packNode tail.block)) ?_).trans ?_
        · refine Eq.trans (run_raw_emitLazyBlock_log (ambient := ambient) codec input
            tail.stmt tail.salt tail.packNode tail.block tail.carry rest st.wrapper oc) ?_
          simp only [emitLazyBlock, StateT.run_bind, StateT.run_get, StateT.run_set,
            StateT.run_pure, OptionT.run_bind, OptionT.run_pure, Option.elimM,
            LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind, simulateQ_pure,
            run_ogRoute_queryBlockEntries, run_ogRoute_sample, bind_map_left,
            _root_.map_bind, LawfulApplicative.map_pure]
        · congr 1
          simp only [emitLazyBlock, StateT.run_bind, StateT.run_get, StateT.run_set,
            StateT.run_pure, OptionT.run_bind, OptionT.run_pure, Option.elimM,
            LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind, simulateQ_pure,
            run_ogRoute_queryBlockEntries, run_ogRoute_sample, bind_map_left, bind_assoc]
      | none =>
        cases hbt : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
            st.wrapper.table input with
        | err =>
          have hf := congrArg (Functor.map fun p => ((p.1.1, pLog ++ p.1.2),
            (({ wrapper := st.wrapper, aborted := true } : LazyTotalState StmtIn U δ codec), p.2)))
            (hfb oc)
          simpa only [hbt, LazyRun.abort, StateT.run_mk, OptionT.run_mk, withQueryLog_bind,
            simulateQ_bind, StateT.run_bind, withQueryLog_pure, simulateQ_pure,
            StateT.run_pure, LawfulMonad.pure_bind, _root_.map_bind, List.append_nil,
            Functor.map_map, simulateQ_map, StateT.run_map, LawfulApplicative.map_pure,
            Prod.map, id_eq, map_eq_pure_bind, bind_assoc] using hf
        | noResult =>
          simp only
          refine (hwrap_const (LazyRun.ordinaryForward codec input)
            (run_raw_lazyOrdForward_log codec input st.wrapper oc)).trans ?_
          refine congrArg _ (bind_congr fun z => by rcases z.1 with _ | ⟨ans, w⟩ <;> rfl)
        | some key =>
          by_cases hk0 : key.block = 0
          · simp only [hk0, ite_true]
            cases hin : TraceTableOps.inlu st.wrapper.index.p input with
            | some out =>
              have hqb := run_raw_queryBlockEntries_log (ambient := ambient) codec key.stmt
                key.salt (blockEntries codec key.node 0) st.wrapper oc
              simp only [StateT.run_bind, StateT.run_set, StateT.run_pure,
                OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind,
                withQueryLog_bind, simulateQ_bind, _root_.map_bind,
                bind_assoc]
              have hsome : ∀ z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (((queryBlockEntries codec key.stmt key.salt (blockEntries codec key.node 0)).run
                    st.wrapper).run).withQueryLog).run oc), z.1.1.isSome := by
                intro z hz
                have hz' : ((z.1.1, sourceLogDecode (ambient := ambient) codec z.1.2), z.2) ∈
                    (fun w => ((w.1.1, sourceLogDecode (ambient := ambient) codec w.1.2), w.2)) ''
                      support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
                        (((queryBlockEntries codec key.stmt key.salt
                          (blockEntries codec key.node 0)).run st.wrapper).run).withQueryLog).run
                        oc) := Set.mem_image_of_mem _ hz
                rw [← _root_.support_map, hqb, _root_.support_map] at hz'
                obtain ⟨w, _, hw⟩ := hz'
                have hw1 := congrArg (fun x => x.1.1) hw
                rw [← hw1]; rfl
              have hqb' := congrArg (fun m => m >>= fun z =>
                pure ((out, pLog ++ z.1.2),
                  (({ wrapper := { st.wrapper with
                    table := .forward input out :: st.wrapper.table }, aborted := false } :
                    LazyTotalState StmtIn U δ codec), z.2))) hqb
              simp only [bind_map_left] at hqb'
              refine Eq.trans ?_ hqb'
              refine bind_congr_of_forall_mem_support _ fun z hz => ?_
              rcases Option.isSome_iff_exists.mp (hsome z hz) with ⟨⟨u0, s1⟩, hu0⟩
              rw [hu0]
              simp [Option.elim_some, withQueryLog_pure, simulateQ_pure, StateT.run_pure,
                sourceLogDecode, List.append_nil]
            | none =>
              simp only
              refine (hwrap' (emitLazyBlock codec input key.stmt key.salt key.node 0 []
                st.wrapper.pending) (fun c =>
                  blockEntriesLog (ambient := ambient) codec c key.stmt key.salt
                    (blockEntries codec key.node 0)) ?_).trans ?_
              · refine Eq.trans (run_raw_emitLazyBlock_log (ambient := ambient) codec input
                  key.stmt key.salt key.node 0 [] st.wrapper.pending st.wrapper oc) ?_
                simp only [emitLazyBlock, StateT.run_bind, StateT.run_get, StateT.run_set,
                  StateT.run_pure, OptionT.run_bind, OptionT.run_pure, Option.elimM,
                  LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind, simulateQ_pure,
                  run_ogRoute_queryBlockEntries, run_ogRoute_sample, bind_map_left,
                  _root_.map_bind, LawfulApplicative.map_pure]
              · simp only [_root_.map_bind, emitLazyBlock, StateT.run_bind, StateT.run_get,
                  StateT.run_set, StateT.run_pure, OptionT.run_bind, OptionT.run_pure,
                  Option.elimM, LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind,
                  simulateQ_pure, run_ogRoute_queryBlockEntries, run_ogRoute_sample,
                  bind_map_left, bind_assoc, run_emitLazyBlockZero, List.nil_append,
                  Nat.zero_add, Nat.one_mul, ite_true, LawfulApplicative.map_pure]
                rfl
          · simp only [hk0, ite_false]
            refine (hwrap_const (LazyRun.ordinaryForward codec input)
              (run_raw_lazyOrdForward_log codec input st.wrapper oc)).trans ?_
            refine congrArg _ (bind_congr fun z => by rcases z.1 with _ | ⟨ans, w⟩ <;> rfl)
    · simp only [LazyRun.totalImpl, cachedLazyLogImpl, StateT.run_mk, ha, Bool.false_eq_true,
        ite_false, LazyRun.impl]
      refine (hwrap_const (LazyRun.inverse codec output)
        (run_raw_lazyInverse_log codec output st.wrapper oc)).trans ?_
      refine congrArg _ (bind_congr fun z => by rcases z.1 with _ | ⟨ans, w⟩ <;> rfl)
  · rcases q with _ | _ | _ <;>
    · have hf := congrArg (Functor.map fun p => ((p.1.1, pLog ++ p.1.2), (st, p.2))) (hfb oc)
      simpa only [LazyRun.totalImpl, cachedLazyLogImpl, StateT.run_mk, ha, ite_true,
        withQueryLog_bind, simulateQ_bind, StateT.run_bind, _root_.map_bind,
        withQueryLog_pure, simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind,
        simulateQ_map, StateT.run_map, LawfulApplicative.map_pure, Prod.map, id_eq,
        Functor.map_map, bind_map_left, List.append_nil, map_eq_pure_bind, bind_assoc] using hf

omit [SpongeSize U] [SpongeUnit U] in
private theorem run_cachedWordSource_route_log {α : Type} (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (p : OGSource StmtIn U δ codec α)
    (a : world.State) (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    let route : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
        (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) :=
      ⟨fun
        | Sum.inl key => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
            (Sum.inr (Sum.inr key))
        | Sum.inr n => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
            (Sum.inl n)⟩
    (fun r => ((r.1.1, decodedWordLog codec r.1.2), r.2)) <$>
      (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (simulateQ route p).withQueryLog).run (a, oc) =
    (fun r => ((r.1.1, sourceLogDecode (ambient := ambient) codec r.1.2), (a, r.2))) <$>
      (simulateQ (rawCachedWordSource codec (wordSampler codec)) p.withQueryLog).run oc := by
  intro route
  induction p using OracleComp.inductionOn generalizing oc with
  | pure x => simp [decodedWordLog, sourceLogDecode, QueryLog.publicQueries, QueryLog.snd]
  | query_bind t next ih =>
    rw [withQueryLog_bind,
      withQueryLog_query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)]
    simp only [simulateQ_bind, simulateQ_spec_query, withQueryLog_bind,
      bind_assoc, LawfulMonad.pure_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
      _root_.map_bind, Functor.map_map]
    rcases t with key | n
    · have hq : (route (Sum.inl key)).withQueryLog =
          (fun a => (a, [(⟨Sum.inr (Sum.inr key), a⟩ :
            Sigma (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)))])) <$>
          query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
            (Sum.inr (Sum.inr key)) := by
        simp [route, withQueryLog, simulateQ_query, OracleQuery.cont_query]
      rw [hq]
      have hqrun : (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
          (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
            (Sum.inr (Sum.inr key)))).run (a, oc) =
          (fun w => (w.1, (a, w.2))) <$> ((wordSampler codec).withCaching key).run oc := by
        simp [cachedWordSourceImpl, StateT.run_mk]; rfl
      rw [simulateQ_map, StateT.run_map, bind_map_left, hqrun, bind_map_left]
      simp only [rawCachedWordSource, QueryImpl.mk_apply]
      refine bind_congr fun w => ?_
      have h1 := congrArg (Functor.map fun r =>
        ((r.1.1, [⟨.inr key, w.1.1⟩] ++ r.1.2), r.2)) (ih w.1 w.2)
      simp only [Functor.map_map, List.singleton_append] at h1
      dsimp only [route] at h1 ⊢
      exact h1
    · have hq : (route (Sum.inr n)).withQueryLog =
          (fun a => (a, [(⟨Sum.inl n, a⟩ :
            Sigma (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)))])) <$>
          query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
            (Sum.inl n) := by
        simp [route, withQueryLog, simulateQ_query, OracleQuery.cont_query]
      rw [hq]
      have hqrun : (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
          (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
            (Sum.inl n))).run (a, oc) =
          (fun v => (v, (a, oc))) <$> query (spec := unifSpec) n := by
        simp [cachedWordSourceImpl, StateT.run_lift, LawfulMonad.bind_pure_comp]
      rw [simulateQ_map, StateT.run_map, bind_map_left, hqrun, bind_map_left]
      simp only [rawCachedWordSource, QueryImpl.mk_apply, StateT.run_lift, bind_map_left,
        LawfulMonad.bind_pure_comp]
      refine bind_congr fun v => ?_
      have h1 := ih v oc
      dsimp only [route] at h1 ⊢
      exact h1

/-- Running `cachedWordSourceImpl` on `(LazyRun.transformTotal codec program).withQueryLog`
agrees with `gameLazyLogImpl` on `program`, with `pOcLog = decodedWordLog codec lazyWordLog`. -/
theorem lazyTransformTotal_logged_cachedWordSource_evalDistEq {α : Type}
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun r => ((r.1.1, decodedWordLog codec r.1.2), r.2)) <$>
      (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (LazyRun.transformTotal codec program).withQueryLog).run (a, oc) =ᵈ
    (fun r => ((r.1, r.2.2.2.2), (r.2.1, r.2.2.2.1))) <$>
      (simulateQ (gameLazyLogImpl codec world.impl) program).run (a, ({}, oc, [])) := by
  let route : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
      (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))) :=
    ⟨fun
      | Sum.inl key => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (Sum.inr (Sum.inr key))
      | Sum.inr n => query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
          (Sum.inl n)⟩
  let hdl : QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (LazyTotalState StmtIn U δ codec)
        (OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)))) :=
    ⟨fun
      | Sum.inl n => StateT.lift (query (spec := unifSpec +
          (ambient + challengeWordSpec StmtIn U δ codec)) (Sum.inl n))
      | Sum.inr (Sum.inl q) => StateT.lift (query (spec := unifSpec +
          (ambient + challengeWordSpec StmtIn U δ codec)) (Sum.inr (Sum.inl q)))
      | Sum.inr (Sum.inr q) => StateT.mk fun st =>
          simulateQ route ((LazyRun.totalImpl codec q).run st)⟩
  have hgen : ∀ {β : Type}
      (prog : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) β)
      (a : world.State) (st : LazyTotalState StmtIn U δ codec)
      (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
      (pLog : QueryLog (ambient + targetSpec StmtIn U δ protocol)),
      (fun r => ((r.1.1.1, pLog ++ decodedWordLog codec r.1.2), (r.2.1, r.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
          ((simulateQ hdl prog).run st).withQueryLog).run (a, oc) =ᵈ
      (fun r => ((r.1, r.2.2.2.2), (r.2.1, r.2.2.2.1))) <$>
        (simulateQ (gameLazyLogImpl codec world.impl) prog).run (a, (st, oc, pLog)) := by
    intro β prog
    induction prog using OracleComp.inductionOn with
    | pure x =>
      intro a st oc pLog
      simp [decodedWordLog, QueryLog.publicQueries, QueryLog.snd]
    | query_bind t next ih =>
      intro a st oc pLog
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, withQueryLog_bind,
        _root_.map_bind]
      rcases t with n | q | q
      · have hq : withQueryLog (query (spec := unifSpec +
            (ambient + challengeWordSpec StmtIn U δ codec)) (Sum.inl n)) =
          (fun a => (a, [(⟨Sum.inl n, a⟩ :
            Sigma (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)))])) <$>
          query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
            (Sum.inl n) := by
          simp [withQueryLog, simulateQ_query, OracleQuery.cont_query]
        have hqrun : (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
            (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
              (Sum.inl n))).run (a, oc) =
            (fun v => (v, (a, oc))) <$> query (spec := unifSpec) n := by
          simp [cachedWordSourceImpl, StateT.run_lift, LawfulMonad.bind_pure_comp]
        dsimp only [hdl]
        rw [StateT.run_lift, withQueryLog_bind, hq, simulateQ_bind, StateT.run_bind,
          simulateQ_map, StateT.run_map, bind_map_left, hqrun, bind_map_left]
        simp only [gameLazyLogImpl, StateT.run_lift, bind_map_left, withQueryLog_pure,
          simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind, simulateQ_map, StateT.run_map,
          Functor.map_map, Prod.map, id_eq, bind_assoc, List.append_nil,
          LawfulMonad.bind_pure_comp]
        refine EvalDistEq.bind_right _ fun v => ?_
        have h1 := ih v a st oc pLog
        simp only [decodedWordLog, QueryLog.publicQueries, QueryLog.snd,
          List.singleton_append, List.filterMap_cons] at h1 ⊢
        convert h1 using 1; simp only [gameLazyLogImpl, LawfulMonad.bind_pure_comp]
      · have hq : withQueryLog (query (spec := unifSpec +
            (ambient + challengeWordSpec StmtIn U δ codec)) (Sum.inr (Sum.inl q))) =
          (fun a => (a, [(⟨Sum.inr (Sum.inl q), a⟩ :
            Sigma (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)))])) <$>
          query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
            (Sum.inr (Sum.inl q)) := by
          simp [withQueryLog, simulateQ_query, OracleQuery.cont_query]
        have hqrun : (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
            (query (spec := unifSpec + (ambient + challengeWordSpec StmtIn U δ codec))
              (Sum.inr (Sum.inl q)))).run (a, oc) =
            (fun z => (z.1, (z.2, oc))) <$> (world.impl q).run a := by
          simp [cachedWordSourceImpl, StateT.run_mk]; rfl
        dsimp only [hdl]
        rw [StateT.run_lift, withQueryLog_bind, hq, simulateQ_bind, StateT.run_bind,
          simulateQ_map, StateT.run_map, bind_map_left, hqrun, bind_map_left]
        simp only [gameLazyLogImpl, StateT.run_mk, bind_map_left, withQueryLog_pure,
          simulateQ_pure, StateT.run_pure, simulateQ_map, StateT.run_map,
          Functor.map_map, Prod.map, id_eq, bind_assoc, LawfulMonad.pure_bind,
          List.singleton_append]
        refine EvalDistEq.bind_right _ fun z => ?_
        have h1 := ih z.1 z.2 st oc (pLog ++ [⟨.inl q, z.1⟩])
        simp only [decodedWordLog, QueryLog.publicQueries, QueryLog.snd,
          List.singleton_append, List.filterMap_cons, List.map_cons, List.append_assoc] at h1 ⊢
        convert h1 using 1; simp only [gameLazyLogImpl, LawfulMonad.bind_pure_comp]
      · have hroute := run_cachedWordSource_route_log codec world
          ((LazyRun.totalImpl codec q).run st) a oc
        have hstep := run_raw_lazy_step_log (ambient := ambient) codec q st oc pLog
        have hdec_app : ∀ l₁ l₂ :
            QueryLog (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)),
            decodedWordLog codec (l₁ ++ l₂) =
              decodedWordLog codec l₁ ++ decodedWordLog codec l₂ :=
          fun l₁ l₂ => by simp [decodedWordLog, QueryLog.publicQueries, QueryLog.snd]
        let cont (x : (duplexSpongeOracle StmtIn U).Range q)
            (s : LazyTotalState StmtIn U δ codec)
            (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
            (lg : QueryLog (ambient + targetSpec StmtIn U δ protocol)) :=
          (fun u => ((u.1.1.1, lg ++ decodedWordLog codec u.1.2), (u.2.1, u.2.2))) <$>
            (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
              ((simulateQ hdl (next x)).run s).withQueryLog).run (a, c)
        have hroute' := congrArg (fun m => m >>= fun z =>
          cont z.1.1.1 z.1.1.2 z.2.2 (pLog ++ z.1.2)) hroute
        have hstep' := congrArg (fun m => m >>= fun z =>
          cont z.1.1 z.2.1 z.2.2 z.1.2) hstep
        simp only [bind_map_left] at hroute' hstep'
        have hcomb := hroute'.trans hstep'
        rw [show ((gameLazyLogImpl codec world.impl (.inr (.inr q))).run (a, (st, oc, pLog))) =
            (fun r => (r.1, (a, r.2))) <$> (cachedLazyLogImpl codec q).run (st, oc, pLog) from by
            simp only [gameLazyLogImpl, StateT.run_mk, map_eq_pure_bind],
          bind_map_left]
        have hfst : ∀ r ∈ support ((simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
            (simulateQ route ((LazyRun.totalImpl codec q).run st)).withQueryLog).run (a, oc)),
            r.2.1 = a := by
          intro r hr
          have hr' : ((r.1.1, decodedWordLog codec r.1.2), r.2) ∈
              (fun x => ((x.1.1, decodedWordLog codec x.1.2), x.2)) ''
                support ((simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                  (simulateQ route ((LazyRun.totalImpl codec q).run st)).withQueryLog).run
                  (a, oc)) := Set.mem_image_of_mem _ hr
          rw [← _root_.support_map, hroute, _root_.support_map] at hr'
          obtain ⟨w, _, hw⟩ := hr'
          exact (congrArg (fun x => x.2.1) hw).symm
        have hlhs : (do
            let a_1 ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
              (simulateQ route ((LazyRun.totalImpl codec q).run st)).withQueryLog).run (a, oc)
            (fun r => ((r.1.1.1, pLog ++ decodedWordLog codec r.1.2), (r.2.1, r.2.2))) <$>
              (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                ((Prod.map id fun x => a_1.1.2 ++ x) <$>
                  ((simulateQ hdl (next a_1.1.1.1)).run a_1.1.1.2).withQueryLog)).run a_1.2) =
          (do
            let r ← (cachedLazyLogImpl codec q).run (st, oc, pLog)
            cont r.1 r.2.1 r.2.2.1 r.2.2.2) := by
          refine (bind_congr_of_forall_mem_support _ fun a_1 ha1 => ?_).trans hcomb
          rw [show a_1.2 = (a, a_1.2.2) from Prod.ext (hfst a_1 ha1) rfl]
          simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq, hdec_app,
            List.append_assoc, cont]
        dsimp only [hdl] at hlhs ⊢
        simp only [StateT.run_mk]
        refine EvalDistEq.trans ?_ (EvalDistEq.bind_right _ fun r => ih r.1 a r.2.1 r.2.2.1 r.2.2.2)
        erw [hlhs]
  have htr : (fun r => ((r.1.1, decodedWordLog codec r.1.2), r.2)) <$>
      (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (LazyRun.transformTotal codec program).withQueryLog).run (a, oc) =
      (fun r => ((r.1.1.1, [] ++ decodedWordLog codec r.1.2), (r.2.1, r.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
          ((simulateQ hdl program).run {}).withQueryLog).run (a, oc) := by
    simp only [LazyRun.transformTotal, withQueryLog_map, simulateQ_map, StateT.run_map,
      Functor.map_map, List.nil_append]
    rfl
  rw [htr]
  exact hgen program a {} oc []

end Bridge

end Interactive.DuplexSponge.RunExtraction
