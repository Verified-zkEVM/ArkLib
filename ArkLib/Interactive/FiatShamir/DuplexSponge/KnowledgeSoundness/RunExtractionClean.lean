/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunExtractionLog

/-!
# Dropping ghost state and erasing dummy fills for logged lazy extraction

Connects `gameEagerLazyTraceImpl` (from `RunExtractionCoupling` / `RunExtractionLog`) to
`cachedWordSourceImpl` running `(LazyRun.transformTotal codec program).withQueryLog`:

* `gameEagerLazyLogImpl` / `simulateQ_eagerLazyTrace_drop`: drops ghost `(pc, tbl, seen)`.
* `cachedLazyLogImpl` / `gameLazyLogImpl`: removes dummy `laterEntries` fills while preserving
  `pOcLog`.
* `simulateQ_eagerLazyLog_client_evalDistEq`: commutes dummy `laterEntries` fills past the
  remainder of the adversary and any trailing `challengeWordSpec` client that drops the final word
  cache, leaving `pOcLog` unchanged.
* `lazyTransformTotal_logged_cachedWordSource_evalDistEq`: identifies `gameLazyLogImpl` with
  `cachedWordSourceImpl` on `(LazyRun.transformTotal codec program).withQueryLog`, showing
  `pOcLog = decodedWordLog codec lazyWordLog`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.RunExtraction

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage D2SQuery TraceTransform LazyRun
open RunTraceReplay

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

/-! ## Helpers for `dummyCacheList` preserving `blockEntriesLog` -/

section DummyLogHelpers

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)] in
theorem blockEntriesLog_eq_of_le_cache {codec : Codec protocol U}
    (stmt : StmtIn) (salt : Vector U δ) (es : List (RunEntry codec))
    {c c' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hdom : ∀ e ∈ es, (c (stmt, salt, e.node)).isSome) (hle : c ≤ c') :
    blockEntriesLog (ambient := ambient) codec c' stmt salt es =
      blockEntriesLog (ambient := ambient) codec c stmt salt es :=
  blockEntriesLog_eq_of_le codec stmt salt es hdom hle

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem dummyCacheList_le {codec : Codec protocol U}
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (ks : List (challengeWordSpec StmtIn U δ codec).Domain)
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {c' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hc : c' ∈ support (dummyCacheList sampler ks c)) :
    c ≤ c' := by
  induction ks generalizing c c' with
  | nil =>
    simp only [dummyCacheList, support_pure, Set.mem_singleton_iff] at hc
    subst hc; exact le_rfl
  | cons k ks ih =>
    simp only [dummyCacheList, mem_support_bind_iff] at hc
    obtain ⟨w, hw, hrest⟩ := hc
    have hle1 : c ≤ w.2 := by
      have heq := QueryImpl.withCaching_run_eq_cacheQuery sampler hw
      intro k' v hv
      rw [heq]
      by_cases h : k' = k
      · subst h
        have hv' : c k' = some v := hv
        rw [QueryImpl.withCaching_run_some sampler hv', support_pure, Set.mem_singleton_iff] at hw
        have hw2 : w.2 = c := congrArg Prod.snd hw
        rw [← heq, hw2]
        exact hv'
      · simp [QueryCache.cacheQuery_of_ne _ _ h, hv]
    exact hle1.trans (ih w.2 hrest)

omit [SpongeSize U] [SpongeUnit U] in
/-- Running `queryCachedEntriesList` produces the exact same `blockEntriesLog` whether `k` is
pre-sampled or post-sampled. -/
private theorem withCaching_dummy_queryBlockEntriesLog' {β : Type}
    (codec : Codec protocol U)
    (k : (challengeWordSpec StmtIn U δ codec).Domain)
    (stmt : StmtIn) (salt : Vector U δ) (es : List (RunEntry codec))
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (f : List U → QueryLog (ambient + targetSpec StmtIn U δ protocol) →
      (challengeWordSpec StmtIn U δ codec).QueryCache → ProbComp β) :
    (do
      let (_, c₁) ← ((wordSampler codec).withCaching k).run oc
      let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt es).run c₁
      f z.1 (blockEntriesLog (ambient := ambient) codec z.2 stmt salt es) z.2) =ᵈ
    (do
      let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt es).run oc
      let (_, c₂) ← ((wordSampler codec).withCaching k).run z.2
      f z.1 (blockEntriesLog (ambient := ambient) codec z.2 stmt salt es) c₂) := by
  have hgen : ∀ (es : List (RunEntry codec))
      (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
      (g : List U → QueryLog (ambient + targetSpec StmtIn U δ protocol) →
        (challengeWordSpec StmtIn U δ codec).QueryCache → ProbComp β),
      (do
        let (_, c₁) ← ((wordSampler codec).withCaching k).run c
        let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt es).run c₁
        g z.1 (blockEntriesLog (ambient := ambient) codec z.2 stmt salt es) z.2) =ᵈ
      (do
        let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt es).run c
        let (_, c₂) ← ((wordSampler codec).withCaching k).run z.2
        g z.1 (blockEntriesLog (ambient := ambient) codec z.2 stmt salt es) c₂) := by
    intro es
    induction es with
    | nil =>
      intro c g
      simp only [queryCachedEntriesList, StateT.run_pure, LawfulMonad.pure_bind,
        blockEntriesLog, List.filterMap_nil]
      exact EvalDistEq.rfl
    | cons e es ih =>
      intro c g
      simp only [queryCachedEntriesList, StateT.run_bind, bind_assoc]
      have hsw := (withCaching_dummy_swap (wordSampler codec) k (stmt, salt, e.node) c).bind_left
        fun (w : (challengeWordSpec StmtIn U δ codec).Range (stmt, salt, e.node) ×
          (challengeWordSpec StmtIn U δ codec).QueryCache) => do
          let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt es).run w.2
          g (w.1.2.toList ++ z.1)
            (blockEntriesLog (ambient := ambient) codec z.2 stmt salt (e :: es)) z.2
      have hsw' : (do
          let (_, c₁) ← ((wordSampler codec).withCaching k).run c
          let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt (e :: es)).run c₁
          g z.1 (blockEntriesLog (ambient := ambient) codec z.2 stmt salt (e :: es)) z.2) =ᵈ
        (do
          let w ← ((wordSampler codec).withCaching (stmt, salt, e.node)).run c
          let (_, c₁) ← ((wordSampler codec).withCaching k).run w.2
          let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt es).run c₁
          g (w.1.2.toList ++ z.1)
            (blockEntriesLog (ambient := ambient) codec z.2 stmt salt (e :: es)) z.2) := by
        have hL : (do
            let (_, c₁) ← ((wordSampler codec).withCaching k).run c
            let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt (e :: es)).run c₁
            g z.1 (blockEntriesLog (ambient := ambient) codec z.2 stmt salt (e :: es)) z.2) =
          (do
            let x ← ((wordSampler codec).withCaching k).run c
            let w ← ((wordSampler codec).withCaching (stmt, salt, e.node)).run x.2
            let z ← (queryCachedEntriesList codec (wordSampler codec) stmt salt es).run w.2
            g (w.1.2.toList ++ z.1)
              (blockEntriesLog (ambient := ambient) codec z.2 stmt salt (e :: es)) z.2) := by
          simp only [queryCachedEntriesList, StateT.run_bind, bind_assoc]
          refine bind_congr fun x => bind_congr fun w => ?_
          rcases w.1 with ⟨fst, wv⟩
          simp only [StateT.run_bind, StateT.run_pure, bind_assoc, LawfulMonad.pure_bind]
        rw [hL]
        simpa only [bind_assoc, LawfulMonad.pure_bind] using hsw
      simp only [queryCachedEntriesList, StateT.run_bind, bind_assoc] at hsw' ⊢
      refine hsw'.trans ?_
      refine EvalDistEq.bind_congr_of_support _ fun w hw => ?_
      have hdomW : (w.2 (stmt, salt, e.node)).isSome := by
        rw [QueryImpl.withCaching_run_eq_cacheQuery (wordSampler codec) hw]; simp
      have hcons : ∀ {c₁ c₂ : (challengeWordSpec StmtIn U δ codec).QueryCache},
          c₁ ≤ c₂ → (hd : (c₁ (stmt, salt, e.node)).isSome) →
          blockEntriesLog (ambient := ambient) codec c₂ stmt salt (e :: es) =
            [⟨.inr (stmt, salt, e.node), ((c₁ (stmt, salt, e.node)).get hd).1⟩] ++
              blockEntriesLog (ambient := ambient) codec c₂ stmt salt es := by
        intro c₁ c₂ hle hd
        obtain ⟨val, hc⟩ := Option.isSome_iff_exists.mp hd
        have hc2 : c₂ (stmt, salt, e.node) = some val := hle hc
        simp [blockEntriesLog, hc, hc2]
      have hstep := ih w.2 (fun us log c' =>
        g (w.1.2.toList ++ us)
          ([⟨.inr (stmt, salt, e.node), ((w.2 (stmt, salt, e.node)).get hdomW).1⟩] ++ log) c')
      rcases w with ⟨⟨fst, wv⟩, wc⟩
      simp only [StateT.run_bind, StateT.run_pure, bind_assoc, LawfulMonad.pure_bind] at hstep ⊢
      refine (EvalDistEq.trans ?_ hstep).trans ?_
      · refine EvalDistEq.bind_congr_of_support _ fun w1 hw1 =>
          EvalDistEq.bind_congr_of_support _ fun z hz => ?_
        have hle1 : wc ≤ w1.2 := dummyCacheList_le (wordSampler codec) [k] wc
          ((mem_support_bind_iff _ _ _).mpr ⟨w1, hw1, by simp [dummyCacheList]⟩)
        have hle2 : w1.2 ≤ z.2 := (queryCachedEntriesList_mono_dom codec _ _ _ _ hz).1
        rw [hcons (hle1.trans hle2) hdomW]
      · refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
        have hle2 : wc ≤ z.2 := (queryCachedEntriesList_mono_dom codec _ _ _ _ hz).1
        rw [hcons hle2 hdomW]
  exact hgen es oc f

end DummyLogHelpers

/-! ## Clean logged handlers (dropping ghost `(pc, tbl, seen)`) -/

section CleanHandlers

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

/-- `gameEagerLazyTraceImpl` with ghost `(pc, tbl, seen)` dropped, keeping only `pOcLog`. -/
def cachedEagerLazyLogImpl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ codec).QueryCache ×
        QueryLog (ambient + targetSpec StmtIn U δ protocol)) ProbComp) where
  toFun
  | .inl stmt => StateT.mk fun (st, oc, pLog) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec (.inl stmt))).run oc
      pure (ans, (st, oc', pLog))
    else
      let (res, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (((LazyRun.hash codec stmt).run st.wrapper).run)).run oc
      match res with
      | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, oc', pLog))
      | none =>
        let (ans, oc'') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec (.inl stmt))).run oc'
        pure (ans, ({ st with aborted := true }, oc'', pLog))
  | .inr (.inl input) => StateT.mk fun (st, oc, pLog) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec (.inr (.inl input)))).run oc
      pure (ans, (st, oc', pLog))
    else
      match popLazyTailByInput st.wrapper.pending input with
      | some (tail, rest) =>
        let (res, oc') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (((emitLazyBlock codec input tail.stmt tail.salt tail.packNode
                tail.block tail.carry rest).run st.wrapper).run)).run oc
        match res with
        | some (ans, w) =>
          let add := blockEntriesLog (ambient := ambient) codec oc' tail.stmt tail.salt
            (blockEntries codec tail.packNode tail.block)
          pure (ans, ({ wrapper := w, aborted := false }, oc', pLog ++ add))
        | none =>
          let (ans, oc'') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (LazyRun.fallback codec (.inr (.inl input)))).run oc'
          pure (ans, ({ st with aborted := true }, oc'', pLog))
      | none =>
        match backtrackSqueezeKey (δ := δ) (packCodec protocol codec) st.wrapper.table input with
        | .err =>
          let (ans, oc') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (LazyRun.fallback codec (.inr (.inl input)))).run oc
          pure (ans, ({ st with aborted := true }, oc', pLog))
        | .noResult =>
          let (res, oc') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (((LazyRun.ordinaryForward codec input).run st.wrapper).run)).run oc
          match res with
          | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, oc', pLog))
          | none =>
            let (ans, oc'') ←
              (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (LazyRun.fallback codec (.inr (.inl input)))).run oc'
            pure (ans, ({ st with aborted := true }, oc'', pLog))
        | .some key =>
          if key.block = 0 then
            let (u0, oc1) ←
              (queryCachedEntriesList codec (wordSampler codec)
                key.stmt key.salt (blockEntries codec key.node 0)).run oc
            let (_, oc2) ←
              (queryCachedEntriesList codec (wordSampler codec)
                key.stmt key.salt (laterEntries codec key.node 0)).run oc1
            let add := blockEntriesLog (ambient := ambient) codec oc2 key.stmt key.salt
              (blockEntries codec key.node 0)
            match TraceTableOps.inlu st.wrapper.index.p input with
            | some out =>
              pure (out, ({ wrapper := { st.wrapper with
                table := .forward input out :: st.wrapper.table }, aborted := false },
                oc2, pLog ++ add))
            | none =>
              let (res, oc3) ←
                (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (((emitLazyBlockZero codec input key.stmt key.salt key.node
                      u0 st.wrapper.pending).run st.wrapper).run)).run oc2
              match res with
              | some (ans, w) =>
                pure (ans, ({ wrapper := w, aborted := false }, oc3, pLog ++ add))
              | none =>
                let (ans, oc4) ←
                  (simulateQ (rawCachedWordSource codec (wordSampler codec))
                    (LazyRun.fallback codec (.inr (.inl input)))).run oc3
                pure (ans, ({ st with aborted := true }, oc4, pLog))
          else
            let (res, oc') ←
              (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((LazyRun.ordinaryForward codec input).run st.wrapper).run)).run oc
            match res with
            | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, oc', pLog))
            | none =>
              let (ans, oc'') ←
                (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (LazyRun.fallback codec (.inr (.inl input)))).run oc'
              pure (ans, ({ st with aborted := true }, oc'', pLog))
  | .inr (.inr output) => StateT.mk fun (st, oc, pLog) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec (.inr (.inr output)))).run oc
      pure (ans, (st, oc', pLog))
    else
      let (res, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (((LazyRun.inverse codec output).run st.wrapper).run)).run oc
      match res with
      | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, oc', pLog))
      | none =>
        let (ans, oc'') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec (.inr (.inr output)))).run oc'
        pure (ans, ({ st with aborted := true }, oc'', pLog))

/-- Public game handler for `cachedEagerLazyLogImpl`. -/
def gameEagerLazyLogImpl {σ : Type} (codec : Codec protocol U)
    (worldImpl : QueryImpl ambient (StateT σ ProbComp)) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (σ × (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ codec).QueryCache ×
        QueryLog (ambient + targetSpec StmtIn U δ protocol))) ProbComp) where
  toFun
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr (.inl q) => StateT.mk fun (a, st, oc, pLog) => do
      let (ans, a') ← (worldImpl q).run a
      pure (ans, (a', st, oc, pLog ++ [⟨.inl q, ans⟩]))
  | .inr (.inr q) => StateT.mk fun (a, s) => do
      let (ans, s') ← (cachedEagerLazyLogImpl codec q).run s
      pure (ans, (a, s'))

/-- Clean lazy handler without `laterEntries` fills, maintaining `pOcLog`. -/
def cachedLazyLogImpl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ codec).QueryCache ×
        QueryLog (ambient + targetSpec StmtIn U δ protocol)) ProbComp) where
  toFun
  | .inl stmt => StateT.mk fun (st, oc, pLog) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec (.inl stmt))).run oc
      pure (ans, (st, oc', pLog))
    else
      let (res, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (((LazyRun.hash codec stmt).run st.wrapper).run)).run oc
      match res with
      | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, oc', pLog))
      | none =>
        let (ans, oc'') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec (.inl stmt))).run oc'
        pure (ans, ({ st with aborted := true }, oc'', pLog))
  | .inr (.inl input) => StateT.mk fun (st, oc, pLog) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec (.inr (.inl input)))).run oc
      pure (ans, (st, oc', pLog))
    else
      match popLazyTailByInput st.wrapper.pending input with
      | some (tail, rest) =>
        let (res, oc') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (((emitLazyBlock codec input tail.stmt tail.salt tail.packNode
                tail.block tail.carry rest).run st.wrapper).run)).run oc
        match res with
        | some (ans, w) =>
          let add := blockEntriesLog (ambient := ambient) codec oc' tail.stmt tail.salt
            (blockEntries codec tail.packNode tail.block)
          pure (ans, ({ wrapper := w, aborted := false }, oc', pLog ++ add))
        | none =>
          let (ans, oc'') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (LazyRun.fallback codec (.inr (.inl input)))).run oc'
          pure (ans, ({ st with aborted := true }, oc'', pLog))
      | none =>
        match backtrackSqueezeKey (δ := δ) (packCodec protocol codec) st.wrapper.table input with
        | .err =>
          let (ans, oc') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (LazyRun.fallback codec (.inr (.inl input)))).run oc
          pure (ans, ({ st with aborted := true }, oc', pLog))
        | .noResult =>
          let (res, oc') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (((LazyRun.ordinaryForward codec input).run st.wrapper).run)).run oc
          match res with
          | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, oc', pLog))
          | none =>
            let (ans, oc'') ←
              (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (LazyRun.fallback codec (.inr (.inl input)))).run oc'
            pure (ans, ({ st with aborted := true }, oc'', pLog))
        | .some key =>
          if key.block = 0 then
            let (u0, oc1) ←
              (queryCachedEntriesList codec (wordSampler codec)
                key.stmt key.salt (blockEntries codec key.node 0)).run oc
            let add := blockEntriesLog (ambient := ambient) codec oc1 key.stmt key.salt
              (blockEntries codec key.node 0)
            match TraceTableOps.inlu st.wrapper.index.p input with
            | some out =>
              pure (out, ({ wrapper := { st.wrapper with
                table := .forward input out :: st.wrapper.table }, aborted := false },
                oc1, pLog ++ add))
            | none =>
              let (res, oc2) ←
                (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (((emitLazyBlockZero codec input key.stmt key.salt key.node
                      u0 st.wrapper.pending).run st.wrapper).run)).run oc1
              match res with
              | some (ans, w) =>
                pure (ans, ({ wrapper := w, aborted := false }, oc2, pLog ++ add))
              | none =>
                let (ans, oc3) ←
                  (simulateQ (rawCachedWordSource codec (wordSampler codec))
                    (LazyRun.fallback codec (.inr (.inl input)))).run oc2
                pure (ans, ({ st with aborted := true }, oc3, pLog))
          else
            let (res, oc') ←
              (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((LazyRun.ordinaryForward codec input).run st.wrapper).run)).run oc
            match res with
            | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, oc', pLog))
            | none =>
              let (ans, oc'') ←
                (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (LazyRun.fallback codec (.inr (.inl input)))).run oc'
              pure (ans, ({ st with aborted := true }, oc'', pLog))
  | .inr (.inr output) => StateT.mk fun (st, oc, pLog) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec (.inr (.inr output)))).run oc
      pure (ans, (st, oc', pLog))
    else
      let (res, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (((LazyRun.inverse codec output).run st.wrapper).run)).run oc
      match res with
      | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, oc', pLog))
      | none =>
        let (ans, oc'') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec (.inr (.inr output)))).run oc'
        pure (ans, ({ st with aborted := true }, oc'', pLog))

/-- Public game handler for `cachedLazyLogImpl`. -/
def gameLazyLogImpl {σ : Type} (codec : Codec protocol U)
    (worldImpl : QueryImpl ambient (StateT σ ProbComp)) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (σ × (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ codec).QueryCache ×
        QueryLog (ambient + targetSpec StmtIn U δ protocol))) ProbComp) where
  toFun
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr (.inl q) => StateT.mk fun (a, st, oc, pLog) => do
      let (ans, a') ← (worldImpl q).run a
      pure (ans, (a', st, oc, pLog ++ [⟨.inl q, ans⟩]))
  | .inr (.inr q) => StateT.mk fun (a, s) => do
      let (ans, s') ← (cachedLazyLogImpl codec q).run s
      pure (ans, (a, s'))

/-- Dropping ghost `(pc, tbl, seen)` from `gameEagerLazyTraceImpl` gives `gameEagerLazyLogImpl`. -/
theorem simulateQ_eagerLazyTrace_drop {α σ : Type} (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (worldImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : σ) (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (tbl : SpongeTable StmtIn U) (seen : List (CanonicalSpongeState U))
    (pLog : QueryLog (ambient + targetSpec StmtIn U δ protocol)) :
    (fun r => (r.1, (r.2.1, (r.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.2.2)))) <$>
      (simulateQ (gameEagerLazyTraceImpl codec worldImpl) program).run
        (a, (st, pc, oc, tbl, seen, pLog)) =
    (simulateQ (gameEagerLazyLogImpl codec worldImpl) program).run (a, (st, oc, pLog)) := by
  induction program using OracleComp.inductionOn generalizing a st pc oc tbl seen pLog with
  | pure x => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, _root_.map_bind]
    rcases t with n | q | q
    · simp only [gameEagerLazyTraceImpl, gameEagerLazyLogImpl, StateT.run_lift,
        bind_assoc, LawfulMonad.pure_bind]
      exact bind_congr fun v => ih v a st pc oc tbl seen pLog
    · simp only [gameEagerLazyTraceImpl, gameEagerLazyLogImpl, StateT.run_mk,
        bind_assoc, LawfulMonad.pure_bind]
      exact bind_congr fun z => ih z.1 z.2 st pc oc tbl seen
        (pLog ++ [(⟨.inl q, z.1⟩ : Sigma (ambient + targetSpec StmtIn U δ protocol))])
    · simp only [gameEagerLazyTraceImpl, gameEagerLazyLogImpl, StateT.run_mk,
        bind_assoc, LawfulMonad.pure_bind]
      have hstep : (fun r => (r.1, (r.2.1, r.2.2.2.1, r.2.2.2.2.2.2))) <$>
          (cachedEagerLazyTraceImpl codec q).run (st, pc, oc, tbl, seen, pLog) =
          (cachedEagerLazyLogImpl codec q).run (st, oc, pLog) := by
        cases ha : st.aborted
        · rcases q with stmt | input | output
          · simp only [cachedEagerLazyTraceImpl, cachedEagerLazyLogImpl, StateT.run_mk,
              ha, Bool.false_eq_true, ite_false, _root_.map_bind]
            refine bind_congr fun ⟨res, _⟩ => ?_; cases res <;> simp
          · simp only [cachedEagerLazyTraceImpl, cachedEagerLazyLogImpl, StateT.run_mk,
              ha, Bool.false_eq_true, ite_false]
            cases popLazyTailByInput st.wrapper.pending input with
            | some _ =>
              simp only [_root_.map_bind]
              refine bind_congr fun ⟨res, _⟩ => ?_; cases res <;> simp
            | none =>
              cases backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
                  st.wrapper.table input with
              | err => simp only [_root_.map_bind, LawfulApplicative.map_pure]
              | noResult =>
                simp only [_root_.map_bind]
                refine bind_congr fun ⟨res, _⟩ => ?_; cases res <;> simp
              | some key =>
                by_cases hk0 : key.block = 0
                · simp only [hk0, ite_true, _root_.map_bind]
                  refine bind_congr fun _ => bind_congr fun _ => ?_
                  cases TraceTableOps.inlu st.wrapper.index.p input with
                  | some _ => simp only [LawfulApplicative.map_pure]
                  | none =>
                    simp only [_root_.map_bind]
                    refine bind_congr fun ⟨res, _⟩ => ?_; cases res <;> simp
                · simp only [hk0, ite_false, _root_.map_bind]
                  refine bind_congr fun ⟨res, _⟩ => ?_; cases res <;> simp
          · simp only [cachedEagerLazyTraceImpl, cachedEagerLazyLogImpl, StateT.run_mk,
              ha, Bool.false_eq_true, ite_false, _root_.map_bind]
            refine bind_congr fun ⟨res, _⟩ => ?_; cases res <;> simp
        · rcases q with _ | _ | _ <;>
            simp only [cachedEagerLazyTraceImpl, cachedEagerLazyLogImpl, StateT.run_mk,
              ha, ite_true, _root_.map_bind, LawfulApplicative.map_pure]
      rw [← hstep, bind_map_left]
      exact bind_congr fun r => ih r.1 a r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1
        r.2.2.2.2.2.2

end CleanHandlers

/-! ## Dummy cache erasure and identification with `cachedWordSourceImpl` -/

section CleanCoupling

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

/-- Helper: dummy caching commutes past any run+fallback lazy handler branch. -/
private theorem withCaching_dummy_commute_lazy_branch {β : Type}
    (codec : Codec protocol U)
    (k : (challengeWordSpec StmtIn U δ codec).Domain)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (op : StateT (LazyState StmtIn U δ codec) (OptionT (OGSource StmtIn U δ codec))
      ((duplexSpongeOracle StmtIn U).Range q))
    (st : LazyTotalState StmtIn U δ codec)
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (pLog : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    (g : (duplexSpongeOracle StmtIn U).Range q ×
      (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ codec).QueryCache ×
        QueryLog (ambient + targetSpec StmtIn U δ protocol)) → ProbComp β) :
    (do
      let x ← ((wordSampler codec).withCaching k).run c
      let r ← (do
        let z ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((op.run st.wrapper).run)).run x.2
        match z.1 with
        | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false } :
            LazyTotalState StmtIn U δ codec), z.2, pLog)
        | none => do
            let u ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (LazyRun.fallback codec q)).run z.2
            pure (u.1, ({ wrapper := st.wrapper, aborted := true } :
              LazyTotalState StmtIn U δ codec), u.2, pLog))
      g r) =ᵈ
    (do
      let r ← (do
        let z ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          ((op.run st.wrapper).run)).run c
        match z.1 with
        | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false } :
            LazyTotalState StmtIn U δ codec), z.2, pLog)
        | none => do
            let u ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (LazyRun.fallback codec q)).run z.2
            pure (u.1, ({ wrapper := st.wrapper, aborted := true } :
              LazyTotalState StmtIn U δ codec), u.2, pLog))
      let y ← ((wordSampler codec).withCaching k).run r.2.2.1
      g (r.1, r.2.1, y.2, r.2.2.2)) := by
  have hr := withCaching_dummy_commute_run codec k op st.wrapper c
  have hfb1 := hr.bind_left (fun p =>
    match p.1 with
    | some (ans, w) => g (ans, ({ wrapper := w, aborted := false }, p.2, pLog))
    | none => (do
        let (ans, oc'') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (LazyRun.fallback codec q)).run p.2
        g (ans, ({ wrapper := st.wrapper, aborted := true }, oc'', pLog)) : ProbComp β))
  have hfb1' : (do
      let x ← ((wordSampler codec).withCaching k).run c
      let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
        ((op.run st.wrapper).run)).run x.2
      match p.1 with
      | some (ans, w) => g (ans, ({ wrapper := w, aborted := false }, p.2, pLog))
      | none => do
          let (ans, oc'') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec q)).run p.2
          g (ans, ({ wrapper := st.wrapper, aborted := true }, oc'', pLog))) =ᵈ
    (do
      let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
        ((op.run st.wrapper).run)).run c
      let x ← ((wordSampler codec).withCaching k).run p.2
      match p.1 with
      | some (ans, w) => g (ans, ({ wrapper := w, aborted := false }, x.2, pLog))
      | none => do
          let (ans, oc'') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec q)).run x.2
          g (ans, ({ wrapper := st.wrapper, aborted := true }, oc'', pLog))) := by
    simpa only [bind_assoc, LawfulMonad.pure_bind] using hfb1
  have hfb2 : (do
      let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
        ((op.run st.wrapper).run)).run c
      let x ← ((wordSampler codec).withCaching k).run p.2
      match p.1 with
      | some (ans, w) => g (ans, ({ wrapper := w, aborted := false }, x.2, pLog))
      | none => do
          let (ans, oc'') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec q)).run x.2
          g (ans, ({ wrapper := st.wrapper, aborted := true }, oc'', pLog))) =ᵈ
    (do
      let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
        ((op.run st.wrapper).run)).run c
      match p.1 with
      | some (ans, w) =>
          let x ← ((wordSampler codec).withCaching k).run p.2
          g (ans, ({ wrapper := w, aborted := false }, x.2, pLog))
      | none => do
          let (ans, oc'') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (LazyRun.fallback codec q)).run p.2
          let x ← ((wordSampler codec).withCaching k).run oc''
          g (ans, ({ wrapper := st.wrapper, aborted := true }, x.2, pLog))) := by
    refine EvalDistEq.bind_right _ fun p => ?_
    cases p.1 with
    | some _ => exact EvalDistEq.rfl
    | none =>
      dsimp only
      simp only [run_fallback_eq, bind_map_left]
      exact EvalDistEq.bind_bind_swap _ _ _
  refine EvalDistEq.trans ?_ (EvalDistEq.trans (hfb1'.trans hfb2) ?_)
  · simp only [bind_assoc]
    refine EvalDistEq.bind_right _ fun x => EvalDistEq.bind_right _ fun p => ?_
    rcases p with ⟨_ | ⟨ans, w⟩, c''⟩ <;>
      simp only [bind_assoc, LawfulMonad.pure_bind] <;> exact EvalDistEq.rfl
  · simp only [bind_assoc]
    refine EvalDistEq.bind_right _ fun p => ?_
    rcases p with ⟨_ | ⟨ans, w⟩, c''⟩ <;>
      simp only [bind_assoc, LawfulMonad.pure_bind] <;> exact EvalDistEq.rfl

/-- Dummy caching commutes past `cachedLazyLogImpl` on any single sponge query. -/
private theorem withCaching_dummy_list_commute_cachedLazyLog_step {β : Type}
    (codec : Codec protocol U)
    (ks : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : LazyTotalState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (pLog : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    (f : (duplexSpongeOracle StmtIn U).Range q ×
      (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ codec).QueryCache ×
        QueryLog (ambient + targetSpec StmtIn U δ protocol)) → ProbComp β) :
    (do
      let c₁ ← dummyCacheList (wordSampler codec) ks oc
      let r ← (cachedLazyLogImpl codec q).run (st, c₁, pLog)
      f r) =ᵈ
    (do
      let r ← (cachedLazyLogImpl codec q).run (st, oc, pLog)
      let c₂ ← dummyCacheList (wordSampler codec) ks r.2.2.1
      f (r.1, (r.2.1, c₂, r.2.2.2))) := by
  have hsingle : ∀ (k : (challengeWordSpec StmtIn U δ codec).Domain)
      (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
      (g : (duplexSpongeOracle StmtIn U).Range q ×
        (LazyTotalState StmtIn U δ codec ×
          (challengeWordSpec StmtIn U δ codec).QueryCache ×
          QueryLog (ambient + targetSpec StmtIn U δ protocol)) → ProbComp β),
      (do
        let (_, c₁) ← ((wordSampler codec).withCaching k).run c
        let r ← (cachedLazyLogImpl codec q).run (st, c₁, pLog)
        g r) =ᵈ
      (do
        let r ← (cachedLazyLogImpl codec q).run (st, c, pLog)
        let (_, c₂) ← ((wordSampler codec).withCaching k).run r.2.2.1
        g (r.1, (r.2.1, c₂, r.2.2.2))) := by
    intro k c g
    cases ha : st.aborted
    · rcases q with stmt | input | output
      · simp only [cachedLazyLogImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false]
        convert withCaching_dummy_commute_lazy_branch codec k (.inl stmt)
          (LazyRun.hash codec stmt) st c pLog g using 2
        · funext _; congr 1; refine bind_congr fun z => ?_; cases z.1 <;> rfl
        · refine bind_congr fun z => ?_; cases z.1 <;> rfl
      · simp only [cachedLazyLogImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false]
        cases hpop : popLazyTailByInput st.wrapper.pending input with
        | some pair =>
          rcases pair with ⟨tail, rest⟩
          simp only [emitLazyBlock, StateT.run_bind, StateT.run_get, StateT.run_set,
            StateT.run_pure, OptionT.run_bind, OptionT.run_pure, Option.elimM,
            LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind, simulateQ_pure,
            run_ogRoute_queryBlockEntries, run_ogRoute_sample, bind_map_left, bind_assoc]
          refine (withCaching_dummy_queryBlockEntriesLog' (ambient := ambient) codec k tail.stmt
            tail.salt (blockEntries codec tail.packNode tail.block) c fun queried log c' => do
              let head := (tail.carry ++ queried).take (SpongeSize.R U)
              let pad ← $ᵗ (Vector U (SpongeSize.R U - head.length))
              let cap ← $ᵗ (Vector U (SpongeSize.C U))
              let hlen : (head ++ pad.toList).length = SpongeSize.R U := by
                simp only [List.length_append, Vector.length_toList]
                exact Nat.add_sub_of_le (List.length_take_le _ _)
              let rate : Vector U (SpongeSize.R U) :=
                ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩
              let out := d2sSynthesisState rate cap
              let pend :=
                if (tail.block + 1) * SpongeSize.R U <
                    (packCodec protocol codec).challengeSize tail.packNode then
                  let entry : LazyTailEntry StmtIn U δ codec :=
                    ⟨out, tail.stmt, tail.salt, tail.packNode, tail.block + 1,
                      (tail.carry ++ queried).drop (SpongeSize.R U)⟩
                  if tail.block = 0 then rest ++ [entry] else entry :: rest
                else rest
              let w' : LazyState StmtIn U δ codec :=
                { table := .forward input out :: st.wrapper.table, pending := pend }
              g (out, ({ wrapper := w', aborted := false }, c', pLog ++ log))).trans ?_
          refine EvalDistEq.bind_right _ fun z => ?_
          refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
          refine EvalDistEq.bind_right _ fun pad => ?_
          refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
          exact EvalDistEq.bind_right _ fun cap => EvalDistEq.rfl
        | none =>
          cases hbt : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
              st.wrapper.table input with
          | err =>
            simp only [run_fallback_eq, bind_map_left, bind_assoc, LawfulMonad.pure_bind]
            exact EvalDistEq.bind_bind_swap _ _ _
          | noResult =>
            dsimp only
            convert withCaching_dummy_commute_lazy_branch codec k (.inr (.inl input))
              (LazyRun.ordinaryForward codec input) st c pLog g using 2
            · funext _; congr 1; refine bind_congr fun z => ?_; cases z.1 <;> rfl
            · refine bind_congr fun z => ?_; cases z.1 <;> rfl
          | some key =>
            by_cases hk0 : key.block = 0
            · simp only [hk0, ite_true, bind_assoc]
              cases hin : TraceTableOps.inlu st.wrapper.index.p input with
              | some out =>
                dsimp only
                simp only [LawfulMonad.pure_bind]
                exact withCaching_dummy_queryBlockEntriesLog' (ambient := ambient) codec k
                  key.stmt key.salt (blockEntries codec key.node 0) c (fun _ log c' =>
                    g (out, ({ wrapper := { st.wrapper with
                      table := .forward input out :: st.wrapper.table }, aborted := false },
                      c', pLog ++ log)))
              | none =>
                dsimp only
                simp only [run_emitLazyBlockZero, bind_assoc, LawfulMonad.pure_bind]
                refine (withCaching_dummy_queryBlockEntriesLog' (ambient := ambient) codec k
                  key.stmt key.salt (blockEntries codec key.node 0) c (fun u0 log c' => do
                    let pad ← $ᵗ (Vector U (SpongeSize.R U - (u0.take (SpongeSize.R U)).length))
                    let cap ← $ᵗ (Vector U (SpongeSize.C U))
                    let w := mkZeroSt codec input key.stmt key.salt key.node
                      u0 st.wrapper.pending st.wrapper pad cap
                    g (mkZeroOut u0 pad cap, ({ wrapper := w, aborted := false }, c',
                      pLog ++ log)))).trans ?_
                refine EvalDistEq.bind_right _ fun z => ?_
                refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
                refine EvalDistEq.bind_right _ fun pad => ?_
                refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
                exact EvalDistEq.bind_right _ fun cap => EvalDistEq.rfl
            · simp only [hk0, ite_false]
              convert withCaching_dummy_commute_lazy_branch codec k (.inr (.inl input))
                (LazyRun.ordinaryForward codec input) st c pLog g using 2
              · funext _; congr 1; refine bind_congr fun z => ?_; cases z.1 <;> rfl
              · refine bind_congr fun z => ?_; cases z.1 <;> rfl
      · simp only [cachedLazyLogImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false]
        convert withCaching_dummy_commute_lazy_branch codec k (.inr (.inr output))
          (LazyRun.inverse codec output) st c pLog g using 2
        · funext _; congr 1; refine bind_congr fun z => ?_; cases z.1 <;> rfl
        · refine bind_congr fun z => ?_; cases z.1 <;> rfl
    · rcases q with _ | _ | _ <;>
      · simp only [cachedLazyLogImpl, StateT.run_mk, ha, ite_true, run_fallback_eq,
          bind_map_left, bind_assoc, LawfulMonad.pure_bind]
        exact EvalDistEq.bind_bind_swap _ _ _
  induction ks generalizing oc f with
  | nil => simp [dummyCacheList]
  | cons k ks ih =>
    simp only [dummyCacheList, bind_assoc]
    refine (EvalDistEq.bind_right _ fun (z : _ × _) => ih z.2 f).trans ?_
    simpa only [bind_assoc, LawfulMonad.pure_bind] using
      hsingle k oc (fun r => dummyCacheList (wordSampler codec) ks r.2.2.1 >>= fun c₂ =>
        f (r.1, (r.2.1, c₂, r.2.2.2)))

/-- Dummy caching commutes past any public program run under `gameLazyLogImpl`. -/
theorem withCaching_dummy_list_commute_gameLazyLog {α β : Type}
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (ks : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) (st : LazyTotalState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (pLog : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    (f : α × (world.State × (LazyTotalState StmtIn U δ codec ×
      (challengeWordSpec StmtIn U δ codec).QueryCache ×
      QueryLog (ambient + targetSpec StmtIn U δ protocol))) → ProbComp β) :
    (do
      let c₁ ← dummyCacheList (wordSampler codec) ks oc
      let r ← (simulateQ (gameLazyLogImpl codec world.impl) program).run (a, (st, c₁, pLog))
      f r) =ᵈ
    (do
      let r ← (simulateQ (gameLazyLogImpl codec world.impl) program).run (a, (st, oc, pLog))
      let c₂ ← dummyCacheList (wordSampler codec) ks r.2.2.2.1
      f (r.1, (r.2.1, (r.2.2.1, c₂, r.2.2.2.2)))) := by
  induction program using OracleComp.inductionOn generalizing a st oc pLog f with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
    exact EvalDistEq.rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rcases t with n | q | q
    · simp only [gameLazyLogImpl, StateT.run_lift, bind_assoc, LawfulMonad.pure_bind]
      exact (EvalDistEq.bind_bind_swap _ _ _).trans
        (EvalDistEq.bind_right _ fun v => ih v a st oc pLog f)
    · simp only [gameLazyLogImpl, StateT.run_mk, bind_assoc, LawfulMonad.pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind_right _ fun z =>
        ih z.1 z.2 st oc
          (pLog ++ [(⟨.inl q, z.1⟩ : Sigma (ambient + targetSpec StmtIn U δ protocol))]) f
    · simp only [gameLazyLogImpl, StateT.run_mk, bind_assoc, LawfulMonad.pure_bind]
      exact (withCaching_dummy_list_commute_cachedLazyLog_step codec ks q st oc pLog
        (fun r => (simulateQ (gameLazyLogImpl codec world.impl) (next r.1)).run
          (a, r.2) >>= f)).trans
        (EvalDistEq.bind_right _ fun r => ih r.1 a r.2.1 r.2.2.1 r.2.2.2 f)

private theorem eagerLazyLog_dummy_commute {α β : Type}
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (client : α → QueryLog (ambient + targetSpec StmtIn U δ protocol) →
      OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) β)
    (ks : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
    (a' : world.State) (st' : LazyTotalState StmtIn U δ codec)
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (pLog' : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    (prog : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    (do
      let c₁ ← dummyCacheList (wordSampler codec) ks c
      let r ← (simulateQ (gameLazyLogImpl codec world.impl) prog).run (a', (st', c₁, pLog'))
      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
      pure y.1) =ᵈ
    (do
      let r ← (simulateQ (gameLazyLogImpl codec world.impl) prog).run (a', (st', c, pLog'))
      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
      pure y.1) := by
  refine (withCaching_dummy_list_commute_gameLazyLog codec world ks prog a' st' c pLog'
    (fun r => (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
      (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1) >>= fun y => pure y.1)).trans ?_
  refine EvalDistEq.bind_right _ fun r => ?_
  have h2 := (withCaching_dummy_list_commute_gen world (wordSampler codec) ks
    (client r.1 r.2.2.2.2) r.2.1 r.2.2.2.1
    (cachedWordSourceImpl codec world (wordSampler codec))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).bind_left fun y => pure y.1
  simp only [bind_assoc, LawfulMonad.pure_bind] at h2
  exact h2.trans (EvalDistEq.bind_right _ fun y => dummyCacheList_discard _ _ _ _)

/-- Replacing `gameEagerLazyLogImpl` by `gameLazyLogImpl` preserves the distribution of any
trailing `challengeWordSpec` client receiving `(x, pOcLog)` and dropping the final word cache. -/
theorem simulateQ_eagerLazyLog_client_evalDistEq {α β : Type}
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) (st : LazyTotalState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (pLog : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    (client : α → QueryLog (ambient + targetSpec StmtIn U δ protocol) →
      OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) β) :
    (do
      let r ← (simulateQ (gameEagerLazyLogImpl codec world.impl) program).run
        (a, (st, oc, pLog))
      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
      pure y.1) =ᵈ
    (do
      let r ← (simulateQ (gameLazyLogImpl codec world.impl) program).run (a, (st, oc, pLog))
      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
      pure y.1) := by
  induction program using OracleComp.inductionOn generalizing a st oc pLog with
  | pure x => exact EvalDistEq.rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    rcases t with n | q | q
    · dsimp only [gameEagerLazyLogImpl, gameLazyLogImpl]
      simp only [StateT.run_lift, bind_assoc, LawfulMonad.pure_bind]
      exact EvalDistEq.bind_right _ fun v => ih v a st oc pLog
    · dsimp only [gameEagerLazyLogImpl, gameLazyLogImpl]
      simp only [StateT.run_mk, bind_assoc, LawfulMonad.pure_bind]
      exact EvalDistEq.bind_right _ fun z =>
        ih z.1 z.2 st oc
          (pLog ++ [(⟨.inl q, z.1⟩ : Sigma (ambient + targetSpec StmtIn U δ protocol))])
    · dsimp only [gameEagerLazyLogImpl, gameLazyLogImpl]
      simp only [StateT.run_mk, bind_assoc, LawfulMonad.pure_bind]
      cases ha : st.aborted
      · rcases q with stmt | input | output
        · have heq : (cachedEagerLazyLogImpl codec (.inl stmt)).run (st, oc, pLog) =
              (cachedLazyLogImpl codec (.inl stmt)).run (st, oc, pLog) := by
            simp only [cachedEagerLazyLogImpl, cachedLazyLogImpl, StateT.run_mk, ha,
              Bool.false_eq_true, ite_false]
          rw [heq]
          exact EvalDistEq.bind_right _ fun p => ih p.1 a p.2.1 p.2.2.1 p.2.2.2
        · cases hpop : popLazyTailByInput st.wrapper.pending input with
          | some pair =>
            have heq : (cachedEagerLazyLogImpl codec (.inr (.inl input))).run (st, oc, pLog) =
                (cachedLazyLogImpl codec (.inr (.inl input))).run (st, oc, pLog) := by
              simp only [cachedEagerLazyLogImpl, cachedLazyLogImpl, StateT.run_mk, ha,
                Bool.false_eq_true, ite_false, hpop]
            rw [heq]
            exact EvalDistEq.bind_right _ fun p => ih p.1 a p.2.1 p.2.2.1 p.2.2.2
          | none =>
            cases hbt : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
                st.wrapper.table input with
            | err =>
              have heq : (cachedEagerLazyLogImpl codec (.inr (.inl input))).run (st, oc, pLog) =
                  (cachedLazyLogImpl codec (.inr (.inl input))).run (st, oc, pLog) := by
                simp only [cachedEagerLazyLogImpl, cachedLazyLogImpl, StateT.run_mk, ha,
                  Bool.false_eq_true, ite_false, hpop, hbt]
              rw [heq]
              exact EvalDistEq.bind_right _ fun p => ih p.1 a p.2.1 p.2.2.1 p.2.2.2
            | noResult =>
              have heq : (cachedEagerLazyLogImpl codec (.inr (.inl input))).run (st, oc, pLog) =
                  (cachedLazyLogImpl codec (.inr (.inl input))).run (st, oc, pLog) := by
                simp only [cachedEagerLazyLogImpl, cachedLazyLogImpl, StateT.run_mk, ha,
                  Bool.false_eq_true, ite_false, hpop, hbt]
              rw [heq]
              exact EvalDistEq.bind_right _ fun p => ih p.1 a p.2.1 p.2.2.1 p.2.2.2
            | some key =>
              by_cases hk0 : key.block = 0
              · simp only [cachedEagerLazyLogImpl, cachedLazyLogImpl, StateT.run_mk, ha,
                  Bool.false_eq_true, ite_false, hpop, hbt, hk0, ite_true, bind_assoc]
                refine EvalDistEq.bind_congr_of_support _ fun z0 hz0 => ?_
                have hdom0 := (queryCachedEntriesList_mono_dom codec _ _ _ _ hz0).2.2
                have hlat := queryCachedEntriesList_snd_eq_dummy codec (wordSampler codec)
                  key.stmt key.salt (laterEntries codec key.node 0) z0.2
                let ks := (laterEntries codec key.node 0).map fun e : RunEntry codec =>
                  (key.stmt, key.salt, e.node)
                cases hin : TraceTableOps.inlu st.wrapper.index.p input with
                | some out =>
                  dsimp only
                  simp only [LawfulMonad.pure_bind]
                  let stHit : LazyTotalState StmtIn U δ codec :=
                    { wrapper := { st.wrapper with
                        table := .forward input out :: st.wrapper.table }, aborted := false }
                  let pLog' := pLog ++ blockEntriesLog (ambient := ambient) codec z0.2
                    key.stmt key.salt (blockEntries codec key.node 0)
                  have hmid : (do
                      let z1 ← (queryCachedEntriesList codec (wordSampler codec)
                        key.stmt key.salt (laterEntries codec key.node 0)).run z0.2
                      let r ← (simulateQ (gameEagerLazyLogImpl codec world.impl) (next out)).run
                        (a, (stHit, z1.2, pLog ++ blockEntriesLog (ambient := ambient) codec z1.2
                          key.stmt key.salt (blockEntries codec key.node 0)))
                      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
                      pure y.1) =ᵈ
                    (do
                      let z1 ← (queryCachedEntriesList codec (wordSampler codec)
                        key.stmt key.salt (laterEntries codec key.node 0)).run z0.2
                      let r ← (simulateQ (gameLazyLogImpl codec world.impl) (next out)).run
                        (a, (stHit, z1.2, pLog'))
                      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
                      pure y.1) := by
                    refine EvalDistEq.bind_congr_of_support _ fun z1 hz1 => ?_
                    have hle1 := (queryCachedEntriesList_mono_dom codec _ _ _ _ hz1).1
                    dsimp only [pLog']
                    rw [blockEntriesLog_eq_of_le codec key.stmt key.salt
                      (blockEntries codec key.node 0) hdom0 hle1]
                    exact ih out a stHit z1.2 pLog'
                  refine hmid.trans ?_
                  have hdummy : (do
                      let z1 ← (queryCachedEntriesList codec (wordSampler codec)
                        key.stmt key.salt (laterEntries codec key.node 0)).run z0.2
                      let r ← (simulateQ (gameLazyLogImpl codec world.impl) (next out)).run
                        (a, (stHit, z1.2, pLog'))
                      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
                      pure y.1) =
                    (do
                      let c₁ ← dummyCacheList (wordSampler codec) ks z0.2
                      let r ← (simulateQ (gameLazyLogImpl codec world.impl) (next out)).run
                        (a, (stHit, c₁, pLog'))
                      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
                      pure y.1) := by rw [← hlat, bind_map_left]
                  rw [hdummy]
                  exact eagerLazyLog_dummy_commute codec world client ks a stHit z0.2 pLog'
                    (next out)
                | none =>
                  dsimp only
                  let pLog' := pLog ++ blockEntriesLog (ambient := ambient) codec z0.2
                    key.stmt key.salt (blockEntries codec key.node 0)
                  let stOf := fun pad cap =>
                    let w := mkZeroSt codec input key.stmt key.salt key.node
                      z0.1 st.wrapper.pending st.wrapper pad cap
                    ({ wrapper := w, aborted := false } : LazyTotalState StmtIn U δ codec)
                  have hmid :
                      ((queryCachedEntriesList codec (wordSampler codec)
                        key.stmt key.salt (laterEntries codec key.node 0)).run z0.2 >>= fun x =>
                      ((simulateQ (rawCachedWordSource codec (wordSampler codec))
                        (((emitLazyBlockZero codec input key.stmt key.salt key.node
                            z0.1 st.wrapper.pending).run st.wrapper).run)).run x.2 >>= fun x_1 =>
                      match x_1.1 with
                      | some (ans, w) =>
                        pure (ans, (({ wrapper := w, aborted := false } :
                          LazyTotalState StmtIn U δ codec), x_1.2,
                          pLog ++ blockEntriesLog (ambient := ambient) codec x.2
                            key.stmt key.salt (blockEntries codec key.node 0)))
                      | none =>
                        (simulateQ (rawCachedWordSource codec (wordSampler codec))
                          (LazyRun.fallback codec (.inr (.inl input)))).run x_1.2 >>= fun __x =>
                        pure (__x.1, (({ wrapper := st.wrapper, aborted := true } :
                          LazyTotalState StmtIn U δ codec), __x.2, pLog))) >>= fun p =>
                      (simulateQ (gameEagerLazyLogImpl codec world.impl) (next p.1)).run
                        (a, p.2) >>= fun r =>
                      (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1) >>= fun y =>
                      pure y.1) =ᵈ
                    (do
                      let z1 ← (queryCachedEntriesList codec (wordSampler codec)
                        key.stmt key.salt (laterEntries codec key.node 0)).run z0.2
                      let pad ← $ᵗ (Vector U (SpongeSize.R U -
                        (z0.1.take (SpongeSize.R U)).length))
                      let cap ← $ᵗ (Vector U (SpongeSize.C U))
                      let r ← (simulateQ (gameLazyLogImpl codec world.impl)
                        (next (mkZeroOut z0.1 pad cap))).run (a, (stOf pad cap, z1.2, pLog'))
                      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
                      pure y.1) := by
                    refine EvalDistEq.bind_congr_of_support _ fun z1 hz1 => ?_
                    have hle1 := (queryCachedEntriesList_mono_dom codec _ _ _ _ hz1).1
                    rw [run_emitLazyBlockZero]
                    dsimp only [pLog']
                    rw [blockEntriesLog_eq_of_le codec key.stmt key.salt
                      (blockEntries codec key.node 0) hdom0 hle1]
                    simp only [bind_assoc, LawfulMonad.pure_bind]
                    exact EvalDistEq.bind_right _ fun pad =>
                      EvalDistEq.bind_right _ fun cap => ih _ a _ z1.2 _
                  have hswap : (do
                        let z1 ← (queryCachedEntriesList codec (wordSampler codec)
                          key.stmt key.salt (laterEntries codec key.node 0)).run z0.2
                        let pad ← $ᵗ (Vector U (SpongeSize.R U -
                          (z0.1.take (SpongeSize.R U)).length))
                        let cap ← $ᵗ (Vector U (SpongeSize.C U))
                        let r ← (simulateQ (gameLazyLogImpl codec world.impl)
                          (next (mkZeroOut z0.1 pad cap))).run (a, (stOf pad cap, z1.2, pLog'))
                        let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                          (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
                        pure y.1) =ᵈ
                      (do
                        let pad ← $ᵗ (Vector U (SpongeSize.R U -
                          (z0.1.take (SpongeSize.R U)).length))
                        let cap ← $ᵗ (Vector U (SpongeSize.C U))
                        let c₁ ← dummyCacheList (wordSampler codec) ks z0.2
                        let r ← (simulateQ (gameLazyLogImpl codec world.impl)
                          (next (mkZeroOut z0.1 pad cap))).run (a, (stOf pad cap, c₁, pLog'))
                        let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                          (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
                        pure y.1) := by
                      have hl1 : (do
                          let z1 ← (queryCachedEntriesList codec (wordSampler codec)
                            key.stmt key.salt (laterEntries codec key.node 0)).run z0.2
                          let pad ← $ᵗ (Vector U (SpongeSize.R U -
                            (z0.1.take (SpongeSize.R U)).length))
                          let cap ← $ᵗ (Vector U (SpongeSize.C U))
                          let r ← (simulateQ (gameLazyLogImpl codec world.impl)
                            (next (mkZeroOut z0.1 pad cap))).run (a, (stOf pad cap, z1.2, pLog'))
                          let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                            (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
                          pure y.1) =
                        (do
                          let c₁ ← dummyCacheList (wordSampler codec) ks z0.2
                          let pad ← $ᵗ (Vector U (SpongeSize.R U -
                            (z0.1.take (SpongeSize.R U)).length))
                          let cap ← $ᵗ (Vector U (SpongeSize.C U))
                          let r ← (simulateQ (gameLazyLogImpl codec world.impl)
                            (next (mkZeroOut z0.1 pad cap))).run (a, (stOf pad cap, c₁, pLog'))
                          let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                            (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1)
                          pure y.1) := by rw [← hlat, bind_map_left]
                      rw [hl1]
                      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
                      refine EvalDistEq.bind_right _ fun pad => ?_
                      exact EvalDistEq.bind_bind_swap _ _ _
                  refine hmid.trans (hswap.trans ?_)
                  have htail := EvalDistEq.bind_right
                    ($ᵗ (Vector U (SpongeSize.R U - (z0.1.take (SpongeSize.R U)).length)))
                    fun pad => EvalDistEq.bind_right ($ᵗ (Vector U (SpongeSize.C U))) fun cap =>
                      eagerLazyLog_dummy_commute codec world client ks a (stOf pad cap) z0.2
                        pLog' (next (mkZeroOut z0.1 pad cap))
                  rw [run_emitLazyBlockZero]
                  simp only [bind_assoc, LawfulMonad.pure_bind]
                  exact htail
              · have heq : (cachedEagerLazyLogImpl codec (.inr (.inl input))).run (st, oc, pLog) =
                    (cachedLazyLogImpl codec (.inr (.inl input))).run (st, oc, pLog) := by
                  simp only [cachedEagerLazyLogImpl, cachedLazyLogImpl, StateT.run_mk, ha,
                    Bool.false_eq_true, ite_false, hpop, hbt, hk0, ite_false]
                rw [heq]
                exact EvalDistEq.bind_right _ fun p => ih p.1 a p.2.1 p.2.2.1 p.2.2.2
        · have heq : (cachedEagerLazyLogImpl codec (.inr (.inr output))).run (st, oc, pLog) =
              (cachedLazyLogImpl codec (.inr (.inr output))).run (st, oc, pLog) := by
            simp only [cachedEagerLazyLogImpl, cachedLazyLogImpl, StateT.run_mk, ha,
              Bool.false_eq_true, ite_false]
          rw [heq]
          exact EvalDistEq.bind_right _ fun p => ih p.1 a p.2.1 p.2.2.1 p.2.2.2
      · have heq : (cachedEagerLazyLogImpl codec q).run (st, oc, pLog) =
            (cachedLazyLogImpl codec q).run (st, oc, pLog) := by
          rcases q with _ | _ | _ <;>
            simp only [cachedEagerLazyLogImpl, cachedLazyLogImpl, StateT.run_mk, ha, ite_true]
        rw [heq]
        exact EvalDistEq.bind_right _ fun p => ih p.1 a p.2.1 p.2.2.1 p.2.2.2


end CleanCoupling

end Interactive.DuplexSponge.RunExtraction
