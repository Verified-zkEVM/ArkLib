/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyRunPackEquiv

/-!
# Soundness bound via the lazy original-oracle wrapper

Completes the distributional coupling from the run-packed `D2SQuery.totalImpl` to the lazy
original-oracle wrapper `LazyRun.totalImpl`:

1. `cachedPackImpl` couples step-for-step with `cachedEagerLazyGhostImpl` under `PackCacheRel`,
   `PendingInv`, and `samplePending`.
2. Projecting out the ghost packed cache `pc` recovers `cachedEagerLazyImpl`.
3. Under `PackCacheRel`, `wordViewProgram` on `packCodec` (mapped by `unpackView`) has the same
   output distribution as `wordViewProgram` on the original `codec`.
4. Chaining with `simulateQ_eagerLazy_client_evalDistEq` and the `packCodec` soundness chain
   yields `prEvent_soundnessProgram_duplexSpongeFiatShamir_le_lazyWordDirect` with zero
   `ChallengesAligned` hypothesis on the original codec.
-/

@[expose] public section

namespace Interactive.DuplexSponge.LazyRun

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage TraceTransform D2SQuery
open scoped NNReal ENNReal

section GhostAndCoupling

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Split a successful `readCachedEntriesList` along `xs ++ ys`. -/
theorem readCachedEntriesList_append_eq (codec : Codec protocol U)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (stmt : StmtIn) (salt : Vector U δ)
    (xs ys : List (RunEntry codec)) {units : List U}
    (hr : readCachedEntriesList codec oc stmt salt (xs ++ ys) = some units) :
    ∃ ux uy,
      readCachedEntriesList codec oc stmt salt xs = some ux ∧
      readCachedEntriesList codec oc stmt salt ys = some uy ∧
      ux ++ uy = units := by
  induction xs generalizing units with
  | nil => exact ⟨[], units, rfl, hr, rfl⟩
  | cons x xs ih =>
    dsimp only [List.cons_append, readCachedEntriesList] at hr ⊢
    cases hx : oc (stmt, salt, x.node) with
    | none => rw [hx] at hr; cases hr
    | some val =>
      rw [hx] at hr
      cases htl : readCachedEntriesList codec oc stmt salt (xs ++ ys) with
      | none => rw [htl] at hr; cases hr
      | some tl =>
        rw [htl] at hr
        dsimp only [Option.bind, Option.pure_def] at hr
        obtain ⟨ux, uy, hux, huy, happ⟩ := ih htl
        refine ⟨val.2.toList ++ ux, uy, ?_, huy, ?_⟩
        · rw [hux]; rfl
        · rw [List.append_assoc, happ]; exact Option.some.inj hr

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Compute `readCachedEntriesList` along `laterEntries codec q b` using `PackCacheRel`. -/
theorem readCachedEntriesList_later_eq (codec : Codec protocol U)
    {pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache}
    {oc : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hrel : PackCacheRel codec pc oc)
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    {w : Vector U ((packCodec protocol codec).challengeSize q)}
    (hpc : pc (stmt, salt, q) = some ((packCodec protocol codec).decode q w, w))
    (b : Nat) :
    ∃ u, readCachedEntriesList codec oc stmt salt (laterEntries codec q b) = some u ∧
      (laterEntries codec q b = [] ∨
        ∃ e es, laterEntries codec q b = e :: es ∧
          (b + 1) * SpongeSize.R U ≤ e.off ∧
          u.length = (packCodec protocol codec).challengeSize q - e.off) := by
  rcases hrel stmt salt q with ⟨hnone, _⟩ | ⟨w', hpc', hslices⟩
  · rw [hpc] at hnone; cases hnone
  · rw [hpc] at hpc'
    have hw : w' = w := (Prod.mk.inj (Option.some.inj hpc')).2.symm
    subst w'
    have hcont := packNodeEntries_contiguous protocol codec q
    have hsplit : ∀ {s t cut : Nat} {es : List (RunEntry codec)},
        RunEntry.Contiguous s es t →
        ∃ start, RunEntry.Contiguous start (es.filter fun e => decide (cut ≤ e.off)) t ∧
          (es.filter (fun e => decide (cut ≤ e.off)) = [] ∨
            ∃ e es', es.filter (fun e => decide (cut ≤ e.off)) = e :: es' ∧
              cut ≤ e.off ∧ start = e.off) := by
      intro s t cut es hc
      induction es generalizing s with
      | nil => exact ⟨s, hc, Or.inl rfl⟩
      | cons e rest ih =>
        obtain ⟨hoff, hrest⟩ := hc
        by_cases hcut : cut ≤ s
        · have hall : rest.filter (fun x => decide (cut ≤ x.off)) = rest :=
            List.filter_eq_self.mpr fun x hx =>
              decide_eq_true (by have := hrest.off_ge x hx; have := e.pos; omega)
          have he : decide (cut ≤ e.off) = true := decide_eq_true (by omega)
          refine ⟨s, ?_, Or.inr ⟨e, rest, by simp [he, hall], by omega, hoff.symm⟩⟩
          simp only [List.filter_cons, he, ite_true, hall]
          exact ⟨hoff, hrest⟩
        · have he : decide (cut ≤ e.off) = false := decide_eq_false (by omega)
          simp only [List.filter_cons, he, Bool.false_eq_true, ite_false]
          exact ih hrest
    obtain ⟨start, hsc, hcase⟩ := hsplit (cut := (b + 1) * SpongeSize.R U) hcont
    have hread := readCachedEntriesList_of_slices codec stmt salt w oc hsc fun e he =>
      hslices e (List.mem_filter.mp he).1
    refine ⟨w.toList.drop start, hread, ?_⟩
    rcases hcase with hnil | ⟨e, es, heq, hge, rfl⟩
    · exact Or.inl hnil
    · refine Or.inr ⟨e, es, heq, hge, ?_⟩
      simp only [List.length_drop, Vector.length_toList]

/-- Ghost-state cache update on a fresh packed node `q`. -/
def ghostCacheUpdate (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (units : List U) :
    (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache :=
  match pc (stmt, salt, q) with
  | some _ => pc
  | none =>
      if hlen : units.length = (packCodec protocol codec).challengeSize q then
        let w : Vector U ((packCodec protocol codec).challengeSize q) :=
          ⟨units.toArray, by simpa using hlen⟩
        pc.cacheQuery (stmt, salt, q) ((packCodec protocol codec).decode q w, w)
      else pc

/-- Single cached query step of `D2SQuery.totalImpl` on `packCodec`. -/
def cachedPackImpl (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (TotalState StmtIn U ×
        (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache) ProbComp) where
  toFun q := StateT.mk fun (state, pc) => do
    let ((ans, state'), pc') ←
      (simulateQ (rawCachedWordSource (packCodec protocol codec)
          (wordSampler (packCodec protocol codec)))
        ((D2SQuery.totalImpl (packCodec protocol codec) q).run state)).run pc
    pure (ans, (state', pc'))

/-- Ghost-state version of `cachedEagerLazyImpl`, recording the concatenated `packNode` word into
`pc` on each `block = 0` miss. It never reads `pc` to produce answers, tables, pending queues, or
`oc`. -/
def cachedEagerLazyGhostImpl (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))] :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache ×
        (challengeWordSpec StmtIn U δ codec).QueryCache) ProbComp) where
  toFun
  | .inl stmt => StateT.mk fun (st, pc, oc) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (fallback codec (.inl stmt))).run oc
      pure (ans, (st, pc, oc'))
    else
      let (res, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (((hash codec stmt).run st.wrapper).run)).run oc
      match res with
      | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, pc, oc'))
      | none =>
        let (ans, oc'') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (fallback codec (.inl stmt))).run oc'
        pure (ans, ({ st with aborted := true }, pc, oc''))
  | .inr (.inl input) => StateT.mk fun (st, pc, oc) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (fallback codec (.inr (.inl input)))).run oc
      pure (ans, (st, pc, oc'))
    else
      match popLazyTailByInput st.wrapper.pending input with
      | some (tail, rest) =>
        let (res, oc') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (((emitLazyBlock codec input tail.stmt tail.salt tail.packNode
                tail.block tail.carry rest).run st.wrapper).run)).run oc
        match res with
        | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, pc, oc'))
        | none =>
          let (ans, oc'') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (fallback codec (.inr (.inl input)))).run oc'
          pure (ans, ({ st with aborted := true }, pc, oc''))
      | none =>
        match backtrackSqueezeKey (δ := δ) (packCodec protocol codec) st.wrapper.table input with
        | .err =>
          let (ans, oc') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (fallback codec (.inr (.inl input)))).run oc
          pure (ans, ({ st with aborted := true }, pc, oc'))
        | .noResult =>
          let (res, oc') ←
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (((ordinaryForward codec input).run st.wrapper).run)).run oc
          match res with
          | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, pc, oc'))
          | none =>
            let (ans, oc'') ←
              (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (fallback codec (.inr (.inl input)))).run oc'
            pure (ans, ({ st with aborted := true }, pc, oc''))
        | .some key =>
          if key.block = 0 then
            let (u0, oc1) ←
              (queryCachedEntriesList codec (wordSampler codec)
                key.stmt key.salt (blockEntries codec key.node 0)).run oc
            let (u1, oc2) ←
              (queryCachedEntriesList codec (wordSampler codec)
                key.stmt key.salt (laterEntries codec key.node 0)).run oc1
            let pc' := ghostCacheUpdate codec pc key.stmt key.salt key.node (u0 ++ u1)
            match TraceTableOps.inlu st.wrapper.index.p input with
            | some out =>
              pure (out, ({ wrapper := { st.wrapper with
                table := .forward input out :: st.wrapper.table }, aborted := false }, pc', oc2))
            | none =>
              let (res, oc3) ←
                (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (((emitLazyBlockZero codec input key.stmt key.salt key.node
                      u0 st.wrapper.pending).run st.wrapper).run)).run oc2
              match res with
              | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, pc', oc3))
              | none =>
                let (ans, oc4) ←
                  (simulateQ (rawCachedWordSource codec (wordSampler codec))
                    (fallback codec (.inr (.inl input)))).run oc3
                pure (ans, ({ st with aborted := true }, pc', oc4))
          else
            let (res, oc') ←
              (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((ordinaryForward codec input).run st.wrapper).run)).run oc
            match res with
            | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, pc, oc'))
            | none =>
              let (ans, oc'') ←
                (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (fallback codec (.inr (.inl input)))).run oc'
              pure (ans, ({ st with aborted := true }, pc, oc''))
  | .inr (.inr output) => StateT.mk fun (st, pc, oc) => do
    if st.aborted then
      let (ans, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (fallback codec (.inr (.inr output)))).run oc
      pure (ans, (st, pc, oc'))
    else
      let (res, oc') ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (((inverse codec output).run st.wrapper).run)).run oc
      match res with
      | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, pc, oc'))
      | none =>
        let (ans, oc'') ←
          (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (fallback codec (.inr (.inr output)))).run oc'
        pure (ans, ({ st with aborted := true }, pc, oc''))

/-- Dropping the ghost packed cache `pc` from `cachedEagerLazyGhostImpl` recovers
`cachedEagerLazyImpl` identically in distribution. -/
theorem cachedEagerLazyGhostImpl_drop_step (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun r => (r.1, (r.2.1, r.2.2.2))) <$>
      (cachedEagerLazyGhostImpl codec q).run (st, pc, oc) =
    (cachedEagerLazyImpl codec q).run (st, oc) := by
  cases ha : st.aborted
  · rcases q with stmt | input | output
    · simp only [cachedEagerLazyGhostImpl, cachedEagerLazyImpl, eagerLazyTotalImpl,
        eagerLazyImpl, QueryImpl.mk_apply, StateT.run_mk, ha, Bool.false_eq_true, ite_false,
        simulateQ_bind, StateT.run_bind, _root_.map_bind, bind_assoc]
      refine bind_congr fun r => ?_
      rcases r with ⟨res, oc'⟩
      cases res <;> simp
    · simp only [cachedEagerLazyGhostImpl, cachedEagerLazyImpl, eagerLazyTotalImpl,
        eagerLazyImpl, eagerLazyForward, QueryImpl.mk_apply, StateT.run_mk, ha,
        Bool.false_eq_true, ite_false, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind]
      cases hp : popLazyTailByInput st.wrapper.pending input with
      | some pair =>
        simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind, bind_assoc]
        refine bind_congr fun r => ?_
        rcases r with ⟨res, oc'⟩
        cases res <;> simp
      | none =>
        cases hb : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
            st.wrapper.table input with
        | err => simp [abort]
        | noResult =>
          simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind, bind_assoc]
          refine bind_congr fun r => ?_
          rcases r with ⟨res, oc'⟩
          cases res <;> simp
        | some key =>
          by_cases hk0 : key.block = 0
          · simp only [hk0, ite_true, StateT.run_bind, OptionT.run_bind, Option.elimM,
              simulateQ_bind, run_ogRoute_queryBlockEntries, bind_map_left, Option.elim_some,
              _root_.map_bind, bind_assoc]
            refine bind_congr fun z0 => bind_congr fun z1 => ?_
            cases hin : TraceTableOps.inlu st.wrapper.index.p input with
            | some out => simp
            | none =>
              simp only [
                _root_.map_bind]
              refine bind_congr fun r => ?_
              rcases r with ⟨res, oc3⟩
              cases res <;> simp
          · simp only [hk0, ite_false, simulateQ_bind, StateT.run_bind, _root_.map_bind,
              bind_assoc]
            refine bind_congr fun r => ?_
            rcases r with ⟨res, oc'⟩
            cases res <;> simp
    · simp only [cachedEagerLazyGhostImpl, cachedEagerLazyImpl, eagerLazyTotalImpl,
        eagerLazyImpl, QueryImpl.mk_apply, StateT.run_mk, ha, Bool.false_eq_true, ite_false,
        simulateQ_bind, StateT.run_bind, _root_.map_bind, bind_assoc]
      refine bind_congr fun r => ?_
      rcases r with ⟨res, oc'⟩
      cases res <;> simp
  · rcases q with _ | _ | _ <;>
      simp [cachedEagerLazyGhostImpl, cachedEagerLazyImpl, eagerLazyTotalImpl, ha,
        Functor.map_map]

/-- Dropping the ghost packed cache `pc` across any public program recovers
`cachedEagerLazyImpl`. -/
theorem simulateQ_cachedEagerLazyGhost_drop {α : Type}
    (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (fun r => (r.1, (r.2.1, (r.2.2.1, r.2.2.2.2)))) <$>
      (simulateQ (gameImpl world.impl (cachedEagerLazyGhostImpl codec)) program).run
        (a, (st, pc, oc)) =
    (simulateQ (gameImpl world.impl (cachedEagerLazyImpl codec)) program).run (a, (st, oc)) := by
  induction program using OracleComp.inductionOn generalizing a st pc oc with
  | pure x => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, _root_.map_bind]
    rcases t with n | q | q
    · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_lift, bind_assoc,
        LawfulMonad.pure_bind]
      exact bind_congr fun v => by
        change _ = (simulateQ (gameImpl world.impl (cachedEagerLazyImpl codec)) (next v)).run
          (a, (st, oc))
        exact ih v a st pc oc
    · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, bind_assoc,
        LawfulMonad.pure_bind]
      exact bind_congr fun z : ambient.Range q × world.State => by
        change _ = (simulateQ (gameImpl world.impl (cachedEagerLazyImpl codec)) (next z.1)).run
          (z.2, (st, oc))
        exact ih z.1 z.2 st pc oc
    · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, bind_assoc,
        LawfulMonad.pure_bind]
      have hd := cachedEagerLazyGhostImpl_drop_step codec q st pc oc
      rw [← hd, bind_map_left]
      exact bind_congr fun r => by
        change _ = (simulateQ (gameImpl world.impl (cachedEagerLazyImpl codec)) (next r.1)).run
          (a, (r.2.1, r.2.2.2))
        exact ih r.1 a r.2.1 r.2.2.1 r.2.2.2

/-- Coupled invariant relating packed and ghost eager-lazy wrapper states. -/
def GhostRel (codec : Codec protocol U)
    (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) : Prop :=
  PackCacheRel codec pc oc ∧ PendingInv codec pc oc st.wrapper.pending

/-- Convert a ghost lazy state and a sampled rate-only pending list into a packed `TotalState`. -/
def toPackState {codec : Codec protocol U} (st : LazyTotalState StmtIn U δ codec)
    (pend : List (RateOnlyCacheEntry (U := U))) : TotalState StmtIn U :=
  { wrapper := { table := st.wrapper.table, pending := pend }, aborted := st.aborted }

omit [∀ n, SampleableType (Vector U n)] in
/-- `GhostRel` is preserved when sampling a fresh block-0 packed node. -/
theorem GhostRel.insert_fresh (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    {st : LazyTotalState StmtIn U δ codec}
    {pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache}
    {oc : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hrel : GhostRel codec st pc oc)
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (w : Vector U ((packCodec protocol codec).challengeSize q))
    (hpcNone : pc (stmt, salt, q) = none) :
    let pc' := pc.cacheQuery (stmt, salt, q) ((packCodec protocol codec).decode q w, w)
    let oc' := (packNodeEntries protocol codec q).foldl (fun c e =>
      if hle : e.off - 0 + codec.challengeSize e.node ≤
          (packCodec protocol codec).challengeSize q - 0 then
        let sl := (w.extract (e.off - 0) (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
        c.cacheQuery (stmt, salt, e.node) (codec.decode e.node sl, sl)
      else c) oc
    PackCacheRel codec pc' oc' ∧ PendingInv codec pc' oc' st.wrapper.pending :=
  ⟨PackCacheRel.insert codec hrel.1 stmt salt q w,
   PendingInv.insert_fresh codec hrel.2 stmt salt q w hpcNone⟩

section StepCoupling

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Helper: `readCachedEntriesList` along `entries` with `cache` matches `ghostCacheUpdate`
when `pc` is already populated. -/
theorem ghostCacheUpdate_of_some (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (val : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).Range (stmt, salt, q))
    (hpc : pc (stmt, salt, q) = some val) (units : List U) :
    ghostCacheUpdate codec pc stmt salt q units = pc := by
  simp [ghostCacheUpdate, hpc]

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Helper: `ghostCacheUpdate` on a fresh packed node `q` with exact length `totalLen`. -/
theorem ghostCacheUpdate_of_none (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    (w : Vector U ((packCodec protocol codec).challengeSize q))
    (hpc : pc (stmt, salt, q) = none) :
    ghostCacheUpdate codec pc stmt salt q w.toList =
      pc.cacheQuery (stmt, salt, q) ((packCodec protocol codec).decode q w, w) := by
  have hlen : w.toList.length = (packCodec protocol codec).challengeSize q := by simp
  have hw : (⟨w.toList.toArray, by rw [List.size_toArray, Vector.length_toList]⟩ :
      Vector U ((packCodec protocol codec).challengeSize q)) = w := by
    apply Vector.toArray_inj.mp
    simp [Vector.toList]
  dsimp only [ghostCacheUpdate]
  rw [hpc, dite_eq_left hlen]
  simp only [hw]

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Helper: `readCachedEntriesList` on `blockEntries 0` and `laterEntries 0` when `pc` already
caches `q`. -/
theorem readCached_zero_of_cached (codec : Codec protocol U)
    {pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache}
    {oc : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hrel : PackCacheRel codec pc oc)
    (stmt : StmtIn) (salt : Vector U δ)
    (q : ChallengeNode plainRoles (packSpec protocol codec))
    {w : Vector U ((packCodec protocol codec).challengeSize q)}
    (hpc : pc (stmt, salt, q) = some ((packCodec protocol codec).decode q w, w)) :
    ∃ u0 u1,
      readCachedEntriesList codec oc stmt salt (blockEntries codec q 0) = some u0 ∧
      readCachedEntriesList codec oc stmt salt (laterEntries codec q 0) = some u1 ∧
      u0 ++ u1 = w.toList ∧
      (SpongeSize.R U < (packCodec protocol codec).challengeSize q →
        SpongeSize.R U ≤ u0.length) := by
  rcases hrel stmt salt q with ⟨hnone, _⟩ | ⟨w', hpc', hslices⟩
  · rw [hpc] at hnone; cases hnone
  · rw [hpc] at hpc'
    have hw : w' = w := (Prod.mk.inj (Option.some.inj hpc')).2.symm
    subst w'
    have hcont := packNodeEntries_contiguous protocol codec q
    have hall := readCachedEntriesList_of_slices codec stmt salt w oc hcont hslices
    rw [List.drop_zero, ← blockEntries_zero_append_later codec q] at hall
    obtain ⟨u0, u1, hu0, hu1, happ⟩ := readCachedEntriesList_append_eq codec oc stmt salt _ _ hall
    refine ⟨u0, u1, hu0, hu1, happ, fun hlt => ?_⟩
    have hcont' : RunEntry.Contiguous 0 (blockEntries codec q 0 ++ laterEntries codec q 0)
        ((packCodec protocol codec).challengeSize q) := by
      rwa [blockEntries_zero_append_later codec q]
    have hge := readCachedEntriesList_prefix_ge_of_later codec oc stmt salt (cut := SpongeSize.R U)
      hcont' (fun e he => by simpa only [Nat.zero_add, Nat.one_mul] using
        (List.mem_filter.mp he).2 |> of_decide_eq_true) hu0
    rcases hge with hnil | hlen
    · rw [hnil] at hu1
      simp only [readCachedEntriesList, Option.some.injEq] at hu1
      subst hu1
      rw [List.append_nil] at happ
      have := congrArg List.length happ
      simp only [Vector.length_toList] at this
      omega
    · simpa only [Nat.sub_zero] using hlen

omit [DecidableEq StmtIn] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Helper: `PendingInv` is preserved when removing an entry via `popLazyTailByInput`. -/
private theorem popLazyTailByInput_mem (codec : Codec protocol U)
    {ls : List (LazyTailEntry StmtIn U δ codec)}
    {input : CanonicalSpongeState U} {hit : LazyTailEntry StmtIn U δ codec}
    {rest : List (LazyTailEntry StmtIn U δ codec)}
    (hp : popLazyTailByInput ls input = some (hit, rest)) :
    hit ∈ ls ∧ ∀ l ∈ rest, l ∈ ls := by
  induction ls generalizing hit rest with
  | nil => simp [popLazyTailByInput] at hp
  | cons x xs ih =>
    simp only [popLazyTailByInput] at hp
    split at hp
    · cases hp
      exact ⟨List.mem_cons_self .., fun l hl => List.mem_cons_of_mem _ hl⟩
    · cases hxs : popLazyTailByInput xs input with
      | none => rw [hxs] at hp; cases hp
      | some pair =>
        rcases pair with ⟨hit', rest'⟩
        rw [hxs] at hp
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, hrestEq⟩ := hp
        obtain ⟨hh, hr⟩ := ih hxs
        exact ⟨List.mem_cons_of_mem _ hh, fun l hl => by
          rw [← hrestEq] at hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hr l hl')⟩

/-- Helper: `run_emitLazyBlock_tail` evaluates `emitLazyBlock` at a pending tail whose block
entries are already cached in `oc`. -/
private theorem run_emitLazyBlock_cached (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (stmt : StmtIn) (salt : Vector U δ)
    (packNode : ChallengeNode plainRoles (packSpec protocol codec))
    (block : Nat) (carry : List U) (pendingBase : List (LazyTailEntry StmtIn U δ codec))
    (st : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    {queried : List U}
    (hread : readCachedEntriesList codec oc stmt salt (blockEntries codec packNode block) =
      some queried) :
    (simulateQ (rawCachedWordSource codec (wordSampler codec))
      (((emitLazyBlock codec input stmt salt packNode block carry pendingBase).run st).run)).run
      oc =
    (do
      let buf := carry ++ queried
      let head := buf.take (SpongeSize.R U)
      let pad ← $ᵗ (Vector U (SpongeSize.R U - head.length))
      have hlen : (head ++ pad.toList).length = SpongeSize.R U := by
        have hle := List.length_take_le (SpongeSize.R U) buf
        simp only [List.length_append, Vector.length_toList]
        exact Nat.add_sub_of_le hle
      let rate : Vector U (SpongeSize.R U) := ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩
      let cap ← $ᵗ (Vector U (SpongeSize.C U))
      let output := d2sSynthesisState rate cap
      let totalLen := (packCodec protocol codec).challengeSize packNode
      let pend :=
        if (block + 1) * SpongeSize.R U < totalLen then
          let entry : LazyTailEntry StmtIn U δ codec :=
            ⟨output, stmt, salt, packNode, block + 1, buf.drop (SpongeSize.R U)⟩
          if block = 0 then pendingBase ++ [entry] else entry :: pendingBase
        else pendingBase
      pure (some (output,
        { table := .forward input output :: st.table, pending := pend }), oc)) := by
  simp only [emitLazyBlock, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
    OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind, Option.elim_some,
    simulateQ_bind, simulateQ_pure, run_ogRoute_queryBlockEntries,
    queryCachedEntriesList_of_cached codec (wordSampler codec) stmt salt _ oc hread,
    run_ogRoute_sample, bind_map_left]

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Helper: running `D2SQuery.consumeTail` on a rate-only tail with `blocks = block :: rest`. -/
private theorem run_consumeTail_of_blocks (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (input : CanonicalSpongeState U) (blocks : List (Vector U (SpongeSize.R U)))
    (tail : RateOnlyTail (U := U)) (htail : RateOnlyTail.ofBlocks? blocks = some tail)
    (restPend : List (RateOnlyCacheEntry (U := U)))
    (st : D2SQuery.State StmtIn U)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache) :
    (simulateQ (rawCachedWordSource (packCodec protocol codec)
        (wordSampler (packCodec protocol codec)))
      (((D2SQuery.consumeTail (packCodec protocol codec) input tail restPend).run st).run)).run
      pc =
    (match blocks with
    | [] => pure (some (input, st), pc)
    | rate :: rest => do
      let cap ← $ᵗ (Vector U (SpongeSize.C U))
      let out := d2sSynthesisState rate cap
      let pend := match RateOnlyTail.ofBlocks? rest with
        | none => restPend
        | some t => ⟨out, t⟩ :: restPend
      pure (some (out, { table := .forward input out :: st.table, pending := pend }), pc)) := by
  have hsample : ∀ n, (simulateQ (rawCachedWordSource (packCodec protocol codec)
        (wordSampler (packCodec protocol codec)))
      (((D2SQuery.sample (δ := δ) (packCodec protocol codec) n).run st).run)).run pc =
      (fun v => (some (v, st), pc)) <$> ($ᵗ (Vector U n)) := fun n => by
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
  cases blocks with
  | nil => simp [RateOnlyTail.ofBlocks?] at htail
  | cons rate rest =>
    cases hrest : RateOnlyTail.ofBlocks? rest with
    | none =>
      have : rest = [] := by
        cases rest with
        | nil => rfl
        | cons r rs => simp [RateOnlyTail.ofBlocks?] at hrest
      subst this
      simp only [RateOnlyTail.ofBlocks?, Option.some.injEq] at htail
      subst htail
      simp only [D2SQuery.consumeTail, materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry,
        materializeRateOnlyTail, RateOnlyTail.advance?, RateOnlyTail.ofBlocks?,
        StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, OptionT.run_bind,
        OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind,
        simulateQ_pure, hsample, bind_map_left, Option.map_none]
    | some t =>
      cases rest with
      | nil => simp [RateOnlyTail.ofBlocks?] at hrest
      | cons r rs =>
        simp only [RateOnlyTail.ofBlocks?, Option.some.injEq] at htail hrest
        subst htail
        simp only [D2SQuery.consumeTail, materializePoppedRateOnlyTail,
          materializeRateOnlyCacheEntry, materializeRateOnlyTail, RateOnlyTail.advance?,
          StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, OptionT.run_bind,
          OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind,
          simulateQ_pure, hsample, bind_map_left, RateOnlyTail.ofBlocks?, Option.map_some]

omit [SpongeUnit U] in
/-- Helper: `ordinaryForward`, `hash`, `inverse`, and `fallback` depend only on `table` (not on
`pending` or caches). -/
theorem run_fallback_eq (codec : Codec protocol U)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (rawCachedWordSource codec (wordSampler codec)) (fallback codec q)).run oc =
      (fun ans => (ans, oc)) <$>
        (match q with
         | .inl _ => $ᵗ (Vector U (SpongeSize.C U))
         | .inr (.inl _) => $ᵗ (Vector U (SpongeSize.N U))
         | .inr (.inr _) => $ᵗ (Vector U (SpongeSize.N U))) := by
  rcases q with _ | _ | _ <;>
    exact QueryImpl.Stateful.simulateQ_liftComp_run_of_query _
      (fun n c'' => by
        change (simulateQ (rawCachedWordSource codec (wordSampler codec)) (query
          (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n))).run c'' = _
        rw [simulateQ_HasQuery_query]; rfl) _ oc

omit [SpongeUnit U] [DecidableEq U] [∀ n, SampleableType (Vector U n)] in
/-- Helper: `RateOnlyTail.ofBlocks?` succeeds iff the list is nonempty. -/
private theorem ofBlocks?_eq_some_iff {xs : List (Vector U (SpongeSize.R U))} :
    (∃ t, RateOnlyTail.ofBlocks? xs = some t) ↔ xs ≠ [] := by
  cases xs with
  | nil => simp [RateOnlyTail.ofBlocks?]
  | cons x xs => simp [RateOnlyTail.ofBlocks?]

omit [SpongeUnit U] [DecidableEq U] in
/-- Helper: `sampleRates count units` produces a list of length `count`. -/
theorem sampleRates_length (count : Nat) (units : List U)
    {xs : List (Vector U (SpongeSize.R U))}
    (hx : xs ∈ support (sampleRates count units)) :
    xs.length = count := by
  induction count generalizing units xs with
  | zero =>
    simp only [sampleRates, support_pure, Set.mem_singleton_iff] at hx
    subst hx; rfl
  | succ c ih =>
    simp only [sampleRates, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨_, _, rest, hrest, rfl⟩ := hx
    simp [ih _ hrest]

/-- Helper: `sampleOnePending` on a `block` whose `packNode` is in `pc` with `(b + 1) * R < len`
yields `ofBlocks? blocks = some tail` and `blocks = rate :: rest`. -/
theorem run_cachedPack_pop_some (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    {st : LazyTotalState StmtIn U δ codec}
    {pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache}
    {oc : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (hrel : GhostRel codec st pc oc)
    (input : CanonicalSpongeState U)
    (tail : LazyTailEntry StmtIn U δ codec)
    (rest : List (LazyTailEntry StmtIn U δ codec))
    (hp : popLazyTailByInput st.wrapper.pending input = some (tail, rest)) :
    (do
      let ph ← sampleOnePending codec pc tail
      let pr ← samplePending codec pc rest
      let res ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
          (wordSampler (packCodec protocol codec)))
        (((D2SQuery.consumeTail (packCodec protocol codec) input ph.tail pr).run
          ⟨st.wrapper.table, pr⟩).run)).run pc
      match res.1 with
      | some (ans, w) => pure (ans, ({ wrapper := w, aborted := false }, res.2))
      | none =>
        let fb ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
            (wordSampler (packCodec protocol codec)))
          (D2SQuery.fallback (packCodec protocol codec) (.inr (.inl input)))).run res.2
        pure (fb.1, ({ wrapper := ⟨st.wrapper.table, pr⟩, aborted := true }, fb.2))) =ᵈ
    (do
      let (res, oc') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((emitLazyBlock codec input tail.stmt tail.salt tail.packNode
          tail.block tail.carry rest).run st.wrapper).run)).run oc
      match res with
      | some (ans, w) =>
        let p' ← samplePending codec pc w.pending
        pure (ans, (toPackState { wrapper := w, aborted := false } p', pc))
      | none =>
        let fb ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (fallback codec (.inr (.inl input)))).run oc'
        let p' ← samplePending codec pc st.wrapper.pending
        pure (fb.1, (toPackState { st with aborted := true } p', pc))) := by
  obtain ⟨hhit, hrest⟩ := popLazyTailByInput_mem codec hp
  obtain ⟨hb1, hlt, w, hpcW, tailUnits, hreadLater, happCarry⟩ := hrel.2 tail hhit
  have hsplitEntries :
      blockEntries codec tail.packNode tail.block ++
        laterEntries codec tail.packNode tail.block =
      laterEntries codec tail.packNode (tail.block - 1) := by
    have := blockEntries_succ_append_later codec tail.packNode (tail.block - 1)
    rwa [Nat.sub_add_cancel hb1] at this
  rw [← hsplitEntries] at hreadLater
  obtain ⟨uBlk, uLat, huBlk, huLat, huApp⟩ :=
    readCachedEntriesList_append_eq codec oc tail.stmt tail.salt _ _ hreadLater
  have hbufApp : (tail.carry ++ uBlk) ++ uLat = w.toList.drop (tail.block * SpongeSize.R U) := by
    rw [List.append_assoc, huApp, happCarry]
  have hfull : uLat = [] ∨ SpongeSize.R U ≤ (tail.carry ++ uBlk).length := by
    cases hlat : laterEntries codec tail.packNode tail.block with
    | nil =>
      rw [hlat] at huLat
      simp only [readCachedEntriesList, Option.some.injEq] at huLat
      exact Or.inl huLat.symm
    | cons eLat esLat =>
      have hne : laterEntries codec tail.packNode tail.block ≠ [] := by simp [hlat]
      have hpcRes := readCachedEntriesList_later_eq codec hrel.1 tail.stmt tail.salt
        tail.packNode hpcW tail.block
      obtain ⟨uLat', huLat', hcase⟩ := hpcRes
      rw [huLat] at huLat'
      have huEq : uLat' = uLat := Option.some.inj huLat'.symm
      subst huEq
      rcases hcase with hnil | ⟨e', es', heq, hge, hlenLat⟩
      · exact absurd hnil hne
      · have hlenApp := congrArg List.length hbufApp
        simp only [List.length_append, List.length_drop, Vector.length_toList] at hlenApp
        have heMem : e' ∈ packNodeEntries protocol codec tail.packNode := by
          have : e' ∈ laterEntries codec tail.packNode tail.block := by rw [heq]; simp
          exact (List.mem_filter.mp this).1
        have heLe := contiguous_end_le_total
          (packNodeEntries_contiguous protocol codec tail.packNode) e' heMem
        have hePos := e'.pos
        have hmul : (tail.block + 1) * SpongeSize.R U =
            tail.block * SpongeSize.R U + SpongeSize.R U := by ring
        have hsub1 : uLat'.length ≤
            (packCodec protocol codec).challengeSize tail.packNode -
              (tail.block + 1) * SpongeSize.R U := by
          rw [hlenLat]
          exact Nat.sub_le_sub_left hge _
        have hsub2 : (packCodec protocol codec).challengeSize tail.packNode -
            (tail.block + 1) * SpongeSize.R U =
            (packCodec protocol codec).challengeSize tail.packNode -
              tail.block * SpongeSize.R U - SpongeSize.R U := by
          rw [hmul, Nat.sub_sub]
        have hsum1 : (tail.carry ++ uBlk).length + uLat'.length =
            (packCodec protocol codec).challengeSize tail.packNode -
              tail.block * SpongeSize.R U := by
          simpa only [List.length_append, List.length_drop, Vector.length_toList] using hlenApp
        right
        omega
  have hcount : 1 ≤ Lookahead.numBlocks (U := U)
      ((packCodec protocol codec).challengeSize tail.packNode) - tail.block := by
    have := (succ_lt_numBlocks_iff (U := U)
      ((packCodec protocol codec).challengeSize tail.packNode) (tail.block - 1)).mpr
      (by rwa [Nat.sub_add_cancel hb1])
    rw [Nat.sub_add_cancel hb1] at this
    omega
  have hrateSplit := sampleRates_tail_split
    (Lookahead.numBlocks (U := U) ((packCodec protocol codec).challengeSize tail.packNode) -
      tail.block)
    (tail.carry ++ uBlk) uLat (w.toList.drop (tail.block * SpongeSize.R U))
    hcount hbufApp hfull
  rw [run_emitLazyBlock_cached codec input tail.stmt tail.salt tail.packNode tail.block
    tail.carry rest st.wrapper oc huBlk]
  unfold sampleOnePending
  simp only [hpcW, hrateSplit, bind_assoc, LawfulMonad.pure_bind]
  refine EvalDistEq.bind_right _ fun pad => ?_
  have hlenR : ((tail.carry ++ uBlk).take (SpongeSize.R U) ++ pad.toList).length =
      SpongeSize.R U := by
    have hle := List.length_take_le (SpongeSize.R U) (tail.carry ++ uBlk)
    simp only [List.length_append, Vector.length_toList]
    exact Nat.add_sub_of_le hle
  let rate : Vector U (SpongeSize.R U) :=
    ⟨((tail.carry ++ uBlk).take (SpongeSize.R U) ++ pad.toList).toArray, by simp [hlenR]⟩
  have hdrop : (tail.carry ++ uBlk).drop (SpongeSize.R U) ++ uLat =
      w.toList.drop ((tail.block + 1) * SpongeSize.R U) := by
    rcases hfull with rfl | hgeR
    · rw [List.append_nil] at hbufApp ⊢
      rw [hbufApp, List.drop_drop]
      congr 1; ring
    · rw [← List.drop_append_of_le_length hgeR, hbufApp, List.drop_drop]
      congr 1; ring
  have hneIff : Lookahead.numBlocks (U := U)
      ((packCodec protocol codec).challengeSize tail.packNode) - tail.block - 1 ≠ 0 ↔
      (tail.block + 1) * SpongeSize.R U <
        (packCodec protocol codec).challengeSize tail.packNode := by
    rw [← succ_lt_numBlocks_iff (U := U)]
    omega
  have hstepL : (do
      let tailRest ← sampleRates
        (Lookahead.numBlocks (U := U) ((packCodec protocol codec).challengeSize tail.packNode) -
          tail.block - 1)
        ((tail.carry ++ uBlk).drop (SpongeSize.R U) ++ uLat)
      let pr ← samplePending codec pc rest
      let r ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
          (wordSampler (packCodec protocol codec)))
        (((D2SQuery.consumeTail (packCodec protocol codec) input
          (match RateOnlyTail.ofBlocks? (rate :: tailRest) with
           | some t => t
           | none => ⟨Vector.replicate (SpongeSize.R U) 0, []⟩) pr).run
          ⟨st.wrapper.table, pr⟩).run)).run pc
      match r.1 with
      | some (ans, w) =>
          pure (ans, ((⟨w, false⟩ : TotalState StmtIn U), r.2))
      | none =>
        let fb ← (simulateQ (rawCachedWordSource (packCodec protocol codec)
            (wordSampler (packCodec protocol codec)))
          (D2SQuery.fallback (packCodec protocol codec) (.inr (.inl input)))).run r.2
        pure (fb.1, ((⟨⟨st.wrapper.table, pr⟩, true⟩ : TotalState StmtIn U), fb.2))) =ᵈ
    (do
      let cap ← $ᵗ (Vector U (SpongeSize.C U))
      let out := d2sSynthesisState rate cap
      let tailRest ← sampleRates
        (Lookahead.numBlocks (U := U) ((packCodec protocol codec).challengeSize tail.packNode) -
          tail.block - 1)
        ((tail.carry ++ uBlk).drop (SpongeSize.R U) ++ uLat)
      let pr ← samplePending codec pc rest
      let pend : List (RateOnlyCacheEntry (U := U)) :=
        match RateOnlyTail.ofBlocks? tailRest with
        | none => pr
        | some t => ⟨out, t⟩ :: pr
      pure (out, ((⟨⟨.forward input out :: st.wrapper.table, pend⟩, false⟩ :
        TotalState StmtIn U), pc))) := by
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _)
    refine EvalDistEq.bind_right _ fun tailRest => ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _)
    refine EvalDistEq.bind_right _ fun pr => ?_
    have htr : RateOnlyTail.ofBlocks? (rate :: tailRest) =
        some (match RateOnlyTail.ofBlocks? (rate :: tailRest) with
          | some t => t
          | none => ⟨Vector.replicate (SpongeSize.R U) 0, []⟩) := by
      simp [RateOnlyTail.ofBlocks?]
    rw [run_consumeTail_of_blocks codec input (rate :: tailRest) _ htr pr _ pc]
    simp only [bind_assoc, LawfulMonad.pure_bind]
    exact EvalDistEq.rfl
  refine (EvalDistEq.bind_bind_swap _ (samplePending codec pc rest) _).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine hstepL.trans ?_
  refine EvalDistEq.bind_right _ fun cap => ?_
  have hb0 : ¬tail.block = 0 := by omega
  by_cases hmore : (tail.block + 1) * SpongeSize.R U <
      (packCodec protocol codec).challengeSize tail.packNode
  · simp only [hmore, hb0, ite_true, ite_false, samplePending, sampleOnePending, hpcW,
      bind_assoc, LawfulMonad.pure_bind]
    have hsubEq : Lookahead.numBlocks (U := U)
        ((packCodec protocol codec).challengeSize tail.packNode) - tail.block - 1 =
        Lookahead.numBlocks (U := U)
          ((packCodec protocol codec).challengeSize tail.packNode) - (tail.block + 1) := by omega
    rw [hsubEq, hdrop]
    refine EvalDistEq.bind_congr_of_support _ fun tailRest htr => ?_
    have hne : tailRest ≠ [] := fun h => by
      have hlen := sampleRates_length _ _ (h ▸ htr)
      simp only [List.length_nil] at hlen
      exact (hneIff.mpr hmore) hlen.symm
    cases tailRest with
    | nil => exact absurd rfl hne
    | cons r rs =>
      simp only [RateOnlyTail.ofBlocks?, toPackState]
      refine EvalDistEq.bind_right _ fun pr => EvalDistEq.rfl
  · simp only [hmore, ite_false]
    have hzero : Lookahead.numBlocks (U := U)
        ((packCodec protocol codec).challengeSize tail.packNode) - tail.block - 1 = 0 := by
      exact not_not.mp (hneIff.not.mpr hmore)
    rw [hzero, sampleRates, LawfulMonad.pure_bind]
    simp only [RateOnlyTail.ofBlocks?, toPackState]
    exact EvalDistEq.rfl

/-- One step of `cachedPackImpl` couples in distribution with `cachedEagerLazyGhostImpl`,
maintaining `GhostRel` on every support element. -/
theorem cachedEagerLazyGhostImpl_preserves_ghostRel (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hrel : GhostRel codec st pc oc)
    {r : (duplexSpongeOracle StmtIn U).Range q ×
      (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache ×
        (challengeWordSpec StmtIn U δ codec).QueryCache)}
    (hr : r ∈ support ((cachedEagerLazyGhostImpl codec q).run (st, pc, oc))) :
    GhostRel codec r.2.1 r.2.2.1 r.2.2.2 := by
  have hfb_pres : ∀ (st' : LazyTotalState StmtIn U δ codec)
      (pc' : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
      (oc' : (challengeWordSpec StmtIn U δ codec).QueryCache)
      (q' : (duplexSpongeOracle StmtIn U).Domain)
      (h : GhostRel codec st' pc' oc')
      {z : (duplexSpongeOracle StmtIn U).Range q' ×
        (challengeWordSpec StmtIn U δ codec).QueryCache},
      z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (fallback codec q')).run oc') →
      GhostRel codec st' pc' z.2 := by
    intro st' pc' oc' q' h z hz
    rw [run_fallback_eq] at hz
    rw [_root_.support_map] at hz
    obtain ⟨ans, _, heq⟩ := hz
    cases heq
    exact h
  have hord_pres : ∀ (st' : LazyTotalState StmtIn U δ codec)
      (pc' : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
      (oc' : (challengeWordSpec StmtIn U δ codec).QueryCache)
      (input : CanonicalSpongeState U)
      (h : GhostRel codec st' pc' oc')
      {res : Option (CanonicalSpongeState U × LazyState StmtIn U δ codec) ×
        (challengeWordSpec StmtIn U δ codec).QueryCache},
      res ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((ordinaryForward codec input).run st'.wrapper).run)).run oc') →
      res.2 = oc' ∧ ∀ ans w, res.1 = some (ans, w) → w.pending = st'.wrapper.pending := by
    intro st' pc' oc' input h res hres
    unfold ordinaryForward at hres
    cases hin : TraceTableOps.inlu st'.wrapper.index.p input with
    | some out =>
      simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        OptionT.run_pure, LawfulMonad.pure_bind,
        simulateQ_pure, support_pure, Set.mem_singleton_iff] at hres
      cases hres
      exact ⟨rfl, fun _ _ heq => by cases heq; rfl⟩
    | none =>
      simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind,
        Option.elim_some, simulateQ_bind, simulateQ_pure, run_ogRoute_sample, bind_map_left,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
      obtain ⟨out, _, heq⟩ := hres
      cases heq
      exact ⟨rfl, fun _ _ h => by cases h; rfl⟩
  cases ha : st.aborted
  · rcases q with stmt | input | output
    · simp only [cachedEagerLazyGhostImpl, QueryImpl.mk_apply, StateT.run_mk, ha,
        Bool.false_eq_true, ite_false, mem_support_bind_iff] at hr
      obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
      have hoc : oc' = oc ∧ ∀ ans w, res = some (ans, w) → w.pending = st.wrapper.pending := by
        unfold hash at hres
        cases hin : TraceTableOps.inlu st.wrapper.index.h stmt with
        | some cap =>
          simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            OptionT.run_pure, LawfulMonad.pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hres
          cases hres; exact ⟨rfl, fun _ _ heq => by cases heq; rfl⟩
        | none =>
          simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind,
            Option.elim_some, simulateQ_bind, simulateQ_pure, run_ogRoute_sample, bind_map_left,
            mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
          obtain ⟨cap, _, heq⟩ := hres
          cases heq
          exact ⟨rfl, fun _ _ h => by cases h; rfl⟩
      cases res with
      | some p =>
        simp only [support_pure, Set.mem_singleton_iff] at hr'
        subst hr'
        exact ⟨hoc.1 ▸ hrel.1, by rw [hoc.1, hoc.2 _ _ rfl]; exact hrel.2⟩
      | none =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
        obtain ⟨fb, hfb, rfl⟩ := hr'
        exact hfb_pres _ _ _ _ ⟨hoc.1 ▸ hrel.1, hoc.1 ▸ hrel.2⟩ hfb
    · simp only [cachedEagerLazyGhostImpl, QueryImpl.mk_apply, StateT.run_mk, ha,
        Bool.false_eq_true, ite_false] at hr
      cases hp : popLazyTailByInput st.wrapper.pending input with
      | some pair =>
        rcases pair with ⟨tail, rest⟩
        simp only [hp, mem_support_bind_iff] at hr
        obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
        obtain ⟨hhit, hrestMem⟩ := popLazyTailByInput_mem codec hp
        obtain ⟨hb1, hlt, w, hpcW, tailUnits, hreadLater, happCarry⟩ := hrel.2 tail hhit
        have hsplitEntries :
            blockEntries codec tail.packNode tail.block ++
              laterEntries codec tail.packNode tail.block =
            laterEntries codec tail.packNode (tail.block - 1) := by
          have := blockEntries_succ_append_later codec tail.packNode (tail.block - 1)
          rwa [Nat.sub_add_cancel hb1] at this
        rw [← hsplitEntries] at hreadLater
        obtain ⟨uBlk, uLat, huBlk, huLat, huApp⟩ :=
          readCachedEntriesList_append_eq codec oc tail.stmt tail.salt _ _ hreadLater
        rw [run_emitLazyBlock_cached codec input tail.stmt tail.salt tail.packNode tail.block
          tail.carry rest st.wrapper oc huBlk] at hres
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
        obtain ⟨pad, _, cap, _, heq⟩ := hres
        cases heq
        simp only [support_pure, Set.mem_singleton_iff] at hr'
        subst hr'
        refine ⟨hrel.1, fun l hl => ?_⟩
        have hb0 : ¬tail.block = 0 := by omega
        by_cases hmore : (tail.block + 1) * SpongeSize.R U <
            (packCodec protocol codec).challengeSize tail.packNode
        · simp only [hmore, hb0, ite_true, ite_false, List.mem_cons] at hl
          rcases hl with rfl | hlRest
          · refine ⟨by dsimp only; omega, hmore, w, hpcW, uLat, ?_, ?_⟩
            · simpa only [Nat.add_sub_cancel] using huLat
            · have hbufApp : (tail.carry ++ uBlk) ++ uLat =
                  w.toList.drop (tail.block * SpongeSize.R U) := by
                rw [List.append_assoc, huApp, happCarry]
              have hfull : uLat = [] ∨ SpongeSize.R U ≤ (tail.carry ++ uBlk).length := by
                cases hlat : laterEntries codec tail.packNode tail.block with
                | nil =>
                  rw [hlat] at huLat
                  simp only [readCachedEntriesList, Option.some.injEq] at huLat
                  exact Or.inl huLat.symm
                | cons eLat esLat =>
                  have hpcRes := readCachedEntriesList_later_eq codec hrel.1 tail.stmt tail.salt
                    tail.packNode hpcW tail.block
                  obtain ⟨uLat', huLat', hcase⟩ := hpcRes
                  rw [huLat] at huLat'
                  have huEq : uLat' = uLat := Option.some.inj huLat'.symm
                  subst huEq
                  rcases hcase with hnil | ⟨e', _, heq', hge, hlenLat⟩
                  · rw [hlat] at hnil; cases hnil
                  · have hlenApp := congrArg List.length hbufApp
                    simp only [List.length_append, List.length_drop, Vector.length_toList]
                      at hlenApp
                    have heMem : e' ∈ packNodeEntries protocol codec tail.packNode := by
                      have : e' ∈ laterEntries codec tail.packNode tail.block := by rw [heq']; simp
                      exact (List.mem_filter.mp this).1
                    have heLe := contiguous_end_le_total
                      (packNodeEntries_contiguous protocol codec tail.packNode) e' heMem
                    have hePos := e'.pos
                    have hmul : (tail.block + 1) * SpongeSize.R U =
                        tail.block * SpongeSize.R U + SpongeSize.R U := by ring
                    have hsub1 : uLat'.length ≤
                        (packCodec protocol codec).challengeSize tail.packNode -
                          (tail.block + 1) * SpongeSize.R U := by
                      rw [hlenLat]
                      exact Nat.sub_le_sub_left hge _
                    have hsub2 : (packCodec protocol codec).challengeSize tail.packNode -
                        (tail.block + 1) * SpongeSize.R U =
                        (packCodec protocol codec).challengeSize tail.packNode -
                          tail.block * SpongeSize.R U - SpongeSize.R U := by
                      rw [hmul, Nat.sub_sub]
                    have hsum1 : (tail.carry ++ uBlk).length + uLat'.length =
                        (packCodec protocol codec).challengeSize tail.packNode -
                          tail.block * SpongeSize.R U := by
                      simpa only [List.length_append, List.length_drop, Vector.length_toList]
                        using hlenApp
                    right; omega
              dsimp only
              rcases hfull with hnilU | hgeR
              · rw [hnilU, List.append_nil] at hbufApp ⊢
                rw [hbufApp, List.drop_drop]; congr 1; ring
              · rw [← List.drop_append_of_le_length hgeR, hbufApp, List.drop_drop]; congr 1; ring
          · exact hrel.2 l (hrestMem l hlRest)
        · simp only [hmore, ite_false] at hl
          exact hrel.2 l (hrestMem l hl)
      | none =>
        simp only [hp] at hr
        cases hb : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
            st.wrapper.table input with
        | err =>
          simp only [hb, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
          obtain ⟨fb, hfb, rfl⟩ := hr
          exact hfb_pres _ _ _ _ hrel hfb
        | noResult =>
          simp only [hb, mem_support_bind_iff] at hr
          obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
          obtain ⟨hoc, hpend⟩ := hord_pres st pc oc input hrel hres
          cases res with
          | some p =>
            simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'
            exact ⟨hoc ▸ hrel.1, by rw [hoc, hpend _ _ rfl]; exact hrel.2⟩
          | none =>
            simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
            obtain ⟨fb, hfb, rfl⟩ := hr'
            exact hfb_pres _ _ _ _ (by rw [show oc' = oc from hoc]; exact hrel) hfb
        | some key =>
          simp only [hb] at hr
          by_cases hk0 : key.block = 0
          · simp only [hk0, ite_true, mem_support_bind_iff] at hr
            obtain ⟨⟨u0, oc1⟩, hu0, ⟨u1, oc2⟩, hu1, hr'⟩ := hr
            have hpostRel : ∃ w : Vector U ((packCodec protocol codec).challengeSize key.node),
                ghostCacheUpdate codec pc key.stmt key.salt key.node (u0 ++ u1)
                  (key.stmt, key.salt, key.node) =
                  some ((packCodec protocol codec).decode key.node w, w) ∧
                u0 ++ u1 = w.toList ∧
                GhostRel codec st
                  (ghostCacheUpdate codec pc key.stmt key.salt key.node (u0 ++ u1)) oc2 ∧
                (SpongeSize.R U < (packCodec protocol codec).challengeSize key.node →
                  SpongeSize.R U ≤ u0.length) ∧
                readCachedEntriesList codec oc2 key.stmt key.salt
                  (laterEntries codec key.node 0) = some u1 := by
              rcases hrel.1 key.stmt key.salt key.node with ⟨hnone, hnoneO⟩ | ⟨w, hpcW, hslices⟩
              · have happ := queryCachedEntriesList_append codec (wordSampler codec)
                  key.stmt key.salt (blockEntries codec key.node 0)
                  (laterEntries codec key.node 0) oc
                rw [blockEntries_zero_append_later codec key.node] at happ
                have hmem : (u0 ++ u1, oc2) ∈ support
                    ((queryCachedEntriesList codec (wordSampler codec) key.stmt key.salt
                      (packNodeEntries protocol codec key.node)).run oc) := by
                  rw [happ]
                  exact (mem_support_bind_iff _ _ _).mpr ⟨(u0, oc1), hu0,
                    (mem_support_bind_iff _ _ _).mpr ⟨(u1, oc2), hu1, by simp⟩⟩
                have hfresh := queryCachedEntriesList_fresh_evalDistEq codec key.stmt key.salt
                  (packNodeEntries protocol codec key.node)
                  (packNodeEntries_contiguous protocol codec key.node)
                  (packNodeEntries_nodup protocol codec key.node) oc hnoneO
                rw [support_eq_of_evalDistEq hfresh, _root_.support_map] at hmem
                obtain ⟨w', _, heq⟩ := hmem
                have hlen0 : (packCodec protocol codec).challengeSize key.node - 0 =
                    (packCodec protocol codec).challengeSize key.node := Nat.sub_zero _
                let w : Vector U ((packCodec protocol codec).challengeSize key.node) :=
                  w'.cast hlen0
                have hpair := Prod.mk.inj heq
                have huEq : u0 ++ u1 = w.toList := by simpa [w] using hpair.1.symm
                have hoc2Eq : oc2 = (packNodeEntries protocol codec key.node).foldl (fun c e =>
                    if hle : e.off - 0 + codec.challengeSize e.node ≤
                        (packCodec protocol codec).challengeSize key.node - 0 then
                      let sl := (w.extract (e.off - 0)
                        (e.off - 0 + codec.challengeSize e.node)).cast (by omega)
                      c.cacheQuery (key.stmt, key.salt, e.node) (codec.decode e.node sl, sl)
                    else c) oc := by simpa [w] using hpair.2.symm
                have hpcEq := ghostCacheUpdate_of_none codec pc key.stmt key.salt key.node w hnone
                rw [← huEq] at hpcEq
                have hins0 := GhostRel.insert_fresh codec hrel key.stmt key.salt key.node w hnone
                have hreadAll := readCachedEntriesList_of_slices codec key.stmt key.salt w oc2
                  (packNodeEntries_contiguous protocol codec key.node)
                  (by
                    rcases hins0.1 key.stmt key.salt key.node with ⟨hn, _⟩ | ⟨w2, h2, hs⟩
                    · erw [QueryCache.cacheQuery_self] at hn; cases hn
                    · erw [QueryCache.cacheQuery_self] at h2
                      have hw2 : w2 = w := (Prod.mk.inj (Option.some.inj h2)).2.symm
                      subst w2; exact hoc2Eq ▸ hs)
                have hins : GhostRel codec st
                    (ghostCacheUpdate codec pc key.stmt key.salt key.node (u0 ++ u1)) oc2 := by
                  rw [hpcEq, hoc2Eq]; exact hins0
                rw [List.drop_zero, ← blockEntries_zero_append_later codec key.node] at hreadAll
                obtain ⟨u0', u1', hu0', hu1', happ'⟩ :=
                  readCachedEntriesList_append_eq codec oc2 key.stmt key.salt _ _ hreadAll
                have hlen0' : u0.length = u0'.length := by
                  have h1 : ∃ t, RunEntry.Contiguous 0 (blockEntries codec key.node 0) t ∧
                      RunEntry.Contiguous t (laterEntries codec key.node 0)
                        ((packCodec protocol codec).challengeSize key.node) := by
                    have hsplit : ∀ {s tot : Nat} (xs ys : List (RunEntry codec)),
                        RunEntry.Contiguous s (xs ++ ys) tot →
                        ∃ t, RunEntry.Contiguous s xs t ∧ RunEntry.Contiguous t ys tot := by
                      intro s tot xs ys hc
                      induction xs generalizing s with
                      | nil => exact ⟨s, rfl, hc⟩
                      | cons e es ih =>
                        obtain ⟨hoff, hrest⟩ := hc
                        obtain ⟨t, ht1, ht2⟩ := ih hrest
                        exact ⟨t, ⟨hoff, ht1⟩, ht2⟩
                    have hc := packNodeEntries_contiguous protocol codec key.node
                    rw [← blockEntries_zero_append_later codec key.node] at hc
                    exact hsplit _ _ hc
                  obtain ⟨t, ht1, _⟩ := h1
                  have hl' := readCachedEntriesList_length_eq codec oc2 key.stmt key.salt ht1 hu0'
                  have hu0_eq : u0.length = t - 0 := by
                    clear * - hu0 ht1
                    have hlenQ : ∀ (s t : Nat) (es : List (RunEntry codec))
                        (c : (challengeWordSpec StmtIn U δ codec).QueryCache) {u c'},
                        RunEntry.Contiguous s es t →
                        (u, c') ∈ support ((queryCachedEntriesList codec (wordSampler codec)
                          key.stmt key.salt es).run c) →
                        u.length = t - s := by
                      intro s t es c u c' hc hm
                      induction es generalizing s c u c' with
                      | nil =>
                        change s = t at hc; subst hc
                        simp only [queryCachedEntriesList, StateT.run_pure, support_pure,
                          Set.mem_singleton_iff] at hm
                        have := (Prod.mk.inj hm).1; subst this; simp
                      | cons e es ih =>
                        obtain ⟨hoff, hrest⟩ := hc
                        simp only [queryCachedEntriesList, StateT.run_bind, mem_support_bind_iff]
                          at hm
                        obtain ⟨⟨⟨_, ve⟩, c₁⟩, _, hrest_m⟩ := hm
                        simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
                          support_pure, Set.mem_singleton_iff] at hrest_m
                        obtain ⟨⟨tl, c₂⟩, htl, heq⟩ := hrest_m
                        obtain ⟨rfl, _⟩ := Prod.mk.inj heq
                        have := ih _ _ hrest htl
                        have := contiguous_start_le_total hrest
                        simp only [List.length_append, Vector.length_toList]; omega
                    exact hlenQ _ _ _ _ ht1 hu0
                  omega
                have hsplitEq : u0 = u0' ∧ u1 = u1' :=
                  List.append_inj (huEq.trans happ'.symm) hlen0'
                refine ⟨w, by rw [hpcEq]; exact QueryCache.cacheQuery_self _ _ _, huEq, hins,
                  fun hlt => ?_, by rw [hsplitEq.2]; exact hu1'⟩
                have hcont' : RunEntry.Contiguous 0
                    (blockEntries codec key.node 0 ++ laterEntries codec key.node 0)
                    ((packCodec protocol codec).challengeSize key.node) := by
                  exact blockEntries_zero_append_later codec key.node ▸
                    packNodeEntries_contiguous protocol codec key.node
                have hge := readCachedEntriesList_prefix_ge_of_later codec oc2 key.stmt key.salt
                  (cut := SpongeSize.R U) hcont' (fun e he => by
                    simpa only [Nat.zero_add, Nat.one_mul] using
                      of_decide_eq_true (List.mem_filter.mp he).2) hu0'
                rcases hge with hnil | hlenGe
                · rw [hnil] at hu1'
                  simp only [readCachedEntriesList, Option.some.injEq] at hu1'
                  subst hu1'; rw [List.append_nil] at happ'
                  have := congrArg List.length happ'; simp only [Vector.length_toList] at this
                  omega
                · rw [hsplitEq.1]; simpa only [Nat.sub_zero] using hlenGe
              · obtain ⟨u0', u1', hu0', hu1', happ', hge⟩ :=
                  readCached_zero_of_cached codec hrel.1 key.stmt key.salt key.node hpcW
                rw [queryCachedEntriesList_of_cached codec _ _ _ _ _ hu0', support_pure,
                  Set.mem_singleton_iff] at hu0
                cases hu0
                rw [queryCachedEntriesList_of_cached codec _ _ _ _ _ hu1', support_pure,
                  Set.mem_singleton_iff] at hu1
                cases hu1
                rw [ghostCacheUpdate_of_some codec pc _ _ _ _ hpcW]
                exact ⟨w, hpcW, happ', hrel, hge, hu1'⟩
            obtain ⟨w, hpcW', huApp, hrel', hgeR, hreadLat⟩ := hpostRel
            cases hin : TraceTableOps.inlu st.wrapper.index.p input with
            | some out =>
              simp only [hin, support_pure, Set.mem_singleton_iff] at hr'
              subst hr'; exact hrel'
            | none =>
              simp only [hin, mem_support_bind_iff] at hr'
              obtain ⟨⟨res, oc3⟩, hres, hr''⟩ := hr'
              rw [run_emitLazyBlockZero] at hres
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
              obtain ⟨pad, _, cap, _, heq⟩ := hres
              cases heq
              simp only [support_pure, Set.mem_singleton_iff] at hr''
              subst hr''
              refine ⟨hrel'.1, fun l hl => ?_⟩
              dsimp only [mkZeroSt] at hl
              by_cases hmore : SpongeSize.R U < (packCodec protocol codec).challengeSize key.node
              · simp only [hmore, ite_true, List.mem_append, List.mem_singleton] at hl
                rcases hl with hlOld | rfl
                · exact hrel'.2 l hlOld
                · refine ⟨le_rfl, by simpa using hmore, w, hpcW', u1, hreadLat, ?_⟩
                  rw [← List.drop_append_of_le_length (hgeR hmore), huApp, Nat.one_mul]
              · simp only [hmore, ite_false] at hl
                exact hrel'.2 l hl
          · simp only [hk0, ite_false, mem_support_bind_iff] at hr
            obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
            obtain ⟨hoc, hpend⟩ := hord_pres st pc oc input hrel hres
            cases res with
            | some p =>
              simp only [support_pure, Set.mem_singleton_iff] at hr'; subst hr'
              exact ⟨hoc ▸ hrel.1, by rw [hoc, hpend _ _ rfl]; exact hrel.2⟩
            | none =>
              simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
              obtain ⟨fb, hfb, rfl⟩ := hr'
              exact hfb_pres _ _ _ _ (by rw [show oc' = oc from hoc]; exact hrel) hfb
    · simp only [cachedEagerLazyGhostImpl, QueryImpl.mk_apply, StateT.run_mk, ha,
        Bool.false_eq_true, ite_false, mem_support_bind_iff] at hr
      obtain ⟨⟨res, oc'⟩, hres, hr'⟩ := hr
      have hoc : oc' = oc ∧ ∀ ans w, res = some (ans, w) → w.pending = st.wrapper.pending := by
        unfold inverse at hres
        cases hin : TraceTableOps.outlu st.wrapper.index.p output with
        | some inp =>
          simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            OptionT.run_pure, LawfulMonad.pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hres
          cases hres; exact ⟨rfl, fun _ _ heq => by cases heq; rfl⟩
        | none =>
          simp only [hin, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            OptionT.run_bind, OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind,
            Option.elim_some, simulateQ_bind, simulateQ_pure, run_ogRoute_sample, bind_map_left,
            mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
          obtain ⟨inp, _, heq⟩ := hres
          cases heq; exact ⟨rfl, fun _ _ h => by cases h; rfl⟩
      cases res with
      | some p =>
        simp only [support_pure, Set.mem_singleton_iff] at hr'
        subst hr'
        exact ⟨hoc.1 ▸ hrel.1, by rw [hoc.1, hoc.2 _ _ rfl]; exact hrel.2⟩
      | none =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr'
        obtain ⟨fb, hfb, rfl⟩ := hr'
        exact hfb_pres _ _ _ _ ⟨hoc.1 ▸ hrel.1, hoc.1 ▸ hrel.2⟩ hfb
  · rcases q with stmt | input | output <;>
    · simp only [cachedEagerLazyGhostImpl, QueryImpl.mk_apply, StateT.run_mk, ha, ite_true,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨fb, hfb, rfl⟩ := hr
      exact hfb_pres _ _ _ _ hrel hfb

end StepCoupling

end GhostAndCoupling

end Interactive.DuplexSponge.LazyRun
