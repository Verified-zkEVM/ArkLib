/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeProverReplay
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyRunCoupling

/-!
# Distributional equivalence between packed D2SQuery and the lazy original-oracle wrapper

Couples the eager run-packed `D2SQuery.totalImpl (packCodec protocol codec)` with the lazy
original-oracle wrapper `LazyRun.totalImpl codec` in two small hops:

1. **Pack ↔ Eager-Lazy (with ghost `pc`).** Introduce `eagerLazyForward`, which is identical to
   `LazyRun.forward` except that on `block = 0` it also queries `laterEntries codec q 0` as a
   dummy cache fill. Keeping the packed cache `pc` as ghost state, `PackCacheRel` and
   `PendingInv` hold after every query step, and `samplePending` reproduces the exact rate-block
   queue of `D2SQuery.totalImpl (packCodec protocol codec)`.
2. **Eager-Lazy ↔ Lazy.** Drop the ghost `pc` and commute the dummy `laterEntries` cache fills
   past the remainder of the adversary and any subsequent `wordCodec` client using
   `withCaching_dummy_list_commute_gen`, then discard them with `dummyCacheList_discard`.

Combined with `dsfsSoundnessCore_eq_pack`, `prEvent_idealProgram_le_historyGame`, and
`prEvent_historySoundness_le_nativeWordDirect` on `packCodec`, this yields
`prEvent_soundnessProgram_duplexSpongeFiatShamir_le_lazyWordDirect` with zero `ChallengesAligned`
assumption on the original codec.
-/

@[expose] public section

namespace Interactive.DuplexSponge.LazyRun

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage TraceTransform D2SQuery
open scoped NNReal ENNReal

section Helpers

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

omit [SpongeSize U] [SpongeUnit U] in
/-- A contiguous slice read from `cache` has exact length `total - start`. -/
theorem readCachedEntriesList_length_eq (codec : Codec protocol U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (stmt : StmtIn) (salt : Vector U δ) {start total : Nat}
    {entries : List (RunEntry codec)} (hc : RunEntry.Contiguous start entries total)
    {units : List U}
    (hr : readCachedEntriesList codec cache stmt salt entries = some units) :
    units.length = total - start := by
  induction entries generalizing start units with
  | nil =>
    change start = total at hc
    subst start
    simp only [readCachedEntriesList, Option.some.injEq] at hr
    subst hr
    simp
  | cons e rest ih =>
    obtain ⟨hoff, hrest⟩ := hc
    dsimp only [readCachedEntriesList] at hr
    cases hce : cache (stmt, salt, e.node) with
    | none => rw [hce] at hr; cases hr
    | some val =>
      rw [hce] at hr
      cases htl : readCachedEntriesList codec cache stmt salt rest with
      | none => rw [htl] at hr; cases hr
      | some tl =>
        rw [htl] at hr
        dsimp only [Option.bind, Option.pure_def] at hr
        have heq := Option.some.inj hr
        subst heq
        have htlLen := ih hrest htl
        have hle := contiguous_start_le_total hrest
        simp only [List.length_append, Vector.length_toList, htlLen]
        omega

omit [SpongeUnit U] in
/-- Splitting one rate block off `sampleRates` when `remUnits` either is empty or starts after a
full block of length `R`. -/
theorem sampleRates_tail_split [∀ n, SampleableType (Vector U n)]
    (count : Nat) (buf remUnits units : List U)
    (hcount : 1 ≤ count) (happ : buf ++ remUnits = units)
    (hfull : remUnits = [] ∨ SpongeSize.R U ≤ buf.length) :
    sampleRates count units = (do
      let head := buf.take (SpongeSize.R U)
      let pad ← $ᵗ (Vector U (SpongeSize.R U - head.length))
      have hlen : (head ++ pad.toList).length = SpongeSize.R U := by
        have hle := List.length_take_le (SpongeSize.R U) buf
        simp only [List.length_append, Vector.length_toList]
        exact Nat.add_sub_of_le hle
      let block : Vector U (SpongeSize.R U) :=
        ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩
      let rest ← sampleRates (count - 1) (buf.drop (SpongeSize.R U) ++ remUnits)
      pure (block :: rest)) := by
  cases count with
  | zero => omega
  | succ c =>
    rcases hfull with rfl | hge
    · rw [List.append_nil] at happ
      subst happ
      simp only [sampleRates, Nat.add_sub_cancel, List.append_nil]
    · subst happ
      have ht : List.take (SpongeSize.R U) (buf ++ remUnits) = List.take (SpongeSize.R U) buf :=
        List.take_append_of_le_length hge
      have hd : List.drop (SpongeSize.R U) (buf ++ remUnits) =
          List.drop (SpongeSize.R U) buf ++ remUnits :=
        List.drop_append_of_le_length hge
      have haux : ∀ (h₁ h₂ : List U) (heq : h₁ = h₂)
          (h1le : h₁.length ≤ SpongeSize.R U) (h2le : h₂.length ≤ SpongeSize.R U),
          (do
            let pad ← $ᵗ (Vector U (SpongeSize.R U - h₁.length))
            let rest ← sampleRates c (List.drop (SpongeSize.R U) buf ++ remUnits)
            have hlen : (h₁ ++ pad.toList).length = SpongeSize.R U := by
              simp only [List.length_append, Vector.length_toList]; omega
            pure ((⟨(h₁ ++ pad.toList).toArray, by simpa using hlen⟩ :
              Vector U (SpongeSize.R U)) :: rest)) =
          (do
            let pad ← $ᵗ (Vector U (SpongeSize.R U - h₂.length))
            let rest ← sampleRates c (List.drop (SpongeSize.R U) buf ++ remUnits)
            have hlen : (h₂ ++ pad.toList).length = SpongeSize.R U := by
              simp only [List.length_append, Vector.length_toList]; omega
            pure ((⟨(h₂ ++ pad.toList).toArray, by simpa using hlen⟩ :
              Vector U (SpongeSize.R U)) :: rest)) := by
        rintro h₁ _ rfl _ _; rfl
      simp only [sampleRates, Nat.add_sub_cancel, hd]
      exact haux _ _ ht (List.length_take_le _ _) (List.length_take_le _ _)

/-- Sampling private coins through `rawCachedWordSource` leaves the cache untouched. -/
theorem run_ogRoute_sample [DecidableEq StmtIn] [DecidableEq U]
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [∀ n, SampleableType (Vector U n)]
    (codec : Codec protocol U) (n : Nat)
    (st : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (rawCachedWordSource codec (wordSampler codec))
      (((sample (δ := δ) codec n).run st).run)).run oc =
      (fun v => (some (v, st), oc)) <$> ($ᵗ (Vector U n)) := by
  have hlift : (((sample (δ := δ) codec n).run st).run) =
      (fun v => some (v, st)) <$>
        liftComp ($ᵗ (Vector U n)) (challengeWordSpec StmtIn U δ codec + unifSpec) := by
    change (StateT.run (StateT.lift (OptionT.lift (liftComp ($ᵗ (Vector U n))
      (challengeWordSpec StmtIn U δ codec + unifSpec))) :
      Run StmtIn U δ codec (Vector U n)) st).run = _
    simp only [StateT.run_lift, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
      Option.elimM, bind_assoc, LawfulMonad.pure_bind, Option.elim_some, map_eq_pure_bind]
  rw [hlift, simulateQ_map, StateT.run_map,
    QueryImpl.Stateful.simulateQ_liftComp_run_of_query
      (rawCachedWordSource codec (wordSampler codec))
      (fun m c => by
        change (simulateQ (rawCachedWordSource codec (wordSampler codec))
          (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr m))).run c = _
        rw [simulateQ_HasQuery_query]
        rfl),
    Functor.map_map]

/-- Running `queryBlockEntries` through `rawCachedWordSource` runs `queryCachedEntriesList`. -/
theorem run_ogRoute_queryBlockEntries [DecidableEq StmtIn] [DecidableEq U]
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [∀ n, SampleableType (Vector U n)]
    (codec : Codec protocol U) (stmt : StmtIn) (salt : Vector U δ)
    (entries : List (RunEntry codec)) (st : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (rawCachedWordSource codec (wordSampler codec))
      (((queryBlockEntries codec stmt salt entries).run st).run)).run oc =
      (fun z => (some (z.1, st), z.2)) <$>
        (queryCachedEntriesList codec (wordSampler codec) stmt salt entries).run oc := by
  induction entries generalizing oc with
  | nil =>
    simp [queryBlockEntries, queryCachedEntriesList]
  | cons e rest ih =>
    have hq : (simulateQ (rawCachedWordSource codec (wordSampler codec))
        (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
          (.inl (stmt, salt, e.node)))).run oc =
        ((wordSampler codec).withCaching (stmt, salt, e.node)).run oc := by
      rw [simulateQ_HasQuery_query]
      rfl
    have hstep : (((queryBlockEntries codec stmt salt (e :: rest)).run st).run) =
        ((query (spec := challengeWordSpec StmtIn U δ codec + unifSpec)
          (.inl (stmt, salt, e.node)) : OGSource StmtIn U δ codec _) >>= fun p =>
          ((queryBlockEntries codec stmt salt rest).run st).run >>= fun r =>
            pure (r.elim none fun x => some (p.2.toList ++ x.1, x.2))) := by
      simp only [queryBlockEntries, StateT.run_bind, StateT.run_lift, OptionT.run_bind,
        OptionT.run_lift, Option.elimM, bind_assoc, LawfulMonad.pure_bind,
        Option.elim_some]
      refine bind_congr fun ⟨_, word⟩ => ?_
      simp only [StateT.run_bind, OptionT.run_bind, Option.elimM, StateT.run_pure,
        OptionT.run_pure]
      refine bind_congr fun r => ?_
      cases r <;> rfl
    rw [hstep, simulateQ_bind, StateT.run_bind, hq]
    simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, ih,
      queryCachedEntriesList, _root_.map_bind, bind_map_left, Option.elim_some]
    refine bind_congr fun ⟨⟨_, w⟩, c₁⟩ => ?_
    simp only [StateT.run_bind, StateT.run_pure, _root_.map_bind, LawfulApplicative.map_pure]

omit [SpongeSize U] [SpongeUnit U] in
/-- A contiguous list starting at `s` with non-empty `later` starting at `cut` satisfies
`units.length = cut - s` when `prefix ++ later = es`. -/
theorem readCachedEntriesList_prefix_ge_of_later (codec : Codec protocol U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (stmt : StmtIn) (salt : Vector U δ) {s t cut : Nat}
    {pref later : List (RunEntry codec)}
    (hc : RunEntry.Contiguous s (pref ++ later) t)
    (hlater : ∀ e ∈ later, cut ≤ e.off)
    {units : List U}
    (hr : readCachedEntriesList codec cache stmt salt pref = some units) :
    later = [] ∨ cut - s ≤ units.length := by
  induction pref generalizing s units with
  | nil =>
    cases later with
    | nil => exact Or.inl rfl
    | cons e es =>
      have hge := hlater e (List.mem_cons_self ..)
      have hoff : e.off = s := hc.1
      exact Or.inr (by omega)
  | cons e rest ih =>
    obtain ⟨hoff, hrest⟩ := hc
    dsimp only [readCachedEntriesList] at hr
    cases hce : cache (stmt, salt, e.node) with
    | none => rw [hce] at hr; cases hr
    | some val =>
      rw [hce] at hr
      cases htl : readCachedEntriesList codec cache stmt salt rest with
      | none => rw [htl] at hr; cases hr
      | some tl =>
        rw [htl] at hr
        dsimp only [Option.bind, Option.pure_def] at hr
        have heq := Option.some.inj hr
        subst heq
        rcases ih hrest htl with rfl | hge
        · exact Or.inl rfl
        · have hle := contiguous_start_le_total hrest
          simp only [List.length_append, Vector.length_toList]
          exact Or.inr (by omega)

end Helpers

/-! ## Eager-lazy wrapper and dummy-fill erasure -/

section EagerLazy

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Emit block 0 from already-queried units of block 0 (after filling `laterEntries 0` into the
cache). -/
def emitLazyBlockZero (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (stmt : StmtIn) (salt : Vector U δ)
    (packNode : ChallengeNode plainRoles (packSpec protocol codec))
    (queried : List U) (pendingBase : List (LazyTailEntry StmtIn U δ codec)) :
    Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  let head := queried.take (SpongeSize.R U)
  let pad ← sample codec (SpongeSize.R U - head.length)
  have hlen : (head ++ pad.toList).length = SpongeSize.R U := by
    have hle := List.length_take_le (SpongeSize.R U) queried
    simp only [List.length_append, Vector.length_toList]
    exact Nat.add_sub_of_le hle
  let rate : Vector U (SpongeSize.R U) := ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩
  let cap ← sample codec (SpongeSize.C U)
  let output := d2sSynthesisState rate cap
  let totalLen := (packCodec protocol codec).challengeSize packNode
  let pending :=
    if SpongeSize.R U < totalLen then
      pendingBase ++ [⟨output, stmt, salt, packNode, 1, queried.drop (SpongeSize.R U)⟩]
    else pendingBase
  set ({ table := .forward input output :: state.table, pending } :
    LazyState StmtIn U δ codec)
  pure output

/-- Variant of `LazyRun.forward` that additionally queries `laterEntries codec key.node 0` as a
dummy cache fill at `block = 0`. -/
def eagerLazyForward (codec : Codec protocol U) (input : CanonicalSpongeState U) :
    Run StmtIn U δ codec (CanonicalSpongeState U) := do
  let state ← get
  match popLazyTailByInput state.pending input with
  | some (tail, rest) =>
      emitLazyBlock codec input tail.stmt tail.salt tail.packNode tail.block tail.carry rest
  | none =>
      match backtrackSqueezeKey (δ := δ) (packCodec protocol codec) state.table input with
      | .err => abort codec
      | .noResult => ordinaryForward codec input
      | .some key =>
          if key.block = 0 then
            let queried ← queryBlockEntries codec key.stmt key.salt (blockEntries codec key.node 0)
            let _ ← queryBlockEntries codec key.stmt key.salt (laterEntries codec key.node 0)
            match TraceTableOps.inlu state.index.p input with
            | some output =>
                set { state with table := .forward input output :: state.table }
                pure output
            | none =>
                emitLazyBlockZero codec input key.stmt key.salt key.node queried state.pending
          else ordinaryForward codec input

/-- Partial eager-lazy oracle implementation. -/
def eagerLazyImpl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U) (Run StmtIn U δ codec) where
  toFun
  | .inl stmt => hash codec stmt
  | .inr (.inl input) => eagerLazyForward codec input
  | .inr (.inr output) => inverse codec output

/-- Total eager-lazy wrapper. -/
def eagerLazyTotalImpl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (LazyTotalState StmtIn U δ codec) (OGSource StmtIn U δ codec)) where
  toFun q := StateT.mk fun state => do
    if state.aborted then
      let answer ← fallback codec q
      pure (answer, state)
    else
      match ← ((eagerLazyImpl codec q).run state.wrapper).run with
      | some (answer, wrapper) => pure (answer, { wrapper, aborted := false })
      | none =>
          let answer ← fallback codec q
          pure (answer, { state with aborted := true })

/-- Cached-word realization of `LazyRun.totalImpl`. -/
def cachedLazyImpl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ codec).QueryCache) ProbComp) where
  toFun q := StateT.mk fun (state, cache) => do
    let ((ans, state'), cache') ←
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        ((totalImpl codec q).run state)).run cache
    pure (ans, (state', cache'))

/-- Cached-word realization of `eagerLazyTotalImpl`. -/
def cachedEagerLazyImpl (codec : Codec protocol U) :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (LazyTotalState StmtIn U δ codec ×
        (challengeWordSpec StmtIn U δ codec).QueryCache) ProbComp) where
  toFun q := StateT.mk fun (state, cache) => do
    let ((ans, state'), cache') ←
      (simulateQ (rawCachedWordSource codec (wordSampler codec))
        ((eagerLazyTotalImpl codec q).run state)).run cache
    pure (ans, (state', cache'))

/-- Dummy caching of a single key commutes past any `LazyRun.Run` computation evaluated through
`rawCachedWordSource`. -/
theorem withCaching_dummy_commute_run {α : Type}
    (codec : Codec protocol U)
    (k : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    (prog : Run StmtIn U δ codec α) (st : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (do
      let (_, c₁) ← ((wordSampler codec).withCaching k).run oc
      (simulateQ (rawCachedWordSource codec (wordSampler codec)) ((prog.run st).run)).run c₁) =ᵈ
    (do
      let (r, c₁) ←
        (simulateQ (rawCachedWordSource codec (wordSampler codec)) ((prog.run st).run)).run oc
      let (_, c₂) ← ((wordSampler codec).withCaching k).run c₁
      pure (r, c₂)) := by
  generalize ((prog.run st).run) = p
  induction p using OracleComp.inductionOn generalizing oc with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
    rw [← map_eq_pure_bind]
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases q with key | n
    · simp only [rawCachedWordSource, QueryImpl.mk_apply]
      have hsw := (withCaching_dummy_swap (wordSampler codec) k key oc).bind_left
        (fun z : (challengeWordSpec StmtIn U δ codec).Range key ×
          (challengeWordSpec StmtIn U δ codec).QueryCache =>
          (simulateQ (rawCachedWordSource codec (wordSampler codec)) (next z.1)).run z.2)
      simp only [bind_assoc, LawfulMonad.pure_bind] at hsw
      have hih : (do
          let z ← ((wordSampler codec).withCaching key).run oc
          let z' ← ((wordSampler codec).withCaching k).run z.2
          (simulateQ (rawCachedWordSource codec (wordSampler codec)) (next z.1)).run z'.2) =ᵈ
        (do
          let z ← ((wordSampler codec).withCaching key).run oc
          let r ← (simulateQ (rawCachedWordSource codec (wordSampler codec)) (next z.1)).run z.2
          let z' ← ((wordSampler codec).withCaching k).run r.2
          pure (r.1, z'.2)) :=
        EvalDistEq.bind_right _ fun z => ih z.1 z.2
      simp only [bind_assoc]
      exact hsw.trans hih
    · simp only [rawCachedWordSource, QueryImpl.mk_apply, StateT.run_lift]
      exact (EvalDistEq.bind_bind_swap _ (query (spec := unifSpec) n : ProbComp _) _).trans
        (EvalDistEq.bind_right (query (spec := unifSpec) n : ProbComp _) fun a => ih a oc)

/-- Dummy caching of a key list commutes past `cachedLazyImpl` on any single query. -/
private theorem withCaching_dummy_list_commute_cachedLazy_step
    (codec : Codec protocol U)
    (ks : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (st : LazyTotalState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (do
      let c₁ ← dummyCacheList (wordSampler codec) ks oc
      ((cachedLazyImpl codec q).run (st, c₁))) =ᵈ
    (do
      let (ans, (st', c₁)) ← (cachedLazyImpl codec q).run (st, oc)
      let c₂ ← dummyCacheList (wordSampler codec) ks c₁
      pure (ans, (st', c₂))) := by
  induction ks generalizing oc with
  | nil => simp [dummyCacheList]
  | cons k ks ih =>
    simp only [dummyCacheList, bind_assoc]
    refine (EvalDistEq.bind_right _ fun z : (challengeWordSpec StmtIn U δ codec).Range k ×
        (challengeWordSpec StmtIn U δ codec).QueryCache => ih z.2).trans ?_
    have h1 : (do
        let (_, c₁) ← ((wordSampler codec).withCaching k).run oc
        (cachedLazyImpl codec q).run (st, c₁)) =ᵈ
      (do
        let (ans, (st', c₁)) ← (cachedLazyImpl codec q).run (st, oc)
        let (_, c₂) ← ((wordSampler codec).withCaching k).run c₁
        pure (ans, (st', c₂))) := by
      cases ha : st.aborted
      · simp only [cachedLazyImpl, totalImpl, QueryImpl.mk_apply, StateT.run_mk, ha,
          Bool.false_eq_true, ite_false, simulateQ_bind, StateT.run_bind]
        have hrun := withCaching_dummy_commute_run codec k (impl codec q) st.wrapper oc
        have hfb : ∀ c, (do
            let (_, c₁) ← ((wordSampler codec).withCaching k).run c
            let (ans, c₂) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (fallback codec q)).run c₁
            pure (ans, ({ st with aborted := true }, c₂))) =ᵈ
          (do
            let (ans, c₁) ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (fallback codec q)).run c
            let (_, c₂) ← ((wordSampler codec).withCaching k).run c₁
            pure (ans, ({ st with aborted := true }, c₂))) := by
          intro c
          have hf : ∀ (m : ProbComp ((duplexSpongeOracle StmtIn U).Range q)) c',
              (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (liftComp m (challengeWordSpec StmtIn U δ codec + unifSpec))).run c' =
                (fun ans => (ans, c')) <$> m :=
            fun m c' => QueryImpl.Stateful.simulateQ_liftComp_run_of_query _
              (fun n c'' => by
                change (simulateQ (rawCachedWordSource codec (wordSampler codec)) (query
                  (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n))).run c'' = _
                rw [simulateQ_HasQuery_query]; rfl) m c'
          have hfx : ∀ (c' : (challengeWordSpec StmtIn U δ codec).QueryCache),
              (simulateQ (rawCachedWordSource (δ := δ) codec (wordSampler codec))
              (fallback (δ := δ) codec q)).run c' = (fun ans => (ans, c')) <$>
                (match q with
                 | .inl _ => $ᵗ (Vector U (SpongeSize.C U))
                 | .inr (.inl _) => $ᵗ (Vector U (SpongeSize.N U))
                 | .inr (.inr _) => $ᵗ (Vector U (SpongeSize.N U))) := by
            intro c'
            rcases q with _ | _ | _ <;> exact hf _ c'
          simp only [hfx, bind_map_left]
          exact EvalDistEq.bind_bind_swap _ _ _
        have hstep := hrun.bind_left fun (r, c) =>
          match r with
          | some (ans, w) => pure (ans, (({ wrapper := w, aborted := false } :
              LazyTotalState StmtIn U δ codec), c))
          | none => do
              let (ans, c') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (fallback codec q)).run c
              pure (ans, ({ st with aborted := true }, c'))
        have hswap : ∀ r c,
            (do
              let (_, c₁) ← ((wordSampler codec).withCaching k).run c
              match r with
              | some (ans, w) => pure (ans, (({ wrapper := w, aborted := false } :
                  LazyTotalState StmtIn U δ codec), c₁))
              | none => do
                  let (ans, c') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                    (fallback codec q)).run c₁
                  pure (ans, ({ st with aborted := true }, c'))) =ᵈ
            (do
              let (ans, (st', c₁)) ← (match r with
                | some (ans, w) => pure (ans, (({ wrapper := w, aborted := false } :
                    LazyTotalState StmtIn U δ codec), c))
                | none => do
                    let (ans, c') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                      (fallback codec q)).run c
                    pure (ans, ({ st with aborted := true }, c')))
              let (_, c₂) ← ((wordSampler codec).withCaching k).run c₁
              pure (ans, (st', c₂))) := by
          rintro (_ | ⟨ans, w⟩) c
          · simpa only [bind_assoc, LawfulMonad.pure_bind] using hfb c
          · simp only [LawfulMonad.pure_bind]; exact EvalDistEq.rfl
        have hmatch : ∀ (r : Option ((duplexSpongeOracle StmtIn U).Range q ×
            LazyState StmtIn U δ codec))
            (c : (challengeWordSpec StmtIn U δ codec).QueryCache),
            (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (match r with
               | some (answer, wrapper) => pure (answer, ({ wrapper, aborted := false } :
                   LazyTotalState StmtIn U δ codec))
               | none => do
                   let answer ← fallback codec q
                   pure (answer, { st with aborted := true }))).run c =
            (match r with
            | some (ans, w) => pure ((ans, ({ wrapper := w, aborted := false } :
                LazyTotalState StmtIn U δ codec)), c)
            | none => do
                let (ans, c') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (fallback codec q)).run c
                pure ((ans, { st with aborted := true }), c')) := by
          rintro (_ | ⟨ans, w⟩) c
          · simp
          · simp
        have hmid : (do
            let (_, c₁) ← ((wordSampler codec).withCaching k).run oc
            let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (((impl codec q).run st.wrapper).run)).run c₁
            match p.1 with
            | some (ans, w) => pure (ans, (({ wrapper := w, aborted := false } :
                LazyTotalState StmtIn U δ codec), p.2))
            | none => do
                let (ans, c') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                  (fallback codec q)).run p.2
                pure (ans, ({ st with aborted := true }, c'))) =ᵈ
          (do
            let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
              (((impl codec q).run st.wrapper).run)).run oc
            let (ans, (st', c₁)) ← (match p.1 with
              | some (ans, w) => pure (ans, (({ wrapper := w, aborted := false } :
                  LazyTotalState StmtIn U δ codec), p.2))
              | none => do
                  let (ans, c') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                    (fallback codec q)).run p.2
                  pure (ans, ({ st with aborted := true }, c')))
            let (_, c₂) ← ((wordSampler codec).withCaching k).run c₁
            pure (ans, (st', c₂))) := by
          simp only [bind_assoc] at hstep
          exact hstep.trans (EvalDistEq.bind_right
            ((simulateQ (rawCachedWordSource codec (wordSampler codec))
              (((impl codec q).run st.wrapper).run)).run oc)
            fun (p : Option ((duplexSpongeOracle StmtIn U).Range q × LazyState StmtIn U δ codec) ×
              (challengeWordSpec StmtIn U δ codec).QueryCache) => hswap p.1 p.2)
        have hstepL : ∀ c,
            (do
              let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((impl codec q).run st.wrapper).run)).run c
              let __x ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (match p.1 with
                 | some (answer, wrapper) => pure (answer, ({ wrapper, aborted := false } :
                     LazyTotalState StmtIn U δ codec))
                 | none => do
                     let answer ← fallback codec q
                     pure (answer, { st with aborted := true }))).run p.2
              pure (__x.1.1, (__x.1.2, __x.2))) =
            (do
              let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((impl codec q).run st.wrapper).run)).run c
              match p.1 with
              | some (ans, w) => pure (ans, (({ wrapper := w, aborted := false } :
                  LazyTotalState StmtIn U δ codec), p.2))
              | none => do
                  let (ans, c') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                    (fallback codec q)).run p.2
                  pure (ans, ({ st with aborted := true }, c'))) := fun c => by
          refine bind_congr fun p => ?_
          rw [hmatch p.1 p.2]
          cases p.1 <;> simp
        simp only [bind_assoc, LawfulMonad.pure_bind]
        have hstepR :
            (do
              let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((impl codec q).run st.wrapper).run)).run oc
              let __x ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (match p.1 with
                 | some (answer, wrapper) => pure (answer, ({ wrapper, aborted := false } :
                     LazyTotalState StmtIn U δ codec))
                 | none => do
                     let answer ← fallback codec q
                     pure (answer, { st with aborted := true }))).run p.2
              let z ← ((wordSampler codec).withCaching k).run __x.2
              pure (__x.1.1, (__x.1.2, z.2))) =
            (do
              let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((impl codec q).run st.wrapper).run)).run oc
              let (ans, (st', c₁)) ← (match p.1 with
                | some (ans, w) => pure (ans, (({ wrapper := w, aborted := false } :
                    LazyTotalState StmtIn U δ codec), p.2))
                | none => do
                    let (ans, c') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                      (fallback codec q)).run p.2
                    pure (ans, ({ st with aborted := true }, c')))
              let (_, c₂) ← ((wordSampler codec).withCaching k).run c₁
              pure (ans, (st', c₂))) := by
          refine bind_congr fun p => ?_
          rw [hmatch p.1 p.2]
          cases p.1 <;> simp
        have hL_eq : (do
              let __x ← ((wordSampler codec).withCaching k).run oc
              let x ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((impl codec q).run st.wrapper).run)).run __x.2
              let __x ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (match x.1 with
                 | some (answer, wrapper) => pure (answer, ({ wrapper, aborted := false } :
                     LazyTotalState StmtIn U δ codec))
                 | none => do
                     let answer ← fallback codec q
                     pure (answer, { st with aborted := true }))).run x.2
              pure (__x.1.1, (__x.1.2, __x.2))) =
            (do
              let __x ← ((wordSampler codec).withCaching k).run oc
              let p ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((impl codec q).run st.wrapper).run)).run __x.2
              match p.1 with
              | some (ans, w) => pure (ans, (({ wrapper := w, aborted := false } :
                  LazyTotalState StmtIn U δ codec), p.2))
              | none => do
                  let (ans, c') ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                    (fallback codec q)).run p.2
                  pure (ans, ({ st with aborted := true }, c'))) :=
          bind_congr fun (z : (challengeWordSpec StmtIn U δ codec).Range k ×
            (challengeWordSpec StmtIn U δ codec).QueryCache) => hstepL z.2
        have h1 : (do
              let __x ← ((wordSampler codec).withCaching k).run oc
              let x ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (((impl codec q).run st.wrapper).run)).run __x.2
              let __x ← (simulateQ (rawCachedWordSource codec (wordSampler codec))
                (match x.1 with
                 | some (answer, wrapper) => pure (answer, ({ wrapper, aborted := false } :
                     LazyTotalState StmtIn U δ codec))
                 | none => do
                     let answer ← fallback codec q
                     pure (answer, { st with aborted := true }))).run x.2
              pure (__x.1.1, (__x.1.2, __x.2))) =ᵈ _ :=
          hL_eq ▸ hmid
        rw [← hstepR] at h1
        exact h1
      · simp only [cachedLazyImpl, totalImpl, QueryImpl.mk_apply, StateT.run_mk, ha, ite_true,
          simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
          LawfulMonad.pure_bind]
        have hfx : ∀ (c' : (challengeWordSpec StmtIn U δ codec).QueryCache),
            (simulateQ (rawCachedWordSource (δ := δ) codec (wordSampler codec))
            (fallback (δ := δ) codec q)).run c' = (fun ans => (ans, c')) <$>
              (match q with
               | .inl _ => $ᵗ (Vector U (SpongeSize.C U))
               | .inr (.inl _) => $ᵗ (Vector U (SpongeSize.N U))
               | .inr (.inr _) => $ᵗ (Vector U (SpongeSize.N U))) := by
          intro c'
          rcases q with _ | _ | _ <;>
            exact QueryImpl.Stateful.simulateQ_liftComp_run_of_query _
              (fun n c'' => by
                change (simulateQ (rawCachedWordSource codec (wordSampler codec)) (query
                  (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n))).run c'' = _
                rw [simulateQ_HasQuery_query]; rfl) _ c'
        simp only [hfx, bind_map_left]
        exact EvalDistEq.bind_bind_swap _ _ _
    have h1' := h1.bind_left fun r =>
      (fun c₂ => (r.1, (r.2.1, c₂))) <$> dummyCacheList (wordSampler codec) ks r.2.2
    simpa only [bind_assoc, LawfulMonad.pure_bind, map_eq_pure_bind] using h1'

/-- Dummy caching of a key list commutes past any public program run under `cachedLazyImpl`. -/
theorem withCaching_dummy_list_commute_cachedLazy {α : Type}
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (ks : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) (st : LazyTotalState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (do
      let c₁ ← dummyCacheList (wordSampler codec) ks oc
      (simulateQ (gameImpl world.impl (cachedLazyImpl codec)) program).run (a, (st, c₁))) =ᵈ
    (do
      let (x, (a₁, (st₁, c₁))) ←
        (simulateQ (gameImpl world.impl (cachedLazyImpl codec)) program).run (a, (st, oc))
      let c₂ ← dummyCacheList (wordSampler codec) ks c₁
      pure (x, (a₁, (st₁, c₂)))) := by
  induction program using OracleComp.inductionOn generalizing a st oc with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
    rw [← map_eq_pure_bind]
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with n | q | q
    · simp only [gameImpl, StateT.run_lift, bind_assoc]
      have hsw : ∀ (m : ProbComp (unifSpec.Range n)),
          (dummyCacheList (wordSampler codec) ks oc >>= fun c₁ => m >>= fun v =>
            (simulateQ (gameImpl world.impl (cachedLazyImpl codec)) (next v)).run (a, (st, c₁))) =ᵈ
          (m >>= fun v => dummyCacheList (wordSampler codec) ks oc >>= fun c₁ =>
            (simulateQ (gameImpl world.impl (cachedLazyImpl codec)) (next v)).run (a, (st, c₁))) :=
        fun m => EvalDistEq.bind_bind_swap _ _ _
      exact (hsw _).trans (EvalDistEq.bind_right _ fun v => ih v a st oc)
    · have hamb : ∀ c, ((gameImpl world.impl (cachedLazyImpl codec)) (.inr (.inl q))).run
          (a, (st, c)) = (fun z => (z.1, (z.2, (st, c)))) <$> (world.impl q).run a := fun c => by
        simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, map_eq_pure_bind]
      simp only [hamb, bind_map_left, bind_assoc]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind_right _ fun z : ambient.Range q × world.State => ih z.1 z.2 st oc
    · have hsp : ∀ c, ((gameImpl world.impl (cachedLazyImpl codec)) (.inr (.inr q))).run
          (a, (st, c)) = (fun r => (r.1, (a, r.2))) <$> (cachedLazyImpl codec q).run (st, c) :=
        fun c => by simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, map_eq_pure_bind]
      simp only [hsp, bind_map_left, bind_assoc]
      have hstep := (withCaching_dummy_list_commute_cachedLazy_step codec ks q st oc).bind_left
        fun r : (duplexSpongeOracle StmtIn U).Range q ×
          (LazyTotalState StmtIn U δ codec × (challengeWordSpec StmtIn U δ codec).QueryCache) =>
          (simulateQ (gameImpl world.impl (cachedLazyImpl codec)) (next r.1)).run (a, r.2)
      simp only [bind_assoc, LawfulMonad.pure_bind] at hstep
      exact hstep.trans (EvalDistEq.bind_right _ fun r => ih r.1 a r.2.1 r.2.2)

/-- Output state built by block 0 from `queried`, `pad`, and `cap`. -/
def mkZeroOut (queried : List U)
    (pad : Vector U (SpongeSize.R U - (queried.take (SpongeSize.R U)).length))
    (cap : Vector U (SpongeSize.C U)) : CanonicalSpongeState U :=
  d2sSynthesisState
    ⟨(queried.take (SpongeSize.R U) ++ pad.toList).toArray, by
      have hle := List.length_take_le (SpongeSize.R U) queried
      simp only [List.size_toArray, List.length_append, Vector.length_toList]
      exact Nat.add_sub_of_le hle⟩
    cap

/-- Wrapper state update performed by block 0 from `queried`, `pad`, and `cap`. -/
def mkZeroSt (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (stmt : StmtIn) (salt : Vector U δ)
    (packNode : ChallengeNode plainRoles (packSpec protocol codec))
    (queried : List U) (pendingBase : List (LazyTailEntry StmtIn U δ codec))
    (st : LazyState StmtIn U δ codec)
    (pad : Vector U (SpongeSize.R U - (queried.take (SpongeSize.R U)).length))
    (cap : Vector U (SpongeSize.C U)) : LazyState StmtIn U δ codec :=
  let out := mkZeroOut queried pad cap
  let pend :=
    if SpongeSize.R U < (packCodec protocol codec).challengeSize packNode then
      pendingBase ++ [⟨out, stmt, salt, packNode, 1, queried.drop (SpongeSize.R U)⟩]
    else pendingBase
  { table := .forward input out :: st.table, pending := pend }

theorem run_emitLazyBlockZero (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (stmt : StmtIn) (salt : Vector U δ)
    (packNode : ChallengeNode plainRoles (packSpec protocol codec))
    (queried : List U) (pendingBase : List (LazyTailEntry StmtIn U δ codec))
    (st : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (rawCachedWordSource codec (wordSampler codec))
      (((emitLazyBlockZero codec input stmt salt packNode queried pendingBase).run st).run)).run
      oc =
    (do
      let pad ← $ᵗ (Vector U (SpongeSize.R U - (queried.take (SpongeSize.R U)).length))
      let cap ← $ᵗ (Vector U (SpongeSize.C U))
      pure (some (mkZeroOut queried pad cap,
        mkZeroSt codec input stmt salt packNode queried pendingBase st pad cap), oc)) := by
  simp only [emitLazyBlockZero, mkZeroOut, mkZeroSt, StateT.run_bind, StateT.run_get,
    StateT.run_set, StateT.run_pure, OptionT.run_bind, OptionT.run_pure, Option.elimM,
    LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind, simulateQ_pure,
    run_ogRoute_sample, bind_map_left]

theorem run_emitLazyBlock_zero (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (stmt : StmtIn) (salt : Vector U δ)
    (packNode : ChallengeNode plainRoles (packSpec protocol codec))
    (st : LazyState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (rawCachedWordSource codec (wordSampler codec))
      (((emitLazyBlock codec input stmt salt packNode 0 [] st.pending).run st).run)).run oc =
    (do
      let z0 ← (queryCachedEntriesList codec (wordSampler codec)
        stmt salt (blockEntries codec packNode 0)).run oc
      let pad ← $ᵗ (Vector U (SpongeSize.R U - (z0.1.take (SpongeSize.R U)).length))
      let cap ← $ᵗ (Vector U (SpongeSize.C U))
      pure (some (mkZeroOut z0.1 pad cap,
        mkZeroSt codec input stmt salt packNode z0.1 st.pending st pad cap), z0.2)) := by
  simp only [emitLazyBlock, mkZeroOut, mkZeroSt, StateT.run_bind, StateT.run_get,
    StateT.run_set, StateT.run_pure, OptionT.run_bind, OptionT.run_pure, Option.elimM,
    LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind, simulateQ_pure,
    run_ogRoute_queryBlockEntries, run_ogRoute_sample, bind_map_left,
    List.nil_append, Nat.zero_add, Nat.one_mul, ite_true]

omit [SpongeSize U] [SpongeUnit U] [DecidableEq U] [∀ n, SampleableType (Vector U n)] in
private theorem erase_dummy_after_sample {β σ Pad Cap : Type}
    (pSample : ProbComp Pad) (cSample : ProbComp Cap)
    (qFill : ProbComp (List U × σ))
    (dummy : ProbComp σ) (s₀ : σ)
    (hlat : Prod.snd <$> qFill = dummy)
    (fE fL : Pad → Cap → σ → ProbComp β)
    (hih : ∀ p c s, fE p c s =ᵈ fL p c s)
    (hcomm : ∀ p c, (do let s ← dummy; fL p c s) =ᵈ fL p c s₀) :
    (do
      let z ← qFill
      let p ← pSample
      let c ← cSample
      fE p c z.2) =ᵈ
    (do
      let p ← pSample
      let c ← cSample
      fL p c s₀) := by
  refine (EvalDistEq.bind_right qFill fun z =>
    EvalDistEq.bind_right pSample fun p =>
    EvalDistEq.bind_right cSample fun c => hih p c z.2).trans ?_
  have hd : (do let z ← qFill; let p ← pSample; let c ← cSample; fL p c z.2) =
      (do let s ← dummy; let p ← pSample; let c ← cSample; fL p c s) := by
    rw [← hlat, bind_map_left]
  rw [hd]
  refine (EvalDistEq.bind_bind_swap dummy pSample _).trans ?_
  refine EvalDistEq.bind_right pSample fun p => ?_
  refine (EvalDistEq.bind_bind_swap dummy cSample _).trans ?_
  exact EvalDistEq.bind_right cSample fun c => hcomm p c

/-- Replacing `cachedEagerLazyImpl` by `cachedLazyImpl` preserves the output distribution of any
trailing `challengeWordSpec` client that drops the final word cache. -/
theorem simulateQ_eagerLazy_client_evalDistEq {α β : Type}
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : world.State) (st : LazyTotalState StmtIn U δ codec)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (client : α → LazyTotalState StmtIn U δ codec →
      OracleComp (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)) β) :
    (do
      let r ← (simulateQ (gameImpl world.impl (cachedEagerLazyImpl codec)) program).run
        (a, (st, oc))
      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (client r.1 r.2.2.1)).run (r.2.1, r.2.2.2)
      pure y.1) =ᵈ
    (do
      let r ← (simulateQ (gameImpl world.impl (cachedLazyImpl codec)) program).run
        (a, (st, oc))
      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (client r.1 r.2.2.1)).run (r.2.1, r.2.2.2)
      pure y.1) := by
  induction program using OracleComp.inductionOn generalizing a st oc with
  | pure x => exact EvalDistEq.rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with n | q | q
    · simp only [gameImpl, StateT.run_lift, bind_assoc]
      exact EvalDistEq.bind_right _ fun v => ih v a st oc
    · have hamb1 : ((gameImpl world.impl (cachedEagerLazyImpl codec)) (.inr (.inl q))).run
          (a, (st, oc)) = (fun z => (z.1, (z.2, (st, oc)))) <$> (world.impl q).run a := by
        simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, map_eq_pure_bind]
      have hamb2 : ((gameImpl world.impl (cachedLazyImpl codec)) (.inr (.inl q))).run
          (a, (st, oc)) = (fun z => (z.1, (z.2, (st, oc)))) <$> (world.impl q).run a := by
        simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, map_eq_pure_bind]
      simp only [hamb1, hamb2, bind_map_left, bind_assoc]
      exact EvalDistEq.bind_right _ fun z => ih z.1 z.2 st oc
    · have hsp1 : ((gameImpl world.impl (cachedEagerLazyImpl codec)) (.inr (.inr q))).run
          (a, (st, oc)) =
          (fun r => (r.1, (a, r.2))) <$> (cachedEagerLazyImpl codec q).run (st, oc) := by
        simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, map_eq_pure_bind]
      have hsp2 : ((gameImpl world.impl (cachedLazyImpl codec)) (.inr (.inr q))).run
          (a, (st, oc)) = (fun r => (r.1, (a, r.2))) <$> (cachedLazyImpl codec q).run (st, oc) := by
        simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, map_eq_pure_bind]
      simp only [hsp1, hsp2, bind_map_left, bind_assoc]
      have hcomm (ks : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
          (ans : (duplexSpongeOracle StmtIn U).Range q)
          (st' : LazyTotalState StmtIn U δ codec)
          (c : (challengeWordSpec StmtIn U δ codec).QueryCache) :
          (do
            let c₁ ← dummyCacheList (wordSampler codec) ks c
            let r ← (simulateQ (gameImpl world.impl (cachedLazyImpl codec)) (next ans)).run
              (a, (st', c₁))
            let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
              (client r.1 r.2.2.1)).run (r.2.1, r.2.2.2)
            pure y.1) =ᵈ
          (do
            let r ← (simulateQ (gameImpl world.impl (cachedLazyImpl codec)) (next ans)).run
              (a, (st', c))
            let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
              (client r.1 r.2.2.1)).run (r.2.1, r.2.2.2)
            pure y.1) := by
        have h1 := (withCaching_dummy_list_commute_cachedLazy codec world ks (next ans) a st' c
          ).bind_left fun r => do
            let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
              (client r.1 r.2.2.1)).run (r.2.1, r.2.2.2)
            pure y.1
        have h1a := h1
        simp only [bind_assoc] at h1a
        refine h1a.trans ?_
        refine EvalDistEq.bind_right _ fun r => ?_
        have h2 := (withCaching_dummy_list_commute_gen world (wordSampler codec) ks
          (client r.1 r.2.2.1) r.2.1 r.2.2.2
          (cachedWordSourceImpl codec world (wordSampler codec))
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).bind_left fun y => pure y.1
        simp only [bind_assoc, LawfulMonad.pure_bind] at h2
        refine h2.trans ?_
        refine EvalDistEq.bind_right _ fun y => dummyCacheList_discard _ _ _ _
      cases ha : st.aborted
      · rcases q with stmt | input | output
        · simp only [cachedEagerLazyImpl, cachedLazyImpl, totalImpl, eagerLazyTotalImpl,
            eagerLazyImpl, impl, QueryImpl.mk_apply, StateT.run_mk, ha, Bool.false_eq_true,
            ite_false]
          exact EvalDistEq.bind_right _ fun r => ih r.1 a r.2.1 r.2.2
        · simp only [cachedEagerLazyImpl, cachedLazyImpl, totalImpl, eagerLazyTotalImpl,
            eagerLazyImpl, impl, QueryImpl.mk_apply, StateT.run_mk, ha, Bool.false_eq_true,
            ite_false, eagerLazyForward, forward, StateT.run_bind, StateT.run_get,
            LawfulMonad.pure_bind]
          cases hp : popLazyTailByInput st.wrapper.pending input with
          | some pair =>
            exact EvalDistEq.bind_right _ fun r => ih r.1 a r.2.1 r.2.2
          | none =>
            cases hb : backtrackSqueezeKey (δ := δ) (packCodec protocol codec)
                st.wrapper.table input with
            | err => exact EvalDistEq.bind_right _ fun r => ih r.1 a r.2.1 r.2.2
            | noResult => exact EvalDistEq.bind_right _ fun r => ih r.1 a r.2.1 r.2.2
            | some key =>
              by_cases hk0 : key.block = 0
              · cases hin : TraceTableOps.inlu st.wrapper.index.p input with
                | some out =>
                  simp only [hk0, ite_true, emitLazyBlock, StateT.run_bind, StateT.run_set,
                    StateT.run_pure, OptionT.run_bind, OptionT.run_pure, Option.elimM,
                    LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind, simulateQ_pure,
                    run_ogRoute_queryBlockEntries, bind_map_left, bind_assoc]
                  refine EvalDistEq.bind_right
                    ((queryCachedEntriesList codec (wordSampler codec)
                      key.stmt key.salt (blockEntries codec key.node 0)).run oc) fun z0 => ?_
                  have hlat := queryCachedEntriesList_snd_eq_dummy codec (wordSampler codec)
                    key.stmt key.salt (laterEntries codec key.node 0) z0.2
                  let st' : LazyTotalState StmtIn U δ codec :=
                    { wrapper := { st.wrapper with
                        table := .forward input out :: st.wrapper.table }, aborted := false }
                  have hdummy : (do
                      let z1 ← (queryCachedEntriesList codec (wordSampler codec)
                        key.stmt key.salt (laterEntries codec key.node 0)).run z0.2
                      let r ← (simulateQ (gameImpl world.impl (cachedLazyImpl codec))
                        (next out)).run (a, (st', z1.2))
                      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                        (client r.1 r.2.2.1)).run (r.2.1, r.2.2.2)
                      pure y.1) =
                    (do
                      let c₁ ← dummyCacheList (wordSampler codec)
                        ((laterEntries codec key.node 0).map fun e : RunEntry codec =>
                          (key.stmt, key.salt, e.node)) z0.2
                      let r ← (simulateQ (gameImpl world.impl (cachedLazyImpl codec))
                        (next out)).run (a, (st', c₁))
                      let y ← (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                        (client r.1 r.2.2.1)).run (r.2.1, r.2.2.2)
                      pure y.1) := by
                    rw [← hlat, bind_map_left]
                  refine (EvalDistEq.bind_right _ fun z1 :
                      List U × (challengeWordSpec StmtIn U δ codec).QueryCache =>
                      ih out a st' z1.2).trans ?_
                  rw [hdummy]
                  exact hcomm _ _ _ _
                | none =>
                  simp only [hk0, ite_true, StateT.run_bind, OptionT.run_bind, Option.elimM,
                    LawfulMonad.pure_bind, Option.elim_some, simulateQ_bind,
                    run_ogRoute_queryBlockEntries, bind_map_left, bind_assoc]
                  have hR := run_emitLazyBlock_zero codec input key.stmt key.salt key.node
                    st.wrapper oc
                  simp only [hR, bind_assoc, LawfulMonad.pure_bind]
                  refine EvalDistEq.bind_right _ fun z0 => ?_
                  have hL : ∀ z1 : List U × (challengeWordSpec StmtIn U δ codec).QueryCache,
                      (simulateQ (rawCachedWordSource codec (wordSampler codec))
                        (((emitLazyBlockZero codec input key.stmt key.salt key.node z0.1
                            st.wrapper.pending).run st.wrapper).run)).run z1.2 = _ := fun z1 =>
                    run_emitLazyBlockZero codec input key.stmt key.salt key.node z0.1
                      st.wrapper.pending st.wrapper z1.2
                  simp only [hL, bind_assoc, LawfulMonad.pure_bind]
                  have hlat := queryCachedEntriesList_snd_eq_dummy codec (wordSampler codec)
                    key.stmt key.salt (laterEntries codec key.node 0) z0.2
                  let ks := (laterEntries codec key.node 0).map fun e : RunEntry codec =>
                    (key.stmt, key.salt, e.node)
                  exact erase_dummy_after_sample
                    ($ᵗ (Vector U (SpongeSize.R U - (z0.1.take (SpongeSize.R U)).length)))
                    ($ᵗ (Vector U (SpongeSize.C U)))
                    ((queryCachedEntriesList codec (wordSampler codec)
                      key.stmt key.salt (laterEntries codec key.node 0)).run z0.2)
                    (dummyCacheList (wordSampler codec) ks z0.2)
                    z0.2 hlat
                    (fun pad cap c₁ =>
                      let out := mkZeroOut z0.1 pad cap
                      let st' : LazyTotalState StmtIn U δ codec :=
                        { wrapper := mkZeroSt codec input key.stmt key.salt key.node
                            z0.1 st.wrapper.pending st.wrapper pad cap, aborted := false }
                      (simulateQ (gameImpl world.impl (cachedEagerLazyImpl codec))
                        (next out)).run (a, (st', c₁)) >>= fun r =>
                      (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                        (client r.1 r.2.2.1)).run (r.2.1, r.2.2.2) >>= fun y => pure y.1)
                    (fun pad cap c₁ =>
                      let out := mkZeroOut z0.1 pad cap
                      let st' : LazyTotalState StmtIn U δ codec :=
                        { wrapper := mkZeroSt codec input key.stmt key.salt key.node
                            z0.1 st.wrapper.pending st.wrapper pad cap, aborted := false }
                      (simulateQ (gameImpl world.impl (cachedLazyImpl codec))
                        (next out)).run (a, (st', c₁)) >>= fun r =>
                      (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
                        (client r.1 r.2.2.1)).run (r.2.1, r.2.2.2) >>= fun y => pure y.1)
                    (fun pad cap c₁ => ih _ a _ c₁)
                    (fun pad cap => hcomm ks _ _ z0.2)
              · simp only [hk0, ite_false]
                exact EvalDistEq.bind_right _ fun r => ih r.1 a r.2.1 r.2.2
        · simp only [cachedEagerLazyImpl, cachedLazyImpl, totalImpl, eagerLazyTotalImpl,
            eagerLazyImpl, impl, QueryImpl.mk_apply, StateT.run_mk, ha, Bool.false_eq_true,
            ite_false]
          exact EvalDistEq.bind_right _ fun r => ih r.1 a r.2.1 r.2.2
      · simp only [cachedEagerLazyImpl, cachedLazyImpl, totalImpl, eagerLazyTotalImpl,
          QueryImpl.mk_apply, StateT.run_mk, ha, ite_true]
        exact EvalDistEq.bind_right _ fun r => ih r.1 a r.2.1 r.2.2

end EagerLazy

end Interactive.DuplexSponge.LazyRun
