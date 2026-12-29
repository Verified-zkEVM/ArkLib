/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeProverLog
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeTraceReadout
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeAdaptiveCoupling

/-!
# Replay of the native prover's source log

Log the queries issued by the native duplex-to-sponge wrapper as the wrapper runs. The
source log retains the chronological order of ambient replies and repeated verifier-message
queries. A collision-free run lets BackTrack recover those queries from the original sponge
log, including when the verifier extends that log.

## Main results

* `transformTotal_tracked_log_evalDistEq` relates the actual total wrapper's source log
  and external state to the run that also records its sampled table.
* `trackedTotalLogged_forget_evalDistEq` erases the source log from that run.
* `trackedLogged_run_occurrences` identifies the wrapper's newest-first occurrence table.
* `trackedLogged_run_trace` identifies the actual decoded source log with the prover
  segment of the tagged trace read from the verifier-extended table and word cache.
-/

@[expose] public section
namespace Interactive.DuplexSponge.D2SQuery
open OracleComp OracleSpec PFunctor FreeM Interaction PFunctor.FreeM

variable {ι κ σ τ α : Type} {spec : OracleSpec ι} {source : OracleSpec κ}

/-- Run a total wrapper step, retaining external state and its actual source query log. -/
def loggedTotalImpl
    (inner : QueryImpl spec (StateT σ (OracleComp source)))
    (outer : QueryImpl source (StateT τ ProbComp)) :
    QueryImpl spec (StateT (σ × τ × QueryLog source) ProbComp) :=
  ⟨fun q => StateT.mk fun s => do
    let r ← (simulateQ outer ((inner q).run s.1).withQueryLog).run s.2.1
    pure (r.1.1.1, r.1.1.2, r.2, s.2.2 ++ r.1.2)⟩

/-- Retaining the source log step by step gives the log of the actual nested total run. -/
theorem loggedTotalImpl_run
    (inner : QueryImpl spec (StateT σ (OracleComp source)))
    (outer : QueryImpl source (StateT τ ProbComp))
    (p : OracleComp spec α) (s : σ) (t : τ) (log : QueryLog source) :
    (simulateQ (loggedTotalImpl inner outer) p).run (s, t, log) =
      (fun z => (z.1.1.1, z.1.1.2, z.2, log ++ z.1.2)) <$>
        (simulateQ outer ((simulateQ inner p).run s).withQueryLog).run t := by
  induction p using OracleComp.inductionOn generalizing s t log with
  | pure x => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, loggedTotalImpl,
      StateT.run_mk, bind_assoc, LawfulMonad.pure_bind]
    rw [withQueryLog_bind, simulateQ_bind, StateT.run_bind, _root_.map_bind]
    refine bind_congr fun z => ?_
    rcases z with ⟨⟨⟨answer, state⟩, stepLog⟩, ext⟩
    change (simulateQ (loggedTotalImpl inner outer) (next answer)).run
      (state, ext, log ++ stepLog) = _
    rw [ih]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq,
      List.append_assoc]


section Concrete

open Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)]

local notation "Word" c => challengeWordSpec StmtIn U δ c
local notation "Full" c => unifSpec + (ambient + Word c)
local notation "PublicGame" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)

/-- Route a raw wrapper’s word queries and coins through the public source interface. -/
def wrapperSourceRoute (codec : Codec protocol U) :
    QueryImpl ((Word codec) + unifSpec) (OracleComp (Full codec)) :=
  ⟨fun
    | .inl key => query (spec := Full codec) (.inr (.inr key))
    | .inr n => query (spec := Full codec) (.inl n)⟩

/-- The stateful handler of the concrete total wrapper, before interpreting its word source. -/
def totalHandler (codec : Codec protocol U) :
    QueryImpl PublicGame (StateT (TotalState StmtIn U) (OracleComp (Full codec))) :=
  ⟨fun
    | .inl n => StateT.lift (query (spec := Full codec) (.inl n))
    | .inr (.inl q) => StateT.lift (query (spec := Full codec) (.inr (.inl q)))
    | .inr (.inr q) => StateT.mk fun state =>
        simulateQ (wrapperSourceRoute codec) ((totalImpl codec q).run state)⟩

/-- The actual source log of the total wrapper is the log recorded by its stateful run. -/
private theorem transformTotal_run_log_eq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (p : OracleComp PublicGame β) (a : world.State) :
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (transformTotal codec p).withQueryLog).run (a, ∅) =
      (fun z => ((z.1, z.2.2.2), z.2.2.1)) <$>
        (simulateQ (loggedTotalImpl (totalHandler codec)
          (cachedWordSourceImpl codec world sampler)) p).run ({}, (a, ∅), []) := by
  have h := loggedTotalImpl_run (totalHandler codec)
    (cachedWordSourceImpl codec world sampler) p {} (a, ∅) []
  have hm := congrArg (Functor.map (fun z => ((z.1, z.2.2.2), z.2.2.1))) h
  have he : transformTotal (δ := δ) codec p =
      Prod.fst <$> (simulateQ (totalHandler codec) p).run {} := by
    unfold transformTotal
    dsimp only
    congr 1
    apply congrArg (fun h : QueryImpl PublicGame
      (StateT (TotalState StmtIn U) (OracleComp (Full codec))) =>
        (simulateQ h p).run {})
    ext q
    rcases q with coin | ambientQuery | spongeQuery <;> rfl
  simpa only [he, withQueryLog_map, simulateQ_map, StateT.run_map, Functor.map_map,
    List.nil_append] using hm.symm

/-- The same cached word source on the wrapper’s smaller interface. -/
def rawCachedWordSource (codec : Codec protocol U) (sampler : QueryImpl (Word codec) ProbComp) :
    QueryImpl ((Word codec) + unifSpec) (StateT (Word codec).QueryCache ProbComp) :=
  ⟨fun
    | .inl key => sampler.withCaching key
    | .inr n => StateT.lift (query (spec := unifSpec) n)⟩

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem wrapperSourceRoute_run_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (p : OracleComp ((Word codec) + unifSpec) β)
    (a : world.State) (c : (Word codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (simulateQ (wrapperSourceRoute codec) p)).run (a, c) =ᵈ
      Prod.map id (a, ·) <$> (simulateQ (rawCachedWordSource codec sampler) p).run c := by
  rw [← QueryImpl.simulateQ_compose]
  apply OracleComp.evalDistEq_simulateQ_run_map _ _ (a, ·) _ p c
  rintro (key | coin) cache
  · change (simulateQ (cachedWordSourceImpl codec world sampler)
      (query (spec := Full codec) (.inr (.inr key)))).run (a, cache) =ᵈ _
    rw [simulateQ_HasQuery_query]
    exact EvalDistEq.rfl
  · change (simulateQ (cachedWordSourceImpl codec world sampler)
      (query (spec := Full codec) (.inl coin))).run (a, cache) =ᵈ _
    rw [simulateQ_HasQuery_query]
    simp only [cachedWordSourceImpl, rawCachedWordSource, QueryImpl.mk_apply,
      StateT.run_lift, LawfulMonad.bind_pure_comp, Functor.map_map]
    exact EvalDistEq.rfl

private theorem simulateQ_run_forgetLog (impl : QueryImpl source (StateT τ ProbComp))
    {β : Type} (p : OracleComp source β) (s : τ) :
    (fun r => (r.1.1, r.2)) <$> (simulateQ impl p.withQueryLog).run s =
      (simulateQ impl p).run s := by
  have h : Prod.fst <$> p.withQueryLog = p := loggingOracle.fst_map_run_simulateQ p
  calc
    _ = (simulateQ impl (Prod.fst <$> p.withQueryLog)).run s := by
      rw [simulateQ_map, StateT.run_map]
    _ = _ := congrArg (fun p' => (simulateQ impl p').run s) h

/-- Tracked state carrying the chronological source log in addition to the usual
collision-tracking, wrapper, ambient and cached-word states. -/
abbrev LoggedTrackedState (ambient : OracleSpec ι) (StmtIn : Type) (δ : Nat)
    (codec : Codec protocol U) (σ : Type) :=
  (σ × TrackedWordState StmtIn U δ codec) ×
    (unifSpec + (ambient + challengeWordSpec StmtIn U δ codec)).QueryLog

/-- Record a sponge sample, leaving ambient calls and private coins out of the sampled table. -/
def recordGameSample :
    (q : (PublicGame).Domain) → (PublicGame).Range q →
      SpongeTable StmtIn U → SpongeTable StmtIn U
  | .inl _, _, table => table
  | .inr (.inl _), _, table => table
  | .inr (.inr q), answer, table => recordSample table (SpongeTableEntry.ofQuery q answer)

/-- Recover the state of the native wrapper and its source from the tracked run. -/
def projectLoggedTracked (codec : Codec protocol U) {σ : Type}
    (s : LoggedTrackedState ambient StmtIn δ codec σ) :
    TotalState StmtIn U × (σ × (Word codec).QueryCache) × (Full codec).QueryLog :=
  (⟨s.1.2.wrapper, s.1.2.aborted⟩, (s.1.1, s.1.2.cache), s.2)

/-- Add a sampled-table projection to the real logged wrapper. -/
def trackedTotalLoggedImpl (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp) :
    QueryImpl PublicGame
      (StateT (LoggedTrackedState ambient StmtIn δ codec world.State) ProbComp) :=
  ⟨fun q => StateT.mk fun s =>
    (fun r : ((PublicGame).Range q × _) =>
      let table := recordGameSample q r.1 s.1.2.table
      (r.1, ((r.2.2.1.1, ⟨table, r.2.1.wrapper, r.2.2.1.2, r.2.1.aborted⟩), r.2.2.2))) <$>
      ((loggedTotalImpl (totalHandler codec) (cachedWordSourceImpl codec world sampler) q).run
        (projectLoggedTracked codec s))⟩

/-- Project the tracked native run to the ordinary total wrapper, its ambient and word
cache states, and its chronological source log. This works from an arbitrary initial state. -/
theorem trackedTotalLogged_source_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp) {β : Type} (p : OracleComp PublicGame β)
    (start : LoggedTrackedState ambient StmtIn δ codec world.State) :
    (fun z => (z.1.1.1, z.1.1.2, z.2, start.2 ++ z.1.2)) <$>
      (simulateQ (cachedWordSourceImpl codec world sampler)
        ((simulateQ (totalHandler codec) p).run (projectLoggedTracked codec start).1).withQueryLog
        ).run (start.1.1, start.1.2.cache) =ᵈ
      Prod.map id (projectLoggedTracked codec) <$>
        (simulateQ (trackedTotalLoggedImpl codec world sampler) p).run start := by
  let raw := loggedTotalImpl (totalHandler codec) (cachedWordSourceImpl codec world sampler)
  have hstep (q : (PublicGame).Domain)
      (s : LoggedTrackedState ambient StmtIn δ codec world.State) :
      (raw q).run (projectLoggedTracked codec s) =ᵈ
        Prod.map id (projectLoggedTracked codec) <$>
          ((trackedTotalLoggedImpl codec world sampler q).run s) := by
    simp only [trackedTotalLoggedImpl, QueryImpl.mk_apply, StateT.run_mk, Functor.map_map,
      Prod.map, id_eq, projectLoggedTracked]
    change _ =ᵈ id <$> (raw q).run (projectLoggedTracked codec s)
    rw [LawfulFunctor.id_map]
    exact EvalDistEq.rfl
  have h := OracleComp.evalDistEq_simulateQ_run_map raw _ (projectLoggedTracked codec) hstep p start
  have he := loggedTotalImpl_run (totalHandler codec) (cachedWordSourceImpl codec world sampler)
    p (projectLoggedTracked codec start).1 (start.1.1, start.1.2.cache) start.2
  exact he.symm ▸ h

/-- The real wrapper's logged run is the logged tracked run without the sampled-table
projection. The original ambient and FS source cache states agree. -/
theorem transformTotal_tracked_log_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (p : OracleComp PublicGame β) (a : world.State) :
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (transformTotal codec p).withQueryLog).run (a, ∅) =ᵈ
      (fun z => ((z.1, z.2.2), (z.2.1.1, z.2.1.2.cache))) <$>
        (simulateQ (trackedTotalLoggedImpl codec world sampler) p).run
          ((a, ⟨[], {}, ∅, false⟩), []) := by
  rw [transformTotal_run_log_eq, loggedTotalImpl_run]
  let start : LoggedTrackedState ambient StmtIn δ codec world.State :=
    ((a, ⟨[], {}, ∅, false⟩), [])
  have h := trackedTotalLogged_source_evalDistEq codec world sampler p start
  simpa only [Functor.map_map, Prod.map, id_eq, projectLoggedTracked, start] using
    h.map (fun z => ((z.1, z.2.2.2), z.2.2.1))


/-- A tracked logged outcome projects to an outcome of the ordinary total wrapper under
the same ambient and cached word source. -/
theorem transformTotal_mem_support_of_trackedLogged (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp) {β : Type} (p : OracleComp PublicGame β)
    (a : world.State) (z : β × LoggedTrackedState ambient StmtIn δ codec world.State)
    (hz : z ∈ support ((simulateQ (trackedTotalLoggedImpl codec world sampler) p).run
      ((a, ⟨[], {}, ∅, false⟩), []))) :
    ((z.1, z.2.2), (z.2.1.1, z.2.1.2.cache)) ∈ support
      ((simulateQ (cachedWordSourceImpl codec world sampler)
        (transformTotal codec p).withQueryLog).run (a, ∅)) := by
  rw [support_eq_of_evalDistEq (transformTotal_tracked_log_evalDistEq codec world sampler p a),
    _root_.support_map]
  exact ⟨z, hz, rfl⟩

/-- From an empty cache, a tracked native run retains exactly its logged source word keys. -/
theorem trackedTotalLogged_run_empty_cache_isSome_iff (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp) {β : Type} (p : OracleComp PublicGame β)
    (a : world.State) (z : β × LoggedTrackedState ambient StmtIn δ codec world.State)
    (hz : z ∈ support ((simulateQ (trackedTotalLoggedImpl codec world sampler) p).run
      ((a, ⟨[], {}, ∅, false⟩), []))) (key : (Word codec).Domain) :
    (z.2.1.2.cache key).isSome ↔ key ∈ z.2.2.filterMap (sourceWordKey codec) :=
  cachedWordSource_run_log_empty_cache_isSome_iff codec world sampler (transformTotal codec p)
    a _ (transformTotal_mem_support_of_trackedLogged codec world sampler p a z hz) key

private theorem loggedTotalImpl_step_forget
    {κ χ σ τ : Type} {spec : OracleSpec κ} {source : OracleSpec χ}
    (inner : QueryImpl spec (StateT σ (OracleComp source)))
    (outer : QueryImpl source (StateT τ ProbComp))
    (q : spec.Domain) (s : σ) (t : τ) (log : QueryLog source) :
    (fun z => (z.1, z.2.1, z.2.2.1)) <$> ((loggedTotalImpl inner outer q).run (s, t, log)) =
      (fun z => (z.1.1, z.1.2, z.2)) <$> (simulateQ outer ((inner q).run s)).run t := by
  have h := congrArg (Functor.map (fun z : (spec.Range q × σ) × τ => (z.1.1, z.1.2, z.2)))
    (simulateQ_run_forgetLog outer ((inner q).run s) t)
  simp only [loggedTotalImpl, StateT.run_mk, LawfulMonad.bind_pure_comp, Functor.map_map]
  simpa only [Functor.map_map] using h

/-- Erasing the source log from the logged tracked run gives the existing unlogged tracked run.
The projection retains the native wrapper state and its abort flag. -/
theorem trackedTotalLogged_forget_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (p : OracleComp PublicGame β)
    (s : LoggedTrackedState ambient StmtIn δ codec world.State) :
    (simulateQ (gameImpl world.impl (trackedTotalImpl codec (rawCachedWordSource codec sampler)))
      p).run s.1 =ᵈ
      Prod.map id Prod.fst <$>
        (simulateQ (trackedTotalLoggedImpl codec world sampler) p).run s := by
  apply OracleComp.evalDistEq_simulateQ_run_map _ _ Prod.fst _ p s
  intro q t
  let settle (r : (PublicGame).Range q × TotalState StmtIn U ×
      (world.State × (Word codec).QueryCache)) :=
    let table := recordGameSample q r.1 t.1.2.table
    (r.1, (r.2.2.1, (⟨table, r.2.1.wrapper, r.2.2.2, r.2.1.aborted⟩ :
      TrackedWordState StmtIn U δ codec)))
  have h := congrArg (Functor.map settle) (loggedTotalImpl_step_forget
    (totalHandler codec) (cachedWordSourceImpl codec world sampler) q
    (projectLoggedTracked codec t).1 (projectLoggedTracked codec t).2.1
    (projectLoggedTracked codec t).2.2)
  have he : Prod.map id Prod.fst <$> ((trackedTotalLoggedImpl codec world sampler q).run t) =
      (fun z => settle (z.1.1, z.1.2, z.2)) <$>
        (simulateQ (cachedWordSourceImpl codec world sampler)
        (((totalHandler codec) q).run (projectLoggedTracked codec t).1)).run
          (projectLoggedTracked codec t).2.1 := by
    simpa only [trackedTotalLoggedImpl, QueryImpl.mk_apply, StateT.run_mk, Functor.map_map,
      Prod.map, id_eq, settle] using h
  rw [he]
  rcases q with n | q | q
  · change _ =ᵈ (fun z => settle (z.1.1, z.1.2, z.2)) <$>
      (simulateQ (cachedWordSourceImpl codec world sampler)
      ((StateT.lift (query (spec := Full codec) (.inl n)) :
        StateT (TotalState StmtIn U) (OracleComp (Full codec)) _).run
          (projectLoggedTracked codec t).1)).run (projectLoggedTracked codec t).2.1
    simp only [StateT.run_lift, LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run_map,
      simulateQ_HasQuery_query, cachedWordSourceImpl, Functor.map_map]
    simp only [gameImpl, StateT.run_lift, LawfulMonad.bind_pure_comp]
    cases t with
    | mk p _ =>
      cases p with
      | mk a state => cases state; exact EvalDistEq.rfl
  · change _ =ᵈ (fun z => settle (z.1.1, z.1.2, z.2)) <$>
      (simulateQ (cachedWordSourceImpl codec world sampler)
      ((StateT.lift (query (spec := Full codec) (.inr (.inl q))) :
        StateT (TotalState StmtIn U) (OracleComp (Full codec)) _).run
          (projectLoggedTracked codec t).1)).run (projectLoggedTracked codec t).2.1
    simp only [StateT.run_lift, LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run_map,
      simulateQ_HasQuery_query, cachedWordSourceImpl, StateT.run_mk, Functor.map_map]
    simp only [gameImpl, StateT.run_mk, LawfulMonad.bind_pure_comp]
    cases t with
    | mk p _ =>
      cases p with
      | mk a state => cases state; exact EvalDistEq.rfl
  · have hs := wrapperSourceRoute_run_evalDistEq codec world sampler
      ((totalImpl codec q).run (projectLoggedTracked codec t).1)
      (projectLoggedTracked codec t).2.1.1 (projectLoggedTracked codec t).2.1.2
    refine (EvalDistEq.trans ?_ (hs.map (fun z => settle (z.1.1, z.1.2, z.2))).symm)
    simp only [gameImpl, trackedTotalImpl, cachedTotalImpl, QueryImpl.mk_apply,
      StateT.run_mk, LawfulMonad.bind_pure_comp, Functor.map_map, Prod.map, id_eq]
    exact EvalDistEq.rfl


/-- A raw wrapper query is either a word query or a private coin. Routing preserves its
membership in the corresponding slot, without inserting ambient queries. -/
private def wrapperRouteEntry (codec : Codec protocol U) :
    Sigma ((Word codec) + unifSpec) → Sigma (Full codec)
  | ⟨.inl key, reply⟩ => ⟨.inr (.inr key), reply⟩
  | ⟨.inr n, reply⟩ => ⟨.inl n, reply⟩

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem wrapperSourceRoute_withQueryLog (codec : Codec protocol U)
    {β : Type} (p : OracleComp ((Word codec) + unifSpec) β) :
    (simulateQ (wrapperSourceRoute (ambient := ambient) codec) p).withQueryLog =
      (fun z => (z.1, z.2.map (wrapperRouteEntry codec))) <$>
        simulateQ (wrapperSourceRoute (ambient := ambient) codec) p.withQueryLog := by
  apply withQueryLog_simulateQ_of_query _ (wrapperRouteEntry codec) _ p
  rintro (key | coin)
  · simp only [simulateQ_spec_query, withQueryLog_query, simulateQ_bind, simulateQ_pure,
      _root_.map_bind, LawfulApplicative.map_pure]
    change (query (spec := Full codec) (.inr (.inr key)) :
      OracleComp (Full codec) _).withQueryLog = _
    erw [withQueryLog_query]
    rfl
  · simp only [simulateQ_spec_query, withQueryLog_query, simulateQ_bind, simulateQ_pure,
      _root_.map_bind, LawfulApplicative.map_pure]
    change (query (spec := Full codec) (.inl coin) : OracleComp (Full codec) _).withQueryLog = _
    erw [withQueryLog_query]
    rfl

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem wrapperSourceRoute_logged_run_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (p : OracleComp ((Word codec) + unifSpec) β)
    (a : world.State) (c : (Word codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (simulateQ (wrapperSourceRoute codec) p).withQueryLog).run (a, c) =ᵈ
      (fun z => ((z.1.1, z.1.2.map (wrapperRouteEntry codec)), a, z.2)) <$>
          (simulateQ (rawCachedWordSource codec sampler) p.withQueryLog).run c := by
  rw [wrapperSourceRoute_withQueryLog, simulateQ_map, StateT.run_map]
  have h := wrapperSourceRoute_run_evalDistEq codec world sampler p.withQueryLog a c
  simpa only [Functor.map_map, Prod.map, id_eq] using
    h.map (fun z => ((z.1.1, z.1.2.map (wrapperRouteEntry codec)), z.2))

private theorem totalImpl_noAbort_log_support (codec : Codec protocol U)
    (sampler : QueryImpl (Word codec) ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : State StmtIn U)
    (cache nextCache : (Word codec).QueryCache)
    (answer : (duplexSpongeOracle StmtIn U).Range q) (next : State StmtIn U)
    (log : ((Word codec) + unifSpec).QueryLog)
    (h : (((answer, (⟨next, false⟩ : TotalState StmtIn U)), log), nextCache) ∈
      support ((simulateQ (rawCachedWordSource codec sampler)
        ((totalImpl codec q).run ⟨state, false⟩).withQueryLog).run cache)) :
    ((some (answer, next), log), nextCache) ∈ support
      ((simulateQ (rawCachedWordSource codec sampler)
        (((impl codec q).run state).run).withQueryLog).run cache) := by
  simp only [totalImpl, StateT.run_mk, Bool.false_eq_true, ite_false, withQueryLog_bind,
    simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
  obtain ⟨r, hr, h⟩ := h
  rcases r with ⟨⟨first, headLog⟩, headCache⟩
  cases first with
  | some pair =>
    rcases pair with ⟨a, next'⟩
    simp only [withQueryLog_pure, LawfulApplicative.map_pure, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff, Prod.map, id_eq, List.append_nil] at h
    cases h
    exact hr
  | none =>
    rw [withQueryLog_bind] at h
    simp only [withQueryLog_pure, LawfulApplicative.map_pure, simulateQ_map, StateT.run_map,
      _root_.support_map, Set.mem_image] at h
    obtain ⟨r, hr₀, hr⟩ := h
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at hr₀
    obtain ⟨z, -, rfl⟩ := hr₀
    have hbad := congrArg (fun a => a.1.1.2.aborted) hr
    cases hbad


/-- A native sponge step keeps the raw wrapper’s exact source query log, routed
into the full interface after the previously emitted entries, including an aborting step. -/
private theorem trackedTotalLogged_sponge_raw_support (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (s : LoggedTrackedState ambient StmtIn δ codec world.State)
    (z : (duplexSpongeOracle StmtIn U).Range q ×
      LoggedTrackedState ambient StmtIn δ codec world.State)
    (h : z ∈ support (((trackedTotalLoggedImpl codec world sampler) (.inr (.inr q))).run s)) :
    z.2.1.1 = s.1.1 ∧ z.2.1.2.table = recordSample s.1.2.table
      (SpongeTableEntry.ofQuery q z.1) ∧
      ∃ rawLog : ((Word codec) + unifSpec).QueryLog,
        z.2.2 = s.2 ++ rawLog.map (wrapperRouteEntry codec) ∧
        (((z.1, (⟨z.2.1.2.wrapper, z.2.1.2.aborted⟩ : TotalState StmtIn U)), rawLog),
          z.2.1.2.cache) ∈ support
            ((simulateQ (rawCachedWordSource codec sampler)
              ((totalImpl codec q).run ⟨s.1.2.wrapper, s.1.2.aborted⟩).withQueryLog).run
                s.1.2.cache) := by
  let raw := (totalImpl (δ := δ) codec q).run ⟨s.1.2.wrapper, s.1.2.aborted⟩
  change z ∈ support ((fun r :
      (duplexSpongeOracle StmtIn U).Range q × TotalState StmtIn U ×
        (world.State × (Word codec).QueryCache) × (Full codec).QueryLog =>
      (r.1, ((r.2.2.1.1, ⟨recordSample s.1.2.table (SpongeTableEntry.ofQuery q r.1),
        r.2.1.wrapper, r.2.2.1.2, r.2.1.aborted⟩), r.2.2.2))) <$>
      (do
        let r ← (simulateQ (cachedWordSourceImpl codec world sampler)
          (simulateQ (wrapperSourceRoute codec) raw).withQueryLog).run (s.1.1, s.1.2.cache)
        pure (r.1.1.1, r.1.1.2, r.2, s.2 ++ r.1.2))) at h
  have hr := wrapperSourceRoute_logged_run_evalDistEq codec world sampler raw s.1.1 s.1.2.cache
  simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, mem_support_bind_iff,
    mem_support_pure_iff] at h
  obtain ⟨r, hrouted, rfl⟩ := h
  rw [support_eq_of_evalDistEq hr, _root_.support_map] at hrouted
  obtain ⟨r', hraw, rfl⟩ := hrouted
  rcases r' with ⟨⟨⟨answer, ⟨next, flag⟩⟩, log⟩, nextCache⟩
  exact ⟨rfl, rfl, log, rfl, hraw⟩

/-- A successful native sponge step keeps the raw wrapper’s exact source query log, routed
into the full interface after the previously emitted entries. -/
private theorem trackedTotalLogged_sponge_support (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (s : LoggedTrackedState ambient StmtIn δ codec world.State)
    (z : (duplexSpongeOracle StmtIn U).Range q ×
      LoggedTrackedState ambient StmtIn δ codec world.State)
    (hs : s.1.2.aborted = false) (hz : z.2.1.2.aborted = false)
    (h : z ∈ support (((trackedTotalLoggedImpl codec world sampler) (.inr (.inr q))).run s)) :
    z.2.1.1 = s.1.1 ∧ z.2.1.2.table = recordSample s.1.2.table
      (SpongeTableEntry.ofQuery q z.1) ∧
      ∃ rawLog : ((Word codec) + unifSpec).QueryLog,
        z.2.2 = s.2 ++ rawLog.map (wrapperRouteEntry codec) ∧
        ((some (z.1, z.2.1.2.wrapper), rawLog), z.2.1.2.cache) ∈ support
          ((simulateQ (rawCachedWordSource codec sampler)
            (((impl codec q).run s.1.2.wrapper).run).withQueryLog).run s.1.2.cache) := by
  obtain ⟨ha, ht, log, he, hraw⟩ :=
    trackedTotalLogged_sponge_raw_support codec world sampler q s z h
  refine ⟨ha, ht, log, he, ?_⟩
  apply totalImpl_noAbort_log_support
  simpa only [hs, hz] using hraw


/-- A direct coin query changes only the private log and preserves the public observation. -/
private theorem trackedTotalLogged_coin_run (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    (n : ℕ) (s : LoggedTrackedState ambient StmtIn δ codec world.State) :
    ((trackedTotalLoggedImpl codec world sampler) (.inl n)).run s =
      (fun u => (u, (s.1, s.2 ++ [⟨.inl n, u⟩]))) <$>
        (query (spec := unifSpec) n : ProbComp _) := by
  have h : ((totalHandler codec) (.inl n)).run (projectLoggedTracked codec s).1 =
      (fun u => (u, (projectLoggedTracked codec s).1)) <$>
        (query (spec := Full codec) (.inl n) : OracleComp (Full codec) _) := by
    change ((StateT.lift (query (spec := Full codec) (.inl n)) :
      StateT (TotalState StmtIn U) (OracleComp (Full codec)) _).run
        (projectLoggedTracked codec s).1) = _
    rw [StateT.run_lift, LawfulMonad.bind_pure_comp]
  simp only [trackedTotalLoggedImpl, QueryImpl.mk_apply, StateT.run_mk, loggedTotalImpl,
    LawfulMonad.bind_pure_comp, Functor.map_map, h, withQueryLog_map]
  erw [withQueryLog_query (spec := Full codec) (.inl n)]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    cachedWordSourceImpl, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
  rfl

/-- An ambient query records its answer in place and leaves the native sponge and word states
unchanged. -/
private theorem trackedTotalLogged_ambient_run (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    (q : ι) (s : LoggedTrackedState ambient StmtIn δ codec world.State) :
    ((trackedTotalLoggedImpl codec world sampler) (.inr (.inl q))).run s =
      (fun z => (z.1, ((z.2, s.1.2), s.2 ++ [⟨.inr (.inl q), z.1⟩]))) <$>
        (world.impl q).run s.1.1 := by
  have h : ((totalHandler codec) (.inr (.inl q))).run (projectLoggedTracked codec s).1 =
      (fun u => (u, (projectLoggedTracked codec s).1)) <$>
        (query (spec := Full codec) (.inr (.inl q)) : OracleComp (Full codec) _) := by
    change ((StateT.lift (query (spec := Full codec) (.inr (.inl q))) :
      StateT (TotalState StmtIn U) (OracleComp (Full codec)) _).run
        (projectLoggedTracked codec s).1) = _
    rw [StateT.run_lift, LawfulMonad.bind_pure_comp]
  simp only [trackedTotalLoggedImpl, QueryImpl.mk_apply, StateT.run_mk, loggedTotalImpl,
    LawfulMonad.bind_pure_comp, Functor.map_map, h, withQueryLog_map]
  erw [withQueryLog_query (spec := Full codec) (.inr (.inl q))]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
  rw [simulateQ_spec_query]
  simp only [cachedWordSourceImpl, StateT.run_mk]
  rw [bind_map_left]
  rfl

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem rawCachedWordSource_run_log_cache (codec : Codec protocol U)
    (sampler : QueryImpl (Word codec) ProbComp)
    {α : Type} (p : OracleComp (challengeWordSpec StmtIn U δ codec + unifSpec) α)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    ∀ z ∈ support ((simulateQ (rawCachedWordSource codec sampler) p.withQueryLog).run cache),
      cache ≤ z.2 ∧
        ∀ (e : Sigma (challengeWordSpec StmtIn U δ codec)),
          e ∈ z.1.2.fst → z.2 e.1 = some e.2 := by
  induction p using OracleComp.inductionOn generalizing cache with
  | pure a =>
    intro z hz
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    simp [QueryLog.fst]
  | query_bind q next ih =>
    intro z hz
    simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, LawfulMonad.pure_bind,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_map, StateT.run_map,
      mem_support_bind_iff, _root_.support_map, Set.mem_image] at hz
    obtain ⟨first, hf, last, hl, rfl⟩ := hz
    have hl' := ih first.1 first.2 last hl
    rcases q with key | coin
    · change first ∈ support ((sampler.withCaching key).run cache) at hf
      refine ⟨(QueryImpl.withCaching_cache_le _ _ _ first hf).trans hl'.1, ?_⟩
      intro e he
      change e ∈ (⟨key, first.1⟩ :: (last.1.2).fst) at he
      rcases List.mem_cons.mp he with rfl | he
      · change last.2 key = some first.1
        exact hl'.1 (QueryImpl.withCaching_run_caches sampler key cache first hf)
      · exact hl'.2 e he
    · change first ∈ support ((fun u => (u, cache)) <$>
          (query (spec := unifSpec) coin : ProbComp _)) at hf
      rw [_root_.support_map] at hf
      obtain ⟨_, _, rfl⟩ := hf
      exact hl'

private theorem readLog_map_fst_of_cache {κ : Type} {wordSpec : OracleSpec κ}
    (cache : wordSpec.QueryCache) (log : wordSpec.QueryLog)
    (hcache : ∀ e ∈ log, cache e.1 = some e.2) :
    (log.map Sigma.fst).filterMap (fun key => (cache key).map (Sigma.mk key)) = log := by
  induction log with
  | nil => rfl
  | cons e tail ih =>
    have he := hcache e List.mem_cons_self
    simp only [List.map_cons, List.filterMap_cons, he, Option.map_some, Sigma.eta,
      ih (fun x hx => hcache x (List.mem_cons_of_mem _ hx))]

/-- A native uniform-source step's decoded word-log entries are the cache reads at precisely
the first-block keys recovered from the final occurrence log. -/
private theorem rawCachedWordSource_impl_log_from_final_log
    (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)) ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : State StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache)
    {table after newer all : SpongeTable StmtIn U}
    (hr : SpongeTable.Records state.table table) (hcf : table.CollisionFree)
    (hp : PendingKeys (δ := δ) (StaticCodec.toCodec schedule sc) state.pending table)
    (answer : (duplexSpongeOracle StmtIn U).Range q) (next : State StmtIn U)
    (hstep : SpongeTable.Recorded table (SpongeTableEntry.ofQuery q answer) after)
    (hall : SpongeTable.Records all (newer ++ after))
    (hcfAll : SpongeTable.CollisionFree (newer ++ after))
    (log : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc) + unifSpec).QueryLog)
    (nextCache : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache)
    (finalCache : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache)
    (hle : nextCache ≤ finalCache)
    (h : ((some (answer, next), log), nextCache) ∈ support
      ((simulateQ (rawCachedWordSource (StaticCodec.toCodec schedule sc) sampler)
        (((impl (StaticCodec.toCodec schedule sc) q).run state).run).withQueryLog).run cache)) :
    log.fst = (match (generalizing := false) q with
      | .inr (.inl input) =>
        match backtrackSqueezeKey (δ := δ) (StaticCodec.toCodec schedule sc) all input with
        | .some key => if key.block = 0 then [(key.stmt, key.salt, key.node)] else []
        | _ => []
      | _ => []).filterMap (fun key => (finalCache key).map (Sigma.mk key)) := by
  let codec := StaticCodec.toCodec schedule sc
  have hraw := mem_support_of_mem_support_simulateQ_run
    (rawCachedWordSource codec sampler) _ cache h
  have hkeys := impl_queryKeys_from_final_log schedule sc haligned q state hr hcf hp
    answer next hstep hall hcfAll log hraw
  have hcache (e) (he : e ∈ log.fst) : finalCache e.1 = some e.2 :=
    hle ((rawCachedWordSource_run_log_cache codec sampler _ cache _ h).2 e he)
  exact (readLog_map_fst_of_cache _ _ hcache).symm.trans
    (congrArg (List.filterMap fun key => (finalCache key).map (Sigma.mk key)) hkeys)


omit [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem recordSample_extends (table : SpongeTable StmtIn U)
    (e : SpongeTableEntry StmtIn U) : ∃ newer, recordSample table e = newer ++ table := by
  cases e <;> simp only [recordSample] <;> split
  all_goals first | exact ⟨[], rfl⟩ | exact ⟨[_], rfl⟩

private theorem loggedTotal_aborted_persists (codec : Codec protocol U)
    (sampler : QueryImpl (Word codec) ProbComp) (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : State StmtIn U) (cache : (Word codec).QueryCache)
    (z : (((duplexSpongeOracle StmtIn U).Range q × TotalState StmtIn U) ×
      ((Word codec) + unifSpec).QueryLog) × (Word codec).QueryCache)
    (hz : z ∈ support ((simulateQ (rawCachedWordSource codec sampler)
      ((totalImpl codec q).run ⟨state, true⟩).withQueryLog).run cache)) :
    z.1.1.2.aborted = true := by
  have h := mem_support_of_mem_support_simulateQ_run _ _ _ hz
  simp only [totalImpl, StateT.run_mk, ite_true, withQueryLog_bind,
    mem_support_bind_iff, withQueryLog_pure, LawfulApplicative.map_pure,
    mem_support_pure_iff, Prod.map, id_eq, List.append_nil] at h
  obtain ⟨r, -, he⟩ := h
  exact congrArg (fun u => u.1.2.aborted) he

/-- Later steps preserve sampled entries and cached word replies, and cannot clear an abort. -/
private theorem trackedLogged_step_mono (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    (q : (PublicGame).Domain) (s : LoggedTrackedState ambient StmtIn δ codec world.State)
    (z : (PublicGame).Range q × LoggedTrackedState ambient StmtIn δ codec world.State)
    (hz : z ∈ support (((trackedTotalLoggedImpl codec world sampler) q).run s)) :
    (∃ newer, z.2.1.2.table = newer ++ s.1.2.table) ∧
      s.1.2.cache ≤ z.2.1.2.cache ∧ (s.1.2.aborted = true → z.2.1.2.aborted = true) := by
  rcases q with n | q | q
  · rw [trackedTotalLogged_coin_run, _root_.support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨⟨[], rfl⟩, le_rfl, id⟩
  · rw [trackedTotalLogged_ambient_run, _root_.support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact ⟨⟨[], rfl⟩, le_rfl, id⟩
  · obtain ⟨_, ht, log, _, hraw⟩ :=
      trackedTotalLogged_sponge_raw_support codec world sampler q s z hz
    have hcache := (rawCachedWordSource_run_log_cache codec sampler _ _ _ hraw).1
    refine ⟨ht.symm ▸ recordSample_extends _ _, hcache, ?_⟩
    intro hb
    rw [hb] at hraw
    exact loggedTotal_aborted_persists codec sampler q s.1.2.wrapper s.1.2.cache _ hraw

/-- The same monotonicity conditions hold throughout an adaptive run. -/
theorem trackedLogged_run_mono (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (p : OracleComp PublicGame β)
    (s : LoggedTrackedState ambient StmtIn δ codec world.State)
    (z : β × LoggedTrackedState ambient StmtIn δ codec world.State)
    (hz : z ∈ support ((simulateQ (trackedTotalLoggedImpl codec world sampler) p).run s)) :
    (∃ newer, z.2.1.2.table = newer ++ s.1.2.table) ∧
      s.1.2.cache ≤ z.2.1.2.cache ∧ (s.1.2.aborted = true → z.2.1.2.aborted = true) := by
  induction p using OracleComp.inductionOn generalizing s z with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    exact ⟨⟨[], rfl⟩, le_rfl, id⟩
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨r, hr, hz⟩ := hz
    obtain ⟨⟨first, hfirst⟩, h₁, ha₁⟩ := trackedLogged_step_mono codec world sampler q s r hr
    obtain ⟨⟨last, hlast⟩, h₂, ha₂⟩ := ih r.1 r.2 z hz
    exact ⟨⟨last ++ first, by rw [hlast, hfirst, List.append_assoc]⟩, h₁.trans h₂, ha₂ ∘ ha₁⟩


section Recorded

variable (schedule : StaticProtocol) (sc : StaticCodec U schedule)
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
local notation "CodecS" => StaticCodec.toCodec schedule sc

/-- The tracked table records every public occurrence after deduplicating sampled entries.
Pending tails stay at exactly the positive verifier-message block they are to materialize. -/
structure LoggedWrapperValid (state : TrackedWordState StmtIn U δ CodecS) : Prop where
  records : SpongeTable.Records state.wrapper.table state.table
  fresh : PendingFresh state.wrapper.pending state.table
  keys : PendingKeys (δ := δ) CodecS state.wrapper.pending state.table

omit [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)] in
/-- The empty native wrapper and cache satisfy the occurrence and pending-tail invariants. -/
theorem LoggedWrapperValid.empty :
    LoggedWrapperValid schedule sc (⟨[], {}, ∅, false⟩ :
      TrackedWordState StmtIn U δ CodecS) :=
  ⟨.nil, PendingFresh.nil [], by simp [PendingKeys]⟩

private theorem rawSupport_of_loggedSupport {κ β : Type} {spec : OracleSpec κ}
    (p : OracleComp spec β) (z : β × spec.QueryLog) (hz : z ∈ support p.withQueryLog) :
    z.1 ∈ support p := by
  have he : Prod.fst <$> p.withQueryLog = p := loggingOracle.fst_map_run_simulateQ p
  rw [← he, _root_.support_map]
  exact ⟨z, hz, rfl⟩

/-- On a successful collision-free sponge step, the concrete wrapper records its sampling
operation and preserves the pending-key invariants. -/
private theorem trackedLogged_good_sponge_step
    (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word CodecS) ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (s : LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (z : (duplexSpongeOracle StmtIn U).Range q ×
      LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (hi : LoggedWrapperValid schedule sc s.1.2)
    (hgood : z.2.1.2.table.CollisionFree) (ha : z.2.1.2.aborted = false)
    (hz : z ∈ support (((trackedTotalLoggedImpl CodecS world sampler) (.inr (.inr q))).run s)) :
    LoggedWrapperValid schedule sc z.2.1.2 ∧
      SpongeTable.Recorded s.1.2.table (SpongeTableEntry.ofQuery q z.1) z.2.1.2.table ∧
      z.2.1.2.wrapper.table = SpongeTableEntry.ofQuery q z.1 :: s.1.2.wrapper.table := by
  obtain ⟨⟨added, hadded⟩, _, hpersist⟩ :=
    trackedLogged_step_mono CodecS world sampler (.inr (.inr q)) s z hz
  have hb : s.1.2.aborted = false := by
    cases h : s.1.2.aborted
    · rfl
    · rw [hpersist h] at ha
      contradiction
  have hc : s.1.2.table.CollisionFree := by
    rw [hadded] at hgood
    exact hgood.of_append
  obtain ⟨_, ht, log, _, hraw⟩ :=
    trackedTotalLogged_sponge_support CodecS world sampler q s z hb ha hz
  have hu := rawSupport_of_loggedSupport _ _
    (mem_support_of_mem_support_simulateQ_run _ _ _ hraw)
  obtain ⟨hoc, nextTable, hstep, hp, hf⟩ :=
    impl_records CodecS q s.1.2.wrapper s.1.2.table hi.records hc hi.fresh hu
  have he := (recordSample_eq_of_recorded hstep).symm.trans ht.symm
  subst nextTable
  exact ⟨⟨hp, hf hgood, impl_pendingKeys schedule sc haligned q s.1.2.wrapper hi.records
    hc hgood hi.keys hstep hu⟩, hstep, hoc⟩

/-- Every step in a successful collision-free run preserves the concrete wrapper invariant. -/
private theorem trackedLogged_good_step (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word CodecS) ProbComp)
    (q : (PublicGame).Domain)
    (s : LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (z : (PublicGame).Range q × LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (hi : LoggedWrapperValid schedule sc s.1.2)
    (hgood : z.2.1.2.table.CollisionFree) (ha : z.2.1.2.aborted = false)
    (hz : z ∈ support (((trackedTotalLoggedImpl CodecS world sampler) q).run s)) :
    LoggedWrapperValid schedule sc z.2.1.2 := by
  rcases q with n | q | q
  · rw [trackedTotalLogged_coin_run, _root_.support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hi
  · rw [trackedTotalLogged_ambient_run, _root_.support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    exact hi
  · exact (trackedLogged_good_sponge_step schedule sc haligned world sampler q s z hi
      hgood ha hz).1

/-- The tracked native invariant holds at the end of any successful collision-free run. -/
theorem trackedLogged_good_run (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word CodecS) ProbComp)
    {β : Type} (p : OracleComp PublicGame β)
    (s : LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (z : β × LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (hi : LoggedWrapperValid schedule sc s.1.2)
    (hgood : z.2.1.2.table.CollisionFree) (ha : z.2.1.2.aborted = false)
    (hz : z ∈ support ((simulateQ (trackedTotalLoggedImpl CodecS world sampler) p).run s)) :
    LoggedWrapperValid schedule sc z.2.1.2 := by
  induction p using OracleComp.inductionOn generalizing s z with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    exact hi
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨r, hr, hz⟩ := hz
    obtain ⟨⟨newer, he⟩, _, hpersist⟩ := trackedLogged_run_mono CodecS world sampler _ r.2 z hz
    have hm : r.2.1.2.table.CollisionFree := by
      rw [he] at hgood
      exact hgood.of_append
    have hb : r.2.1.2.aborted = false := by
      cases h : r.2.1.2.aborted
      · rfl
      · rw [hpersist h] at ha
        contradiction
    have hvalid := trackedLogged_good_step schedule sc haligned world sampler q s r hi hm hb hr
    exact ih r.1 r.2 z hvalid hgood ha hz


omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The routed public entries contain just the raw word queries and no private coins. -/
private theorem wrapperRouteEntry_publicQueries (codec : Codec protocol U)
    (log : ((Word codec) + unifSpec).QueryLog) :
    QueryLog.publicQueries
      (show (Full codec).QueryLog from log.map (wrapperRouteEntry (ambient := ambient) codec)) =
      QueryLog.inr (spec₁ := ambient) log.fst := by
  induction log with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key | coin, answer⟩
    · simp only [List.map_cons, wrapperRouteEntry, QueryLog.publicQueries, QueryLog.snd,
        QueryLog.fst, QueryLog.inr, List.filterMap_cons, List.map_cons]
      exact congrArg (List.cons ⟨.inr key, answer⟩) ih
    · exact ih

/-- Rebuild the source entry of an observed oracle call using the final occurrence table and
word cache. Only ambient replies and first-block verifier-message queries enter this log. -/
def sourceLogEntry (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U) (cache : (Word codec).QueryCache) :
    Sigma PublicGame → (ambient + (Word codec)).QueryLog
  | ⟨.inl _, _⟩ => []
  | ⟨.inr (.inl q), reply⟩ => [⟨.inl q, reply⟩]
  | ⟨.inr (.inr (.inl _)), _⟩ => []
  | ⟨.inr (.inr (.inr (.inr _))), _⟩ => []
  | ⟨.inr (.inr (.inr (.inl input))), _⟩ =>
    match backtrackSqueezeKey codec occurrences input with
    | .some key =>
      if key.block = 0 then
        let k := (key.stmt, key.salt, key.node)
        ((cache k).map (fun reply => ⟨.inr k, reply⟩)).toList
      else []
    | _ => []

/-- On a successful collision-free step, the chronological source log appends the entry
obtained from the final logged boundaries and cached words. -/
private theorem trackedLogged_step_readback (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word CodecS) ProbComp)
    (q : (PublicGame).Domain)
    (s : LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (z : (PublicGame).Range q × LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (hi : LoggedWrapperValid schedule sc s.1.2)
    (hgood : z.2.1.2.table.CollisionFree) (ha : z.2.1.2.aborted = false)
    (hz : z ∈ support (((trackedTotalLoggedImpl CodecS world sampler) q).run s))
    (all newer : SpongeTable StmtIn U)
    (hall : SpongeTable.Records all (newer ++ z.2.1.2.table))
    (hcf : (newer ++ z.2.1.2.table).CollisionFree)
    (cache : (Word CodecS).QueryCache) (hle : z.2.1.2.cache ≤ cache) :
    z.2.2.publicQueries = s.2.publicQueries ++ sourceLogEntry CodecS all cache ⟨q, z.1⟩ := by
  rcases q with n | q | q
  · rw [trackedTotalLogged_coin_run, _root_.support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp only [sourceLogEntry, QueryLog.publicQueries, QueryLog.snd_append]
    rfl
  · rw [trackedTotalLogged_ambient_run, _root_.support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    simp only [sourceLogEntry, QueryLog.publicQueries, QueryLog.snd_append]
    rfl
  · obtain ⟨⟨added, hadded⟩, _, hpersist⟩ :=
      trackedLogged_step_mono CodecS world sampler (.inr (.inr q)) s z hz
    have hb : s.1.2.aborted = false := by
      cases h : s.1.2.aborted
      · rfl
      · rw [hpersist h] at ha
        contradiction
    have hc : s.1.2.table.CollisionFree := by
      rw [hadded] at hgood
      exact hgood.of_append
    obtain ⟨_, _, log, hlog, hraw⟩ :=
      trackedTotalLogged_sponge_support CodecS world sampler q s z hb ha hz
    have hr := (trackedLogged_good_sponge_step schedule sc haligned world sampler q s z hi
      hgood ha hz).2.1
    have he := rawCachedWordSource_impl_log_from_final_log schedule sc haligned sampler q
      s.1.2.wrapper s.1.2.cache hi.records hc hi.keys z.1 z.2.1.2.wrapper hr hall hcf log
      z.2.1.2.cache cache hle hraw
    rw [hlog]
    simp only [QueryLog.publicQueries, QueryLog.snd_append]
    change QueryLog.publicQueries s.2 ++ QueryLog.publicQueries
      (show (Full CodecS).QueryLog from log.map (wrapperRouteEntry (ambient := ambient) CodecS)) =
      QueryLog.publicQueries s.2 ++ sourceLogEntry CodecS all cache ⟨.inr (.inr q), z.1⟩
    rw [wrapperRouteEntry_publicQueries, he]
    congr 1
    rcases q with stmt | input | output
    · rfl
    · dsimp only [sourceLogEntry]
      cases hk : backtrackSqueezeKey (δ := δ) CodecS all input with
      | err => rfl
      | noResult => rfl
      | some key =>
        by_cases hb' : key.block = 0
        · cases h : cache (key.stmt, key.salt, key.node) <;> simp [QueryLog.inr, hb', h]
        · simp [QueryLog.inr, hb']
    · rfl

/-- The actual emitted source log of a good adaptive run is the ordered readback from its
complete original query log and final word cache, with repeated replies and ambient order. -/
theorem trackedLogged_run_readback (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word CodecS) ProbComp)
    {β : Type} (p : OracleComp PublicGame β)
    (s : LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (z : (β × (PublicGame).QueryLog) × LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (hi : LoggedWrapperValid schedule sc s.1.2)
    (hgood : z.2.1.2.table.CollisionFree) (ha : z.2.1.2.aborted = false)
    (hz : z ∈ support ((simulateQ (trackedTotalLoggedImpl CodecS world sampler)
      p.withQueryLog).run s))
    (all newer : SpongeTable StmtIn U)
    (hall : SpongeTable.Records all (newer ++ z.2.1.2.table))
    (hcf : (newer ++ z.2.1.2.table).CollisionFree)
    (cache : (Word CodecS).QueryCache) (hle : z.2.1.2.cache ≤ cache) :
    z.2.2.publicQueries = s.2.publicQueries ++ z.1.2.flatMap
      (sourceLogEntry CodecS all cache) := by
  induction p using OracleComp.inductionOn generalizing s z with
  | pure x =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    simp
  | query_bind q next ih =>
    simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, LawfulMonad.pure_bind,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_map, StateT.run_map,
      mem_support_bind_iff, _root_.support_map, Set.mem_image] at hz
    obtain ⟨mid, hmid, last, hlast, rfl⟩ := hz
    obtain ⟨⟨middle, he⟩, hcache, hpersist⟩ :=
      trackedLogged_run_mono CodecS world sampler _ mid.2 last hlast
    have hm : mid.2.1.2.table.CollisionFree := by
      rw [he] at hgood
      exact hgood.of_append
    have hb : mid.2.1.2.aborted = false := by
      cases h : mid.2.1.2.aborted
      · rfl
      · rw [hpersist h] at ha
        contradiction
    have hvil := trackedLogged_good_step schedule sc haligned world sampler q s mid hi hm hb hmid
    have hext : newer ++ last.2.1.2.table = (newer ++ middle) ++ mid.2.1.2.table := by
      rw [he, List.append_assoc]
    have hh := trackedLogged_step_readback schedule sc haligned world sampler q s mid hi
      hm hb hmid all (newer ++ middle) (hext ▸ hall) (hext ▸ hcf) cache (hcache.trans hle)
    have ht := ih mid.1 mid.2 last hvil hgood ha hlast hall hcf hle
    simp only [Prod.map, id_eq, List.singleton_append, List.flatMap_cons]
    rw [ht, hh, List.append_assoc]

/-- A successful step appends the original sponge occurrence once, including cache hits. -/
private theorem trackedLogged_step_occurrences (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word CodecS) ProbComp)
    (q : (PublicGame).Domain)
    (s : LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (z : (PublicGame).Range q × LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (hi : LoggedWrapperValid schedule sc s.1.2)
    (hgood : z.2.1.2.table.CollisionFree) (ha : z.2.1.2.aborted = false)
    (hz : z ∈ support (((trackedTotalLoggedImpl CodecS world sampler) q).run s)) :
    z.2.1.2.wrapper.table = appendGameOccurrence s.1.2.wrapper.table ⟨q, z.1⟩ := by
  rcases q with n | q | q
  · rw [trackedTotalLogged_coin_run, _root_.support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  · rw [trackedTotalLogged_ambient_run, _root_.support_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  · exact (trackedLogged_good_sponge_step schedule sc haligned world sampler q s z hi
      hgood ha hz).2.2

/-- The native wrapper's occurrence table is exactly the original public sponge log, newest
first. -/
theorem trackedLogged_run_occurrences (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word CodecS) ProbComp)
    {β : Type} (p : OracleComp PublicGame β)
    (s : LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (z : (β × (PublicGame).QueryLog) × LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (hi : LoggedWrapperValid schedule sc s.1.2)
    (hgood : z.2.1.2.table.CollisionFree) (ha : z.2.1.2.aborted = false)
    (hz : z ∈ support ((simulateQ (trackedTotalLoggedImpl CodecS world sampler)
      p.withQueryLog).run s)) (tag : Bool) :
    z.2.1.2.wrapper.table =
      TraceTransform.occurrenceTable (z.1.2.publicQueries.map (tag, ·)) ++ s.1.2.wrapper.table := by
  rw [← foldl_appendGameOccurrence]
  induction p using OracleComp.inductionOn generalizing s z with
  | pure x =>
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    rfl
  | query_bind q next ih =>
    simp only [withQueryLog_bind, withQueryLog_query, bind_assoc, LawfulMonad.pure_bind,
      simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_map, StateT.run_map,
      mem_support_bind_iff, _root_.support_map, Set.mem_image] at hz
    obtain ⟨mid, hmid, last, hlast, rfl⟩ := hz
    obtain ⟨⟨newer, he⟩, _, hpersist⟩ :=
      trackedLogged_run_mono CodecS world sampler _ mid.2 last hlast
    have hm : mid.2.1.2.table.CollisionFree := by
      rw [he] at hgood
      exact hgood.of_append
    have hb : mid.2.1.2.aborted = false := by
      cases h : mid.2.1.2.aborted
      · rfl
      · rw [hpersist h] at ha
        contradiction
    have hvil := trackedLogged_good_step schedule sc haligned world sampler q s mid hi hm hb hmid
    have heq := trackedLogged_step_occurrences schedule sc haligned world sampler q s mid hi
      hm hb hmid
    have ht := ih mid.1 mid.2 last hvil hgood ha hlast
    simpa only [Prod.map, id_eq, List.singleton_append, List.foldl_cons, heq] using ht

end Recorded

omit [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Readback on all original queries agrees with readback on the public subsequence. -/
private theorem sourceLogEntry_flatMap_public (codec : Codec protocol U)
    (all : SpongeTable StmtIn U) (cache : (Word codec).QueryCache)
    (log : (PublicGame).QueryLog) :
    log.flatMap (sourceLogEntry codec all cache) =
      log.publicQueries.flatMap (fun e => sourceLogEntry codec all cache ⟨.inr e.1, e.2⟩) := by
  induction log with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨coin | q, answer⟩
    · exact ih
    · simpa only [List.flatMap_cons, QueryLog.publicQueries, QueryLog.snd,
        List.filterMap_cons] using
          congrArg (sourceLogEntry codec all cache ⟨.inr q, answer⟩ ++ ·) ih

private def decodedSourceEntry (codec : Codec protocol U) :
    Sigma (ambient + (Word codec)) → Sigma (ambient + TraceTransform.targetSpec StmtIn U δ protocol)
  | ⟨.inl q, answer⟩ => ⟨.inl q, answer⟩
  | ⟨.inr key, answer⟩ => ⟨.inr key, answer.1⟩

omit [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- A successful tagged trace has exactly the decoded source entries recovered by the
native readback. The source order and repeated replies agree. -/
private theorem traceFromCache_eq_decoded_readback {Tag : Type} (codec : Codec protocol U)
    (all : SpongeTable StmtIn U) (cache : (Word codec).QueryCache)
    (log : TraceTransform.TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    {translated : TraceTransform.TaggedLog Tag
      (ambient + TraceTransform.targetSpec StmtIn U δ protocol)}
    (h : TraceTransform.traceFromCache codec all cache log = some translated) :
    translated.map Prod.snd = (log.flatMap (fun e =>
      sourceLogEntry codec all cache ⟨.inr e.2.1, e.2.2⟩)).map (decodedSourceEntry codec) := by
  induction log generalizing translated with
  | nil =>
    have he := Option.some.inj h
    subst translated
    rfl
  | cons e rest ih =>
    rcases e with ⟨tag, ⟨q | stmt | input | output, answer⟩⟩
    · cases ht : TraceTransform.traceFromCache codec all cache rest with
      | none => simp [TraceTransform.traceFromCache, ht] at h
      | some tail =>
        have he : (tag, ⟨.inl q, answer⟩) :: tail = translated := by
          simpa [TraceTransform.traceFromCache, ht] using h
        subst translated
        exact congrArg (List.cons ⟨.inl q, answer⟩) (ih ht)
    · exact ih h
    · cases hp : backtrackSqueezeKey (δ := δ) codec all input with
      | err => simp [TraceTransform.traceFromCache, hp] at h
      | noResult =>
        simpa only [List.flatMap_cons, sourceLogEntry, hp, List.nil_append] using
          ih (by simpa only [TraceTransform.traceFromCache, hp] using h)
      | some key =>
        by_cases hb : key.block = 0
        · cases hc : cache (key.stmt, key.salt, key.node) with
          | none => simp [TraceTransform.traceFromCache, hp, hb, hc] at h
          | some reply =>
            cases ht : TraceTransform.traceFromCache codec all cache rest with
            | none => simp [TraceTransform.traceFromCache, hp, hb, hc, ht] at h
            | some tail =>
              have he :
                  (tag, ⟨.inr (key.stmt, key.salt, key.node), reply.1⟩) :: tail = translated := by
                simpa [TraceTransform.traceFromCache, hp, hb, hc, ht] using h
              subst translated
              simpa only [List.flatMap_cons, sourceLogEntry, hp, hb, ite_true, hc,
                Option.map_some, Option.toList_some, List.singleton_append, List.map_cons,
                decodedSourceEntry] using
                congrArg (List.cons ⟨.inr (key.stmt, key.salt, key.node), reply.1⟩) (ih ht)
        · simpa only [List.flatMap_cons, sourceLogEntry, hp, hb, ite_false, List.nil_append] using
            ih (by simpa [TraceTransform.traceFromCache, hp, hb] using h)
    · exact ih h

omit [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Translating a concatenated tagged log splits into translations of its two phases under
the same final occurrence table and word cache. -/
theorem traceFromCache_split {Tag : Type} (codec : Codec protocol U)
    (all : SpongeTable StmtIn U) (cache : (Word codec).QueryCache)
    (beforeLog afterLog : TraceTransform.TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    {translated : TraceTransform.TaggedLog Tag
      (ambient + TraceTransform.targetSpec StmtIn U δ protocol)}
    (h : TraceTransform.traceFromCache codec all cache (beforeLog ++ afterLog) = some translated) :
    ∃ left right,
      TraceTransform.traceFromCache codec all cache beforeLog = some left ∧
      TraceTransform.traceFromCache codec all cache afterLog = some right ∧
      translated = left ++ right := by
  induction beforeLog generalizing translated with
  | nil => exact ⟨[], translated, rfl, h, rfl⟩
  | cons entry rest ih =>
    rcases entry with ⟨tag, ⟨q | stmt | input | output, answer⟩⟩
    · cases ht : TraceTransform.traceFromCache codec all cache (rest ++ afterLog) with
      | none => simp [TraceTransform.traceFromCache, ht] at h
      | some tail =>
        have he : (tag, ⟨.inl q, answer⟩) :: tail = translated := by
          simpa [TraceTransform.traceFromCache, ht] using h
        obtain ⟨left, right, hl, hr, rfl⟩ := ih ht
        subst translated
        exact ⟨(tag, ⟨.inl q, answer⟩) :: left, right,
          by simp [TraceTransform.traceFromCache, hl], hr, rfl⟩
    · exact ih h
    · cases hp : backtrackSqueezeKey (δ := δ) codec all input with
      | err => simp [TraceTransform.traceFromCache, hp] at h
      | noResult =>
        obtain ⟨left, right, hl, hr, rfl⟩ := ih (by
          simpa only [List.cons_append, TraceTransform.traceFromCache, hp] using h)
        exact ⟨left, right, by simp [TraceTransform.traceFromCache, hp, hl], hr, rfl⟩
      | some key =>
        by_cases hb : key.block = 0
        · cases hc : cache (key.stmt, key.salt, key.node) with
          | none => simp [TraceTransform.traceFromCache, hp, hb, hc] at h
          | some reply =>
            cases ht : TraceTransform.traceFromCache codec all cache (rest ++ afterLog) with
            | none => simp [TraceTransform.traceFromCache, hp, hb, hc, ht] at h
            | some tail =>
              have he :
                  (tag, ⟨.inr (key.stmt, key.salt, key.node), reply.1⟩) :: tail = translated := by
                simpa [TraceTransform.traceFromCache, hp, hb, hc, ht] using h
              obtain ⟨left, right, hl, hr, rfl⟩ := ih ht
              subst translated
              exact ⟨(tag, ⟨.inr (key.stmt, key.salt, key.node), reply.1⟩) :: left, right,
                by simp [TraceTransform.traceFromCache, hp, hb, hc, hl], hr, rfl⟩
        · obtain ⟨left, right, hl, hr, rfl⟩ := ih (by
            simpa [TraceTransform.traceFromCache, hp, hb] using h)
          exact ⟨left, right, by simp [TraceTransform.traceFromCache, hp, hb, hl], hr, rfl⟩
    · exact ih h

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Dropping the tags of a translated trace preserves the order and multiplicity of word keys. -/
theorem translatedWordKey_map_snd {Tag : Type} (tag : Tag)
    (log : TraceTransform.TaggedLog Tag (ambient + TraceTransform.targetSpec StmtIn U δ protocol)) :
    (log.map Prod.snd).filterMap (fun e => TraceTransform.translatedWordKey (tag, e)) =
      log.filterMap TraceTransform.translatedWordKey := by
  rw [List.filterMap_map]
  congr 1

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Decoding the source replies and removing private coins preserves all source word keys. -/
theorem decodedWordLog_wordKeys (codec : Codec protocol U) (log : (Full codec).QueryLog) :
    (decodedWordLog codec log).filterMap (fun e => TraceTransform.translatedWordKey (false, e)) =
      log.filterMap (sourceWordKey codec) := by
  induction log with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨coin | q | key, answer⟩
    · exact ih
    · exact ih
    · exact congrArg (key :: ·) ih

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- A translated prover log with the same decoded replies has the actual source key list. -/
theorem translatedWordKeys_eq_sourceWordKeys (codec : Codec protocol U)
    (log : (Full codec).QueryLog)
    (translated : TraceTransform.TaggedLog Bool
      (ambient + TraceTransform.targetSpec StmtIn U δ protocol))
    (h : decodedWordLog codec log = translated.map Prod.snd) :
    translated.filterMap TraceTransform.translatedWordKey =
      log.filterMap (sourceWordKey codec) := by
  rw [← translatedWordKey_map_snd false, ← h, decodedWordLog_wordKeys]

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The verifier's translated source keys are precisely its ordered verifier-message nodes
under the statement and salt of the proof. -/
theorem verifierTrace_filterMap_wordKeys {Tag : Type} (tag : Tag)
    (stmt : StmtIn) (salt : Vector U δ)
    (entries : List (Sigma (challengeSpec plainRoles protocol))) (decisionLog : ambient.QueryLog) :
    ((entries.map fun e => (tag, ⟨.inr (stmt, salt, e.1), e.2⟩)) ++
      (decisionLog.map fun e => (tag, ⟨.inl e.1, e.2⟩)) :
      TraceTransform.TaggedLog Tag (ambient + TraceTransform.targetSpec StmtIn U δ protocol)
    ).filterMap TraceTransform.translatedWordKey =
      entries.map (fun e => (stmt, salt, e.1)) := by
  have hAmbient : (decisionLog.map (fun e => (tag, ⟨.inl e.1, e.2⟩)) :
      TraceTransform.TaggedLog Tag (ambient + TraceTransform.targetSpec StmtIn U δ protocol)
    ).filterMap TraceTransform.translatedWordKey = [] := by
    induction decisionLog with
    | nil => rfl
    | cons entry rest ih => exact ih
  rw [List.filterMap_append, hAmbient, List.append_nil, List.filterMap_map]
  exact List.filterMap_eq_map_iff_forall_eq_some.mpr fun _ _ => rfl

section Trace

variable (schedule : StaticProtocol) (sc : StaticCodec U schedule)
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

local notation "CodecS" => StaticCodec.toCodec schedule sc

/-- The recorded source log of a successful collision-free phase equals the decoded log from
the same original query occurrences and the final cache. The tag identifies the phase. -/
theorem trackedLogged_run_trace_readback (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word CodecS) ProbComp)
    {β Tag : Type} (p : OracleComp PublicGame β)
    (s : LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (z : (β × (PublicGame).QueryLog) × LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (hi : LoggedWrapperValid schedule sc s.1.2)
    (hgood : z.2.1.2.table.CollisionFree) (ha : z.2.1.2.aborted = false)
    (hz : z ∈ support ((simulateQ (trackedTotalLoggedImpl CodecS world sampler)
      p.withQueryLog).run s))
    (all newer : SpongeTable StmtIn U)
    (hall : SpongeTable.Records all (newer ++ z.2.1.2.table))
    (hcf : (newer ++ z.2.1.2.table).CollisionFree)
    (cache : (Word CodecS).QueryCache) (hle : z.2.1.2.cache ≤ cache)
    (tag : Tag) {translated : TraceTransform.TaggedLog Tag
      (ambient + TraceTransform.targetSpec StmtIn U δ schedule.toProtocol)}
    (htrace : TraceTransform.traceFromCache CodecS all cache
      (z.1.2.publicQueries.map (tag, ·)) = some translated) :
    decodedWordLog CodecS z.2.2 = decodedWordLog CodecS s.2 ++ translated.map Prod.snd := by
  have hr := trackedLogged_run_readback schedule sc haligned world sampler p s z hi hgood ha hz
    all newer hall hcf cache hle
  have hd := traceFromCache_eq_decoded_readback CodecS all cache _ htrace
  rw [sourceLogEntry_flatMap_public] at hr
  change z.2.2.publicQueries.map (decodedSourceEntry CodecS) =
    s.2.publicQueries.map (decodedSourceEntry CodecS) ++ translated.map Prod.snd
  rw [hr, hd, List.map_append, List.flatMap_map]

/-- The actual source log of the native prover equals the prover part of the translated
two-phase trace, even when backward scanning uses the final verifier-extended table. -/
theorem trackedLogged_run_trace (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word CodecS) ProbComp)
    {β : Type} (p : OracleComp PublicGame β)
    (s : LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (z : (β × (PublicGame).QueryLog) × LoggedTrackedState ambient StmtIn δ CodecS world.State)
    (hi : LoggedWrapperValid schedule sc s.1.2)
    (hgood : z.2.1.2.table.CollisionFree) (ha : z.2.1.2.aborted = false)
    (hz : z ∈ support ((simulateQ (trackedTotalLoggedImpl CodecS world sampler)
      p.withQueryLog).run s))
    (all newer : SpongeTable StmtIn U)
    (hall : SpongeTable.Records all (newer ++ z.2.1.2.table))
    (hcf : (newer ++ z.2.1.2.table).CollisionFree)
    (cache : (Word CodecS).QueryCache) (hle : z.2.1.2.cache ≤ cache)
    (verifierLog : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    {translated : TraceTransform.TaggedLog Bool
      (ambient + TraceTransform.targetSpec StmtIn U δ schedule.toProtocol)}
    (htrace : TraceTransform.traceFromCache CodecS all cache
      (z.1.2.publicQueries.map (false, ·) ++ verifierLog.map (true, ·)) = some translated) :
    ∃ prover verify,
      TraceTransform.traceFromCache CodecS all cache
        (z.1.2.publicQueries.map (false, ·)) = some prover ∧
      TraceTransform.traceFromCache CodecS all cache (verifierLog.map (true, ·)) = some verify ∧
      translated = prover ++ verify ∧
      decodedWordLog CodecS z.2.2 = decodedWordLog CodecS s.2 ++ prover.map Prod.snd := by
  obtain ⟨prover, verify, hp, hv, hsplit⟩ := traceFromCache_split CodecS all cache _ _ htrace
  refine ⟨prover, verify, hp, hv, hsplit, ?_⟩
  exact trackedLogged_run_trace_readback schedule sc haligned world sampler p s z hi hgood ha hz
    all newer hall hcf cache hle false hp

end Trace

end Concrete
end Interactive.DuplexSponge.D2SQuery
