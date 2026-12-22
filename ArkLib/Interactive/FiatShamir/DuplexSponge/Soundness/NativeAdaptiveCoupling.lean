/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeQueryCoupling
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordGameBound

/-!
# Coupling the native D2S wrapper over adaptive runs

The history game lazily draws the blocks a query exposes. A completion kernel fills the
unexposed suffixes, giving the pending rate cache of the native wrapper and the source word
cache. The joint one-query law lifts to arbitrary adaptive continuations, including stateful
ambient queries. The comparison stops at the first capacity collision.

## Main results

* `D2SQuery.stoppedHistoryGame_run_uniform_evalDistEq` identifies the completed history game
  with the stopped native wrapper and cached uniform word oracle.
* `D2SQuery.stoppedHistoryGame_evalDist_eq` identifies the stopped history run with the
  collision-free part of the ordinary history run.
* `D2SQuery.trackedNativeGame_evalDist_le` bounds the stopped native subdistribution by the
  executable total wrapper. `D2SQuery.simulateQ_trackedTotal_project` projects away the
  sampled table used for collision detection.
* `D2SQuery.completedHistoryGame_prEvent_and_collisionFree_le` applies this comparison to
  an arbitrary continuation after the completed history run.
-/

@[expose] public section

namespace Interactive.DuplexSponge.D2SQuery

open OracleComp OracleSpec Interaction PFunctor FreeM MeasureTheory

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U)
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Update the sampled table on the first occurrence of a query. -/
def recordSample (table : SpongeTable StmtIn U) (entry : SpongeTableEntry StmtIn U) :
    SpongeTable StmtIn U :=
  match entry with
  | .hash stmt _ => if (table.hashLookup stmt).isSome then table else entry :: table
  | .forward input _ => if (table.forwardLookup input).isSome then table else entry :: table
  | .inverse _ output => if (table.inverseLookup output).isSome then table else entry :: table

omit [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- The sampled table is determined by its previous value and the observed query occurrence. -/
theorem recordSample_eq_of_recorded {table next : SpongeTable StmtIn U}
    {entry : SpongeTableEntry StmtIn U} (h : table.Recorded entry next) :
    recordSample table entry = next := by
  cases h <;> rename_i he <;> simp [recordSample, he]

/-- The eager game keeps the native state and word cache, together with the sampled-table
projection used to detect capacity collisions. -/
structure TrackedWordState (StmtIn U : Type) [SpongeSize U] [SpongeUnit U]
    (δ : Nat) {protocol : ProtocolSpec} (codec : Codec protocol U) where
  table : SpongeTable StmtIn U
  wrapper : State StmtIn U
  cache : (challengeWordSpec StmtIn U δ codec).QueryCache
  aborted : Bool := false

variable (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
  (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp))

/-- Run one native wrapper query under a cached word handler and keep its optional result. -/
def nativeCachedStep (q : (duplexSpongeOracle StmtIn U).Domain) (wrapper : State StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    ProbComp (Option ((duplexSpongeOracle StmtIn U).Range q × State StmtIn U ×
      (challengeWordSpec StmtIn U δ codec).QueryCache)) :=
  (fun z => z.1.map fun a => (a.1, a.2, z.2)) <$>
    (simulateQ source (((impl codec q).run wrapper).run)).run cache

/-- Complete a state's word histories, keeping the supplied ambient state unchanged. -/
def completeHistoryState (state : HistoryState StmtIn U δ protocol) :
    ProbComp (TrackedWordState StmtIn U δ codec) :=
  (fun filled => ⟨state.table, ⟨state.occurrences, filled.2⟩, filled.1, false⟩) <$>
    fillHistories codec state.histories

/-- A native response is retained if its new sampled table is collision free. -/
noncomputable def trackGoodResponse (q : (duplexSpongeOracle StmtIn U).Domain)
    (old : SpongeTable StmtIn U) :
    Option ((duplexSpongeOracle StmtIn U).Range q × State StmtIn U ×
      (challengeWordSpec StmtIn U δ codec).QueryCache) →
      Option ((duplexSpongeOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec) := by
  classical
  exact fun response => response.bind fun ⟨answer, wrapper, cache⟩ =>
    let table := recordSample old (SpongeTableEntry.ofQuery q answer)
    if table.CollisionFree then some (answer, ⟨table, wrapper, cache, false⟩) else none

/-- The native game stops on wrapper failure or the first sampled capacity collision. -/
noncomputable def trackedNativeImpl : QueryImpl (duplexSpongeOracle StmtIn U)
    (StateT (TrackedWordState StmtIn U δ codec) (OptionT ProbComp)) :=
  ⟨fun q => StateT.mk fun state =>
    if state.aborted then failure else OptionT.mk
      (trackGoodResponse codec q state.table <$> nativeCachedStep codec source q state.wrapper
        state.cache)⟩

/-- Stop a stateful handler when the returned state violates the given predicate. -/
def stopOn {κ σ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT σ ProbComp)) (keep : σ → Prop) [DecidablePred keep] :
    QueryImpl spec (StateT σ (OptionT ProbComp)) :=
  ⟨fun q => StateT.mk fun s => OptionT.mk
    ((fun a => if keep a.2 then some a else none) <$> (impl q).run s)⟩

/-- The history game stops when a capacity collision first occurs. -/
noncomputable def stoppedHistoryImpl : QueryImpl (duplexSpongeOracle StmtIn U)
    (StateT (HistoryState StmtIn U δ protocol) (OptionT ProbComp)) :=
  open scoped Classical in stopOn (historyImpl codec) (fun s => s.table.CollisionFree)

private theorem evalDistEq_of_optionRun {α : Type} {left right : OptionT ProbComp α}
    (h : left.run =ᵈ right.run) : left =ᵈ right := by
  apply EvalDistEq.of_forall_prEvent_eq
  intro p
  rw [OptionT.prEvent_eq_run, OptionT.prEvent_eq_run]
  exact h.prEvent_eq _

private theorem stopOn_support {κ σ : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT σ ProbComp)) (keep : σ → Prop) [DecidablePred keep]
    (q : spec.Domain) (s : σ) (z : spec.Range q × σ)
    (h : z ∈ support (((stopOn impl keep) q).run s)) :
    z ∈ support ((impl q).run s) ∧ keep z.2 := by
  rw [MonadAttach.mem_support, MonadAttach.OptionT.canReturn_iff] at h
  change some z ∈ support
    ((fun a => if keep a.2 then some a else none) <$> (impl q).run s) at h
  rw [_root_.support_map] at h
  obtain ⟨a, ha, he⟩ := h
  dsimp only at he
  split at he
  · cases he
    exact ⟨ha, by assumption⟩
  · cases he


/-- The joint native query law. A run using completed histories has the same distribution
of answer, wrapper and word cache as a sampled history step followed by completion. -/
def HistoryStepCoupled (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : HistoryState StmtIn U δ protocol) : Prop :=
  (do
    let filled ← fillHistories codec state.histories
    nativeCachedStep codec source q ⟨state.occurrences, filled.2⟩ filled.1) =ᵈ
  (do
    let z ← historyStep codec q state
    let filled ← fillHistories codec z.2.histories
    pure (some (z.1, ⟨z.2.occurrences, filled.2⟩, filled.1)))

/-- The full query law remains valid after restricting the result to a collision-free sampled
table. The native game reconstructs that table by its deterministic response update. -/
theorem stoppedHistoryImpl_intertwines_step
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : HistoryState StmtIn U δ protocol)
    (h : HistoryStepCoupled codec source q state) :
    ((stoppedHistoryImpl codec q).run state >>= fun z =>
      OptionT.lift (completeHistoryState codec z.2) >>= fun s => pure (z.1, s)) =ᵈ
    (OptionT.lift (completeHistoryState codec state) >>= fun s =>
      (trackedNativeImpl codec source q).run s) := by
  classical
  apply evalDistEq_of_optionRun
  have hm := h.map (trackGoodResponse codec q state.table)
  have e₁ :
      (OptionT.lift (completeHistoryState codec state) >>= fun s =>
        (trackedNativeImpl codec source q).run s).run =
      trackGoodResponse codec q state.table <$> (do
        let filled ← fillHistories codec state.histories
        nativeCachedStep codec source q ⟨state.occurrences, filled.2⟩ filled.1) := by
    simp only [completeHistoryState, trackedNativeImpl, QueryImpl.mk_apply, StateT.run_mk,
      OptionT.run_bind, OptionT.run_lift, OptionT.run_mk, Option.elimM, map_eq_pure_bind,
      bind_assoc, LawfulMonad.pure_bind, Option.elim_some, ite_false, Bool.false_eq_true]
  rw [e₁]
  refine EvalDistEq.trans ?_ hm.symm
  simp only [stoppedHistoryImpl, stopOn, historyImpl, QueryImpl.mk_apply, StateT.run_mk,
    OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, OptionT.run_mk, Option.elimM,
    completeHistoryState, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind,
    Option.elim_some]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  have hrecord := (historyStep_recorded codec q state z hz).1
  simp only [trackGoodResponse, Option.bind_some, recordSample_eq_of_recorded hrecord]
  by_cases hc : z.2.table.CollisionFree
  · simp only [hc, ite_true, Option.elim_some]
    exact EvalDistEq.rfl
  · simp only [hc, ite_false, Option.elim_none]
    exact (EvalDistEq.map_const (fillHistories codec z.2.histories) none).symm.trans
      (by simp only [map_eq_pure_bind]; exact EvalDistEq.rfl)

section AmbientGame

variable {ι σ τ : Type} {ambient : OracleSpec ι}

/-- Add stateful ambient queries and private coins to an optional sponge handler. -/
def optionGameImpl (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT τ (OptionT ProbComp))) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (StateT (σ × τ) (OptionT ProbComp)) :=
  ⟨fun
    | .inl coin => StateT.lift (OptionT.lift (query (spec := unifSpec) coin))
    | .inr (.inl q) => StateT.mk fun s => OptionT.lift
      ((fun a => (a.1, (a.2, s.2))) <$> (ambientImpl q).run s.1)
    | .inr (.inr q) => StateT.mk fun s =>
      (fun a => (a.1, (s.1, a.2))) <$> (spongeImpl q).run s.2⟩

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] in
/-- Adding ambient queries and private coins preserves an invariant of the sponge state. -/
theorem optionGameImpl_preservesInv (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    {spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT τ (OptionT ProbComp))}
    {inv : τ → Prop} (h : QueryImpl.PreservesInv spongeImpl inv) :
    QueryImpl.PreservesInv (optionGameImpl ambientImpl spongeImpl) (fun s => inv s.2) := by
  rintro (coin | ambientQuery | spongeQuery) s hs z hz
  · change z ∈ support (do
      let a ← OptionT.lift (query (spec := unifSpec) coin)
      pure (a, s) : OptionT ProbComp _) at hz
    have he : (do
        let a ← OptionT.lift (query (spec := unifSpec) coin)
        pure (a, s) : OptionT ProbComp _) =
        OptionT.lift ((fun r => (r, s)) <$> (query (spec := unifSpec) coin)) := by
      simp only [OptionT.ext_iff, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
        Option.elimM, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, Option.elim_some]
    rw [he] at hz
    have hz' := OptionT.mem_support_of_mem_support_lift hz
    rw [_root_.support_map] at hz'
    obtain ⟨_, _, rfl⟩ := hz'
    exact hs
  · have hz' := OptionT.mem_support_of_mem_support_lift hz
    rw [_root_.support_map] at hz'
    obtain ⟨_, _, rfl⟩ := hz'
    exact hs
  · change z ∈ support ((fun a => (a.1, (s.1, a.2))) <$>
      (spongeImpl spongeQuery).run s.2) at hz
    rw [_root_.support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact h spongeQuery s.2 hs y hy

/-- Complete the history state without changing the state of the ambient oracle. -/
def completeGameHistory (state : σ × HistoryState StmtIn U δ protocol) :
    OptionT ProbComp (σ × TrackedWordState StmtIn U δ codec) :=
  OptionT.lift ((state.1, ·) <$> completeHistoryState codec state.2)

/-- Completing an empty history leaves the native wrapper and cached word oracle empty. -/
theorem completeGameHistory_empty (start : σ) :
    completeGameHistory (δ := δ) codec (start, ({} : HistoryState StmtIn U δ protocol)) =
      pure (start, (⟨[], {}, ∅, false⟩ : TrackedWordState StmtIn U δ codec)) := by
  simp [completeGameHistory, completeHistoryState, fillHistories]

/-- The stopped history query law extends to private coins and arbitrary stateful ambient
handling. These two query branches only commute independent history completion. -/
theorem stoppedHistoryGame_intertwines_step
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (q : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain)
    (s : σ × HistoryState StmtIn U δ protocol)
    (h : ∀ spongeQuery, HistoryStepCoupled codec source spongeQuery s.2) :
    (((optionGameImpl ambientImpl (stoppedHistoryImpl codec)) q).run s >>= fun z =>
      completeGameHistory codec z.2 >>= fun t => pure (z.1, t)) =ᵈ
    (completeGameHistory codec s >>= fun t =>
      ((optionGameImpl ambientImpl (trackedNativeImpl codec source)) q).run t) := by
  have hs := fun spongeQuery =>
    stoppedHistoryImpl_intertwines_step codec source spongeQuery s.2 (h spongeQuery)
  rcases q with coin | ambientQuery | spongeQuery
  · apply evalDistEq_of_optionRun
    simp only [completeGameHistory, optionGameImpl, QueryImpl.mk_apply, StateT.run_lift,
      OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM,
      Option.elim_some, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
    exact EvalDistEq.bind_bind_swap
      (query (spec := unifSpec) coin : ProbComp (unifSpec.Range coin))
      (completeHistoryState codec s.2) (fun ans full => pure (some (ans, (s.1, full))))
  · apply evalDistEq_of_optionRun
    simpa only [completeGameHistory, optionGameImpl, QueryImpl.mk_apply, StateT.run_mk,
      OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM,
      Option.elim_some, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using
      EvalDistEq.bind_bind_swap ((ambientImpl ambientQuery).run s.1)
        (completeHistoryState codec s.2) (fun a full => pure (some (a.1, (a.2, full))))
  · simpa only [completeGameHistory, optionGameImpl, QueryImpl.mk_apply, StateT.run_mk,
      bind_map_left, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, OptionT.lift_bind,
      OptionT.lift_pure] using (hs spongeQuery).map (fun a => (a.1, (s.1, a.2)))

end AmbientGame

section Optionalize

variable {κ σ α : Type} {spec : OracleSpec κ}

/-- Interpret a total handler as an optional one with no failure. -/
def optionalize (impl : QueryImpl spec (StateT σ ProbComp)) :
    QueryImpl spec (StateT σ (OptionT ProbComp)) :=
  ⟨fun q => StateT.mk fun s => OptionT.lift ((impl q).run s)⟩

theorem optionalize_preservesInv (impl : QueryImpl spec (StateT σ ProbComp))
    {inv : σ → Prop} (h : QueryImpl.PreservesInv impl inv) :
    QueryImpl.PreservesInv (optionalize impl) inv := by
  intro q s hs z hz
  exact h q s hs z (OptionT.mem_support_of_mem_support_lift hz)

theorem simulateQ_optionalize_run (impl : QueryImpl spec (StateT σ ProbComp))
    (program : OracleComp spec α) (start : σ) :
    (simulateQ (optionalize impl) program).run start =
      OptionT.lift ((simulateQ impl program).run start) := by
  induction program using OracleComp.inductionOn generalizing start with
  | pure _ => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, ih, OptionT.lift_bind]
    rfl

end Optionalize

section HistoryRestriction

variable {ι σ α : Type} {ambient : OracleSpec ι}

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem historyImpl_bad_persistent :
    QueryImpl.PreservesInv (historyImpl (StmtIn := StmtIn) (δ := δ) codec)
      (fun s => ¬s.table.CollisionFree) := by
  intro q s hs z hz hg
  obtain ⟨newer, hnewer⟩ := (historyStep_recorded codec q s z hz).1.extends
  rw [hnewer] at hg
  exact hs hg.of_append

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem stoppedHistoryImpl_keeps_good :
    QueryImpl.PreservesInv (stoppedHistoryImpl (StmtIn := StmtIn) (δ := δ) codec)
      (fun s => s.table.CollisionFree) := by
  classical
  intro q s _ z hz
  exact (stopOn_support (historyImpl codec) (fun s => s.table.CollisionFree) q s z hz).2

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- A stopped history run has precisely the distribution of the full history run's
collision-free outcomes. The initial sampled table is assumed collision free. -/
theorem stoppedHistoryGame_prEvent_eq
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × HistoryState StmtIn U δ protocol) (hstart : start.2.table.CollisionFree)
    (event : α × (σ × HistoryState StmtIn U δ protocol) → Prop) :
    Pr{let z ← (simulateQ (optionGameImpl ambientImpl (stoppedHistoryImpl codec))
      program).run start}[event z] =
    Pr{let z ← (simulateQ (gameImpl ambientImpl (historyImpl codec))
      program).run start}[event z ∧ z.2.2.table.CollisionFree] := by
  classical
  let stopped := optionGameImpl ambientImpl
    (stoppedHistoryImpl (StmtIn := StmtIn) (δ := δ) codec)
  let full := gameImpl ambientImpl (historyImpl (StmtIn := StmtIn) (δ := δ) codec)
  let good (s : σ × HistoryState StmtIn U δ protocol) := s.2.table.CollisionFree
  have hstep (q : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain)
      (s : σ × HistoryState StmtIn U δ protocol) :
      (let : MeasurableSpace ((unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Range q ×
        (σ × HistoryState StmtIn U δ protocol)) := ⊤
       (𝒟[(stopped q).run s]).restrict {z | good z.2} =
         (𝒟[((optionalize full) q).run s]).restrict {z | good z.2}) := by
    let : MeasurableSpace ((unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Range q ×
      (σ × HistoryState StmtIn U δ protocol)) := ⊤
    ext T hT
    rw [Measure.restrict_apply hT, Measure.restrict_apply hT,
      ← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete,
      OptionT.prEvent_eq_run]
    change _ = Pr{let z ← OptionT.lift ((full q).run s)}[
      z ∈ T ∩ {z | good z.2}]
    rw [OptionT.prEvent_lift]
    rcases q with coin | ambientQuery | spongeQuery
    · simp only [stopped, full, optionGameImpl, gameImpl, QueryImpl.mk_apply, StateT.run_lift,
        OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM,
        Option.elim_some, bind_assoc, LawfulMonad.pure_bind]
      simp only [prEvent_norm, Option.elim_some]
      rfl
    · simp only [stopped, full, optionGameImpl, gameImpl, QueryImpl.mk_apply, StateT.run_mk,
        OptionT.run_lift, bind_map_left]
      simp only [prEvent_norm, Option.elim_some]
      rfl
    · simp only [stopped, full, optionGameImpl, gameImpl, QueryImpl.mk_apply, StateT.run_mk,
        stoppedHistoryImpl, stopOn, historyImpl, map_eq_pure_bind, bind_assoc,
        LawfulMonad.pure_bind]
      simp only [OptionT.run_bind, OptionT.run_mk, Option.elimM, OptionT.run_pure,
        bind_assoc, LawfulMonad.pure_bind]
      have hmap (a : (duplexSpongeOracle StmtIn U).Range spongeQuery ×
          HistoryState StmtIn U δ protocol) :
          (if a.2.table.CollisionFree then some a else none).elim
              (pure none) (fun x => pure (some (x.1, (s.1, x.2)))) =
            (pure (if a.2.table.CollisionFree then some (a.1, (s.1, a.2)) else none) :
              ProbComp _) := by
        by_cases h : a.2.table.CollisionFree <;> simp [h]
      simp_rw [hmap]
      simp only [prEvent_norm]
      apply prEvent_congr
      intro a
      by_cases h : a.2.table.CollisionFree <;> simp [h, good]
  let : MeasurableSpace (α × (σ × HistoryState StmtIn U δ protocol)) := ⊤
  have he := evalDist_simulateQ_run_restrict_eq_of_good stopped (optionalize full) good hstep
    (optionalize_preservesInv full
      (gameImpl_preservesInv ambientImpl (historyImpl_bad_persistent codec))) program start
  rw [simulateQ_optionalize_run, OptionT.evalDist_lift] at he
  have hsupp := simulateQ_run_preservesInv stopped good
    (optionGameImpl_preservesInv ambientImpl (stoppedHistoryImpl_keeps_good codec))
    program start hstart
  have hkeep :
      Pr{let z ← (simulateQ stopped program).run start}[event z] =
        Pr{let z ← (simulateQ stopped program).run start}[event z ∧ good z.2] :=
    prEvent_congr_of_support _ _ _ (fun z hz => ⟨fun hp => ⟨hp, hsupp z hz⟩, And.left⟩)
  refine hkeep.trans ?_
  have he' := congrArg (fun m : Measure (α × (σ × HistoryState StmtIn U δ protocol)) =>
    m {z | event z}) he
  rw [Measure.restrict_apply MeasurableSet.of_discrete,
    Measure.restrict_apply MeasurableSet.of_discrete] at he'
  exact (prEvent_eq_evalDist_of_discrete _ _).trans
    (he'.trans (prEvent_eq_evalDist_of_discrete _ _).symm)


omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The stopped history run is exactly the collision-free part of the full history run,
including the output and all retained state. -/
theorem stoppedHistoryGame_evalDist_eq
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × HistoryState StmtIn U δ protocol) (hstart : start.2.table.CollisionFree) :
    (let : MeasurableSpace (α × (σ × HistoryState StmtIn U δ protocol)) := ⊤
     𝒟[(simulateQ (optionGameImpl ambientImpl (stoppedHistoryImpl codec)) program).run start] =
       (𝒟[(simulateQ (gameImpl ambientImpl (historyImpl codec)) program).run
          start]).restrict {z | z.2.2.table.CollisionFree}) := by
  let : MeasurableSpace (α × (σ × HistoryState StmtIn U δ protocol)) := ⊤
  ext T hT
  rw [Measure.restrict_apply hT, ← prEvent_eq_evalDist_of_discrete,
    ← prEvent_eq_evalDist_of_discrete]
  exact stoppedHistoryGame_prEvent_eq codec ambientImpl program start hstart (· ∈ T)


omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The stopped-to-full comparison retains a probability event after any continuation that
reads the output and final history. -/
theorem stoppedHistoryGame_prEvent_bind_eq {β : Type}
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × HistoryState StmtIn U δ protocol) (hstart : start.2.table.CollisionFree)
    (kernel : α × (σ × HistoryState StmtIn U δ protocol) → ProbComp β)
    (event : β → Prop) :
    Pr{let z ← (simulateQ (optionGameImpl ambientImpl (stoppedHistoryImpl codec))
          program).run start
       let b ← OptionT.lift (kernel z)}[event b] =
      Pr{let z ← (simulateQ (gameImpl ambientImpl (historyImpl codec)) program).run start
         let b ← (fun b => (b, z.2.2.table)) <$> kernel z}[event b.1 ∧ b.2.CollisionFree] := by
  let : MeasurableSpace (α × (σ × HistoryState StmtIn U δ protocol)) := ⊤
  let full := (simulateQ (gameImpl ambientImpl (historyImpl codec)) program).run start
  let stopped := (simulateQ (optionGameImpl ambientImpl (stoppedHistoryImpl codec))
    program).run start
  let good (z : α × (σ × HistoryState StmtIn U δ protocol)) := z.2.2.table.CollisionFree
  let post (z : α × (σ × HistoryState StmtIn U δ protocol)) :=
    (fun b => (b, z.2.2.table)) <$> kernel z
  have hLeft := prEvent_bind_eq_lintegral_of_discrete stopped
    (fun x => OptionT.lift (kernel x)) event
  have hRight := prEvent_bind_eq_lintegral_of_discrete full post
    (fun b => event b.1 ∧ b.2.CollisionFree)
  change Pr{let z ← stopped; let b ← OptionT.lift (kernel z)}[event b] =
    Pr{let z ← full; let b ← post z}[event b.1 ∧ b.2.CollisionFree]
  simp only [prEvent_norm] at hLeft hRight ⊢
  rw [hLeft, hRight]
  have he : 𝒟[stopped] = (𝒟[full]).restrict {z | good z} :=
    stoppedHistoryGame_evalDist_eq codec ambientImpl program start hstart
  rw [he]
  let g (z : α × (σ × HistoryState StmtIn U δ protocol)) :=
    Pr{let b ← post z}[event b.1 ∧ b.2.CollisionFree]
  have hsupp : Function.support g ⊆ {z | good z} := by
    intro z hz
    by_contra hbad
    apply hz
    change ¬z.2.2.table.CollisionFree at hbad
    simp [g, post, hbad, prEvent_norm]
  calc
    _ = ∫⁻ z in {z | good z}, g z ∂𝒟[full] := by
      apply setLIntegral_congr_fun MeasurableSet.of_discrete
      intro z hz
      change z.2.2.table.CollisionFree at hz
      simp [g, post, hz, prEvent_norm]
    _ = _ := setLIntegral_eq_of_support_subset hsupp

end HistoryRestriction

section TotalNative

/-- Interpret the ordinary total wrapper under the stateful source handler. -/
def cachedTotalImpl : QueryImpl (duplexSpongeOracle StmtIn U)
    (StateT (TotalState StmtIn U ×
      (challengeWordSpec StmtIn U δ codec).QueryCache) ProbComp) :=
  ⟨fun q => StateT.mk fun s =>
    (fun z => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ source ((totalImpl codec q).run s.1)).run s.2⟩

/-- Record each sampled-table update alongside the native total wrapper state. -/
def trackedTotalImpl : QueryImpl (duplexSpongeOracle StmtIn U)
    (StateT (TrackedWordState StmtIn U δ codec) ProbComp) :=
  ⟨fun q => StateT.mk fun state =>
    (fun z : (duplexSpongeOracle StmtIn U).Range q × (TotalState StmtIn U × _) =>
      (z.1, ⟨recordSample state.table (SpongeTableEntry.ofQuery q z.1),
        z.2.1.wrapper, z.2.2, z.2.1.aborted⟩)) <$>
      ((cachedTotalImpl codec source) q).run
        (⟨state.wrapper, state.aborted⟩, state.cache)⟩

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The table used for collision tracking does not change the native total run's output,
ambient state, wrapper state or word cache. -/
theorem simulateQ_trackedTotal_project {ι σ α : Type} {ambient : OracleSpec ι}
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × TrackedWordState StmtIn U δ codec) :
    (simulateQ (gameImpl ambientImpl (cachedTotalImpl codec source)) program).run
        (start.1, (⟨start.2.wrapper, start.2.aborted⟩, start.2.cache)) =ᵈ
      Prod.map id (fun s : σ × TrackedWordState StmtIn U δ codec =>
        (s.1, (⟨s.2.wrapper, s.2.aborted⟩, s.2.cache))) <$>
        (simulateQ (gameImpl ambientImpl (trackedTotalImpl codec source)) program).run start := by
  refine OracleComp.evalDistEq_simulateQ_run_map _ _
    (fun s : σ × TrackedWordState StmtIn U δ codec =>
      (s.1, ((⟨s.2.wrapper, s.2.aborted⟩ : TotalState StmtIn U), s.2.cache))) ?_ program start
  rintro (coin | ambientQuery | spongeQuery) s
  · simp [gameImpl, Prod.map, Functor.map_map]
  · simp [gameImpl, Prod.map]
  · simp [gameImpl, cachedTotalImpl, trackedTotalImpl, Prod.map, Functor.map_map]


omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Before aborting, a tracked total step runs the partial wrapper and records its successful
answer or continues with a private fallback after failure. -/
theorem trackedTotalImpl_run_active
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : TrackedWordState StmtIn U δ codec)
    (h : ¬state.aborted = true) :
    ((trackedTotalImpl codec source) q).run state =
      (do
        let z ← (simulateQ source (((impl codec q).run state.wrapper).run)).run state.cache
        match z.1 with
        | none =>
          (fun a => (a.1, ⟨recordSample state.table (SpongeTableEntry.ofQuery q a.1),
            state.wrapper, a.2, true⟩)) <$> (simulateQ source (fallback codec q)).run z.2
        | some (answer, wrapper) =>
          pure (answer, ⟨recordSample state.table (SpongeTableEntry.ofQuery q answer),
            wrapper, z.2, false⟩)) := by
  simp only [trackedTotalImpl, cachedTotalImpl, QueryImpl.mk_apply, StateT.run_mk, totalImpl,
    h, Bool.false_eq_true, ite_false, simulateQ_bind, StateT.run_bind, _root_.map_bind,
    Functor.map_map]
  congr 1
  funext z
  rcases z with ⟨z, cache⟩
  rcases z with (_ | ⟨answer, wrapper⟩)
  · simp only [LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]
  · simp only [simulateQ_pure, StateT.run_pure, LawfulApplicative.map_pure]

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Stopping a native run only discards outcomes. Before a wrapper abort, the ordinary total
handler gives the same successful answers and continues on discarded branches. -/
theorem trackedNativeImpl_prEvent_le
    (q : (duplexSpongeOracle StmtIn U).Domain) (state : TrackedWordState StmtIn U δ codec)
    (event : (duplexSpongeOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec → Prop) :
    Pr{let z ← ((trackedNativeImpl codec source) q).run state}[event z] ≤
      Pr{let z ← ((trackedTotalImpl codec source) q).run state}[event z] := by
  classical
  by_cases h : state.aborted = true
  · simp [trackedNativeImpl, h]
  · rw [trackedTotalImpl_run_active codec source q state h, OptionT.prEvent_eq_run]
    simp only [trackedNativeImpl, QueryImpl.mk_apply, StateT.run_mk, h, Bool.false_eq_true,
      ite_false, OptionT.run_mk, nativeCachedStep, map_eq_pure_bind,
      bind_assoc, LawfulMonad.pure_bind]
    let raw := (simulateQ source (((impl codec q).run state.wrapper).run)).run state.cache
    let kept (z : Option ((duplexSpongeOracle StmtIn U).Range q × State StmtIn U) ×
        (challengeWordSpec StmtIn U δ codec).QueryCache) :=
      trackGoodResponse codec q state.table (z.1.map fun a => (a.1, a.2, z.2))
    let total (z : Option ((duplexSpongeOracle StmtIn U).Range q × State StmtIn U) ×
        (challengeWordSpec StmtIn U δ codec).QueryCache) :
        ProbComp ((duplexSpongeOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec) :=
      match z.1 with
      | none => (fun a => (a.1, ⟨recordSample state.table (SpongeTableEntry.ofQuery q a.1),
          state.wrapper, a.2, true⟩)) <$> (simulateQ source (fallback codec q)).run z.2
      | some (answer, wrapper) =>
        pure (answer, ⟨recordSample state.table (SpongeTableEntry.ofQuery q answer),
          wrapper, z.2, false⟩)
    have he := prEvent_bind_mono_of_forall_le raw (fun z => pure (kept z)) total
      (fun x => x.elim False event) event (by
        rintro ⟨_ | ⟨answer, wrapper⟩, cache⟩
        · simp [kept, total, trackGoodResponse, prEvent_norm]
        · by_cases hf :
              (recordSample state.table (SpongeTableEntry.ofQuery q answer)).CollisionFree
          <;> simp [hf, kept, total, trackGoodResponse, prEvent_norm])
    simpa only [raw, kept, total, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] using he


variable {ι σ α : Type} {ambient : OracleSpec ι}

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The subdistribution of a stopped native run is dominated by the corresponding total run. -/
theorem trackedNativeGame_evalDist_le
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × TrackedWordState StmtIn U δ codec) :
    (let : MeasurableSpace (α × (σ × TrackedWordState StmtIn U δ codec)) := ⊤
     𝒟[(simulateQ (optionGameImpl ambientImpl (trackedNativeImpl codec source)) program).run
        start] ≤
      𝒟[(simulateQ (gameImpl ambientImpl (trackedTotalImpl codec source)) program).run
        start]) := by
  let : MeasurableSpace (α × (σ × TrackedWordState StmtIn U δ codec)) := ⊤
  let stopped := optionGameImpl ambientImpl (trackedNativeImpl codec source)
  let full := gameImpl ambientImpl (trackedTotalImpl codec source)
  have he := evalDist_simulateQ_run_le_of_discrete stopped (optionalize full) ?_ program start
  · rw [simulateQ_optionalize_run, OptionT.evalDist_lift] at he
    exact he
  · intro q s
    let : MeasurableSpace ((unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Range q ×
      (σ × TrackedWordState StmtIn U δ codec)) := ⊤
    refine Measure.le_iff.mpr fun T _ => ?_
    rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
    change _ ≤ Pr{let z ← OptionT.lift ((full q).run s)}[z ∈ T]
    rw [OptionT.prEvent_lift]
    rcases q with coin | ambientQuery | spongeQuery
    · rw [OptionT.prEvent_eq_run]
      simp only [stopped, full, optionGameImpl, gameImpl, QueryImpl.mk_apply, StateT.run_lift,
        OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM, Option.elim_some,
        bind_assoc, LawfulMonad.pure_bind]
      simp only [prEvent_norm, Option.elim_some]
      exact le_rfl
    · change Pr{let z ← OptionT.lift ((fun a => (a.1, (a.2, s.2))) <$>
        (ambientImpl ambientQuery).run s.1)}[z ∈ T] ≤ _
      rw [OptionT.prEvent_lift]
      simp [full, gameImpl, prEvent_norm]
    · change Pr{let z ← (fun a => (a.1, (s.1, a.2))) <$>
        ((trackedNativeImpl codec source) spongeQuery).run s.2}[z ∈ T] ≤ _
      simpa [full, gameImpl, prEvent_norm] using trackedNativeImpl_prEvent_le codec source
        spongeQuery s.2 (fun a => (a.1, (s.1, a.2)) ∈ T)

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The domination holds after running any continuation on the output and final state. -/
theorem trackedNativeGame_prEvent_bind_le {β : Type}
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × TrackedWordState StmtIn U δ codec)
    (kernel : α × (σ × TrackedWordState StmtIn U δ codec) → ProbComp β)
    (event : β → Prop) :
    Pr{let z ← (simulateQ (optionGameImpl ambientImpl (trackedNativeImpl codec source))
          program).run start
       let b ← OptionT.lift (kernel z)}[event b] ≤
      Pr{let z ← (simulateQ (gameImpl ambientImpl (trackedTotalImpl codec source))
            program).run start
         let b ← kernel z}[event b] := by
  let : MeasurableSpace (α × (σ × TrackedWordState StmtIn U δ codec)) := ⊤
  have hleft := prEvent_bind_eq_lintegral_of_discrete
    ((simulateQ (optionGameImpl ambientImpl (trackedNativeImpl codec source)) program).run start)
    (fun z => OptionT.lift (kernel z)) event
  have hright := prEvent_bind_eq_lintegral_of_discrete
    ((simulateQ (gameImpl ambientImpl (trackedTotalImpl codec source)) program).run start)
    kernel event
  simp only [prEvent_norm] at hleft hright ⊢
  rw [hleft, hright]
  refine lintegral_mono' (trackedNativeGame_evalDist_le codec source ambientImpl program start) ?_
  intro z
  exact (OptionT.prEvent_lift (kernel z) event).le

end TotalNative

section Invariant

variable (schedule : StaticProtocol) (sc : StaticCodec U schedule)


/-- A successful step of the stopped history game keeps the history invariant and has no
sampled capacity collision. -/
theorem stoppedHistoryImpl_preservesInv (haligned : sc.ChallengesAligned) :
    QueryImpl.PreservesInv (stoppedHistoryImpl (StmtIn := StmtIn) (δ := δ)
      (StaticCodec.toCodec schedule sc))
      (fun s => HistoryState.Valid schedule sc s ∧ s.table.CollisionFree) := by
  classical
  intro q s hs z hz
  have h := stopOn_support (historyImpl (StaticCodec.toCodec schedule sc))
    (fun s => s.table.CollisionFree) q s z hz
  exact ⟨historyImpl_preservesInv schedule sc haligned q s hs.1 z h.1, h.2⟩


variable {ι σ α : Type} {ambient : OracleSpec ι}
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
  (source : QueryImpl (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc) + unifSpec)
    (StateT (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache ProbComp))

/-- The stopped joint law lifts to arbitrary adaptive programs. It retains the output,
final ambient state, tracked sponge state, and the completed word cache. -/
theorem stoppedHistoryGame_run_evalDistEq
    (haligned : sc.ChallengesAligned)
    (step : ∀ q (s : HistoryState StmtIn U δ schedule.toProtocol),
      HistoryState.Valid schedule sc s → s.table.CollisionFree →
        HistoryStepCoupled (StaticCodec.toCodec schedule sc) source q s)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × HistoryState StmtIn U δ schedule.toProtocol)
    (hvalid : HistoryState.Valid schedule sc start.2) (hgood : start.2.table.CollisionFree) :
    (do
      let z ← (simulateQ (optionGameImpl ambientImpl
        (stoppedHistoryImpl (StaticCodec.toCodec schedule sc))) program).run start
      let t ← completeGameHistory (StaticCodec.toCodec schedule sc) z.2
      pure (z.1, t)) =ᵈ
    (do
      let t ← completeGameHistory (StaticCodec.toCodec schedule sc) start
      (simulateQ (optionGameImpl ambientImpl
        (trackedNativeImpl (StaticCodec.toCodec schedule sc) source)) program).run t) := by
  let codec := StaticCodec.toCodec schedule sc
  let inv (s : σ × HistoryState StmtIn U δ schedule.toProtocol) :=
    HistoryState.Valid schedule sc s.2 ∧ s.2.table.CollisionFree
  let : MeasurableSpace (α × σ × TrackedWordState StmtIn U δ codec) := ⊤
  apply EvalDistEq.of_evalDist_eq
  refine OracleComp.simulateQ_intertwine_of_invariant
    (optionGameImpl ambientImpl (stoppedHistoryImpl codec))
    (optionGameImpl ambientImpl (trackedNativeImpl codec source))
    (completeGameHistory codec) inv
    (optionGameImpl_preservesInv ambientImpl (stoppedHistoryImpl_preservesInv schedule sc haligned))
    ?_ program start ⟨hvalid, hgood⟩
  intro q s hs
  exact stoppedHistoryGame_intertwines_step codec source ambientImpl q s
    (fun sq => step sq s.2 hs.1 hs.2)


/-- Instantiate the adaptive law with the uniform cached word source. -/
theorem stoppedHistoryGame_run_uniform_evalDistEq
    (haligned : sc.ChallengesAligned)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × HistoryState StmtIn U δ schedule.toProtocol)
    (hvalid : HistoryState.Valid schedule sc start.2) (hgood : start.2.table.CollisionFree) :
    (do
      let z ← (simulateQ (optionGameImpl ambientImpl
        (stoppedHistoryImpl (StaticCodec.toCodec schedule sc))) program).run start
      let t ← completeGameHistory (StaticCodec.toCodec schedule sc) z.2
      pure (z.1, t)) =ᵈ
    (do
      let t ← completeGameHistory (StaticCodec.toCodec schedule sc) start
      (simulateQ (optionGameImpl ambientImpl (trackedNativeImpl (StaticCodec.toCodec schedule sc)
        (uniformWordSource (StaticCodec.toCodec schedule sc)))) program).run t) := by
  refine stoppedHistoryGame_run_evalDistEq schedule sc _ haligned ?_ ambientImpl program
    start hvalid hgood
  intro q s hv hcf
  simpa only [HistoryStepCoupled, nativeCachedStep, runCompletedStep, completeHistoryStep,
    map_eq_pure_bind] using runCompletedStep_evalDistEq schedule sc haligned s hv hcf q


/-- An event of the completed history run on collision-free paths is bounded by the same
event of the executable total wrapper. The continuation may inspect all retained state. -/
theorem completedHistoryGame_prEvent_and_collisionFree_le {β : Type}
    (haligned : sc.ChallengesAligned)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ)
    (kernel : α × (σ × TrackedWordState StmtIn U δ (StaticCodec.toCodec schedule sc)) →
      ProbComp β) (event : β → Prop) :
    Pr{let z ← (simulateQ (gameImpl ambientImpl
          (historyImpl (StaticCodec.toCodec schedule sc))) program).run (start, {})
       let filled ← completeHistoryState (StaticCodec.toCodec schedule sc) z.2.2
       let b ← (fun b => (b, z.2.2.table)) <$> kernel (z.1, (z.2.1, filled))}[
         event b.1 ∧ b.2.CollisionFree] ≤
      Pr{let z ← (simulateQ (gameImpl ambientImpl (trackedTotalImpl
            (StaticCodec.toCodec schedule sc)
            (uniformWordSource (StaticCodec.toCodec schedule sc)))) program).run
              (start, ⟨[], {}, ∅, false⟩)
         let b ← kernel z}[event b] := by
  let codec := StaticCodec.toCodec schedule sc
  let observe (z : α × (σ × HistoryState StmtIn U δ schedule.toProtocol)) : ProbComp β := do
    let filled ← completeHistoryState codec z.2.2
    kernel (z.1, (z.2.1, filled))
  have hLeft := stoppedHistoryGame_prEvent_bind_eq codec ambientImpl program (start, {})
    (by trivial) observe event
  have hEq := stoppedHistoryGame_run_uniform_evalDistEq schedule sc haligned ambientImpl
    program (start, ({} : HistoryState StmtIn U δ schedule.toProtocol))
    (HistoryState.valid_empty schedule sc) (by trivial)
  rw [completeGameHistory_empty codec start, LawfulMonad.pure_bind] at hEq
  have hObs := (hEq.bind_left (fun z => OptionT.lift (kernel z))).prEvent_eq event
  have hRight := trackedNativeGame_prEvent_bind_le codec (uniformWordSource codec) ambientImpl
    program (start, ⟨[], {}, ∅, false⟩) kernel event
  simp only [observe, completeGameHistory, OptionT.lift_bind, OptionT.lift_pure,
    map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] at hLeft hObs hRight ⊢
  exact hLeft.symm.le.trans (hObs.le.trans hRight)

end Invariant

end Interactive.DuplexSponge.D2SQuery

/-! ## From the ideal sponge to sampled histories -/

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM D2SQuery MeasureTheory
open scoped ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [∀ n, SampleableType (Vector U n)] {δ : Nat}

section Generic

variable [DecidableEq StmtIn] [DecidableEq U] {protocol : ProtocolSpec}

/-- The history and fresh-block games have the same joint outcome and sampled table. -/
theorem playHistoryGame_evalDistEq_freshBlock (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    (fun z => (z.1, z.2.table)) <$>
        playGame world (historyImpl (δ := δ) codec) {} program =ᵈ
      (fun z => (z.1, z.2.1.table)) <$>
        playGame world (simulatorWith (δ := δ) codec freshBlockSource) ({}, ()) program := by
  simp only [playGame, _root_.map_bind, LawfulApplicative.map_pure]
  refine EvalDistEq.bind_right _ fun a => ?_
  have hh := simulateQ_historyImpl_evalDistEq codec world.impl program
    (a, ({} : HistoryState StmtIn U δ protocol))
  have hf := simulateQ_sampledImpl_evalDistEq codec world.impl program
    (a, (({} : SimulatorState StmtIn U δ protocol), ()))
  have h := (hh.symm.trans hf).map (fun z => (z.1, z.2.2))
  simpa only [Functor.map_map, Prod.map, id_eq, map_eq_pure_bind, bind_assoc,
    LawfulMonad.pure_bind, Function.comp_apply] using h

end Generic

section Ideal

variable [VCVCompatible StmtIn] [VCVCompatible U]
  (schedule : StaticProtocol) (sc : StaticCodec U schedule)


local notation "C" => StaticCodec.toCodec schedule sc

/-- An ideal duplex-sponge event is bounded by the same event on collision-free history paths,
plus the capacity collision error for its sponge queries. -/
theorem prEvent_idealProgram_le_historyGame {α : Type}
    (world : StatefulOracle unifSpec ambient)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (q : Nat) (hq : (liftPublic (δ := δ) (codec := C) program).IsQueryBoundP
      (hybridSpongeCounts (ι := ι) (StmtIn := StmtIn) (U := U) (δ := δ)
        (protocol := schedule.toProtocol)) q) (P : α → Prop) :
    Pr{let z ← (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
        program}[P z] ≤
      Pr{let z ← playGame world (historyImpl (δ := δ) C) {} program}[
        P z.1 ∧ z.2.table.CollisionFree] +
        (q : ℝ≥0∞) ^ 2 / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U := by
  let : DecidableEq (ChallengeNode plainRoles schedule.toProtocol) := Classical.decEq _
  let history := playGame world (historyImpl (δ := δ) C) {} program
  have hlazy := (experiment_idealWorldWith_evalDistEq_lazy world program).prEvent_eq P
  simp only [prEvent_map] at hlazy
  refine (le_of_eq hlazy).trans ?_
  have hsim := prEvent_playGame_lazy_le_simulator (δ := δ) C world program P
  have hproj := playHistoryGame_evalDistEq_freshBlock C world program (δ := δ)
  have hsim' := hproj.prEvent_eq (fun z => P z.1 ∨ ¬ z.2.CollisionFree)
  simp only [prEvent_map] at hsim'
  have hbad := hproj.prEvent_eq (fun z => ¬ z.2.CollisionFree)
  have hword := (playGame_freshBlock_eq_playWordGame (δ := δ) C world program).prEvent_eq
    (fun z => ¬ z.2.CollisionFree)
  simp only [prEvent_map] at hbad hword
  have hcollision := prEvent_playWordGame_not_collisionFree_le C world (wordSampler C)
    (liftPublic program) q hq
  have hsplit :
      Pr{let z ← history}[P z.1 ∨ ¬ z.2.table.CollisionFree] ≤
      Pr{let z ← history}[P z.1 ∧ z.2.table.CollisionFree] +
        Pr{let z ← history}[¬ z.2.table.CollisionFree] := by
    refine (prEvent_congr history _ _ (fun _ => by tauto)).le.trans (prEvent_or_le _ _ _)
  exact hsim.trans (hsim'.symm.le.trans (hsplit.trans (add_le_add le_rfl
    (hbad.le.trans (hword.le.trans hcollision)))))

end Ideal

end Interactive.DuplexSponge
