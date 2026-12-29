/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HistoryGame
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.WordGames

/-!
# Completing histories across native duplex-sponge queries

The completion kernel samples each unrevealed word suffix once. A pending forward query
reveals a rate block from that suffix, while a new verifier-message query introduces a word.
Hash and inverse queries leave the sampled source cache unchanged.

## Main results

* `runCompletedStep_evalDistEq` compares a concrete D2SQuery step after completion
  with a sampled-table step followed by completion from the new histories.
-/

@[expose] public section

namespace Interactive.DuplexSponge.D2SQuery
open OracleComp OracleSpec Interaction PFunctor FreeM
open DuplexSpongeFS ProverTransform DSTraceStorage

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] [Fintype U]
  [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U) [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Interpret the source word oracle by sampling and caching uniform words. -/
def uniformWordSource : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
    (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp) :=
  ⟨fun
    | .inl key => (wordSampler codec).withCaching key
    | .inr n => StateT.lift (query (spec := unifSpec) n)⟩

omit [SpongeSize U] [SpongeUnit U] [Fintype U] in
private theorem uniformWordSource_coins (n : Nat) :
    uniformWordSource (StmtIn := StmtIn) (δ := δ) codec (.inr n) =
      StateT.lift (query (spec := unifSpec) n) := rfl

omit [SpongeSize U] [SpongeUnit U] [Fintype U] in
private theorem uniformWordSource_fresh
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) (h : cache key = none) :
    (uniformWordSource codec (.inl key)).run cache =
      (fun word => ((codec.decode key.2.2 word, word),
        cache.cacheQuery key (codec.decode key.2.2 word, word))) <$>
        ($ᵗ (Vector U (codec.challengeSize key.2.2))) := by
  change ((wordSampler codec).withCaching key).run cache = _
  rw [QueryImpl.withCaching_run_none _ h]
  simp only [wordSampler, QueryImpl.mk_apply, map_eq_pure_bind, bind_assoc]
  congr 1

omit [SpongeSize U] [SpongeUnit U] [Fintype U] in
private theorem uniformWordSource_cached
    (key : (challengeWordSpec StmtIn U δ codec).Domain)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (reply : (challengeWordSpec StmtIn U δ codec).Range key)
    (h : cache key = some reply) :
    (uniformWordSource codec (.inl key)).run cache = pure (reply, cache) :=
  QueryImpl.withCaching_run_some _ h


omit [SpongeSize U] [SpongeUnit U] [Fintype U] in
private theorem run_lifted_coins {α : Type} (program : ProbComp α)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (uniformWordSource codec)
      (liftComp program (challengeWordSpec StmtIn U δ codec + unifSpec))).run cache =
      (fun value => (value, cache)) <$> program :=
  QueryImpl.Stateful.simulateQ_liftComp_run_of_query (uniformWordSource codec)
    (fun n s => by
      change (simulateQ (uniformWordSource codec)
        (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n))).run s = _
      rw [simulateQ_HasQuery_query, uniformWordSource_coins]
      rfl) program cache

omit [Fintype U] in
private theorem run_sample_reply {α : Type} (length : Nat)
    (finish : Vector U length → α × State StmtIn U)
    (state : State StmtIn U) (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (uniformWordSource codec)
        (((do
          let value ← sample codec length
          set (finish value).2
          pure (finish value).1 : Run StmtIn U δ codec α).run state).run)).run cache =
      (fun v => (some (finish v), cache)) <$> ($ᵗ (Vector U length)) := by
  have hs : (((sample (δ := δ) codec length).run state).run) =
      (fun value => some (value, state)) <$>
        liftComp ($ᵗ (Vector U length)) (challengeWordSpec StmtIn U δ codec + unifSpec) := by
    change ((StateT.lift (OptionT.lift
      (liftComp ($ᵗ (Vector U length)) (challengeWordSpec StmtIn U δ codec + unifSpec)))).run
        state).run = _
    simp only [StateT.run_lift, OptionT.run_bind, OptionT.run_lift, OptionT.run_pure,
      bind_assoc, Option.elimM, Option.elim_some, LawfulMonad.pure_bind,
      map_eq_bind_pure_comp, Function.comp_def]
  simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, OptionT.run_bind, hs,
    OptionT.run_pure, Option.elimM, LawfulMonad.pure_bind, simulateQ_bind,
    run_lifted_coins, bind_map_left, Option.elim_some, simulateQ_pure]
  rw [map_eq_pure_bind]


omit [Fintype U] in
private theorem run_hash_uniform (stmt : StmtIn) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (uniformWordSource codec) (((hash codec stmt).run state).run)).run cache =
      match table.hashLookup stmt with
      | some value => pure (some (value,
          { state with table := .hash stmt value :: state.table }), cache)
      | none => (fun value => (some (value,
          { state with table := .hash stmt value :: state.table }), cache)) <$>
          ($ᵗ (Vector U (SpongeSize.C U))) := by
  have hi : TraceTableOps.inlu state.index.h stmt = table.hashLookup stmt :=
    hr.hashIndex_inlu_eq stmt
  cases hh : table.hashLookup stmt with
  | some value => simp [hash, hi, hh]
  | none =>
    have hs := run_sample_reply codec _
      (fun value => (value, { state with table := .hash stmt value :: state.table }))
      state cache
    simpa only [hash, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind, hi, hh]
      using hs

omit [Fintype U] in
private theorem run_inverse_uniform (output : CanonicalSpongeState U) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (hcf : table.CollisionFree)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (uniformWordSource codec) (((inverse codec output).run state).run)).run cache =
      match table.inverseLookup output with
      | some input => pure (some (input,
          { state with table := .inverse input output :: state.table }), cache)
      | none => (fun input => (some (input,
          { state with table := .inverse input output :: state.table }), cache)) <$>
          ($ᵗ (Vector U (SpongeSize.N U))) := by
  have hi : TraceTableOps.outlu state.index.p output = table.inverseLookup output :=
    hr.permutationIndex_outlu_eq hcf output
  cases hh : table.inverseLookup output with
  | some input => simp [inverse, hi, hh]
  | none =>
    have hs := run_sample_reply codec _
      (fun input => (input, { state with table := .inverse input output :: state.table }))
      state cache
    simpa only [inverse, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind, hi, hh]
      using hs

omit [Fintype U] in
private theorem run_ordinaryForward_uniform (input : CanonicalSpongeState U)
    (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hr : SpongeTable.Records state.table table)
    (hcf : table.CollisionFree)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (uniformWordSource codec)
      (((ordinaryForward codec input).run state).run)).run cache =
      match table.forwardLookup input with
      | some output => pure (some (output,
          { state with table := .forward input output :: state.table }), cache)
      | none => (fun output => (some (output,
          { state with table := .forward input output :: state.table }), cache)) <$>
          ($ᵗ (Vector U (SpongeSize.N U))) := by
  have hi : TraceTableOps.inlu state.index.p input = table.forwardLookup input :=
    hr.permutationIndex_inlu_eq hcf input
  cases hh : table.forwardLookup input with
  | some output => simp [ordinaryForward, hi, hh]
  | none =>
    have hs := run_sample_reply codec _
      (fun output => (output, { state with table := .forward input output :: state.table }))
      state cache
    simpa only [ordinaryForward, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind, hi, hh]
      using hs


section StepCoupling

/-- Run one native step after sampling the unexposed parts of preceding source words. -/
def runCompletedStep {α : Type}
    (occurrences : SpongeTable StmtIn U) (histories : List (SqueezeHistory StmtIn U δ protocol))
    (step : Run StmtIn U δ codec α) :
    ProbComp (Option (α × State StmtIn U ×
      (challengeWordSpec StmtIn U δ codec).QueryCache)) := do
  let filled ← fillHistories codec histories
  let result ← (simulateQ (uniformWordSource codec)
    ((step.run ⟨occurrences, filled.2⟩).run)).run filled.1
  pure (result.1.map fun pair => (pair.1, pair.2, result.2))

omit [Fintype U] in
private theorem runCompletedStep_congr {α : Type} (occurrences : SpongeTable StmtIn U)
    (histories : List (SqueezeHistory StmtIn U δ protocol)) (step other : Run StmtIn U δ codec α)
    (h : ∀ filled ∈ support (fillHistories codec histories),
      step.run ⟨occurrences, filled.2⟩ = other.run ⟨occurrences, filled.2⟩) :
    runCompletedStep codec occurrences histories step =ᵈ
      runCompletedStep codec occurrences histories other := by
  unfold runCompletedStep
  exact EvalDistEq.bind_congr_of_support _ fun filled hf => by rw [h filled hf]

/-- Complete the words after revealing the next sampled answer and recording its history. -/
def completeHistoryStep (q : (duplexSpongeOracle StmtIn U).Domain)
    (state : HistoryState StmtIn U δ protocol) :
    ProbComp (Option ((duplexSpongeOracle StmtIn U).Range q × State StmtIn U ×
      (challengeWordSpec StmtIn U δ codec).QueryCache)) := do
  let (answer, next) ← historyStep codec q state
  let filled ← fillHistories codec next.histories
  pure (some (answer, ⟨next.occurrences, filled.2⟩, filled.1))

omit [Fintype U] in
private theorem completed_hash
    (stmt : StmtIn) (state : HistoryState StmtIn U δ protocol)
    (hr : SpongeTable.Records state.occurrences state.table) :
    runCompletedStep codec state.occurrences state.histories (hash codec stmt) =ᵈ
      completeHistoryStep codec (.inl stmt) state := by
  unfold runCompletedStep completeHistoryStep historyStep sampledStep
  simp_rw [run_hash_uniform codec stmt ⟨state.occurrences, _⟩ state.table hr]
  cases hk : state.table.hashLookup stmt with
  | some value =>
    simp only [recordHistory, LawfulMonad.pure_bind, LawfulApplicative.map_pure,
      Option.map_some]
    exact EvalDistEq.rfl
  | none =>
    simp only [recordHistory, bind_map_left, Option.map_some]
    exact EvalDistEq.bind_bind_swap _ _ _

omit [Fintype U] in
private theorem completed_inverse
    (output : CanonicalSpongeState U) (state : HistoryState StmtIn U δ protocol)
    (hr : SpongeTable.Records state.occurrences state.table) (hcf : state.table.CollisionFree) :
    runCompletedStep codec state.occurrences state.histories (inverse codec output) =ᵈ
      completeHistoryStep codec (.inr (.inr output)) state := by
  unfold runCompletedStep completeHistoryStep historyStep sampledStep
  simp_rw [run_inverse_uniform codec output ⟨state.occurrences, _⟩ state.table hr hcf]
  cases hk : state.table.inverseLookup output with
  | some input =>
    simp only [recordHistory, LawfulMonad.pure_bind, LawfulApplicative.map_pure,
      Option.map_some]
    exact EvalDistEq.rfl
  | none =>
    simp only [recordHistory, bind_map_left, Option.map_some]
    exact EvalDistEq.bind_bind_swap _ _ _

omit [Fintype U] in
private theorem completed_forward_pending
    (state : HistoryState StmtIn U δ protocol)
    (hv : HistoriesValid codec state.histories state.table)
    (input : CanonicalSpongeState U)
    (history : SqueezeHistory StmtIn U δ protocol)
    (rest : List (SqueezeHistory StmtIn U δ protocol))
    (he : state.histories.extractp (fun h => 0 < h.remaining ∧ h.frontier = input) =
      (some history, rest)) :
    runCompletedStep codec state.occurrences state.histories (forward codec input) =ᵈ
      completeHistoryStep codec (.inr (.inl input)) state := by
  obtain ⟨⟨hpositive, rfl⟩, pre, post, hlist, rfl, _⟩ :=
    extractp_pending_some state.histories input he
  have hrecorded := hv.valid history (by rw [hlist]; simp)
  have hlookup := hrecorded.fresh hpositive
  have hn := List.nodup_append.mp
    (show (pre.map SqueezeHistory.key ++ history.key :: post.map SqueezeHistory.key).Nodup
      from by simpa only [hlist, List.map_append, List.map_cons] using hv.keys)
  have hkey : history.key ∉ pre.map SqueezeHistory.key :=
    fun hm => hn.2.2 _ hm _ List.mem_cons_self rfl
  have hfrontier : ∀ other ∈ pre, other.frontier ≠ history.frontier := by
    intro other hm heq
    have hf := List.nodup_append.mp
      (show (pre.map SqueezeHistory.frontier ++ history.frontier ::
          post.map SqueezeHistory.frontier).Nodup
        from by simpa only [hlist, List.map_append, List.map_cons] using hv.frontiers)
    exact hf.2.2 _ (List.mem_map.mpr ⟨other, hm, rfl⟩) _ List.mem_cons_self heq
  have h := forward_uniform_history codec (uniformWordSource codec)
    (uniformWordSource_coins codec) pre post history hkey hfrontier
    (history.remaining - 1) (by omega) state.occurrences
  rw [← hlist] at h
  simpa only [runCompletedStep, completeHistoryStep, historyStep, sampledStep, hlookup,
    bind_assoc, bind_map_left, SpongeTableEntry.ofQuery, recordHistory, he,
    LawfulMonad.pure_bind] using h


omit [Fintype U] in
private theorem completed_ordinaryForward
    (input : CanonicalSpongeState U) (state : HistoryState StmtIn U δ protocol)
    (hr : SpongeTable.Records state.occurrences state.table) (hcf : state.table.CollisionFree)
    (hrecord : ∀ output, recordHistory codec state.occurrences state.table state.histories
      (.forward input output) = state.histories) :
    runCompletedStep codec state.occurrences state.histories (ordinaryForward codec input) =ᵈ
      completeHistoryStep codec (.inr (.inl input)) state := by
  unfold runCompletedStep completeHistoryStep historyStep sampledStep
  simp_rw [run_ordinaryForward_uniform codec input ⟨state.occurrences, _⟩ state.table hr hcf]
  cases hk : state.table.forwardLookup input with
  | some output =>
    simp only [LawfulMonad.pure_bind, LawfulApplicative.map_pure, Option.map_some,
      SpongeTableEntry.ofQuery, hrecord]
    exact EvalDistEq.rfl
  | none =>
    simp only [bind_assoc, bind_map_left, LawfulMonad.pure_bind, Option.map_some,
      SpongeTableEntry.ofQuery, hrecord]
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    have h := (uniform_synthesis_evalDistEq (U := U)).symm.bind_left (fun output => do
      let filled ← fillHistories codec state.histories
      pure (some (output, (⟨.forward input output :: state.occurrences, filled.2⟩ :
        State StmtIn U), filled.1)))
    simpa only [bind_assoc, LawfulMonad.pure_bind] using h


omit [Fintype U] in
private theorem completed_programForward
    (state : HistoryState StmtIn U δ protocol)
    (hr : SpongeTable.Records state.occurrences state.table)
    (hcf : state.table.CollisionFree)
    (hv : HistoriesValid codec state.histories state.table)
    (input : CanonicalSpongeState U) (key : SqueezeKey StmtIn U δ protocol)
    (hk : backtrackSqueezeKey codec state.occurrences input = .some key)
    (hb : key.block = 0)
    (hfirst : honestSqueezeInput codec state.table key = some input)
    (hcount : 0 < Lookahead.numBlocks (U := U) (codec.challengeSize key.node))
    (hcached : ∀ output, state.table.forwardLookup input = some output →
      (key.stmt, key.salt, key.node) ∈ state.histories.map SqueezeHistory.key)
    (rest : List (SqueezeHistory StmtIn U δ protocol))
    (he : state.histories.extractp (fun h => 0 < h.remaining ∧ h.frontier = input) =
      (none, rest)) :
    runCompletedStep codec state.occurrences state.histories (programForward codec input key) =ᵈ
      completeHistoryStep codec (.inr (.inl input)) state := by
  cases hlookup : state.table.forwardLookup input with
  | some output =>
    have hi : TraceTableOps.inlu
        (State.index (⟨state.occurrences, []⟩ : State StmtIn U)).p input =
        some output := (hr.permutationIndex_inlu_eq hcf input).trans hlookup
    have h := programForward_cached_fillHistories codec (uniformWordSource codec) key
      (uniformWordSource_cached codec _) state.histories (hcached output hlookup)
      input output state.occurrences hi
    have heq := h.map fun result => result.1.map fun pair => (pair.1, pair.2, result.2)
    simpa only [runCompletedStep, completeHistoryStep, historyStep, sampledStep, hlookup,
      SpongeTableEntry.ofQuery, recordHistory, bind_map_left, map_eq_pure_bind, bind_assoc,
      LawfulMonad.pure_bind, Option.map_some] using heq
  | none =>
    have hi : TraceTableOps.inlu
        (State.index (⟨state.occurrences, []⟩ : State StmtIn U)).p input =
        none := (hr.permutationIndex_inlu_eq hcf input).trans hlookup
    have hfirst' : honestSqueezeInput codec state.table ⟨key.stmt, key.salt, key.node, 0⟩ =
        some input := by
      have hkey : (⟨key.stmt, key.salt, key.node, 0⟩ :
          SqueezeKey StmtIn U δ protocol) = key := by
        cases key
        simp_all
      rwa [hkey]
    have hfresh := hv.fresh_key codec hr.queriesFresh hcf
      (key.stmt, key.salt, key.node) input hfirst' hlookup
    have h := programForward_fillHistories codec (uniformWordSource codec)
      (uniformWordSource_coins codec) key (uniformWordSource_fresh codec _) state.histories
      hfresh input state.occurrences hi
      (Lookahead.numBlocks (U := U) (codec.challengeSize key.node) - 1) (by omega)
    have heq := h.map fun result => result.1.map fun pair => (pair.1, pair.2, result.2)
    simpa only [runCompletedStep, completeHistoryStep, historyStep, sampledStep, hlookup,
      SpongeTableEntry.ofQuery, recordHistory, he, hk, hb, ↓reduceIte, bind_map_left,
      map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, Option.map_some] using heq

end StepCoupling

section StaticProtocol

variable (schedule : StaticProtocol) (sc : StaticCodec U schedule)
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

local notation "C" => StaticCodec.toCodec schedule sc

omit [Fintype U] in
/-- On a collision-free prefix, completing the history before running the concrete query
gives the same joint answer, wrapper and source cache as recording one sampled answer first. -/
theorem runCompletedStep_evalDistEq
    (haligned : sc.ChallengesAligned)
    (state : HistoryState StmtIn U δ schedule.toProtocol)
    (hvalid : HistoryState.Valid schedule sc state) (hcf : state.table.CollisionFree)
    (q : (duplexSpongeOracle StmtIn U).Domain) :
    runCompletedStep C state.occurrences state.histories (impl C q) =ᵈ
      completeHistoryStep C q state := by
  have hr := hvalid.1
  obtain ⟨hv, hcover⟩ := hvalid.2 hcf
  rcases q with stmt | input | output
  · exact completed_hash C stmt state hr
  · cases he : state.histories.extractp (fun h => 0 < h.remaining ∧ h.frontier = input) with
    | mk found rest =>
      cases found with
      | some history => exact completed_forward_pending C state hv input history rest he
      | none =>
        have hpop (filled : (challengeWordSpec StmtIn U δ C).QueryCache ×
            List (RateOnlyCacheEntry (U := U)))
            (hf : filled ∈ support (fillHistories C state.histories)) :=
          fillHistories_pop_none_of_extractp_none C input he hf
        have hordinary (hkey : ∀ filled ∈ support (fillHistories C state.histories),
            (forward C input).run ⟨state.occurrences, filled.2⟩ =
              (ordinaryForward C input).run ⟨state.occurrences, filled.2⟩)
            (hrecord : ∀ output, recordHistory C state.occurrences state.table state.histories
              (.forward input output) = state.histories) :
            runCompletedStep C state.occurrences state.histories (forward C input) =ᵈ
              completeHistoryStep C (.inr (.inl input)) state :=
          (runCompletedStep_congr C _ _ _ _ hkey).trans
            (completed_ordinaryForward C input state hr hcf hrecord)
        cases hk : backtrackSqueezeKey (δ := δ) C state.occurrences input with
        | err => exact False.elim (hr.backtrackSqueezeKey_ne_err C hcf input hk)
        | noResult =>
          apply hordinary
          · intro filled hf
            simp [forward, hpop filled hf, hk]
          · intro output
            cases hh : state.table.forwardLookup input <;> simp [recordHistory, hh, he, hk]
        | some key =>
          by_cases hb : key.block = 0
          · have hfirst := StaticCodec.honestSqueezeInput_of_backtrackSqueezeKey schedule sc
              haligned hr hcf input key hk
            have hbound := ((StaticCodec.honestSqueezeInput_eq_some_iff schedule sc
              state.table key input).mp hfirst).1
            have hpositive : 0 < (C).challengeSize key.node := by simpa [hb] using hbound
            have hcount : 0 < Lookahead.numBlocks (U := U) ((C).challengeSize key.node) := by
              by_contra hn
              have hle := Lookahead.length_le_numBlocks_mul_R (U := U) ((C).challengeSize key.node)
              have hz : Lookahead.numBlocks (U := U) ((C).challengeSize key.node) = 0 := by omega
              rw [hz, Nat.zero_mul] at hle
              omega
            refine (runCompletedStep_congr C _ _ (forward C input)
              (programForward C input key) ?_).trans ?_
            · intro filled hf
              simp [forward, hpop filled hf, hk, hb]
            · exact completed_programForward C state hr hcf hv input key hk hb hfirst hcount
                (fun output hlookup => hcover.cached schedule sc haligned hr hcf input output
                  key hlookup hk hb) rest he
          · apply hordinary
            · intro filled hf
              simp [forward, hpop filled hf, hk, hb]
            · intro output
              cases hh : state.table.forwardLookup input <;>
                simp [recordHistory, hh, he, hk, hb]
  · exact completed_inverse C output state hr hcf

end StaticProtocol


end Interactive.DuplexSponge.D2SQuery
