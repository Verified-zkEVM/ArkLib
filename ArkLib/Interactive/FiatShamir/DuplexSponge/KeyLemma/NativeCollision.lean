/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.CollisionHazard
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.Defs
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeHistorySupport

/-!
# Capacity collisions in the native D2S wrapper

Conditioned on the source word and all preceding replies, a fresh native sponge answer
still samples a uniform capacity. For a collision-free table of length `k`, there are
at most `2k + 1` capacities to avoid. In particular, biased source words do not change
the capacity estimate.

## Main results

* `trackedTotalGame_bad_le` bounds collision or abort by `q² / |U|^C` for a program with
  at most `q` public sponge queries. Positive encoded verifier-message lengths prevent
  programming from exhausting the rate blocks on a collision-free path.
-/

@[expose] public section

namespace Interactive.DuplexSponge.D2SQuery

open OracleComp OracleSpec Interaction PFunctor FreeM ENNReal
open DuplexSpongeFS ProverTransform DSTraceStorage

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [Fintype U] [∀ n, SampleableType (Vector U n)]
  {δ : Nat} {protocol : ProtocolSpec} [DecidableEq (ChallengeNode plainRoles protocol)]
  (codec : Codec protocol U)

local notation "bound" table =>
  ((2 * (List.length table) + 1 : Nat) : ENNReal) /
    (Fintype.card U : ENNReal) ^ SpongeSize.C U

omit [SpongeUnit U] [Fintype U] [∀ n, SampleableType (Vector U n)] in
private theorem recordSample_bad_imp (table : SpongeTable StmtIn U) (hcf : table.CollisionFree)
    (entry : SpongeTableEntry StmtIn U)
    (hbad : ¬ (recordSample table entry).CollisionFree) :
    entry.sampledCapacity ∈ table.capacities ++ entry.queriedCapacities := by
  have h : recordSample table entry = table ∨ recordSample table entry = entry :: table := by
    cases entry <;> simp only [recordSample] <;> split_ifs <;> simp
  rcases h with h | h
  · exact False.elim (hbad (h.symm ▸ hcf))
  · by_contra hfresh
    rw [h, SpongeTable.CollisionFree] at hbad
    exact hbad ⟨fun hm => hfresh (List.mem_append_left _ hm),
      fun hm => hfresh (List.mem_append_right _ hm), hcf⟩

omit [SpongeUnit U] [Fintype U] [∀ n, SampleableType (Vector U n)] in
private theorem recordSample_length_le (table : SpongeTable StmtIn U)
    (entry : SpongeTableEntry StmtIn U) :
    (recordSample table entry).length ≤ table.length + 1 := by
  cases entry <;> simp only [recordSample] <;> split_ifs <;> simp

private def badResponse (q : (duplexSpongeOracle StmtIn U).Domain)
    (table : SpongeTable StmtIn U) :
    Option ((duplexSpongeOracle StmtIn U).Range q × State StmtIn U) ×
      (challengeWordSpec StmtIn U δ codec).QueryCache → Prop
  | (none, _) => True
  | (some (answer, _), _) =>
    ¬ (recordSample table (SpongeTableEntry.ofQuery q answer)).CollisionFree

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem freshResponse_bad_le {n : Nat} (q : (duplexSpongeOracle StmtIn U).Domain)
    (table : SpongeTable StmtIn U) (hcf : table.CollisionFree)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (finish : Vector U n → (duplexSpongeOracle StmtIn U).Range q × State StmtIn U)
    (queried : List (Vector U (SpongeSize.C U))) (hqueried : queried.length ≤ 1)
    (hq : ∀ value, (SpongeTableEntry.ofQuery q (finish value).1).queriedCapacities = queried)
    (hcap :
      Pr{let value ← $ᵗ (Vector U n)}[(SpongeTableEntry.ofQuery q
        (finish value).1).sampledCapacity ∈ table.capacities ++ queried] ≤
      ((table.capacities ++ queried).length : ENNReal) /
        (Fintype.card U : ENNReal) ^ SpongeSize.C U) :
    Pr{let z ← ((fun value => (some (finish value), cache)) <$> ($ᵗ (Vector U n)))}[
      badResponse codec q table z] ≤ bound table := by
  rw [prEvent_map]
  refine (prEvent_mono_of_support _ _ _ (fun v _ hv => ?_)).trans (hcap.trans ?_)
  · rw [← hq v]
    exact recordSample_bad_imp table hcf _ hv
  · gcongr
    have hlen := length_capacities_le table
    rw [List.length_append]
    omega

variable (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
  (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp))
variable (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))

include hcoins

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [Fintype U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem run_lifted_coins {α : Type} (program : ProbComp α)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ source
      (liftComp program (challengeWordSpec StmtIn U δ codec + unifSpec))).run cache =
        (fun value => (value, cache)) <$> program :=
  QueryImpl.Stateful.simulateQ_liftComp_run_of_query source
    (fun n s => by
      change (simulateQ source
        (query (spec := challengeWordSpec StmtIn U δ codec + unifSpec) (.inr n))).run s = _
      rw [simulateQ_HasQuery_query, hcoins]
      rfl) program cache

omit [DecidableEq StmtIn] [DecidableEq U] [Fintype U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem run_sample_reply {α : Type} (length : Nat)
    (finish : Vector U length → α × State StmtIn U) (state : State StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ source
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
    run_lifted_coins codec source hcoins, bind_map_left, Option.elim_some, simulateQ_pure]
  rw [map_eq_pure_bind]

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem hash_bad_le (stmt : StmtIn) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hcf : table.CollisionFree)
    (hr : SpongeTable.Records state.table table)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    Pr{let z ← (simulateQ source (((hash codec stmt).run state).run)).run cache}[
      badResponse codec (.inl stmt) table z] ≤ bound table := by
  have hi : TraceTableOps.inlu state.index.h stmt = table.hashLookup stmt :=
    hr.hashIndex_inlu_eq stmt
  cases hh : table.hashLookup stmt with
  | some value => simp [hash, hi, hh, badResponse, recordSample, SpongeTableEntry.ofQuery, hcf]
  | none =>
    have hs := run_sample_reply codec source hcoins _
      (fun value => (value, { state with table := .hash stmt value :: state.table }))
      state cache
    simp only [hash, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind,
      hi, hh] at hs ⊢
    rw [hs]
    refine freshResponse_bad_le codec (.inl stmt) table hcf cache _ [] (by simp)
      (fun _ => rfl) ?_
    exact prEvent_uniform_capacity_mem_le _

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem inverse_bad_le (output : CanonicalSpongeState U) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hcf : table.CollisionFree)
    (hr : SpongeTable.Records state.table table)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    Pr{let z ← (simulateQ source (((inverse codec output).run state).run)).run cache}[
      badResponse codec (.inr (.inr output)) table z] ≤ bound table := by
  have hi : TraceTableOps.outlu state.index.p output = table.inverseLookup output :=
    hr.permutationIndex_outlu_eq hcf output
  cases hh : table.inverseLookup output with
  | some value =>
    simp [inverse, hi, hh, badResponse, recordSample, SpongeTableEntry.ofQuery, hcf]
  | none =>
    have hs := run_sample_reply codec source hcoins _
      (fun value => (value, { state with table := .inverse value output :: state.table }))
      state cache
    simp only [inverse, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind,
      hi, hh] at hs ⊢
    rw [hs]
    refine freshResponse_bad_le codec (.inr (.inr output)) table hcf cache _
      [output.capacitySegment] le_rfl (fun _ => rfl) ?_
    exact prEvent_uniform_capacitySegment_mem_le _

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem ordinaryForward_bad_le (input : CanonicalSpongeState U) (state : State StmtIn U)
    (table : SpongeTable StmtIn U) (hcf : table.CollisionFree)
    (hr : SpongeTable.Records state.table table)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    Pr{let z ← (simulateQ source (((ordinaryForward codec input).run state).run)).run cache}[
      badResponse codec (.inr (.inl input)) table z] ≤ bound table := by
  have hi : TraceTableOps.inlu state.index.p input = table.forwardLookup input :=
    hr.permutationIndex_inlu_eq hcf input
  cases hh : table.forwardLookup input with
  | some value =>
    simp [ordinaryForward, hi, hh, badResponse, recordSample, SpongeTableEntry.ofQuery, hcf]
  | none =>
    have hs := run_sample_reply codec source hcoins _
      (fun value => (value, { state with table := .forward input value :: state.table }))
      state cache
    simp only [ordinaryForward, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind,
      hi, hh] at hs ⊢
    rw [hs]
    refine freshResponse_bad_le codec (.inr (.inl input)) table hcf cache _
      [input.capacitySegment] le_rfl (fun _ => rfl) ?_
    exact prEvent_uniform_capacitySegment_mem_le _

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem consumeTail_bad_le (input : CanonicalSpongeState U)
    (tail : RateOnlyTail (U := U)) (rest : List (RateOnlyCacheEntry (U := U)))
    (state : State StmtIn U) (table : SpongeTable StmtIn U)
    (hcf : table.CollisionFree) (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    Pr{let z ← ((simulateQ source
      (((consumeTail codec input tail rest).run state).run)).run cache)}[
        badResponse codec (.inr (.inl input)) table z] ≤ bound table := by
  rw [consumeTail_simulateQ codec source hcoins]
  refine freshResponse_bad_le codec (.inr (.inl input)) table hcf cache
    (fun capacity =>
      let next := materializePoppedRateOnlyTail input tail rest capacity
      (next.1, { state with table := .forward input next.1 :: state.table, pending := next.2 }))
    [input.capacitySegment] le_rfl (fun _ => rfl) ?_
  simpa only [SpongeTableEntry.ofQuery, SpongeTableEntry.sampledCapacity,
    materializePoppedRateOnlyTail, materializeRateOnlyCacheEntry, materializeRateOnlyTail,
    d2sSynthesisState_capacitySegment] using
    prEvent_uniform_capacity_mem_le (table.capacities ++ [input.capacitySegment])

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem programForward_bad_le (input : CanonicalSpongeState U)
    (key : SqueezeKey StmtIn U δ protocol) (hpos : 0 < codec.challengeSize key.node)
    (state : State StmtIn U) (table : SpongeTable StmtIn U)
    (hcf : table.CollisionFree) (hr : SpongeTable.Records state.table table)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    Pr{let z ← (simulateQ source (((programForward codec input key).run state).run)).run cache}[
      badResponse codec (.inr (.inl input)) table z] ≤ bound table := by
  have hi : TraceTableOps.inlu state.index.p input = table.forwardLookup input :=
    hr.permutationIndex_inlu_eq hcf input
  cases hh : table.forwardLookup input with
  | some output =>
    rw [programForward_run_of_cached codec input output key state (hi.trans hh)]
    simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind, simulateQ_pure,
      StateT.run_pure]
    apply prEvent_bind_le_of_forall_le
    intro result
    simp [badResponse, recordSample, SpongeTableEntry.ofQuery, hh, hcf]
  | none =>
    rw [programForward_run_of_fresh codec input key state (hi.trans hh)]
    simp only [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind]
    apply prEvent_bind_le_of_forall_le
    rintro ⟨reply, sourceCache⟩
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ ?_
    intro z hz
    have hraw := mem_support_of_mem_support_simulateQ_run source _ sourceCache hz
    obtain ⟨blocks, hb, hlen, _⟩ := rateBlocks_word_support codec reply.2 state _ hraw
    obtain ⟨result, newCache⟩ := z
    have hresult : result = some (blocks, state) := hb
    subst result
    cases blocks with
    | nil =>
      have hbound := Lookahead.length_le_numBlocks_mul_R (U := U) (codec.challengeSize key.node)
      rw [← hlen] at hbound
      simp at hbound
      omega
    | cons rate rest =>
      simp only [simulateQ_bind, StateT.run_bind, run_lifted_coins codec source hcoins,
        bind_map_left, simulateQ_pure, StateT.run_pure]
      rw [← map_eq_pure_bind]
      refine freshResponse_bad_le codec (.inr (.inl input)) table hcf newCache
        (fun capacity =>
          let output := d2sSynthesisState rate capacity
          let pending : List (RateOnlyCacheEntry (U := U)) := match RateOnlyTail.ofBlocks? rest with
            | none => state.pending
            | some tail => state.pending ++ [⟨output, tail⟩]
          (output, { state with table := .forward input output :: state.table, pending }))
        [input.capacitySegment] le_rfl (fun _ => rfl) ?_
      simpa only [SpongeTableEntry.ofQuery, SpongeTableEntry.sampledCapacity,
        d2sSynthesisState_capacitySegment] using
        prEvent_uniform_capacity_mem_le (table.capacities ++ [input.capacitySegment])

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem impl_bad_le (q : (duplexSpongeOracle StmtIn U).Domain)
    (hpos : ∀ node, 0 < codec.challengeSize node)
    (state : State StmtIn U) (table : SpongeTable StmtIn U)
    (hcf : table.CollisionFree) (hr : SpongeTable.Records state.table table)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    Pr{let z ← (simulateQ source (((impl codec q).run state).run)).run cache}[
      badResponse codec q table z] ≤ bound table := by
  rcases q with stmt | input | output
  · exact hash_bad_le codec source hcoins stmt state table hcf hr cache
  · change Pr{let z ← (simulateQ source (((forward codec input).run state).run)).run cache}[
      badResponse codec (.inr (.inl input)) table z] ≤ bound table
    simp only [forward, StateT.run_bind, StateT.run_get, LawfulMonad.pure_bind]
    cases hpop : popRateOnlyTailByInput state.pending input with
    | some p => exact consumeTail_bad_le codec source hcoins input p.1 p.2 state table hcf cache
    | none =>
      cases hkey : backtrackSqueezeKey (δ := δ) codec state.table input with
      | err => exact False.elim (hr.backtrackSqueezeKey_ne_err codec hcf input hkey)
      | noResult => exact ordinaryForward_bad_le codec source hcoins input state table hcf hr cache
      | some key =>
        by_cases hfirst : key.block = 0
        · simpa only [hfirst, ite_true] using
            programForward_bad_le codec source hcoins input key (hpos key.node)
              state table hcf hr cache
        · simpa only [hfirst, ite_false] using
            ordinaryForward_bad_le codec source hcoins input state table hcf hr cache
  · exact inverse_bad_le codec source hcoins output state table hcf hr cache

private def bad (state : TrackedWordState StmtIn U δ codec) : Prop :=
  ¬state.table.CollisionFree ∨ state.aborted = true

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem trackedTotalImpl_bad_le (q : (duplexSpongeOracle StmtIn U).Domain)
    (hpos : ∀ node, 0 < codec.challengeSize node)
    (s : TrackedWordState StmtIn U δ codec)
    (hcf : s.table.CollisionFree) (habort : s.aborted = false)
    (hr : SpongeTable.Records s.wrapper.table s.table) :
    Pr{let z ← ((trackedTotalImpl codec source) q).run s}[bad codec z.2] ≤ bound s.table := by
  rw [trackedTotalImpl_run_active codec source q s (by simp [habort])]
  refine (prEvent_bind_mono_of_forall_le _ _ (fun x => pure x)
    (fun x : (duplexSpongeOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec =>
      bad codec x.2) (badResponse codec q s.table) ?_).trans ?_
  · rintro ⟨_ | ⟨answer, wrapper⟩, cache⟩
    · simp [badResponse]
    · simp [badResponse, bad]
  · simp only [_root_.bind_pure]
    exact impl_bad_le codec source hcoins q hpos s.wrapper s.table hcf hr s.cache

omit hcoins [Fintype U] [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem trackedTotalImpl_step_valid (q : (duplexSpongeOracle StmtIn U).Domain)
    (s : TrackedWordState StmtIn U δ codec)
    (z : (duplexSpongeOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec)
    (hz : z ∈ support (((trackedTotalImpl codec source) q).run s))
    (hi : ¬bad codec s → SpongeTable.Records s.wrapper.table s.table ∧
      PendingFresh s.wrapper.pending s.table)
    (hgood : ¬bad codec z.2) :
    SpongeTable.Records z.2.wrapper.table z.2.table ∧
      PendingFresh z.2.wrapper.pending z.2.table := by
  have hc : z.2.table.CollisionFree := not_not.mp fun h => hgood (Or.inl h)
  have ha : z.2.aborted = false := Bool.eq_false_of_not_eq_true fun h => hgood (Or.inr h)
  obtain ⟨hcb, hab, _⟩ := trackedTotalImpl_mem_stopped_of_good codec source q s z hz hc ha
  obtain ⟨hr, hp⟩ := hi (by simp [bad, hcb, hab])
  rw [trackedTotalImpl_run_active codec source q s (by simp [hab]),
    mem_support_bind_iff] at hz
  obtain ⟨⟨raw, cache⟩, hraw, hz⟩ := hz
  rcases raw with _ | ⟨answer, next⟩
  · rw [_root_.support_map] at hz
    obtain ⟨r, _, rfl⟩ := hz
    contradiction
  · rw [mem_support_pure_iff] at hz
    subst z
    have hs := mem_support_of_mem_support_simulateQ_run source _ s.cache hraw
    obtain ⟨_, _, hrecord, hnext, hfresh⟩ := impl_records codec q s.wrapper s.table hr hcb hp hs
    rw [recordSample_eq_of_recorded hrecord] at hc ⊢
    exact ⟨hnext, hfresh hc⟩

section Ambient

variable {ι σ α : Type} {ambient : OracleSpec ι}
  (ambientImpl : QueryImpl ambient (StateT σ ProbComp))

omit [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- With a source that forwards private coins, the native wrapper's collision-or-abort
probability from empty state is at most `q² / |U|^C`. The word replies can be biased. -/
theorem trackedTotalGame_bad_le (hpos : ∀ node, 0 < codec.challengeSize node)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (q : ℕ)
    (hq : program.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) q)
    (start : σ) :
    Pr{let z ← ((simulateQ (gameImpl ambientImpl (trackedTotalImpl codec source)) program).run
      (start, ⟨[], {}, ∅, false⟩))}[
        ¬z.2.2.table.CollisionFree ∨ z.2.2.aborted = true] ≤
      (q : ENNReal) ^ 2 / (Fintype.card U : ENNReal) ^ SpongeSize.C U := by
  let inv (s : TrackedWordState StmtIn U δ codec) :=
    ¬bad codec s → SpongeTable.Records s.wrapper.table s.table ∧
      PendingFresh s.wrapper.pending s.table
  let full := gameImpl ambientImpl (trackedTotalImpl codec source)
  let init : σ × TrackedWordState StmtIn U δ codec := (start, ⟨[], {}, ∅, false⟩)
  refine (prEvent_simulateQ_run_le_sum_of_isQueryBoundP full
    (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U))
    (fun s => s.2.table.length) (fun s => inv s.2) (fun s => bad codec s.2)
    (fun k => ((2 * k + 1 : ℕ) : ENNReal) / (Fintype.card U : ENNReal) ^ SpongeSize.C U)
    (fun a b hab => ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
    ?_ ?_ ?_ ?_ program hq init
    (fun _ => ⟨.nil, PendingFresh.nil _⟩)
    (by simp [init, bad, SpongeTable.CollisionFree])).trans (le_of_eq ?_)
  · refine gameImpl_preservesInv ambientImpl (impl₁ := trackedTotalImpl codec source)
      (bad := inv) ?_
    intro p s hs z hz
    exact trackedTotalImpl_step_valid codec source p s z hz hs
  · intro t s ht _ hb z hz
    rcases t with n | a | p
    · simp only [full, gameImpl, StateT.run_lift, mem_support_bind_iff] at hz
      obtain ⟨reply, _, heq⟩ := hz
      rw [mem_support_pure_iff] at heq
      subst z
      exact ⟨rfl, hb⟩
    · simp only [full, gameImpl, QueryImpl.mk_apply, StateT.run_mk, mem_support_bind_iff] at hz
      obtain ⟨reply, _, heq⟩ := hz
      rw [mem_support_pure_iff] at heq
      subst z
      exact ⟨rfl, hb⟩
    · exact False.elim (ht trivial)
  · intro t s ht _ _ z hz
    rcases t with n | a | p
    · exact False.elim ht
    · exact False.elim ht
    · simp only [full, gameImpl, QueryImpl.mk_apply, StateT.run_mk, mem_support_bind_iff] at hz
      obtain ⟨reply, hreply, heq⟩ := hz
      rw [mem_support_pure_iff] at heq
      subst z
      simp only [trackedTotalImpl, QueryImpl.mk_apply, StateT.run_mk, _root_.support_map,
        Set.mem_image] at hreply
      obtain ⟨result, _, rfl⟩ := hreply
      exact recordSample_length_le _ _
  · intro t s ht hs hb
    rcases t with n | a | p
    · exact False.elim ht
    · exact False.elim ht
    · simp only [full, gameImpl, QueryImpl.mk_apply, StateT.run_mk,
        LawfulMonad.bind_pure_comp, prEvent_map]
      exact trackedTotalImpl_bad_le codec source hcoins p hpos s.2
        (not_not.mp (fun h => hb (Or.inl h)))
        (Bool.eq_false_of_not_eq_true (fun h => hb (Or.inr h))) (hs hb).1
  · simp only [init, List.length_nil, ← ENNReal.sum_div]
    congr 1
    have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * (0 + i) + 1) = n ^ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; simp; ring
    rw [← Nat.cast_sum, hs, Nat.cast_pow]

end Ambient

end Interactive.DuplexSponge.D2SQuery
