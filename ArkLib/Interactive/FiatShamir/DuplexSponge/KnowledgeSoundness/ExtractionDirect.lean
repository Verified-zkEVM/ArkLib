/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionDirectCache
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyDomination

/-!
# Reading challenge words from the final cache

The direct verifier reads its challenge words from the word oracle. The extraction tail reads the
final word cache, so the comparison of the two verifiers must also preserve that cache. This file
shows that rereading the words of a proof path from a cache that already holds them returns the
same view and leaves the cache unchanged.

## Main statements

* `run_wordViewProgram_of_cached`: a word view over cached keys is deterministic.
* `run_wordViewAndCacheProgram_of_cached`: the same for the program that also returns the cache.
* `run_wordViewAndCacheProgram_evalDistEq`: the output law of the word view together with its final
  cache.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]
  {δ : Nat}

/-! ## Reading words from the cache -/

section ReadWords

variable {protocol : ProtocolSpec} [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

omit [SpongeUnit U] [SpongeSize U] in
/-- Reading cached keys into an accumulator overwrites the accumulator at the keys with the
cached words and keeps the cache. -/
private theorem run_readWords_foldlM (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    ∀ (keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
      (acc : (challengeWordSpec StmtIn U δ codec).QueryCache),
      (∀ key ∈ keys, (cache key).isSome) →
      (simulateQ sampler.withCaching (keys.foldlM (fun c key => do
          let word ← query (spec := challengeWordSpec StmtIn U δ codec) key
          pure (c.cacheQuery key word)) acc)).run cache =
        pure (QueryCache.ofFn fun key => if key ∈ keys then cache key else acc key, cache)
  | [], acc, _ => by
    simp only [List.foldlM_nil, simulateQ_pure, StateT.run_pure, List.not_mem_nil, ite_false]
    rfl
  | k :: keys, acc, hkeys => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hkeys k (List.mem_cons_self ..))
    simp only [List.foldlM_cons, simulateQ_bind, StateT.run_bind, simulateQ_HasQuery_query,
      QueryImpl.withCaching_run_some _ hv, simulateQ_pure, StateT.run_pure]
    simp only [LawfulMonad.pure_bind]
    rw [run_readWords_foldlM codec sampler cache keys _
      fun key hkey => hkeys key (List.mem_cons_of_mem _ hkey)]
    congr 2
    refine QueryCache.ext fun key => ?_
    by_cases hk : key = k
    · subst hk
      simp [hv]
    · simp [hk]

omit [SpongeUnit U] [SpongeSize U] in
/-- Reading cached keys returns the cache restricted to them and keeps the cache. -/
private theorem run_readWords_of_cached (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol))
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hkeys : ∀ key ∈ keys, (cache key).isSome) :
    (simulateQ sampler.withCaching (readWords codec keys)).run cache =
      pure (QueryCache.ofFn fun key => if key ∈ keys then cache key else none, cache) :=
  (run_readWords_foldlM codec sampler cache keys ∅ hkeys).trans (by simp)

end ReadWords

/-! ## Cache keys of cached runs -/

section CachedRuns

variable {κ : Type} [DecidableEq κ] {spec : OracleSpec κ}

/-- A cached query caches its answer and adds at most its key. -/
private theorem run_withCaching_support (sampler : QueryImpl spec ProbComp) {key : κ}
    {cache : spec.QueryCache} {z : spec.Range key × spec.QueryCache}
    (hz : z ∈ support ((sampler.withCaching key).run cache)) :
    z.2 key = some z.1 ∧ ∀ k, (z.2 k).isSome ↔ (cache k).isSome ∨ k = key := by
  cases hc : cache key with
  | some v =>
    rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨hc, fun k => ⟨Or.inl, ?_⟩⟩
    rintro (h | rfl)
    · exact h
    · simp [hc]
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc, _root_.support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    refine ⟨QueryCache.cacheQuery_self _ _ _, fun k => ?_⟩
    by_cases hk : k = key
    · subst hk
      simp
    · simp [hk]

/-- A cached run adds to its cache only keys at which a smaller cache that replays the run is
defined. -/
private theorem isSome_of_run_withCaching (sampler : QueryImpl spec ProbComp) {α : Type}
    (oa : OracleComp spec α) :
    ∀ (cache : spec.QueryCache) (z : α × spec.QueryCache),
      z ∈ support ((simulateQ sampler.withCaching oa).run cache) →
      ∀ d : spec.QueryCache, d ≤ z.2 → (simulateQ d.toPartialImpl oa).isSome →
        ∀ k, (z.2 k).isSome → (cache k).isSome ∨ (d k).isSome := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro cache z hz _ _ _ k hk
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl hk
  | query_bind t next ih =>
    intro cache z hz d hd hsome k hk
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, LawfulFunctor.id_map,
      OracleQuery.input_query, StateT.run_bind] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨hpt, hpdom⟩ := run_withCaching_support sampler hp
    have hgrow : p.2 ≤ z.2 := cacheGrows_simulateQ (get := id) sampler.withCaching
      (fun key => cacheGrows_withCaching key) _ p.2 z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.cont_query, LawfulFunctor.id_map,
      OracleQuery.input_query, QueryCache.toPartialImpl_apply] at hsome
    cases hdt : d t with
    | none => rw [hdt] at hsome; simp at hsome
    | some v =>
      rw [hdt] at hsome
      have hv : p.1 = v := by
        have h₁ := hgrow hpt
        have h₂ := hd hdt
        rw [h₁] at h₂
        exact Option.some.inj h₂
      subst hv
      rcases ih p.1 p.2 z hz d hd (by simpa using hsome) k hk with hold | hnew
      · rcases (hpdom k).mp hold with h | rfl
        · exact Or.inl h
        · exact Or.inr (by simp [hdt])
      · exact Or.inr hnew

end CachedRuns

/-! ## The cached keys are the programmed keys -/

/-! ## The word view replayed from a cache -/

section WordViewReplay

omit [SpongeUnit U] [SpongeSize U] in
/-- A word view replayed from a cache completes the path with the cached challenges of the
proof's salt. -/
private theorem simulateQ_toPartialImpl_wordViewProgram {protocol : ProtocolSpec}
    (codec : Codec protocol U)
    (stmt : StmtIn) (proof : Proof U δ protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    simulateQ cache.toPartialImpl (wordViewProgram codec stmt proof) =
      unsaltedView proof <$> (TranscriptAt.prepend (a := .message (Vector U δ))
        (rest := fun _ => protocol) proof.1 <$>
          completeWith protocol proof.2 (fun q => (cache (stmt, proof.1, q)).map Prod.fst)) := by
  symm
  rw [wordViewProgram, simulateQ_map, ← QueryImpl.simulateQ_compose, complete,
    simulateQ_completeWith]
  change _ = unsaltedView proof <$> (TranscriptAt.prepend (a := .message (Vector U δ))
    (rest := fun _ => protocol) proof.1 <$> completeWith protocol proof.2 _)
  congr 3
  funext q
  simp only [childDraw, keyByStatement, QueryImpl.compose_apply, ChallengeNode.child,
    Function.Embedding.coeFn_mk, saltedKeyRoute, HasQuery.instOfMonadLift_query, simulateQ_query,
    OracleQuery.input_query, OracleQuery.cont_query, LawfulFunctor.id_map]
  refine Eq.trans ?_ (simulateQ_map cache.toPartialImpl _ _).symm
  exact congrArg (Option.map Prod.fst) (simulateQ_spec_query cache.toPartialImpl _).symm

omit [SpongeUnit U] [SpongeSize U] in
/-- The word view replayed from a cache depends only on the cache at the path keys. -/
private theorem simulateQ_toPartialImpl_wordViewProgram_congr {schedule : StaticProtocol}
    (codec : Codec schedule.toProtocol U) (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol)
    {cache cache' : (challengeWordSpec StmtIn U δ codec).QueryCache}
    (h : ∀ q ∈ schedule.pathNodes proof.2, cache (stmt, proof.1, q) = cache' (stmt, proof.1, q)) :
    simulateQ cache.toPartialImpl (wordViewProgram codec stmt proof) =
      simulateQ cache'.toPartialImpl (wordViewProgram codec stmt proof) := by
  rw [simulateQ_toPartialImpl_wordViewProgram, simulateQ_toPartialImpl_wordViewProgram,
    completeWith_congr_pathNodes schedule proof.2 _ _ fun q hq => by rw [h q hq]]

end WordViewReplay

/-! ## The cache keys of the two verifiers -/

section Keys

variable {schedule : StaticProtocol} [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

omit [SpongeUnit U] [SpongeSize U] [∀ n, SampleableType (Vector U n)] in
/-- The direct verifier's word view adds exactly the path keys to the word cache. -/
private theorem wordViewRun_cache_keys (sc : StaticCodec U schedule)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc))
      ProbComp)
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol)
    (cache : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache)
    {r : TranscriptAt plainRoles schedule.toProtocol proof.2 ×
      (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache}
    (hr : r ∈ support ((simulateQ sampler.withCaching
      (wordViewProgram (StaticCodec.toCodec schedule sc) stmt proof)).run cache)) :
    ∀ k, (r.2 k).isSome ↔ (cache k).isSome ∨
      k ∈ (schedule.pathNodes proof.2).map fun node => (stmt, proof.1, node) := by
  have hreplay := QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
    sampler _ hr
  intro k
  constructor
  · intro hk
    let d : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache :=
      QueryCache.ofFn fun k => if k ∈ (schedule.pathNodes proof.2).map
        (fun node => (stmt, proof.1, node)) then r.2 k else none
    have hd : d ≤ r.2 := by
      intro t u h
      simp only [d, QueryCache.ofFn_apply] at h
      split_ifs at h
      exact h
    have hsome : (simulateQ d.toPartialImpl
        (wordViewProgram (StaticCodec.toCodec schedule sc) stmt proof)).isSome := by
      rw [simulateQ_toPartialImpl_wordViewProgram_congr (cache' := r.2) _ _ _
        fun q hq => by simp [d, List.mem_map_of_mem (f := fun node => (stmt, proof.1, node)) hq],
        hreplay]
      rfl
    rcases isSome_of_run_withCaching sampler _ cache r hr d hd hsome k hk with h | h
    · exact Or.inl h
    · right
      by_contra hn
      simp [d, hn] at h
  · rintro (h | h)
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
      exact Option.isSome_iff_exists.mpr ⟨v, cacheGrows_simulateQ (get := id) sampler.withCaching
        (fun key => cacheGrows_withCaching key) _ cache r hr hv⟩
    · obtain ⟨node, hnode, rfl⟩ := List.mem_map.mp h
      have hcomplete := completeWith_of_wordViewProgram _ stmt proof hreplay
      have h := isSome_of_completeWith_eq_some schedule proof.2 _ hcomplete node hnode
      revert h
      cases r.2 (stmt, proof.1, node) with
      | none => exact fun h => h
      | some _ => exact fun _ => rfl

end Keys

/-! ## The direct verifier in the extraction game -/

/-! ## Reading the verifier view and the final cache -/

section WordViewAndCache

variable {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]

local notation "Words" c => challengeWordSpec StmtIn U δ c
local notation "Key" p => StmtIn × Vector U δ × ChallengeNode plainRoles p

/-- Read the direct verifier's view and the words at the requested keys. -/
def wordViewAndCacheProgram (codec : Codec protocol U) (stmt : StmtIn)
    (proof : Proof U δ protocol) (keys : List (Key protocol)) :
    OracleComp (Words codec)
      (TranscriptAt plainRoles protocol proof.2 × (Words codec).QueryCache) := do
  let view ← wordViewProgram codec stmt proof
  let cache ← readWords codec keys
  pure (view, cache)

omit [SpongeUnit U] [SpongeSize U] in
private theorem run_readWords_of_domain (codec : Codec protocol U)
    (sampler : QueryImpl (Words codec) ProbComp) (keys : List (Key protocol))
    (cache : (Words codec).QueryCache)
    (hkeys : ∀ key, (cache key).isSome ↔ key ∈ keys) :
    (simulateQ sampler.withCaching (readWords codec keys)).run cache = pure (cache, cache) := by
  rw [run_readWords_of_cached codec sampler keys cache fun k => (hkeys k).mpr]
  congr 2
  refine QueryCache.ext fun k => ?_
  simp only [QueryCache.ofFn_apply]
  split_ifs with hk
  · rfl
  · cases hc : cache k with
    | none => rfl
    | some w => exact (hk ((hkeys k).mp (by simp only [hc, Option.isSome_some]))).elim

omit [SpongeUnit U] [SpongeSize U] in
/-- Completing the view from already cached words leaves the cache unchanged. -/
theorem run_wordViewProgram_of_cached (codec : Codec protocol U)
    (sampler : QueryImpl (Words codec) ProbComp) (stmt : StmtIn)
    (proof : Proof U δ protocol) (cache : (Words codec).QueryCache)
    (view : TranscriptAt plainRoles protocol proof.2)
    (hview : completeWith protocol proof.2
      (fun q => (cache (stmt, proof.1, q)).map Prod.fst) = some view) :
    (simulateQ sampler.withCaching (wordViewProgram codec stmt proof)).run cache =
      pure (view, cache) := by
  apply QueryImpl.run_simulateQ_withCaching_eq_pure_of_toPartialImpl
  rw [simulateQ_toPartialImpl_wordViewProgram, hview]
  rfl

omit [SpongeUnit U] [SpongeSize U] in
/-- Reading the view and all cached words is deterministic when the cache completes the verifier
view and its domain is precisely the given keys. -/
theorem run_wordViewAndCacheProgram_of_cached (codec : Codec protocol U)
    (sampler : QueryImpl (Words codec) ProbComp) (stmt : StmtIn)
    (proof : Proof U δ protocol) (keys : List (Key protocol)) (cache : (Words codec).QueryCache)
    (view : TranscriptAt plainRoles protocol proof.2)
    (hview : completeWith protocol proof.2
      (fun q => (cache (stmt, proof.1, q)).map Prod.fst) = some view)
    (hkeys : ∀ k, (cache k).isSome ↔ k ∈ keys) :
    (simulateQ sampler.withCaching (wordViewAndCacheProgram codec stmt proof keys)).run cache =
      pure ((view, cache), cache) := by
  simp only [wordViewAndCacheProgram, simulateQ_bind, StateT.run_bind,
    run_wordViewProgram_of_cached codec sampler stmt proof cache view hview,
    run_readWords_of_domain codec sampler keys cache hkeys, simulateQ_pure, StateT.run_pure,
    LawfulMonad.pure_bind]

variable {schedule : StaticProtocol}
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

omit [SpongeUnit U] [SpongeSize U] in
/-- Reading exactly the old cache keys and the verifier's path keys returns the final cache. -/
theorem run_wordViewAndCacheProgram_evalDistEq (sc : StaticCodec U schedule)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)) ProbComp)
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol)
    (keys : List (Key schedule.toProtocol))
    (cache : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache)
    (hkeys : ∀ k, (cache k).isSome ∨
      k ∈ (schedule.pathNodes proof.2).map (fun q => (stmt, proof.1, q)) ↔ k ∈ keys) :
    (simulateQ sampler.withCaching
      (wordViewAndCacheProgram (StaticCodec.toCodec schedule sc) stmt proof keys)).run cache =ᵈ
      (fun r => ((r.1, r.2), r.2)) <$> (simulateQ sampler.withCaching
        (wordViewProgram (StaticCodec.toCodec schedule sc) stmt proof)).run cache := by
  unfold wordViewAndCacheProgram
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    map_eq_pure_bind]
  refine EvalDistEq.bind_congr_of_support _ fun r hr => ?_
  have hdom : ∀ k, (r.2 k).isSome ↔ k ∈ keys :=
    fun k => (wordViewRun_cache_keys sc sampler stmt proof cache hr k).trans (hkeys k)
  rw [run_readWords_of_domain _ sampler keys r.2 hdom, LawfulMonad.pure_bind]

end WordViewAndCache

end Interactive.DuplexSponge
