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
# The direct verifier in the extraction game

In the word game followed by an extraction tail (`wordGameThen`), the DSFS verifier may be
replaced by the direct verifier, which reads its challenges from the word oracle, outside a
sponge-table collision. The tail reads the final word cache, so besides the views, the two games
must agree on the final cache: outside a collision, the cache keys after the DSFS verifier are the
keys programmed by the prover phase and the keys of the challenge nodes of the proof path, and the
same holds after the direct verifier.

## Main statements

* `prEvent_wordGameThen_le_direct`: for an aligned static codec with nonempty challenges, the
  extraction event of the word game with the DSFS verifier and a collision-free final table is
  bounded by the event of the word game with the direct verifier.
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

section CacheMatches

variable {protocol : ProtocolSpec} [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- The keys of the word cache are the word keys of the programmed entries. -/
def CacheMatches (codec : Codec protocol U) (w : WordState StmtIn U δ codec) : Prop :=
  ∀ key, (w.2 key).isSome ↔ ∃ e ∈ w.1.programmed, e.1.wordKey = key

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
private theorem cacheMatches_init (codec : Codec protocol U) :
    CacheMatches (δ := δ) codec (StmtIn := StmtIn) ({}, ∅) := fun key => by simp

variable [∀ n, SampleableType (Vector U n)]

/-- A simulator step programmed from the cached word oracle keeps the cache keys the programmed
keys. -/
private theorem cacheMatches_simulatorStep (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (q : (duplexSpongeOracle StmtIn U).Domain) (w : WordState StmtIn U δ codec)
    (hw : CacheMatches codec w) :
    ∀ z ∈ support ((simulatorWith codec
      (challengeWordSource codec sampler.withCaching) q).run w), CacheMatches codec z.2 := by
  intro z hz
  have hcoins : ∀ n, (challengeWordSource codec sampler.withCaching) (.inr n) =
      StateT.lift (query (spec := unifSpec) n) := fun _ => rfl
  rcases q with stmt | input | output
  · rcases simulatorWith_hash_support _ _ hcoins stmt w hz with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [h] <;> exact hw
  · rcases simulatorWith_forward_support _ _ hcoins input w hz with ⟨-, h⟩ |
      ⟨-, -, h⟩ | ⟨-, key, -, rate, capacity, hsrc, -, h⟩
    · rw [h]; exact hw
    · rw [h]; exact hw
    · rw [← _root_.bind_pure ((challengeWordSource codec sampler.withCaching (.inl key)).run w.2),
        challengeWordSource_block_run] at hsrc
      obtain ⟨y, hy, hsrc⟩ := (mem_support_bind_iff _ _ _).mp hsrc
      obtain ⟨pad, -, hsrc⟩ := (mem_support_bind_iff _ _ _).mp hsrc
      have hcache : z.2.2 = y.2 :=
        congrArg Prod.snd ((mem_support_pure_iff (m := ProbComp) _ _).mp hsrc)
      obtain ⟨-, hdom⟩ := run_withCaching_support sampler hy
      intro k
      rw [hcache, hdom k, hw k, h]
      constructor
      · rintro (⟨e, he, hk⟩ | rfl)
        · exact ⟨e, List.mem_cons_of_mem _ he, hk⟩
        · exact ⟨_, List.mem_cons_self .., rfl⟩
      · rintro ⟨e, he, hk⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr hk.symm
        · exact Or.inl ⟨e, he, hk⟩
  · rcases simulatorWith_inverse_support _ _ hcoins output w hz with ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [h] <;> exact hw

end CacheMatches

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

/-- Outside a collision, the DSFS verifier's sponge run leaves the word cache keyed by the keys
programmed before it and the path keys, for an aligned static codec with nonempty challenges. -/
private theorem spongeRun_cache_keys (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc))
      ProbComp)
    (hsampler : ∀ key, ∀ v ∈ support (sampler key),
      (StaticCodec.toCodec schedule sc).decode key.2.2 v.2 = v.1)
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol)
    (w : WordState StmtIn U δ (StaticCodec.toCodec schedule sc))
    (hw : WordInvariant (StaticCodec.toCodec schedule sc) w)
    (hm : CacheMatches (StaticCodec.toCodec schedule sc) w)
    {r : TranscriptAt plainRoles schedule.toProtocol proof.2 ×
      WordState StmtIn U δ (StaticCodec.toCodec schedule sc)}
    (hr : r ∈ support ((simulateQ (simulatorWith (StaticCodec.toCodec schedule sc)
      (challengeWordSource (StaticCodec.toCodec schedule sc) sampler.withCaching))
        (Prod.fst <$> simulateQ forwardSpongeToFull (completeFromStart schedule.toProtocol
          (StaticCodec.toCodec schedule sc) stmt proof.1 proof.2))).run w))
    (hcf : r.2.1.table.CollisionFree) :
    ∀ k, (r.2.2 k).isSome ↔ k ∈ w.1.programmed.map (·.1.wordKey) ++
      (schedule.pathNodes proof.2).map fun node => (stmt, proof.1, node) := by
  rw [simulateQ_map, StateT.run_map, _root_.support_map] at hr
  obtain ⟨⟨⟨vD, final⟩, w'⟩, hp, rfl⟩ := hr
  dsimp only at hcf ⊢
  have hinv : WordInvariant (StaticCodec.toCodec schedule sc) w' :=
    simulateQ_run_preservesInv _ _
      (fun q w hw z hz => wordInvariant_simulatorStep schedule sc haligned hsampler q w hw z hz)
      _ w hw _ hp
  have hmw : CacheMatches (StaticCodec.toCodec schedule sc) w' :=
    simulateQ_run_preservesInv _ _
      (fun q w hw z hz => cacheMatches_simulatorStep _ sampler q w hw z hz) _ w hm _ hp
  have hreplay := (simulatorRun_replay (StaticCodec.toCodec schedule sc) _ (fun _ => rfl) _ w _
    hp).2 hinv.queriesFresh hcf
  obtain ⟨capacity, made₀, sponge, hcap, hsalt, hcomplete⟩ :=
    simulateQ_completeFromStart_eq_some _ _ _ _ _ _ hreplay
  have hpath := StaticCodec.simulateQ_completeSponge_map_snd w'.1.table.partialPermutation
    schedule sc proof.2 sponge
  rw [hcomplete, Option.map_some] at hpath
  obtain ⟨⟨madeP, finalP⟩, hpathRun, -⟩ := Option.map_eq_some_iff.mp hpath.symm
  have hall := runSpongeOps_append_of_eq_some hsalt hpathRun
  intro k
  constructor
  · intro hk
    obtain ⟨e, he, rfl⟩ := (hmw k).mp hk
    have hsome : (simulateQ (spongeTableImplOn w'.1.table (madeP ++ made₀))
        (completeFromStart schedule.toProtocol (StaticCodec.toCodec schedule sc) stmt proof.1
          proof.2)).isSome := by
      have h := simulateQ_spongeTableImplOn_completeFromStart w'.1.table (madeP ++ made₀)
        schedule sc stmt proof.1 proof.2
      rw [hcap, Option.bind_some, runSpongeOps_restrictPermutation _ _ _ hall fun _ h => h,
        Option.map_some] at h
      generalize simulateQ (spongeTableImplOn w'.1.table (madeP ++ made₀)) _ = o at h ⊢
      cases o with
      | none => cases h
      | some _ => rfl
    rcases simulatorRun_programmed (StaticCodec.toCodec schedule sc) _ (fun _ => rfl)
        (madeP ++ made₀) _ w _ hp hinv.queriesFresh hcf hsome e he with hold | ⟨x, hx, hhonest⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem hold)
    · obtain ⟨node, hnode, hkey⟩ := StaticCodec.exists_pathNode_of_mem_calls schedule sc
        haligned hcf hcap hall hx hhonest
      exact List.mem_append_right _ (List.mem_map.mpr ⟨node, hnode, hkey.symm⟩)
  · intro hk
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hm _).mpr ⟨e, he, rfl⟩)
      exact Option.isSome_iff_exists.mpr ⟨v, (spongeRun_presample _ sampler
        (simulateQ forwardSpongeToFull (completeFromStart schedule.toProtocol
          (StaticCodec.toCodec schedule sc) stmt proof.1 proof.2))).2 w _ hp hv⟩
    · obtain ⟨node, hnode, rfl⟩ := List.mem_map.mp hk
      obtain ⟨rest, hops⟩ := StaticCodec.exists_pathOps_split_of_mem schedule sc proof.2 node hnode
      rw [hops] at hpathRun
      obtain ⟨_, reached, _, hopsRun, hrest, -⟩ := runSpongeOps_append_eq_some hpathRun
      obtain ⟨_, _, _, hreads, -, -⟩ := runSpongeOps_append_eq_some hrest
      have hsq := simulateQ_squeeze w'.1.table.partialPermutation reached
        ((StaticCodec.toCodec schedule sc).challengeSize node)
      rw [hreads, Option.map_some] at hsq
      obtain ⟨⟨encoded, next⟩, hsq', -⟩ := Option.map_eq_some_iff.mp hsq
      obtain ⟨c, hc, -⟩ := cached_word_of_squeeze schedule sc haligned hinv hcf hcap hsalt node
        hopsRun hsq' (hpos node)
      rw [hc]
      rfl

/-- From a state satisfying the word invariant with matching cache keys, a continuation of the
DSFS verifier's sponge run on its view and final word cache has, on a collision-free table, at
most the event probability of the continuation of the direct verifier's word view. -/
private theorem prEvent_spongeRun_le_wordViewRun (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (world : StatefulOracle.{0, 0, 0, 0} unifSpec ambient) (a : world.State)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc))
      ProbComp)
    (hsampler : ∀ key, ∀ v ∈ support (sampler key),
      (StaticCodec.toCodec schedule sc).decode key.2.2 v.2 = v.1)
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol)
    (w : WordState StmtIn U δ (StaticCodec.toCodec schedule sc))
    (hw : WordInvariant (StaticCodec.toCodec schedule sc) w)
    (hm : CacheMatches (StaticCodec.toCodec schedule sc) w) {γ : Type}
    (G : TranscriptAt plainRoles schedule.toProtocol proof.2 →
      (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache → ProbComp γ)
    (event : γ → Prop) :
    prEvent ((simulateQ (simulatorWith (StaticCodec.toCodec schedule sc)
      (challengeWordSource (StaticCodec.toCodec schedule sc) sampler.withCaching))
        (Prod.fst <$> simulateQ forwardSpongeToFull (completeFromStart schedule.toProtocol
          (StaticCodec.toCodec schedule sc) stmt proof.1 proof.2))).run w >>= fun r =>
        (fun y => event y ∧ r.2.1.table.CollisionFree) <$> G r.1 r.2.2) ≤
      prEvent ((simulateQ sampler.withCaching
        (wordViewProgram (StaticCodec.toCodec schedule sc) stmt proof)).run w.2 >>= fun r =>
          event <$> G r.1 r.2) := by
  obtain ⟨keys, hkeysDef⟩ : ∃ keys : List (StmtIn × Vector U δ ×
      ChallengeNode plainRoles schedule.toProtocol), keys = w.1.programmed.map (·.1.wordKey) ++
        (schedule.pathNodes proof.2).map fun node => (stmt, proof.1, node) := ⟨_, rfl⟩
  obtain ⟨client, hclientDef⟩ : ∃ client : OracleComp
      (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc))
      (TranscriptAt plainRoles schedule.toProtocol proof.2 ×
        (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache),
      client = (do
        let v ← wordViewProgram (StaticCodec.toCodec schedule sc) stmt proof
        let c ← readWords (StaticCodec.toCodec schedule sc) keys
        pure (v, c)) := ⟨_, rfl⟩
  have hrun : ∀ c, (simulateQ sampler.withCaching client).run c =
      ((simulateQ sampler.withCaching
        (wordViewProgram (StaticCodec.toCodec schedule sc) stmt proof)).run c >>= fun r =>
        (simulateQ sampler.withCaching
          (readWords (StaticCodec.toCodec schedule sc) keys)).run r.2 >>= fun t =>
          pure ((r.1, t.1), t.2)) := by
    intro c
    simp only [hclientDef, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]
  -- the keys read after the word view are cached, and reading them returns the whole cache
  have hread : ∀ c r, r ∈ support ((simulateQ sampler.withCaching
      (wordViewProgram (StaticCodec.toCodec schedule sc) stmt proof)).run c) →
      (∀ k, (c k).isSome → k ∈ keys) → (∀ k ∈ keys, (r.2 k).isSome) →
      (simulateQ sampler.withCaching
        (readWords (StaticCodec.toCodec schedule sc) keys)).run r.2 = pure (r.2, r.2) := by
    intro c r hr hc hkeys
    rw [run_readWords_of_cached _ sampler keys r.2 hkeys]
    congr 2
    refine QueryCache.ext fun k => ?_
    simp only [QueryCache.ofFn_apply]
    split_ifs with hk
    · rfl
    · cases hrk : r.2 k with
      | none => rfl
      | some _ =>
        rcases (wordViewRun_cache_keys sc sampler stmt proof c hr k).mp (by simp [hrk]) with
          h | h
        · exact absurd (hc k h) hk
        · exact absurd (hkeysDef ▸ List.mem_append_right _ h) hk
  -- insert the word view and the reads after the sponge run
  refine le_trans (b := prEvent ((simulateQ (simulatorWith (StaticCodec.toCodec schedule sc)
      (challengeWordSource (StaticCodec.toCodec schedule sc) sampler.withCaching))
        (Prod.fst <$> simulateQ forwardSpongeToFull (completeFromStart schedule.toProtocol
          (StaticCodec.toCodec schedule sc) stmt proof.1 proof.2))).run w >>= fun r =>
        (simulateQ sampler.withCaching client).run r.2.2 >>= fun t =>
          event <$> G t.1.1 t.1.2)) ?_ (le_of_eq ?_)
  · refine prEvent_bind_mono_of_support _ _ _ fun r hr => ?_
    by_cases hcf : r.2.1.table.CollisionFree
    · have hkeys := spongeRun_cache_keys sc haligned hpos sampler hsampler stmt proof w hw hm hr
        hcf
      rw [← hkeysDef] at hkeys
      have hclient : ∀ t ∈ support ((simulateQ sampler.withCaching client).run r.2.2),
          t.1 = (r.1, r.2.2) := by
        intro t ht
        rw [hrun] at ht
        obtain ⟨u, hu, ht⟩ := (mem_support_bind_iff _ _ _).mp ht
        have hle : r.2.2 ≤ u.2 := cacheGrows_simulateQ (get := id) sampler.withCaching
          (fun key => cacheGrows_withCaching key) _ r.2.2 u hu
        have hu2 : u.2 = r.2.2 := by
          refine QueryCache.ext fun k => ?_
          cases h : r.2.2 k with
          | some v => exact hle h
          | none =>
            cases huk : u.2 k with
            | none => rfl
            | some _ =>
              rcases (wordViewRun_cache_keys sc sampler stmt proof _ hu k).mp (by simp [huk])
                with h' | h'
              · rw [h] at h'; cases h'
              · have := (hkeys k).mpr (by rw [hkeysDef]; exact List.mem_append_right _ h')
                rw [h] at this; cases this
        have hu1 : u.1 = r.1 := by
          refine (spongeView_eq_wordView schedule sc haligned world sampler hsampler (a, w) stmt
            proof hw ((r.1, u.1), (a, (r.2.1, u.2))) ?_ hcf).symm
          simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
            mem_support_bind_iff, support_pure, Set.mem_singleton_iff]
          refine ⟨(r.1, (a, r.2)), ?_, (u.1, (a, (r.2.1, u.2))), ?_, rfl⟩
          · rw [spongeView, run_liftSponge, _root_.support_map]
            exact ⟨r, hr, rfl⟩
          · rw [wordView, run_liftWord, _root_.support_map]
            exact ⟨u, hu, rfl⟩
        rw [hread r.2.2 u hu (fun k hk => (hkeys k).mp hk)
          (fun k hk => hu2 ▸ (hkeys k).mpr hk)] at ht
        simp only [LawfulMonad.pure_bind, support_pure, Set.mem_singleton_iff] at ht
        rw [ht, hu1, hu2]
      rw [prEvent_bind_congr_of_support _ _ (fun _ => event <$> G r.1 r.2.2)
        fun t ht => by rw [hclient t ht], OracleComp.prEvent_bind_const]
      exact le_of_eq (by simp only [hcf, and_true])
    · rw [(prEvent_eq_zero_iff _ _).2 fun x _ h => hcf h.2]
      exact zero_le
  -- remove the sponge run: the word cache is lazily sampled
  · have hsponge := spongeRun_presample _ sampler (Prod.fst <$> simulateQ forwardSpongeToFull
      (completeFromStart schedule.toProtocol (StaticCodec.toCodec schedule sc) stmt proof.1
        proof.2))
    have h := evalDistEq_prefix_withCaching (put := fun (w : WordState StmtIn U δ
        (StaticCodec.toCodec schedule sc)) c =>
        (w.1, c)) _ hsponge.1 hsponge.2 (fun _ _ => rfl) client
      (fun t => event <$> G t.1 t.2) w
    refine Eq.trans ?_ ((h.prEvent_eq id).trans ?_)
    · rw [LawfulFunctor.id_map]
    rw [LawfulFunctor.id_map, hrun, bind_assoc]
    refine prEvent_bind_congr_of_support _ _ _ fun r hr => ?_
    rw [hread w.2 r hr (fun k hk => ?_) (fun k hk => ?_)]
    · simp only [LawfulMonad.pure_bind]
    · obtain ⟨e, he, rfl⟩ := (hm k).mp hk
      exact hkeysDef ▸ List.mem_append_left _ (List.mem_map_of_mem he)
    · rw [hkeysDef] at hk
      rcases List.mem_append.mp hk with hk | hk
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
        exact (wordViewRun_cache_keys sc sampler stmt proof _ hr _).mpr
          (Or.inl ((hm _).mpr ⟨e, he, rfl⟩))
      · exact (wordViewRun_cache_keys sc sampler stmt proof _ hr _).mpr (Or.inr hk)

end Keys

/-! ## The direct verifier in the extraction game -/

section Main

variable {schedule : StaticProtocol} [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

/-- **Direct-verifier hop for extraction.** In the word game with an extraction tail, for an aligned
static codec with nonempty challenges and a sampler whose words decode to its challenges, the event
of the DSFS verifier on a collision-free final table is bounded by the event of the direct verifier.
-/
theorem prEvent_wordGameThen_le_direct {StmtOut : Type}
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) →
      Type}
    {WitIn DecodedWit : Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ schedule.toProtocol))) StmtIn WitIn
        (saltedFamily WitOut))
    (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc))
      ProbComp)
    (hsampler : ∀ key, ∀ v ∈ support (sampler key),
      (StaticCodec.toCodec schedule sc).decode key.2.2 v.2 = v.1)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut)
    (event : (StmtIn ×
        DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn) →
      Prop) :
    Pr{let z ← (wordGameThen (StaticCodec.toCodec schedule sc) world sampler
        (spongeLoggedPrefix V (StaticCodec.toCodec schedule sc) adv)
        (dsfsExtractionTail (StaticCodec.toCodec schedule sc) D E))}[
          event z.1 ∧ z.2.1.table.CollisionFree] ≤
      Pr{let z ← (wordGameThen (StaticCodec.toCodec schedule sc) world sampler
        (directLoggedPrefix V (StaticCodec.toCodec schedule sc) adv)
        (dsfsExtractionTail (StaticCodec.toCodec schedule sc) D E))}[event z.1] := by
  rw [spongeLoggedPrefix_eq]
  unfold wordGameThen directLoggedPrefix
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, _root_.map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun a _ => ?_
  refine prEvent_bind_mono_of_support _ _ _ fun y hy => ?_
  have hlift : simulateQ (wordGameImpl (StaticCodec.toCodec schedule sc) world.impl sampler)
      (liftPublic adv.nargProgram.withQueryLog) =
      simulateQ (gameImpl world.impl (simulatorWith (StaticCodec.toCodec schedule sc)
        (challengeWordSource (StaticCodec.toCodec schedule sc) sampler.withCaching)))
        adv.nargProgram.withQueryLog := by
    unfold liftPublic
    refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) _
    rcases t with n | q | q <;> simp <;> rfl
  rw [hlift] at hy
  obtain ⟨hinv, hm⟩ := simulateQ_run_preservesInv _
    (fun s => WordInvariant (StaticCodec.toCodec schedule sc) s.2 ∧
      CacheMatches (StaticCodec.toCodec schedule sc) s.2)
    (gameImpl_preservesInv world.impl (impl₁ := simulatorWith (StaticCodec.toCodec schedule sc)
      (challengeWordSource (StaticCodec.toCodec schedule sc) sampler.withCaching))
      (bad := fun w => WordInvariant (StaticCodec.toCodec schedule sc) w ∧
        CacheMatches (StaticCodec.toCodec schedule sc) w) (fun q w hw z hz =>
      ⟨wordInvariant_simulatorStep schedule sc haligned hsampler q w hw.1 z hz,
        cacheMatches_simulatorStep _ sampler q w hw.2 z hz⟩)) _ _
    ⟨wordInvariant_init _, cacheMatches_init _⟩ y hy
  simp only [spongeView, wordView, run_liftSponge, run_liftWord, run_liftAmbientHybrid,
    bind_map_left, simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
  have key := prEvent_spongeRun_le_wordViewRun sc haligned hpos world y.2.1 sampler hsampler
    y.1.1.1 y.1.1.2.fst y.2.2 hinv hm (fun v c =>
      (simulateQ world.impl (V.verify y.1.1.1 v.1).run.withQueryLog).run y.2.1 >>=
        fun d => (simulateQ (unifSpec.passthrough + world.impl)
          (dsfsExtractionTail (StaticCodec.toCodec schedule sc) D E ((y.1.1, y.1.2), d.1) c)).run'
            d.2) event
  refine le_of_eq_of_le ?_ (key.trans_eq ?_) <;>
    simp only [prEvent_norm]

end Main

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
