/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunExtractionBridge
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeExtractionDirect

/-!
# Helpers for the generic knowledge soundness reduction

Small self-contained lemmas used by `RunExtraction.prEvent_packTracked_le_lazyWordGame`:

* `prEvent_trackedVerifier_le_wordView_drop`: forward verifier erasure without pinning a fixed
  cache key list.
* `cachedWordSource_run_log_entries_agree`: consistency and domain coverage between the word
  query log and the final word cache of `cachedWordSourceImpl`.
* `translatedKeyedCache_eq_keyedCacheOf_of_logs`: equality between the keyed cache rebuilt from
  a consistent target prover log plus `FiatShamir.verifierLog` and `keyedCacheOf vCache`
  (including zero-length challenges).
* `slicePackCacheAll_completeWith_agree`: positive entries of `unpackView` match
  `slicePackCacheAll`.
* `cleanExtractionTail`: output decoding and straight-line extraction run against the clean
  cache rebuilt from `pOcLog` and `FiatShamir.verifierLog`.
-/

@[expose] public section

namespace Interactive.DuplexSponge.RunExtraction

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage D2SQuery TraceTransform LazyRun
open RunTraceReplay

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

local notation "Word" c => challengeWordSpec StmtIn U δ c
local notation "Forward" => duplexSpongeForwardOracle StmtIn U
local notation "Full" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)
local notation "Words" c => unifSpec + (ambient + challengeWordSpec StmtIn U δ c)
local notation "TargetLog" => QueryLog (ambient + targetSpec StmtIn U δ protocol)

section Helpers

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]

omit [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- Forward verifier erasure without restricting the returned cache to a fixed key list. -/
theorem prEvent_trackedVerifier_le_wordView_drop
    (codec : Codec protocol U)
    (world : StatefulOracle.{0, 0, 0, 0} unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp)
    (stmt : StmtIn) (proof : Proof U δ protocol)
    (a : world.State) (start : TrackedWordState StmtIn U δ codec)
    {β : Type} (program : OracleComp Forward β)
    (L : β × TrackedWordState StmtIn U δ codec → ProbComp Prop)
    (G : TranscriptAt plainRoles protocol proof.2 → ProbComp Prop)
    (hlocal :
      ∀ r ∈ support ((simulateQ (trackedTotalImpl codec (rawCachedWordSource codec sampler))
        (simulateQ forwardSpongeToFull program)).run start),
        prEvent (L r) ≤ prEvent
          ((simulateQ sampler.withCaching (wordViewProgram codec stmt proof)).run r.2.cache >>=
            fun y => G y.1)) :
    prEvent (((simulateQ (trackedTotalImpl codec (rawCachedWordSource codec sampler))
        (simulateQ forwardSpongeToFull program)).run start) >>= L) ≤
    prEvent ((simulateQ sampler.withCaching (wordViewProgram codec stmt proof)).run start.cache >>=
      fun y => G y.1) := by
  let client := wordViewProgram codec stmt proof
  let K (v : TranscriptAt plainRoles protocol proof.2) (_ : world.State) := G v
  refine (prEvent_bind_mono_of_support _ _ _ hlocal).trans (le_of_eq ?_)
  have h := simulateQ_trackedTotal_project codec (rawCachedWordSource codec sampler) world.impl
    (liftComp (simulateQ forwardSpongeToFull program) Full) (a, start)
  simp only [run_liftComp_sponge, Functor.map_map, Prod.map, id_eq] at h
  have h' := h.bind_left (fun r => (simulateQ sampler.withCaching client).run r.2.2.2 >>=
    fun y => K y.1 a)
  simp only [bind_map_left] at h'
  have he := cachedTotalRun_erase codec sampler (rawCachedWordSource codec sampler)
    (fun _ => rfl) (fun _ => rfl) world.impl (simulateQ forwardSpongeToFull program)
    client K (a, (⟨start.wrapper, start.aborted⟩, start.cache))
  rw [run_liftComp_sponge] at he
  simp only [bind_map_left] at he
  simpa only [bind_assoc, K, client, LawfulFunctor.id_map] using
    (h'.symm.trans he).prEvent_eq id

omit [SpongeSize U] [SpongeUnit U]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- Every word query logged by `cachedWordSourceImpl` agrees with the final word cache, and
every defined key in the final cache appeared in the log (or initially). -/
theorem cachedWordSource_run_log_entries_agree (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) {α : Type}
    (p : OracleComp (Words codec) α)
    (s : world.State × (Word codec).QueryCache) :
    ∀ z ∈ support ((simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
      p.withQueryLog).run s),
      s.2 ≤ z.2.2 ∧
      (∀ key ans, (⟨.inr key, ans⟩ : Sigma (ambient + targetSpec StmtIn U δ protocol)) ∈
          decodedWordLog codec z.1.2 → (z.2.2 key).map Prod.fst = some ans) ∧
      (∀ key, (z.2.2 key).isSome ↔ (s.2 key).isSome ∨
          ∃ ans, (⟨.inr key, ans⟩ : Sigma (ambient + targetSpec StmtIn U δ protocol)) ∈
            decodedWordLog codec z.1.2) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    intro z hz
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨le_rfl, ?_, fun _ => by simp [decodedWordLog, QueryLog.publicQueries, QueryLog.snd]⟩
    intro _ _ h
    simp [decodedWordLog, QueryLog.publicQueries, QueryLog.snd] at h
  | query_bind t next ih =>
    rw [withQueryLog_bind, withQueryLog_query]
    simp only [simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
      mem_support_bind_iff]
    intro z ⟨w, hw, hy⟩
    rw [_root_.support_map, Set.mem_image] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    have hmem_dec : ∀ (l₁ l₂ : QueryLog (Words codec)),
        decodedWordLog codec (l₁ ++ l₂) = decodedWordLog codec l₁ ++ decodedWordLog codec l₂ :=
      fun l₁ l₂ => by simp [decodedWordLog, QueryLog.publicQueries, QueryLog.snd]
    rcases t with n | q | key
    · have hq : (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
          (liftM (OracleSpec.query (spec := Words codec) (.inl n)))).run s =
          (fun v => (v, s)) <$> query (spec := unifSpec) n := by
        simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
          cachedWordSourceImpl, StateT.run_lift, LawfulFunctor.id_map,
          LawfulMonad.bind_pure_comp]
        rfl
      rw [hq, _root_.support_map] at hw
      obtain ⟨_, ⟨v, _, rfl⟩, hw⟩ := hw
      rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hw; subst hw
      have hih := ih v s y' hy'
      refine ⟨hih.1, fun k a hm => hih.2.1 k a ?_, fun k => ?_⟩
      · dsimp only [Prod.map, id_eq] at hm
        have hm' := (List.mem_append.mp (by rwa [hmem_dec] at hm)).resolve_left (by
          simp [decodedWordLog, QueryLog.publicQueries, QueryLog.snd])
        exact hm'
      · rw [hih.2.2 k]
        dsimp only [Prod.map, id_eq]
        rw [hmem_dec]
        simp [decodedWordLog, QueryLog.publicQueries, QueryLog.snd]
    · have hq : (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
          (liftM (OracleSpec.query (spec := Words codec) (.inr (.inl q))))).run s =
          (fun u => (u.1, (u.2, s.2))) <$> (world.impl q).run s.1 := by
        simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
          cachedWordSourceImpl, LawfulFunctor.id_map, StateT.run_mk]
        rfl
      rw [hq, _root_.support_map] at hw
      obtain ⟨_, ⟨u, _, rfl⟩, hw⟩ := hw
      rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hw; subst hw
      have hih := ih u.1 (u.2, s.2) y' hy'
      refine ⟨hih.1, fun k a hm => hih.2.1 k a ?_, fun k => ?_⟩
      · dsimp only [Prod.map, id_eq] at hm
        have hm' := (List.mem_append.mp (by rwa [hmem_dec] at hm)).resolve_left (by
          simp [decodedWordLog, QueryLog.publicQueries, QueryLog.snd])
        exact hm'
      · rw [hih.2.2 k]
        dsimp only [Prod.map, id_eq]
        rw [hmem_dec]
        simp [decodedWordLog, QueryLog.publicQueries, QueryLog.snd]
    · have hq : (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
          (liftM (OracleSpec.query (spec := Words codec) (.inr (.inr key))))).run s =
          (fun u => (u.1, (s.1, u.2))) <$> ((wordSampler codec).withCaching key).run s.2 := by
        simp only [simulateQ_query, OracleQuery.cont_query, OracleQuery.input_query,
          cachedWordSourceImpl, LawfulFunctor.id_map, StateT.run_mk]
        rfl
      rw [hq, _root_.support_map] at hw
      obtain ⟨_, ⟨u, hu, rfl⟩, hw⟩ := hw
      rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hw; subst hw
      have hle_step : s.2 ≤ u.2 := cacheGrows_withCaching key s.2 u hu
      have huval : u.2 key = some u.1 := by
        have heq := QueryImpl.withCaching_run_eq_cacheQuery (wordSampler codec) hu
        cases hc : s.2 key with
        | none => rw [heq]; exact QueryCache.cacheQuery_self _ _ _
        | some v =>
          rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hu
          rw [congrArg Prod.snd hu, congrArg Prod.fst hu, hc]
      have hih := ih u.1 (s.1, u.2) y' hy'
      refine ⟨hle_step.trans hih.1, fun k a hm => ?_, fun k => ?_⟩
      · dsimp only [Prod.map, id_eq] at hm
        rw [hmem_dec] at hm
        rcases List.mem_append.mp hm with hhd | htl
        · simp only [decodedWordLog, QueryLog.publicQueries, QueryLog.snd, List.filterMap_cons,
            List.filterMap_nil, List.map_singleton, List.mem_singleton] at hhd
          obtain ⟨h1, h2⟩ := Sigma.mk.inj hhd
          cases Sum.inr.inj h1
          have ha : a = u.1.1 := eq_of_heq h2
          subst ha
          rw [hih.1 huval]; rfl
        · exact hih.2.1 k a htl
      · dsimp only [Prod.map, id_eq]
        rw [hih.2.2 k, hmem_dec]
        constructor
        · rintro (h | ⟨a, ha⟩)
          · by_cases hk : k = key
            · subst hk
              exact Or.inr ⟨u.1.1, List.mem_append_left _ (by
                simp [decodedWordLog, QueryLog.publicQueries, QueryLog.snd])⟩
            · have heq := QueryImpl.withCaching_run_eq_cacheQuery (wordSampler codec) hu
              rw [heq, QueryCache.cacheQuery_of_ne _ _ hk] at h
              exact Or.inl h
          · exact Or.inr ⟨a, List.mem_append_right _ ha⟩
        · rintro (h | ⟨a, ha⟩)
          · refine Or.inl ?_
            cases hv : s.2 k with
            | none => simp [hv] at h
            | some v => rw [hle_step hv]; rfl
          · rcases List.mem_append.mp ha with hhd | htl
            · simp only [decodedWordLog, QueryLog.publicQueries, QueryLog.snd, List.filterMap_cons,
                List.filterMap_nil, List.map_singleton, List.mem_singleton] at hhd
              obtain ⟨rfl, _⟩ := hhd
              exact Or.inl (by rw [huval]; rfl)
            · exact Or.inr ⟨a, htl⟩

omit [SpongeSize U] [SpongeUnit U] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- Rebuilding the keyed cache from a consistent target prover log and the canonical salted
verifier log recovers `keyedCacheOf vCache` identically (including `V(0)` nodes). -/
theorem translatedKeyedCache_eq_keyedCacheOf_of_logs
    (codec : Codec protocol U)
    {stmt : StmtIn} {salt : Vector U δ} {path : Path protocol}
    (oc vCache : (Word codec).QueryCache)
    (pLog : TargetLog)
    (hp_agree : ∀ key ans, (⟨.inr key, ans⟩ : Sigma (ambient + targetSpec StmtIn U δ protocol)) ∈
        pLog → (oc key).map Prod.fst = some ans)
    (hp_cov : ∀ key, (oc key).isSome →
        ∃ ans, (⟨.inr key, ans⟩ : Sigma (ambient + targetSpec StmtIn U δ protocol)) ∈ pLog)
    (hle : oc ≤ vCache)
    {view : TranscriptAt plainRoles protocol path}
    (hview : completeWith protocol path (fun q => (vCache (stmt, salt, q)).map Prod.fst) =
        some view)
    (hv_dom : ∀ k, (vCache k).isSome ↔ (oc k).isSome ∨
        k ∈ (pathNodes protocol path).map (fun q => (stmt, salt, q)))
    (dlog : ambient.QueryLog) :
    translatedKeyedCache (saltedLog pLog ++
        (FiatShamir.verifierLog stmt
          (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
            salt view) dlog :
          QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)))) =
      keyedCacheOf vCache := by
  let KS := keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)
  let record (c : KS.QueryCache) (e : Sigma (ambient + KS)) : KS.QueryCache :=
    match e with
    | ⟨.inl _, _⟩ => c
    | ⟨.inr q, a⟩ => c.cacheQuery q a
  have hfold : ∀ (entries : QueryLog (ambient + KS)) (acc : KS.QueryCache),
      (∀ q a, (⟨.inr q, a⟩ : Sigma (ambient + KS)) ∈ entries → keyedCacheOf vCache q = some a) →
      (∀ q, (acc q).isSome → ∃ a, keyedCacheOf vCache q = some a ∧ acc q = some a) →
      (∀ q, ((entries.foldl record acc) q).isSome ↔
          (acc q).isSome ∨ ∃ a, (⟨.inr q, a⟩ : Sigma (ambient + KS)) ∈ entries) ∧
      (∀ q a, (entries.foldl record acc) q = some a → keyedCacheOf vCache q = some a) := by
    intro entries
    induction entries with
    | nil =>
      intro acc _ hacc
      refine ⟨fun q => by rw [List.foldl_nil]; simp, fun q a h => ?_⟩
      rw [List.foldl_nil] at h
      obtain ⟨a', h1, h2⟩ := hacc q (by simp [h])
      rw [h] at h2; cases h2; exact h1
    | cons e tl ih =>
      intro acc hcons hacc
      rcases e with ⟨q | q, a⟩
      · obtain ⟨hdom, hval⟩ := ih acc
          (fun q' a' hm => hcons q' a' (List.mem_cons_of_mem _ hm)) hacc
        refine ⟨fun q' => ?_, hval⟩
        rw [List.foldl_cons, hdom]; simp
      · have hqval : keyedCacheOf vCache q = some a := hcons q a List.mem_cons_self
        have hacc' : ∀ q', ((acc.cacheQuery q a) q').isSome →
            ∃ a', keyedCacheOf vCache q' = some a' ∧ (acc.cacheQuery q a) q' = some a' := by
          intro q' h'
          by_cases heq : q' = q
          · subst heq; exact ⟨a, hqval, QueryCache.cacheQuery_self _ _ _⟩
          · rw [QueryCache.cacheQuery_of_ne _ _ heq] at h' ⊢
            exact hacc q' h'
        obtain ⟨hdom, hval⟩ := ih (acc.cacheQuery q a)
          (fun q' a' hm => hcons q' a' (List.mem_cons_of_mem _ hm)) hacc'
        refine ⟨fun q' => ?_, hval⟩
        rw [List.foldl_cons, hdom, QueryCache.isSome_cacheQuery_apply_iff]
        constructor
        · rintro ((rfl | ha) | ⟨a', hm⟩)
          · exact Or.inr ⟨a, List.mem_cons_self⟩
          · exact Or.inl ha
          · exact Or.inr ⟨a', List.mem_cons_of_mem _ hm⟩
        · rintro (ha | ⟨a', hm⟩)
          · exact Or.inl (Or.inr ha)
          · rcases List.mem_cons.mp hm with h1 | h2
            · cases h1; exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨a', h2⟩
  let allLog : QueryLog (ambient + KS) := saltedLog pLog ++
    (FiatShamir.verifierLog stmt
      (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol) salt view)
      dlog : QueryLog (ambient + KS))
  have hchal := (completeWith_eq_some_iff protocol path _ view).mp hview
  have hcons : ∀ q a, (⟨.inr q, a⟩ : Sigma (ambient + KS)) ∈ allLog →
      keyedCacheOf vCache q = some a := by
    intro q a hm
    rcases List.mem_append.mp hm with hp | hv
    · simp only [saltedLog, List.mem_map] at hp
      obtain ⟨⟨k | ⟨s, sl, nd⟩, ans⟩, hmem, heq⟩ := hp
      · cases heq
      · cases heq
        have hag := hp_agree (s, sl, nd) ans hmem
        cases hw : oc.toFn (s, sl, nd) with
        | none => rw [hw] at hag; cases hag
        | some w =>
          rcases w with ⟨w1, w2⟩
          rw [hw] at hag
          change some w1 = some ans at hag
          cases hag
          change (vCache.toFn (s, sl, nd)).map Prod.fst = some ans
          rw [hle hw]; rfl
    · simp only [FiatShamir.verifierLog, QueryLog.inr, QueryLog.inl,
        List.mem_append, List.mem_map] at hv
      rcases hv with h1 | h2
      · obtain ⟨_, ⟨e, hmem, rfl⟩, heq⟩ := h1
        have hmem' : e ∈ view.1.challengeEntries.map
            (ChallengeNode.liftEntry (a := .message (Vector U δ)) (roles := plainRoles)
              (next := fun _ => protocol) salt) := by
          change e ∈ (TranscriptAt.prepend (a := .message (Vector U δ))
            (rest := fun _ => protocol) salt view).1.challengeEntries at hmem
          rwa [challengeEntries_prepend_msg] at hmem
        obtain ⟨⟨nd, c⟩, hmV, rfl⟩ := List.mem_map.mp hmem'
        cases heq
        exact hchal ⟨nd, c⟩ hmV
      · obtain ⟨_, _, heq⟩ := h2; cases heq
  obtain ⟨hdom, hval⟩ := hfold allLog ∅ hcons (fun _ h => by simp at h)
  have htr_eq : translatedKeyedCache allLog = allLog.foldl record ∅ := by
    unfold translatedKeyedCache; congr 1
    funext c e; rcases e with ⟨_ | _, _⟩ <;> rfl
  change translatedKeyedCache allLog = keyedCacheOf vCache
  rw [htr_eq]
  refine QueryCache.ext fun q => Option.ext fun a => ?_
  constructor
  · exact hval q a
  · intro hv
    have hisSome : ((allLog.foldl record ∅).toFn q).isSome := by
      rw [hdom]
      right
      rcases q with ⟨s, nd0, h⟩
      cases nd0 with
      | inl u => cases u; simp [keyedCacheOf] at hv
      | inr sn =>
        rcases sn with ⟨sl, nd⟩
        have hvc : (vCache.toFn (s, sl, ⟨nd, h⟩)).isSome := by
          change (vCache.toFn (s, sl, ⟨nd, h⟩)).map Prod.fst = some a at hv
          cases hh : vCache.toFn (s, sl, ⟨nd, h⟩) with
          | none => rw [hh] at hv; cases hv
          | some _ => rfl
        rcases (hv_dom (s, sl, ⟨nd, h⟩)).mp hvc with hoc | hpath
        · obtain ⟨ans, hans⟩ := hp_cov (s, sl, ⟨nd, h⟩) hoc
          exact ⟨ans, List.mem_append_left _ (List.mem_map.mpr ⟨_, hans, rfl⟩)⟩
        · obtain ⟨q', hq', heq⟩ := List.mem_map.mp hpath
          obtain ⟨hs, hslhnd⟩ := Prod.mk.inj heq
          obtain ⟨hsl, hnd⟩ := Prod.mk.inj hslhnd
          subst hs; subst hsl
          have hkeys := challengeEntries_keys protocol view.1
          rw [view.2] at hkeys
          have hqm : q' ∈ view.1.challengeEntries.map Sigma.fst := by rw [hkeys]; exact hq'
          obtain ⟨⟨q'', c⟩, hm, hqeq⟩ := List.mem_map.mp hqm
          have hqeq' : q'' = ⟨nd, h⟩ := hqeq.trans hnd
          subst hqeq'
          exact ⟨c, List.mem_append_right _ (by
            simp only [FiatShamir.verifierLog, QueryLog.inr, QueryLog.inl,
              List.mem_append, List.mem_map]
            refine Or.inl ⟨_, ⟨ChallengeNode.liftEntry (a := .message (Vector U δ))
              (roles := plainRoles) (next := fun _ => protocol) salt ⟨⟨nd, h⟩, c⟩, ?_, rfl⟩,
              rfl⟩
            change _ ∈ (TranscriptAt.prepend (a := .message (Vector U δ))
              (rest := fun _ => protocol) salt view).1.challengeEntries
            rw [challengeEntries_prepend_msg]
            exact List.mem_map_of_mem hm)⟩
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.mp hisSome
    have := hval q a' ha'
    rw [hv, Option.some.injEq] at this
    subst this
    exact ha'

omit [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- Every positive challenge entry of `unpackView` agrees with `slicePackCacheAll` on any
cache-decoding packed cache that completes the packed path. -/
theorem slicePackCacheAll_completeWith_agree (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    {stmt : StmtIn} {salt : Vector U δ} {path : Path protocol}
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (hdec : CacheDecodes (packCodec protocol codec) pc)
    (pv : TranscriptAt plainRoles (packSpec protocol codec) (packPathEquiv protocol codec path))
    (hview : completeWith (packSpec protocol codec) (packPathEquiv protocol codec path)
      (fun q => (pc (stmt, salt, q)).map Prod.fst) = some pv)
    (entry : (q : ChallengeNode plainRoles protocol) × challengeSpec plainRoles protocol q)
    (hm : entry ∈ (unpackView protocol codec path pv).1.challengeEntries)
    (hpos : 0 < codec.challengeSize entry.1) :
    (slicePackCacheAll codec pc (stmt, salt, entry.1)).map Prod.fst = some entry.2 := by
  have hnodup : ∀ (sp : ProtocolSpec) (pth : Path sp), (pathNodes sp pth).Nodup := by
    intro sp
    induction sp using FreeM.rec with
    | pure _ => intro _; exact List.nodup_nil
    | liftBind a rest ih =>
      intro ⟨b, pth⟩
      cases a with
      | message X =>
        exact (ih b pth).map fun q₁ q₂ h => by
          apply Subtype.ext
          injection congrArg Subtype.val h with h'
          obtain ⟨_, hq⟩ := Sigma.mk.inj_iff.mp h'
          exact eq_of_heq hq
      | challenge C =>
        cases b
        refine List.nodup_cons.mpr ⟨?_, (ih () pth).map fun q₁ q₂ h => by
          apply Subtype.ext
          injection congrArg Subtype.val h with h'
          obtain ⟨_, hq⟩ := Sigma.mk.inj_iff.mp h'
          exact eq_of_heq hq⟩
        intro hmem
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hmem
        exact nomatch congrArg Subtype.val heq
  have hnodeMem : entry.1 ∈ (pathNodes protocol path).filter
      (fun n => decide (0 < codec.challengeSize n)) := by
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hpos⟩
    have hkeys := challengeEntries_keys protocol (unpackView protocol codec path pv).1
    rw [(unpackView protocol codec path pv).2] at hkeys
    rw [← hkeys]
    exact List.mem_map_of_mem hm
  rw [packPath_posChallengeNodes protocol codec path] at hnodeMem
  obtain ⟨q, hqPath, heMem⟩ := List.mem_flatMap.mp hnodeMem
  obtain ⟨e, he, hnode⟩ := List.mem_map.mp heMem
  have hpack_c := (completeWith_eq_some_iff _ _ _ _).mp hview
  have hqKeys := challengeEntries_keys (packSpec protocol codec) pv.1
  rw [pv.2] at hqKeys
  have hqIn : q ∈ pv.1.challengeEntries.map Sigma.fst := by rw [hqKeys]; exact hqPath
  obtain ⟨⟨q', cq⟩, hcqMem, rfl⟩ := List.mem_map.mp hqIn
  have hpcq := hpack_c ⟨q', cq⟩ hcqMem
  cases hpcSome : pc.toFn (stmt, salt, q') with
  | none => rw [hpcSome] at hpcq; cases hpcq
  | some pair =>
    rcases pair with ⟨cq', vec⟩
    rw [hpcSome] at hpcq
    change some cq' = some cq at hpcq
    have hpc_eq : cq' = cq := Option.some.inj hpcq
    rw [hpc_eq] at hpcSome
    have hcqEq : cq = (packCodec protocol codec).decode q' vec := (hdec _ _ hpcSome).symm
    have hcqCast : cq = cast (packCodec_challenge_type protocol codec q').symm vec :=
      eq_of_heq ((heq_of_eq hcqEq).trans
        ((LazyRun.packData_decodeIsId protocol codec q' vec).trans (cast_heq _ _).symm))
    subst hcqCast
    obtain ⟨hle, hsliceMem⟩ := unpackView_entry_mem protocol codec path pv q' vec hcqMem e he
    have hndEntries :
        ((unpackView protocol codec path pv).1.challengeEntries.map Sigma.fst).Nodup :=
      by rw [challengeEntries_keys, (unpackView protocol codec path pv).2]; exact hnodup _ _
    have huniq : ∀ (es : List ((n : ChallengeNode plainRoles protocol) ×
          challengeSpec plainRoles protocol n)) (e₁ e₂),
        (es.map Sigma.fst).Nodup → e₁ ∈ es → e₂ ∈ es → e₁.1 = e₂.1 → e₁ = e₂ := by
      intro es
      induction es with
      | nil => intro _ _ _ h; cases h
      | cons x xs ih =>
        intro e₁ e₂ hnd h₁ h₂ heq
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.mp h₁ with rfl | h₁' <;>
          rcases List.mem_cons.mp h₂ with rfl | h₂'
        · rfl
        · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem h₂'))
        · exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem h₁'))
        · exact ih e₁ e₂ hnd.2 h₁' h₂' heq
    have heEq := huniq _ _ entry hndEntries hsliceMem hm hnode
    have hrel : slicePackCacheAll codec pc (stmt, salt, e.node) =
        some (codec.decode e.node
          ((vec.extract e.off (e.off + codec.challengeSize e.node)).cast (by
            simp [min_eq_left hle])),
          (vec.extract e.off (e.off + codec.challengeSize e.node)).cast (by
            simp [min_eq_left hle])) := by
      have hex : ∃ (q₀ : ChallengeNode plainRoles (packSpec protocol codec)) (e₀ : RunEntry codec),
          e₀ ∈ packNodeEntries protocol codec q₀ ∧ e₀.node = e.node := ⟨q', e, he, rfl⟩
      dsimp only [slicePackCacheAll]
      rw [dite_eq_left hex]
      have hqeq : hex.choose = q' :=
        packNodeEntries_disjoint hex.choose_spec.choose_spec.1 he hex.choose_spec.choose_spec.2
      have heeq : hex.choose_spec.choose = e := by
        have hm' : hex.choose_spec.choose ∈ packNodeEntries protocol codec q' := by
          simpa only [hqeq] using hex.choose_spec.choose_spec.1
        have hnd := packNodeEntries_nodup protocol codec q'
        have hgen : ∀ (es : List (RunEntry codec)) (a b : RunEntry codec),
            (es.map RunEntry.node).Nodup → a ∈ es → b ∈ es → a.node = b.node → a = b := by
          intro es; induction es with
          | nil => intro _ _ _ h; cases h
          | cons x xs ih =>
            intro a b hnd' h₁ h₂ heq'
            simp only [List.map_cons, List.nodup_cons] at hnd'
            rcases List.mem_cons.mp h₁ with rfl | h₁' <;>
              rcases List.mem_cons.mp h₂ with rfl | h₂'
            · rfl
            · exact False.elim (hnd'.1 (heq' ▸ List.mem_map_of_mem h₂'))
            · exact False.elim (hnd'.1 (heq'.symm ▸ List.mem_map_of_mem h₁'))
            · exact ih a b hnd'.2 h₁' h₂' heq'
        exact hgen _ _ _ hnd hm' he hex.choose_spec.choose_spec.2
      have haux : ∀ (q₀ : ChallengeNode plainRoles (packSpec protocol codec))
          (e₀ : RunEntry codec) (_ : q₀ = q') (_ : e₀ = e) (hn : e₀.node = e.node),
          (match pc.toFn (stmt, salt, q₀) with
            | none => none
            | some (_, w) => sliceOneEntry codec q₀ e₀ e.node hn w) =
          some (codec.decode e.node
            ((vec.extract e.off (e.off + codec.challengeSize e.node)).cast (by
              simp [min_eq_left hle])),
            (vec.extract e.off (e.off + codec.challengeSize e.node)).cast (by
              simp [min_eq_left hle])) := by
        intro q₀ e₀ hq₀ he₀ hn; subst hq₀; subst he₀
        rw [hpcSome]; simp only [sliceOneEntry, dite_eq_left hle]
      exact (by
        have h := haux hex.choose hex.choose_spec.choose hqeq heeq
          hex.choose_spec.choose_spec.2
        cases hpc0 : pc.toFn (stmt, salt, hex.choose) with
        | none => rw [hpc0] at h; exact h
        | some pr => rw [hpc0] at h; exact h)
    have hmap : slicePackCacheAll codec pc (stmt, salt, e.node) =
        some (codec.decode e.node
          ((vec.extract e.off (e.off + codec.challengeSize e.node)).cast (by
            simp [min_eq_left hle])),
          (vec.extract e.off (e.off + codec.challengeSize e.node)).cast (by
            simp [min_eq_left hle])) := hrel
    cases heEq
    rw [hmap]; rfl

omit [SpongeSize U] [SpongeUnit U]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- Running `wordViewProgram` under `wordSampler.withCaching` extends `c` by precisely
`(pathNodes protocol path).map (fun q => (stmt, salt, q))` and completes to the returned view. -/
theorem wordViewProgram_run_cache_dom (codec : Codec protocol U)
    (stmt : StmtIn) (salt : Vector U δ) (path : Path protocol)
    (c : (Word codec).QueryCache)
    {z : TranscriptAt plainRoles protocol path × (Word codec).QueryCache}
    (hz : z ∈ support ((simulateQ (wordSampler codec).withCaching
      (wordViewProgram codec stmt ⟨salt, path⟩)).run c)) :
    c ≤ z.2 ∧
    completeWith protocol path (fun q => (z.2 (stmt, salt, q)).map Prod.fst) = some z.1 ∧
    ∀ k, (z.2 k).isSome ↔ (c k).isSome ∨
      k ∈ (pathNodes protocol path).map (fun q => (stmt, salt, q)) := by
  have hgen : ∀ (sp : ProtocolSpec) (pth : Path sp)
      (f : ChallengeNode plainRoles sp → ChallengeNode plainRoles protocol)
      (hty : ∀ q : ChallengeNode plainRoles sp,
        challengeSpec plainRoles sp q = challengeSpec plainRoles protocol (f q))
      (cache : (Word codec).QueryCache)
      {w : TranscriptAt plainRoles sp pth × (Word codec).QueryCache},
      w ∈ support ((simulateQ (wordSampler codec).withCaching
        (completeWith sp pth fun q =>
          (fun r => cast (hty q).symm r.1) <$> query (spec := Word codec) (stmt, salt, f q))).run
        cache) →
      cache ≤ w.2 ∧
      completeWith sp pth (fun q => (w.2 (stmt, salt, f q)).map (fun r => cast (hty q).symm r.1)) =
        some w.1 ∧
      ∀ k, (w.2 k).isSome ↔ (cache k).isSome ∨
        k ∈ (pathNodes sp pth).map (fun q => (stmt, salt, f q)) := by
    intro sp
    induction sp using FreeM.rec with
    | pure _ =>
      intro pth f _ cache w hw
      change w ∈ support (pure (⟨(), rfl⟩, cache)) at hw
      rw [support_pure, Set.mem_singleton_iff] at hw
      rw [hw]
      exact ⟨le_rfl, rfl, fun _ => by simp [pathNodes]⟩
    | liftBind a rest ih =>
      intro ⟨b, pth⟩ f hty cache w hw
      cases a with
      | message X =>
        change w ∈ support ((simulateQ (wordSampler codec).withCaching
          (TranscriptAt.prepend (a := .message X) b <$>
            completeWith (rest b) pth (childDraw plainRoles (.message X) rest _ b))).run cache)
          at hw
        simp only [simulateQ_map, StateT.run_map, _root_.support_map, Set.mem_image] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        let f' : ChallengeNode plainRoles (rest b) → ChallengeNode plainRoles protocol :=
          fun q => f ⟨.inr ⟨b, q.1⟩, q.2⟩
        have hih := ih b pth f' (fun q => hty ⟨.inr ⟨b, q.1⟩, q.2⟩) cache hu
        refine ⟨hih.1, ?_, fun k => ?_⟩
        · change Option.map (TranscriptAt.prepend (a := .message X) b)
            (completeWith (rest b) pth
              (fun q => (u.2.toFn (stmt, salt, f' q)).map (fun r => cast _ r.1))) = _
          have h := congrArg (Option.map (TranscriptAt.prepend (a := .message X) b)) hih.2.1
          exact h.trans (by rfl)
        · rw [hih.2.2 k]
          simp only [pathNodes, List.map_map, Function.comp_def, f']; rfl
      | challenge C =>
        cases b
        change w ∈ support ((simulateQ (wordSampler codec).withCaching
          ((fun r => cast (hty ⟨.inl (), rfl⟩).symm r.1) <$>
              query (spec := Word codec) (stmt, salt, f ⟨.inl (), rfl⟩) >>= fun value =>
            TranscriptAt.prepend (a := .challenge C) value <$>
              completeWith (rest ()) pth (childDraw plainRoles (.challenge C) rest _ ()))).run
          cache) at hw
        rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hw
        obtain ⟨r, hr, hrest⟩ := hw
        rw [simulateQ_map, StateT.run_map, _root_.support_map] at hrest
        obtain ⟨y, hy, hret⟩ := hrest
        have hq : (simulateQ (wordSampler codec).withCaching
            ((fun r => cast (hty ⟨.inl (), rfl⟩).symm r.1) <$>
              query (spec := Word codec) (stmt, salt, f ⟨.inl (), rfl⟩))).run cache =
            (fun u => (cast (hty ⟨.inl (), rfl⟩).symm u.1.1, u.2)) <$>
              ((wordSampler codec).withCaching (stmt, salt, f ⟨.inl (), rfl⟩)).run cache := by
          simp [simulateQ_map, StateT.run_map, simulateQ_query]
        rw [hq, _root_.support_map] at hr
        obtain ⟨u, hu, rfl⟩ := hr
        have hle1 : cache ≤ u.2 := cacheGrows_withCaching _ cache u hu
        have huval : u.2 (stmt, salt, f ⟨.inl (), rfl⟩) = some u.1 := by
          have heq := QueryImpl.withCaching_run_eq_cacheQuery (wordSampler codec) hu
          cases hc : cache (stmt, salt, f ⟨.inl (), rfl⟩) with
          | none => rw [heq]; exact QueryCache.cacheQuery_self _ _ _
          | some val =>
            rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hu
            rw [congrArg Prod.snd hu, congrArg Prod.fst hu, hc]
        let f' : ChallengeNode plainRoles (rest ()) → ChallengeNode plainRoles protocol :=
          fun q => f ⟨.inr ⟨(), q.1⟩, q.2⟩
        have hih := ih () pth f' (fun q => hty ⟨.inr ⟨(), q.1⟩, q.2⟩) u.2 hy
        refine ⟨by rw [← hret]; exact hle1.trans hih.1, ?_, fun k => ?_⟩
        · rw [← hret]
          let prepC (value : C) : TranscriptAt plainRoles (rest ()) pth →
              TranscriptAt plainRoles (.liftBind (.challenge C) rest) ⟨(), pth⟩ :=
            fun t => ⟨⟨value, t.1⟩, congrArg (Sigma.mk ()) t.2⟩
          change ((y.2.toFn (stmt, salt, f ⟨.inl (), rfl⟩)).map
              (fun r => cast (hty ⟨.inl (), rfl⟩).symm r.1) >>= fun value =>
            Option.map (prepC value) (completeWith (rest ()) pth _)) = _
          have h := congrArg (Option.map (prepC (cast (hty ⟨.inl (), rfl⟩).symm u.1.1))) hih.2.1
          exact (by
            rw [hih.1 huval, Option.map_some]
            change Option.map (prepC (cast (hty ⟨.inl (), rfl⟩).symm u.1.1))
              (completeWith (rest ()) pth _) = _
            exact h)
        · rw [← hret]; dsimp only; rw [hih.2.2 k]
          constructor
          · rintro (h | hm)
            · by_cases heq : k = (stmt, salt, f ⟨.inl (), rfl⟩)
              · subst heq; exact Or.inr (List.mem_cons_self ..)
              · have hc := QueryImpl.withCaching_run_eq_cacheQuery (wordSampler codec) hu
                rw [hc, QueryCache.cacheQuery_of_ne _ _ heq] at h
                exact Or.inl h
            · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hm
              exact Or.inr (List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨⟨.inr ⟨(), q'.1⟩, q'.2⟩, List.mem_map_of_mem hq', rfl⟩))
          · rintro (h | hm)
            · refine Or.inl ?_
              cases hv' : cache k with
              | none => simp [hv'] at h
              | some val => rw [hle1 hv']; rfl
            · rcases List.mem_cons.mp hm with rfl | htl
              · exact Or.inl (by rw [huval]; rfl)
              · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp htl
                obtain ⟨q'', hq'', rfl⟩ := List.mem_map.mp hq'
                exact Or.inr (List.mem_map.mpr ⟨q'', hq'', rfl⟩)
  have hprog : wordViewProgram codec stmt ⟨salt, path⟩ =
      simulateQ (saltedKeyRoute codec)
        (completeWith protocol path fun q => keyByStatement stmt (saltedNode salt q)) := by
    unfold wordViewProgram saltedPath complete
    dsimp only [saltedProtocol]
    let prepSalt : TranscriptAt plainRoles protocol path →
        TranscriptAt plainRoles (.liftBind (.message (Vector U δ)) fun _ => protocol)
          ⟨salt, path⟩ :=
      TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol) salt
    change unsaltedView ⟨salt, path⟩ <$>
      simulateQ (saltedKeyRoute codec)
        (prepSalt <$> completeWith protocol path (childDraw plainRoles (.message (Vector U δ))
            (fun _ => protocol) (keyByStatement stmt) salt)) = _
    erw [simulateQ_map, Functor.map_map]
    have hid : (fun a => unsaltedView ⟨salt, path⟩ (prepSalt a)) = id := funext fun _ => rfl
    rw [hid, LawfulFunctor.id_map]; rfl
  have hsim : simulateQ (saltedKeyRoute codec)
      (completeWith protocol path fun q => keyByStatement stmt (saltedNode salt q)) =
      completeWith protocol path fun q =>
        Prod.fst <$> query (spec := Word codec) (stmt, salt, q) := by
    have haux : ∀ (sp : ProtocolSpec) (pth : Path sp)
        (d : (q : ChallengeNode plainRoles sp) →
          OracleComp (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
            (challengeSpec plainRoles sp q)),
        simulateQ (saltedKeyRoute codec) (completeWith sp pth d) =
          completeWith sp pth (fun q => simulateQ (saltedKeyRoute codec) (d q)) := by
      intro sp
      induction sp using FreeM.rec with
      | pure _ => intro _ _; rfl
      | liftBind a rest ih =>
        intro ⟨b, pth⟩ d
        cases a with
        | message X =>
          change simulateQ (saltedKeyRoute codec) (TranscriptAt.prepend (a := .message X) b <$>
            completeWith (rest b) pth _) = _
          rw [simulateQ_map, ih]; rfl
        | challenge C =>
          cases b
          let prepC (value : C) : TranscriptAt plainRoles (rest ()) pth →
              TranscriptAt plainRoles (.liftBind (.challenge C) rest) ⟨(), pth⟩ :=
            fun t => ⟨⟨value, t.1⟩, congrArg (Sigma.mk ()) t.2⟩
          change simulateQ (saltedKeyRoute codec) (d ⟨.inl (), rfl⟩ >>= fun value =>
            prepC value <$> completeWith (rest ()) pth _) = _
          rw [simulateQ_bind]
          refine bind_congr fun value => ?_
          rw [simulateQ_map, ih]; rfl
    exact haux protocol path (fun q => keyByStatement stmt (saltedNode salt q))
  rw [hprog, hsim] at hz
  exact hgen protocol path id (fun _ => rfl) c hz

omit [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))] [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- Every key populated in `oc` by `gameEagerLazyTraceImpl` starting from `∅` belongs to
`packNodeEntries protocol codec q` for some packed challenge node `q`. -/
theorem simulateQ_eagerLazyTrace_oc_in_packNodes {α σ : Type}
    (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    [∀ n, SampleableType (Vector U n)]
    (worldImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : σ) (st : LazyTotalState StmtIn U δ codec)
    (pc : (challengeWordSpec StmtIn U δ (packCodec protocol codec)).QueryCache)
    (oc : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (tbl : SpongeTable StmtIn U) (seen : List (CanonicalSpongeState U))
    (pLog : TargetLog)
    (hoc0 : ∀ k, (oc k).isSome → ∃ (q : ChallengeNode plainRoles (packSpec protocol codec))
      (e : RunEntry codec), e ∈ packNodeEntries protocol codec q ∧ e.node = k.2.2)
    {r} (hr : r ∈ support ((simulateQ (gameEagerLazyTraceImpl codec worldImpl) program).run
      (a, (st, pc, oc, tbl, seen, pLog)))) :
    ∀ k, (r.2.2.2.2.1 k).isSome → ∃ (q : ChallengeNode plainRoles (packSpec protocol codec))
      (e : RunEntry codec), e ∈ packNodeEntries protocol codec q ∧ e.node = k.2.2 := by
  have hlist : ∀ (stmt : StmtIn) (salt : Vector U δ)
      (q : ChallengeNode plainRoles (packSpec protocol codec))
      (es : List (RunEntry codec)) (c : (challengeWordSpec StmtIn U δ codec).QueryCache) {z},
      (∀ e ∈ es, e ∈ packNodeEntries protocol codec q) →
      (∀ k, (c k).isSome → ∃ q₀ e₀, e₀ ∈ packNodeEntries protocol codec q₀ ∧ e₀.node = k.2.2) →
      z ∈ support ((queryCachedEntriesList codec (wordSampler codec) stmt salt es).run c) →
      ∀ k, (z.2 k).isSome → ∃ q₀ e₀, e₀ ∈ packNodeEntries protocol codec q₀ ∧ e₀.node = k.2.2 := by
    intro stmt salt q es
    induction es with
    | nil =>
      intro c z _ hc hz
      simp only [queryCachedEntriesList, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz; exact hc
    | cons e es ih =>
      intro c z hsub hc hz
      simp only [queryCachedEntriesList, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨⟨w0, wvec⟩, u2⟩, hu, hz1⟩ := hz
      rw [StateT.run_bind, mem_support_bind_iff] at hz1
      obtain ⟨t, ht, hret⟩ := hz1
      rw [StateT.run_pure, mem_support_pure_iff] at hret
      subst hret; dsimp only at ht
      refine ih u2 (z := t) (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) ?_ ht
      intro k hk
      by_cases heq : k = (stmt, salt, e.node)
      · subst heq; exact ⟨q, e, hsub e List.mem_cons_self, rfl⟩
      · have hcu : u2 = c.cacheQuery (stmt, salt, e.node) (w0, wvec) :=
          QueryImpl.withCaching_run_eq_cacheQuery (wordSampler codec) hu
        rw [hcu] at hk
        change (Function.update c.toFn (stmt, salt, e.node) (some (w0, wvec)) k).isSome = true
          at hk
        rw [Function.update_of_ne heq] at hk
        exact hc k hk
  have hno_word : ∀ {β : Type} (p : OracleComp unifSpec β) (c : (Word codec).QueryCache) {z},
      z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (liftComp p ((Word codec) + unifSpec))).run c) →
      z.2 = c := by
    intro β p c z hz
    induction p using OracleComp.inductionOn generalizing c z with
    | pure x =>
      rw [liftComp_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
      rw [hz]
    | query_bind n next ih =>
      rw [liftComp_bind, liftComp_query, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hz
      obtain ⟨r, hr, hz'⟩ := hz
      have hrc : r.2 = c := by
        simp only [OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map] at hr
        have hq : (simulateQ (rawCachedWordSource codec (wordSampler codec))
            (liftM (OracleSpec.query (spec := (Word codec) + unifSpec) (.inr n)))).run c =
            (fun v => (v, c)) <$> query (spec := unifSpec) n := by
          rw [simulateQ_query]
          simp only [rawCachedWordSource, QueryImpl.mk_apply]
          rfl
        change r ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
            (liftM (OracleSpec.query (spec := (Word codec) + unifSpec) (.inr n)))).run c) at hr
        rw [hq, _root_.support_map] at hr
        obtain ⟨_, _, hre⟩ := hr
        rw [← hre]
      rw [← hrc]
      exact ih r.1 r.2 hz'
  have hfallback : ∀ (q : (duplexSpongeOracle StmtIn U).Domain) (c : (Word codec).QueryCache) {z},
      z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (LazyRun.fallback codec q)).run c) →
      z.2 = c := by
    intro q c z hz
    rcases q with _ | _ | _ <;> exact hno_word _ c hz
  have hsample : ∀ (n : Nat) (c : (Word codec).QueryCache) {z},
      z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (liftComp ($ᵗ (Vector U n)) ((Word codec) + unifSpec))).run c) →
      z.2 = c := fun _ c _ hz => hno_word _ c hz
  have hlift_sample : ∀ (m : Nat) (s : LazyState StmtIn U δ codec),
      ((liftM (liftComp ($ᵗ (Vector U m)) ((Word codec) + unifSpec)) :
        LazyRun.Run StmtIn U δ codec (Vector U m)).run s).run =
      (fun v => some (v, s)) <$> liftComp ($ᵗ (Vector U m)) ((Word codec) + unifSpec) :=
    fun m s => by
      change (do
        let a ← OptionT.lift (liftComp ($ᵗ (Vector U m)) ((Word codec) + unifSpec))
        pure (a, s)).run = _
      simp only [OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM,
        map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      rfl
  have hhash : ∀ (stmt : StmtIn) (st0 : LazyState StmtIn U δ codec) (c : (Word codec).QueryCache)
      {z}, z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.hash codec stmt).run st0).run)).run c) → z.2 = c := by
    intro stmt st0 c z hz
    cases hlu : TraceTableOps.inlu st0.index.h stmt with
    | some cap =>
      have heq : (((LazyRun.hash codec stmt).run st0).run) =
          pure (some (cap, { st0 with table := .hash stmt cap :: st0.table })) := by
        simp [LazyRun.hash, hlu, StateT.run_bind, StateT.run_get,
          StateT.run_set, OptionT.run_pure, LawfulMonad.pure_bind]
      rw [heq, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz; rw [hz]
    | none =>
      have heq : (((LazyRun.hash codec stmt).run st0).run) =
          (liftComp ($ᵗ (Vector U (SpongeSize.C U))) ((Word codec) + unifSpec) >>= fun cap =>
            pure (some (cap, { st0 with table := .hash stmt cap :: st0.table }))) := by
        simp only [LazyRun.hash, LazyRun.sample, hlu, StateT.run_bind, StateT.run_pure,
          OptionT.run_bind, StateT.run_get, StateT.run_set, hlift_sample, OptionT.run_pure,
          Option.elimM, bind_map_left, LawfulMonad.pure_bind]
        rfl
      rw [heq, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨r, hr, hz'⟩ := hz
      rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz'
      rw [hz']; exact hsample _ c hr
  have hord : ∀ (inp : CanonicalSpongeState U) (st0 : LazyState StmtIn U δ codec)
      (c : (Word codec).QueryCache) {z},
      z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.ordinaryForward codec inp).run st0).run)).run c) → z.2 = c := by
    intro inp st0 c z hz
    cases hlu : TraceTableOps.inlu st0.index.p inp with
    | some out =>
      have heq : (((LazyRun.ordinaryForward codec inp).run st0).run) =
          pure (some (out, { st0 with table := .forward inp out :: st0.table })) := by
        simp only [LazyRun.ordinaryForward, hlu, StateT.run_bind, StateT.run_pure,
          StateT.run_get, StateT.run_set, OptionT.run_pure, LawfulMonad.pure_bind]
      rw [heq, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz; rw [hz]
    | none =>
      have heq : (((LazyRun.ordinaryForward codec inp).run st0).run) =
          (liftComp ($ᵗ (Vector U (SpongeSize.N U))) ((Word codec) + unifSpec) >>= fun out =>
            pure (some (out, { st0 with table := .forward inp out :: st0.table }))) := by
        simp only [LazyRun.ordinaryForward, LazyRun.sample, hlu, StateT.run_bind, StateT.run_pure,
          OptionT.run_bind, StateT.run_get, StateT.run_set, hlift_sample, OptionT.run_pure,
          Option.elimM, bind_map_left, LawfulMonad.pure_bind]
        rfl
      rw [heq, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨r, hr, hz'⟩ := hz
      rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz'
      rw [hz']; exact hsample _ c hr
  have hinv : ∀ (out : CanonicalSpongeState U) (st0 : LazyState StmtIn U δ codec)
      (c : (Word codec).QueryCache) {z},
      z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.inverse codec out).run st0).run)).run c) → z.2 = c := by
    intro out st0 c z hz
    cases hlu : TraceTableOps.outlu st0.index.p out with
    | some inp =>
      have heq : (((LazyRun.inverse codec out).run st0).run) =
          pure (some (inp, { st0 with table := .inverse inp out :: st0.table })) := by
        simp only [LazyRun.inverse, hlu, StateT.run_bind, StateT.run_pure,
          StateT.run_get, StateT.run_set, OptionT.run_pure, LawfulMonad.pure_bind]
      rw [heq, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz; rw [hz]
    | none =>
      have heq : (((LazyRun.inverse codec out).run st0).run) =
          (liftComp ($ᵗ (Vector U (SpongeSize.N U))) ((Word codec) + unifSpec) >>= fun inp =>
            pure (some (inp, { st0 with table := .inverse inp out :: st0.table }))) := by
        simp only [LazyRun.inverse, LazyRun.sample, hlu, StateT.run_bind, StateT.run_pure,
          OptionT.run_bind, StateT.run_get, StateT.run_set, hlift_sample, OptionT.run_pure,
          Option.elimM, bind_map_left, LawfulMonad.pure_bind]
        rfl
      rw [heq, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨r, hr, hz'⟩ := hz
      rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz'
      rw [hz']; exact hsample _ c hr
  have hqblock : ∀ (stmt : StmtIn) (salt : Vector U δ)
      (q : ChallengeNode plainRoles (packSpec protocol codec))
      (es : List (RunEntry codec)) (st0 : LazyState StmtIn U δ codec)
      (c : (Word codec).QueryCache) {z},
      (∀ e ∈ es, e ∈ packNodeEntries protocol codec q) →
      (∀ k, (c k).isSome → ∃ q₀ e₀, e₀ ∈ packNodeEntries protocol codec q₀ ∧ e₀.node = k.2.2) →
      z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((LazyRun.queryBlockEntries codec stmt salt es).run st0).run)).run c) →
      ∀ k, (z.2 k).isSome → ∃ q₀ e₀, e₀ ∈ packNodeEntries protocol codec q₀ ∧ e₀.node = k.2.2 := by
    intro stmt salt q es
    have hq_step : ∀ (x : (Word codec).Domain) (c' : (Word codec).QueryCache) {r},
        r ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
          (query (spec := (Word codec) + unifSpec) (.inl x))).run c') →
        r.2 = c'.cacheQuery x r.1 := by
      intro x c' r hr
      rw [show (query (spec := (Word codec) + unifSpec) (.inl x) : OGSource StmtIn U δ codec _) =
        liftM (OracleSpec.query (spec := (Word codec) + unifSpec) (.inl x)) from rfl,
        simulateQ_query] at hr
      simp only [OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map] at hr
      exact QueryImpl.withCaching_run_eq_cacheQuery (wordSampler codec) hr
    induction es with
    | nil =>
      intro st0 c z _ hc hz
      change z ∈ support (pure (some ([], st0), c)) at hz
      rw [mem_support_pure_iff] at hz; rw [hz]; exact hc
    | cons e es ih =>
      intro st0 c z hsub hc hz
      have heq : (((LazyRun.queryBlockEntries codec stmt salt (e :: es)).run st0).run) =
          (query (spec := (Word codec) + unifSpec) (.inl (stmt, salt, e.node)) >>= fun p =>
            (((LazyRun.queryBlockEntries codec stmt salt es).run st0).run) >>= fun res =>
            pure (res.map fun (tl, st') => (p.2.toList ++ tl, st'))) := by
        simp only [LazyRun.queryBlockEntries, StateT.run_bind, OptionT.run_bind,
          StateT.run_lift, OptionT.run_lift, Option.elimM,
          bind_assoc, LawfulMonad.pure_bind]
        refine bind_congr fun p => ?_
        rcases p with ⟨fst, word⟩
        simp only [Option.elim, StateT.run_bind, OptionT.run_bind, StateT.run_pure,
          OptionT.run_pure]
        refine bind_congr fun res => ?_
        cases res <;> rfl
      rw [heq, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨u, hu, hz1⟩ := hz
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz1
      obtain ⟨t, ht, hret⟩ := hz1
      rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hret
      rw [hret]
      refine ih st0 u.2 (z := t) (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) ?_ ht
      intro k hk
      by_cases hk' : k = (stmt, salt, e.node)
      · subst hk'; exact ⟨q, e, hsub e List.mem_cons_self, rfl⟩
      · have hcu := hq_step (stmt, salt, e.node) c hu
        rw [hcu] at hk
        change (Function.update c.toFn (stmt, salt, e.node) (some _) k).isSome = true at hk
        rw [Function.update_of_ne hk'] at hk
        exact hc k hk
  have hemit : ∀ (inp : CanonicalSpongeState U) (stmt : StmtIn) (salt : Vector U δ)
      (q : ChallengeNode plainRoles (packSpec protocol codec)) (block : Nat) (carry : List U)
      (pbase : List (LazyTailEntry StmtIn U δ codec)) (st0 : LazyState StmtIn U δ codec)
      (c : (Word codec).QueryCache) {z},
      (∀ k, (c k).isSome → ∃ q₀ e₀, e₀ ∈ packNodeEntries protocol codec q₀ ∧ e₀.node = k.2.2) →
      z ∈ support ((simulateQ (rawCachedWordSource codec (wordSampler codec))
        (((emitLazyBlock codec inp stmt salt q block carry pbase).run st0).run)).run c) →
      ∀ k, (z.2 k).isSome → ∃ q₀ e₀, e₀ ∈ packNodeEntries protocol codec q₀ ∧ e₀.node = k.2.2 := by
    intro inp stmt salt q block carry pbase st0 c z hc hz
    have hstep : (((emitLazyBlock codec inp stmt salt q block carry pbase).run st0).run) =
        ((((LazyRun.queryBlockEntries codec stmt salt (blockEntries codec q block)).run st0).run)
          >>= fun r0 => match r0 with
          | none => pure none
          | some (queried, st1) =>
            let buf := carry ++ queried
            let head := buf.take (SpongeSize.R U)
            liftComp ($ᵗ (Vector U (SpongeSize.R U - head.length))) ((Word codec) + unifSpec)
              >>= fun pad =>
            liftComp ($ᵗ (Vector U (SpongeSize.C U))) ((Word codec) + unifSpec) >>= fun cap =>
            let hlen : (head ++ pad.toList).length = SpongeSize.R U := by
              have hle := List.length_take_le (SpongeSize.R U) buf
              simp only [List.length_append, Vector.length_toList]
              exact Nat.add_sub_of_le hle
            let output := d2sSynthesisState ⟨(head ++ pad.toList).toArray, by simpa using hlen⟩ cap
            let pending :=
              if (block + 1) * SpongeSize.R U < (packCodec protocol codec).challengeSize q then
                let entry : LazyTailEntry StmtIn U δ codec :=
                  ⟨output, stmt, salt, q, block + 1, buf.drop (SpongeSize.R U)⟩
                if block = 0 then pbase ++ [entry] else entry :: pbase
              else pbase
            pure (some (output, { table := .forward inp output :: st0.table, pending }))) := by
      simp only [emitLazyBlock, LazyRun.sample, StateT.run_bind, StateT.run_pure, OptionT.run_bind,
        StateT.run_get, StateT.run_set, hlift_sample, OptionT.run_pure,
        Option.elimM, bind_map_left, LawfulMonad.pure_bind]
      refine bind_congr fun r0 => ?_
      cases r0 <;> rfl
    rw [hstep, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨r0, hr0, hz1⟩ := hz
    have hc0 := hqblock stmt salt q _ st0 c
      (fun e he => ((mem_blockEntries_iff codec q block e).mp he).1) hc hr0
    cases r01 : r0.1 with
    | none =>
      rw [r01] at hz1; simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz1
      rw [hz1]; exact hc0
    | some pair =>
      rw [r01] at hz1
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz1
      obtain ⟨r1, hr1, r2, hr2, hret⟩ := hz1
      rw [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hret
      rw [hret]; dsimp only
      rw [hsample _ r1.2 hr2, hsample _ r0.2 hr1]; exact hc0
  refine simulateQ_run_preservesInv (gameEagerLazyTraceImpl codec worldImpl)
    (fun s => ∀ k, (s.2.2.2.1 k).isSome →
      ∃ q e, e ∈ packNodeEntries protocol codec q ∧ e.node = k.2.2)
    ?_ program (a, (st, pc, oc, tbl, seen, pLog)) hoc0 r hr
  intro q s hs next hnext
  rcases q with n | q | q
  · simp only [gameEagerLazyTraceImpl, StateT.run_lift, mem_support_bind_iff,
      mem_support_pure_iff] at hnext
    obtain ⟨_, _, rfl⟩ := hnext; exact hs
  · simp only [gameEagerLazyTraceImpl, StateT.run_mk, mem_support_bind_iff,
      mem_support_pure_iff] at hnext
    obtain ⟨_, _, rfl⟩ := hnext; exact hs
  · rcases s with ⟨sa, sst, spc, soc, stbl, sseen, spLog⟩
    simp only [gameEagerLazyTraceImpl, StateT.run_mk, mem_support_bind_iff,
      mem_support_pure_iff] at hnext
    obtain ⟨u, hu, rfl⟩ := hnext
    rcases q with stmt | input | output
    · cases ha : sst.aborted
      · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false,
          mem_support_bind_iff] at hu
        obtain ⟨z, hz, hu'⟩ := hu
        have hzc := hhash stmt sst.wrapper soc hz
        cases hz1 : z.1 with
        | some pair =>
          simp only [hz1, mem_support_pure_iff] at hu'; rw [hu']; dsimp only; rwa [hzc]
        | none =>
          simp only [hz1, mem_support_bind_iff, mem_support_pure_iff] at hu'
          obtain ⟨w, hw, rfl⟩ := hu'; dsimp only
          rw [hfallback _ _ hw, hzc]; exact hs
      · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, ite_true,
          mem_support_bind_iff, mem_support_pure_iff] at hu
        obtain ⟨z, hz, rfl⟩ := hu; dsimp only; rwa [hfallback _ _ hz]
    · cases ha : sst.aborted
      · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false] at hu
        cases hpop : popLazyTailByInput sst.wrapper.pending input with
        | some pair =>
          rcases pair with ⟨tail, rest⟩
          simp only [hpop, mem_support_bind_iff] at hu
          obtain ⟨z, hz, hu'⟩ := hu
          have hzc := hemit input tail.stmt tail.salt tail.packNode tail.block tail.carry rest
            sst.wrapper soc hs hz
          cases hz1 : z.1 with
          | none =>
            simp only [hz1, mem_support_bind_iff, mem_support_pure_iff] at hu'
            obtain ⟨w, hw, rfl⟩ := hu'; dsimp only; rwa [hfallback _ _ hw]
          | some _ =>
            simp only [hz1, mem_support_pure_iff] at hu'; rw [hu']; exact hzc
        | none =>
          simp only [hpop] at hu
          cases hbt : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) sst.wrapper.table
              input with
          | err =>
            simp only [hbt, mem_support_bind_iff, mem_support_pure_iff] at hu
            obtain ⟨w, hw, rfl⟩ := hu; dsimp only; rwa [hfallback _ _ hw]
          | noResult =>
            simp only [hbt, mem_support_bind_iff] at hu
            obtain ⟨z, hz, hu'⟩ := hu
            have hzc := hord input sst.wrapper soc hz
            cases hz1 : z.1 with
            | some _ =>
              simp only [hz1, mem_support_pure_iff] at hu'; rw [hu']; dsimp only; rwa [hzc]
            | none =>
              simp only [hz1, mem_support_bind_iff, mem_support_pure_iff] at hu'
              obtain ⟨w, hw, rfl⟩ := hu'; dsimp only; rw [hfallback _ _ hw, hzc]; exact hs
          | some key =>
            by_cases hk0 : key.block = 0
            · simp only [hbt, hk0, ite_true, mem_support_bind_iff] at hu
              obtain ⟨z0, hz0, z1, hz1, hu'⟩ := hu
              have hc0 := hlist key.stmt key.salt key.node (blockEntries codec key.node 0) soc
                (fun e he => ((mem_blockEntries_iff codec key.node 0 e).mp he).1) hs hz0
              have hc1 := hlist key.stmt key.salt key.node (laterEntries codec key.node 0) z0.2
                (fun e he => by
                  rw [← blockEntries_zero_append_later codec key.node]
                  exact List.mem_append_right _ he) hc0 hz1
              cases hin : TraceTableOps.inlu sst.wrapper.index.p input with
              | some _ =>
                simp only [hin, mem_support_pure_iff] at hu'; rw [hu']; exact hc1
              | none =>
                simp only [hin, mem_support_bind_iff] at hu'
                obtain ⟨z2, hz2, hu''⟩ := hu'
                rw [run_emitLazyBlockZero] at hz2
                simp only [mem_support_bind_iff, mem_support_pure_iff] at hz2
                obtain ⟨_, _, _, _, hz2e⟩ := hz2
                rw [hz2e] at hu''
                rw [mem_support_pure_iff] at hu''; rw [hu'']; exact hc1
            · simp only [hbt, hk0, ite_false, mem_support_bind_iff] at hu
              obtain ⟨z, hz, hu'⟩ := hu
              have hzc := hord input sst.wrapper soc hz
              cases hz1 : z.1 with
              | some _ =>
                simp only [hz1, mem_support_pure_iff] at hu'; rw [hu']; dsimp only; rwa [hzc]
              | none =>
                simp only [hz1, mem_support_bind_iff, mem_support_pure_iff] at hu'
                obtain ⟨w, hw, rfl⟩ := hu'; dsimp only; rw [hfallback _ _ hw, hzc]; exact hs
      · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, ite_true,
          mem_support_bind_iff, mem_support_pure_iff] at hu
        obtain ⟨z, hz, rfl⟩ := hu; dsimp only; rwa [hfallback _ _ hz]
    · cases ha : sst.aborted
      · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, Bool.false_eq_true, ite_false,
          mem_support_bind_iff] at hu
        obtain ⟨z, hz, hu'⟩ := hu
        have hzc := hinv output sst.wrapper soc hz
        cases hz1 : z.1 with
        | some _ =>
          simp only [hz1, mem_support_pure_iff] at hu'; rw [hu']; dsimp only; rwa [hzc]
        | none =>
          simp only [hz1, mem_support_bind_iff, mem_support_pure_iff] at hu'
          obtain ⟨w, hw, rfl⟩ := hu'; dsimp only; rw [hfallback _ _ hw, hzc]; exact hs
      · simp only [cachedEagerLazyTraceImpl, StateT.run_mk, ha, ite_true,
          mem_support_bind_iff, mem_support_pure_iff] at hu
        obtain ⟨z, hz, rfl⟩ := hu; dsimp only; rwa [hfallback _ _ hz]

/-- Run the output decoder and salted FS extractor against the clean cache rebuilt directly from
`pOcLog` and `FiatShamir.verifierLog`. -/
noncomputable def cleanExtractionTail
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    {WitIn DecodedWit : Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (world : StatefulOracle unifSpec ambient)
    (x : StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
    (pOcLog : TargetLog)
    (view : TranscriptAt plainRoles protocol x.2.1.2)
    (verdict : Option StmtOut) (dlog : ambient.QueryLog) (a : world.State) :
    ProbComp (StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn) :=
  let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) := ⟨x.2.1, ()⟩
  let proverLog := saltedLog pOcLog
  let verifierLog : QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)) :=
    FiatShamir.verifierLog x.1
      (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol) x.2.1.1 view)
      dlog
  let cClean := translatedKeyedCache (proverLog ++ verifierLog)
  match verdict with
  | none => pure (x.1, ⟨tr, x.2.2, none⟩, none)
  | some t =>
    match (D x.1).reader ⟨tr, x.2.2, some t⟩ t rfl with
    | none => pure (x.1, ⟨tr, x.2.2, some t⟩, none)
    | some out =>
      (fun r => (x.1, ⟨tr, x.2.2, some t⟩, r.1)) <$>
        (simulateQ world.withImports.impl
          ((simulateQ (extractorKeyedImpl (ambient := ambient))
            (E x.1 (saltedTranscript tr) out proverLog verifierLog).run).run' cClean)).run a

/-- A collision-free, non-aborted run of `trackedTotalImpl` preserves both `Records` and
`PendingFresh` relative to the tracked sampled table. -/
theorem trackedTotalGame_run_preserves_records_pendingFresh
    {α σ : Type} {δ : Nat} {protocol : ProtocolSpec}
    (codec : Codec protocol U)
    (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
      (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp))
    (worldImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (a : σ) (start : TrackedWordState StmtIn U δ codec)
    (h0 : start.aborted = false → start.table.CollisionFree →
      SpongeTable.Records start.wrapper.table start.table ∧
      PendingFresh start.wrapper.pending start.table)
    {z : α × (σ × TrackedWordState StmtIn U δ codec)}
    (hz : z ∈ support ((simulateQ (gameImpl worldImpl (trackedTotalImpl codec source))
      program).run (a, start)))
    (ha : z.2.2.aborted = false) (hcf : z.2.2.table.CollisionFree) :
    SpongeTable.Records z.2.2.wrapper.table z.2.2.table ∧
      PendingFresh z.2.2.wrapper.pending z.2.2.table := by
  have hstep : ∀ q u,
      (u.2.aborted = false → u.2.table.CollisionFree →
        SpongeTable.Records u.2.wrapper.table u.2.table ∧
        PendingFresh u.2.wrapper.pending u.2.table) →
      ∀ next ∈ support (((gameImpl worldImpl (trackedTotalImpl codec source)) q).run u),
      (next.2.2.aborted = false → next.2.2.table.CollisionFree →
        SpongeTable.Records next.2.2.wrapper.table next.2.2.table ∧
        PendingFresh next.2.2.wrapper.pending next.2.2.table) := by
    intro q u hu next hnext hna hncf
    rcases q with n | q | q
    · simp only [gameImpl, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hnext
      obtain ⟨_, _, rfl⟩ := hnext; exact hu hna hncf
    · simp only [gameImpl, StateT.run_mk, mem_support_bind_iff, mem_support_pure_iff] at hnext
      obtain ⟨_, _, rfl⟩ := hnext; exact hu hna hncf
    · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, mem_support_bind_iff,
        mem_support_pure_iff] at hnext
      obtain ⟨⟨ans, s'⟩, hs', rfl⟩ := hnext
      by_cases hab : u.2.aborted = true
      · simp only [trackedTotalImpl, cachedTotalImpl, QueryImpl.mk_apply, StateT.run_mk,
          D2SQuery.totalImpl, hab, ↓reduceIte, simulateQ_bind, StateT.run_bind, simulateQ_pure,
          StateT.run_pure, _root_.map_bind, mem_support_bind_iff, LawfulApplicative.map_pure,
          mem_support_pure_iff, Functor.map_map] at hs'
        obtain ⟨_, _, hpair⟩ := hs'
        have := (Prod.mk.inj hpair).2
        dsimp only at hna; rw [this] at hna; cases hna
      · rw [trackedTotalImpl_run_active codec source q u.2 hab] at hs'
        obtain ⟨⟨res, cache⟩, hres, hs'⟩ := (mem_support_bind_iff _ _ _).mp hs'
        cases res with
        | none =>
          simp only [_root_.support_map] at hs'
          obtain ⟨_, _, hpair⟩ := hs'
          have := (Prod.mk.inj hpair).2
          dsimp only at hna; rw [← this] at hna; cases hna
        | some pair =>
          rcases pair with ⟨answer, wrapper⟩
          replace hs' := (mem_support_pure_iff _ _).mp hs'
          rcases Prod.mk.inj hs' with ⟨_, rfl⟩
          have habU : u.2.aborted = false := Bool.eq_false_iff.mpr hab
          have hrec_raw := mem_support_of_mem_support_simulateQ_run _ _ _ hres
          have hcfU : u.2.table.CollisionFree := by
            cases he : SpongeTableEntry.ofQuery q answer <;>
              simp only [recordSample, he] at hncf <;>
              split at hncf <;> first | exact hncf | exact hncf.2.2
          have hrecU := hu habU hcfU
          obtain ⟨_, sampled, hrecord, hrecords, hpend⟩ :=
            impl_records codec q u.2.wrapper u.2.table hrecU.1 hcfU hrecU.2 hrec_raw
          rw [recordSample_eq_of_recorded hrecord] at hncf ⊢
          exact ⟨hrecords, hpend hncf⟩
  exact simulateQ_run_preservesInv (gameImpl worldImpl (trackedTotalImpl codec source))
    (fun u => u.2.aborted = false → u.2.table.CollisionFree →
      SpongeTable.Records u.2.wrapper.table u.2.table ∧
      PendingFresh u.2.wrapper.pending u.2.table)
    hstep program (a, start) h0 z hz ha hcf

omit [SpongeSize U] [SpongeUnit U] [SampleableType U] in
/-- Lifting a `wordViewProgram` query into `cachedWordSourceImpl` preserves world state. -/
theorem run_cachedWordSource_lift_view {protocol : ProtocolSpec}
    [DecidableEq (ChallengeNode plainRoles protocol)]
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (p : OracleComp (Word codec) β) (st : world.State) (c : (Word codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world sampler) (liftComp p (Words codec))).run (st, c) =
      (fun y => (y.1, (st, y.2))) <$> (simulateQ sampler.withCaching p).run c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure v => simp
  | query_bind t next ih =>
    rw [liftComp_bind, liftComp_query]
    change (simulateQ (cachedWordSourceImpl codec world sampler)
        (query (spec := Words codec) (.inr (.inr t)) >>= fun u =>
          liftComp (next u) (Words codec))).run (st, c) =
      (fun y => (y.1, (st, y.2))) <$>
        (simulateQ sampler.withCaching (query (spec := Word codec) t >>= next)).run c
    simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind, simulateQ_HasQuery_query,
      cachedWordSourceImpl, StateT.run_mk, bind_map_left]
    exact bind_congr fun u => ih u.1 u.2

omit [SpongeSize U] [SpongeUnit U] [SampleableType U] in
/-- Lifting an ambient query into `cachedWordSourceImpl` preserves the word cache. -/
theorem run_cachedWordSource_lift_ambient {protocol : ProtocolSpec}
    [DecidableEq (ChallengeNode plainRoles protocol)]
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (p : OracleComp ambient β) (st : world.State) (c : (Word codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world sampler) (liftComp p (Words codec))).run (st, c) =
      (fun y => (y.1, (y.2, c))) <$> (simulateQ world.impl p).run st := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure v => simp
  | query_bind t next ih =>
    rw [liftComp_bind, liftComp_query]
    change (simulateQ (cachedWordSourceImpl codec world sampler)
        (query (spec := Words codec) (.inr (.inl t)) >>= fun u =>
          liftComp (next u) (Words codec))).run (st, c) =
      (fun y => (y.1, (y.2, c))) <$>
        (simulateQ world.impl (query (spec := ambient) t >>= next)).run st
    simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind, simulateQ_HasQuery_query,
      cachedWordSourceImpl, StateT.run_mk, bind_map_left]
    exact bind_congr fun u => ih u.1 u.2

omit [SpongeSize U] [SpongeUnit U] [SampleableType U] in
/-- Lifting a `unifSpec + ambient` query into `cachedWordSourceImpl` preserves the word cache. -/
theorem run_cachedWordSource_lift_unifAmbient {protocol : ProtocolSpec}
    [DecidableEq (ChallengeNode plainRoles protocol)]
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (p : OracleComp (unifSpec + ambient) β)
    (st : world.State) (c : (Word codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world sampler) (liftComp p (Words codec))).run (st, c) =
      (fun y => (y.1, (y.2, c))) <$> (simulateQ world.withImports.impl p).run st := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure v => simp
  | query_bind t next ih =>
    rw [liftComp_bind, liftComp_query]
    rcases t with n | q
    · change (simulateQ (cachedWordSourceImpl codec world sampler)
          (query (spec := Words codec) (.inl n) >>= fun u =>
            liftComp (next u) (Words codec))).run (st, c) =
        (fun y => (y.1, (y.2, c))) <$>
          (simulateQ world.withImports.impl (query (spec := unifSpec + ambient) (.inl n) >>= next)
            ).run st
      simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind, simulateQ_HasQuery_query,
        cachedWordSourceImpl, StatefulOracle.withImports, StateT.run_lift, bind_map_left,
        LawfulMonad.bind_pure_comp]
      exact bind_congr fun v => ih v st
    · change (simulateQ (cachedWordSourceImpl codec world sampler)
          (query (spec := Words codec) (.inr (.inl q)) >>= fun u =>
            liftComp (next u) (Words codec))).run (st, c) =
        (fun y => (y.1, (y.2, c))) <$>
          (simulateQ world.withImports.impl (query (spec := unifSpec + ambient) (.inr q) >>= next)
            ).run st
      simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind, simulateQ_HasQuery_query,
        cachedWordSourceImpl, StatefulOracle.withImports, StateT.run_mk, bind_map_left]
      exact bind_congr fun u => ih u.1 u.2

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] [SampleableType U] in
/-- Append property for `traceFromCacheRun` when the prefix succeeds with state `(o₁, s₁)`. -/
theorem traceFromCacheRun_append_of_some {δ : Nat} {protocol : ProtocolSpec}
    [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
    (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (l₁ l₂ : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
    (seen : List (CanonicalSpongeState U))
    (o₁ : TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))
    (s₁ : List (CanonicalSpongeState U))
    (h : traceFromCacheRunState codec occurrences cache l₁ seen = some (o₁, s₁)) :
    traceFromCacheRun codec occurrences cache (l₁ ++ l₂) seen =
      (traceFromCacheRun codec occurrences cache l₂ s₁).map (o₁ ++ ·) := by
  induction l₁ generalizing seen o₁ with
  | nil =>
    cases h
    simp
  | cons hd tl ih =>
    rcases hd with ⟨tag, ⟨q | stmt | input | output, ans⟩⟩
    · simp only [traceFromCacheRunState, Option.map_eq_some_iff] at h
      rcases h with ⟨⟨ot, st⟩, ht, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hsub := ih seen ot ht
      simp only [traceFromCacheRun, List.cons_append] at hsub ⊢
      rw [hsub, Option.map_map]; rfl
    · simp only [traceFromCacheRunState, List.cons_append] at h ⊢
      exact ih seen o₁ h
    · simp only [traceFromCacheRunState, List.cons_append] at h ⊢
      cases hbt : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
      | err => simp [hbt] at h
      | noResult =>
        simp only [hbt] at h
        simp only [traceFromCacheRun, hbt]
        exact ih seen o₁ h
      | some rec =>
        simp only [hbt] at h
        simp only [traceFromCacheRun, hbt]
        by_cases hskip : (!tag && decide (rec.block ≠ 0) && decide (input ∈ seen)) = true
        · simp only [hskip, ↓reduceIte] at h ⊢
          exact ih seen o₁ h
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at h ⊢
          split at h
          · rename_i head tail s' hem htl
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            have hsub := ih _ tail htl
            simp only [hem, hsub]
            cases h2 : traceFromCacheRun codec occurrences cache l₂ s' <;>
              simp [List.append_assoc]
          · cases h
    · simp only [traceFromCacheRunState, List.cons_append] at h ⊢
      exact ih seen o₁ h

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] [SampleableType U] in
/-- Every entry emitted by `traceFromCacheRun` on a uniformly tagged input inherits that tag. -/
theorem traceFromCacheRun_all_tag {δ : Nat} {protocol : ProtocolSpec}
    [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
    (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (tag : Bool)
    (l : (ambient + duplexSpongeOracle StmtIn U).QueryLog)
    (seen : List (CanonicalSpongeState U))
    {out : TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)}
    (h : traceFromCacheRun codec occurrences cache (l.map (tag, ·)) seen = some out) :
    ∀ x ∈ out, x.1 = tag := by
  induction l generalizing seen out with
  | nil =>
    simp only [List.map_nil, traceFromCacheRun, Option.some.injEq] at h
    subst h; simp
  | cons hd tl ih =>
    rcases hd with ⟨q | stmt | input | output, ans⟩
    · simp only [List.map_cons, traceFromCacheRun, Option.map_eq_some_iff] at h
      rcases h with ⟨ot, ht, rfl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · exact ih seen ht x hx'
    · simp only [List.map_cons, traceFromCacheRun] at h
      exact ih seen h
    · simp only [List.map_cons, traceFromCacheRun] at h
      cases hbt : backtrackSqueezeKey (δ := δ) (packCodec protocol codec) occurrences input with
      | err => simp [hbt] at h
      | noResult =>
        simp only [hbt] at h
        exact ih seen h
      | some rec =>
        simp only [hbt] at h
        split at h
        · exact ih seen h
        · split at h
          · rename_i tail s' hem htl
            have hout : tail ++ s' = out := Option.some.inj h
            subst hout
            intro x hx
            rcases List.mem_append.mp hx with hxh | hxt
            · have hmapM_tag : ∀ (es : List (RunEntry codec))
                  (hs : List (Bool × Sigma (ambient + targetSpec StmtIn U δ protocol))),
                  es.mapM (fun e =>
                    (cache (rec.stmt, rec.salt, e.node)).map fun r =>
                      (tag, ⟨.inr (rec.stmt, rec.salt, e.node), r.1⟩)) = some hs →
                  ∀ y ∈ hs, y.1 = tag := by
                intro es; induction es with
                | nil => intro hs hm; cases hm; simp
                | cons e es ih' =>
                  intro hs hm
                  simp only [List.mapM_cons] at hm
                  cases hc : cache (rec.stmt, rec.salt, e.node) with
                  | none => simp [hc] at hm
                  | some reply =>
                    simp only [hc, Option.map_some] at hm
                    cases ht' : es.mapM (m := Option) (fun e =>
                        (cache (rec.stmt, rec.salt, e.node)).map fun r =>
                          (tag, (⟨.inr (rec.stmt, rec.salt, e.node), r.1⟩ :
                            Sigma (ambient + targetSpec StmtIn U δ protocol)))) with
                    | none => simp [ht'] at hm
                    | some rest =>
                      rw [ht'] at hm
                      change some ((tag, ⟨.inr (rec.stmt, rec.salt, e.node), reply.1⟩) :: rest) =
                        some hs at hm
                      cases hm
                      intro y hy
                      rcases List.mem_cons.mp hy with rfl | hy'
                      · rfl
                      · exact ih' rest ht' y hy'
              exact hmapM_tag _ _ hem x hxh
            · exact ih _ htl x hxt
          · cases h
    · simp only [List.map_cons, traceFromCacheRun] at h
      exact ih seen h

end Helpers

end Interactive.DuplexSponge.RunExtraction
