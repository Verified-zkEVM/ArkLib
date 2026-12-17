/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.SimulatorReplay
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HistoryGame

/-!
# Reading the native extractor's cache from its trace

A collision-free history records the first forward query of each verifier-message word.
Completing the histories and translating the tagged log therefore give the same source
keys. The translated replies determine the canonical Fiat–Shamir cache, even when a
query appears in both the prover and verifier phases.

## Main results

* `traceFromCache_exists` gives successful readback when every first-block request has a
  cached word. It preserves the order and multiplicity of those requests.
* `fillHistories_keys_iff_firstBlockKeys` identifies the completed cache's domain with the
  first-block requests recovered by BackTrack from the occurrence log.
* `traceFromCache_fillHistories` identifies the extractor cache obtained from the
  translated prover and verifier logs with the keyed cache of the completed words.
-/

@[expose] public section

namespace Interactive.DuplexSponge.TraceTransform

open OracleComp OracleSpec Interaction PFunctor FreeM D2SQuery DuplexSpongeFS DSTraceStorage

variable {ι StmtIn U Tag : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}

/-- Recover a word key only at the first squeeze block of a recorded forward request. -/
def firstBlockKey (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (entry : Tag × Sigma (ambient + duplexSpongeOracle StmtIn U)) :
    Option (StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :=
  match entry.2 with
  | ⟨.inr (.inr (.inl input)), _⟩ =>
    match backtrackSqueezeKey codec occurrences input with
    | .some key => if key.block = 0 then some (key.stmt, key.salt, key.node) else none
    | _ => none
  | _ => none

/-- Retain the key of a translated verifier request and omit ambient requests. -/
def translatedWordKey (entry : Tag × Sigma (ambient + targetSpec StmtIn U δ protocol)) :
    Option (StmtIn × Vector U δ × ChallengeNode plainRoles protocol) :=
  match entry.2.1 with
  | .inr key => some key
  | .inl _ => none

/-- A complete cache gives one answer for each parsed first block, preserving order and repeats. -/
theorem traceFromCache_exists
    (codec : Codec protocol U)
    (occurrences : SpongeTable StmtIn U)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    (hparse : ∀ input, backtrackSqueezeKey (δ := δ) codec occurrences input ≠ .err)
    (hcover : ∀ key ∈ log.filterMap (firstBlockKey codec occurrences), (cache key).isSome) :
    ∃ translated,
      traceFromCache codec occurrences cache log = some translated ∧
      translated.filterMap translatedWordKey = log.filterMap (firstBlockKey codec occurrences) ∧
      ∀ tag key reply, (tag, ⟨.inr key, reply⟩) ∈ translated →
        (cache key).map Prod.fst = some reply := by
  induction log with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons e rest ih =>
    obtain ⟨tail, ht, hkeys, hreply⟩ := ih (fun k hk => hcover k
      (List.mem_filterMap.mpr (by
        obtain ⟨entry, hentry, heq⟩ := List.mem_filterMap.mp hk
        exact ⟨entry, List.mem_cons_of_mem _ hentry, heq⟩)))
    rcases e with ⟨tag, ⟨q | stmt | input | output, answer⟩⟩
    · refine ⟨(tag, ⟨.inl q, answer⟩) :: tail, by simp [traceFromCache, ht], ?_, ?_⟩
      · exact hkeys
      · intro t k reply hm
        rcases List.mem_cons.mp hm with heq | heq
        · cases heq
        · exact hreply _ _ _ heq
    · exact ⟨tail, by simp [traceFromCache, ht], hkeys, hreply⟩
    · cases hp : backtrackSqueezeKey (δ := δ) codec occurrences input with
      | err => exact False.elim (hparse input hp)
      | noResult =>
        exact ⟨tail, by simp [traceFromCache, hp, ht],
          by simpa [firstBlockKey, hp] using hkeys, hreply⟩
      | some key =>
        by_cases hb : key.block = 0
        · have hc := hcover (key.stmt, key.salt, key.node) (by simp [firstBlockKey, hp, hb])
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hc
          refine ⟨(tag, ⟨.inr (key.stmt, key.salt, key.node), r.1⟩) :: tail,
            by simp [traceFromCache, hp, ht, hb, hr], ?_, ?_⟩
          · simp [translatedWordKey, firstBlockKey, hp, hb, hkeys]
          · intro t k reply hm
            rcases List.mem_cons.mp hm with heq | heq
            · obtain ⟨rfl, heq⟩ := Prod.mk.inj heq
              cases heq
              rw [hr]
              rfl
            · exact hreply _ _ _ heq
        · exact ⟨tail, by simp [traceFromCache, hp, ht, hb],
            by simpa [firstBlockKey, hp, hb] using hkeys, hreply⟩
    · exact ⟨tail, by simp [traceFromCache, ht], hkeys, hreply⟩


/-- A completed word cache has exactly the keys that the first-block scan recovers. -/
theorem fillHistories_keys_iff_firstBlockKeys
    (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    [∀ n, SampleableType (Vector U n)]
    (haligned : sc.ChallengesAligned)
    (log : TaggedLog Tag (ambient + duplexSpongeOracle StmtIn U))
    {table : SpongeTable StmtIn U} (hr : SpongeTable.Records (occurrenceTable log) table)
    (hcf : table.CollisionFree)
    (histories : List (SqueezeHistory StmtIn U δ schedule.toProtocol))
    (hvalid : ∀ history ∈ histories, history.Valid (StaticCodec.toCodec schedule sc) table)
    (hcover : HistoryKeysCover (StaticCodec.toCodec schedule sc) histories (occurrenceTable log))
    {filled : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache ×
      List (ProverTransform.RateOnlyCacheEntry (U := U))}
    (hf : filled ∈ support (fillHistories (StaticCodec.toCodec schedule sc) histories))
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles schedule.toProtocol) :
    (filled.1 key).isSome ↔ key ∈ log.filterMap
      (firstBlockKey (StaticCodec.toCodec schedule sc) (occurrenceTable log)) := by
  rw [fillHistories_key (StaticCodec.toCodec schedule sc) hf]
  constructor
  · intro hk
    obtain ⟨history, hm, rfl⟩ := List.mem_map.mp hk
    have hv := hvalid history hm
    have hparse := StaticCodec.backtrackSqueezeKey_eq_of_records schedule sc haligned hcf
      hr ⟨history.key.1, history.key.2.1, history.key.2.2, 0⟩ history.start hv.first
    cases houtputs : history.outputs with
    | nil => exact False.elim (hv.nonempty houtputs)
    | cons first rest =>
      have hchain := hv.chain
      rw [houtputs, List.isChain_cons_cons] at hchain
      have he := hr.sampled_sublist.subset hchain.1
      unfold occurrenceTable at he
      obtain ⟨⟨tag, ⟨q | stmt | input | output, reply⟩⟩, hm, heq⟩ :=
        List.mem_filterMap.mp (List.mem_reverse.mp he)
      · cases heq
      · cases heq
      · simp only [SpongeTableEntry.ofQuery, Option.some.injEq,
          SpongeTableEntry.forward.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact List.mem_filterMap.mpr ⟨_, hm, by simp [firstBlockKey, hparse]⟩
      · cases heq
  · intro hk
    obtain ⟨⟨tag, ⟨q | stmt | input | output, reply⟩⟩, hm, heq⟩ :=
      List.mem_filterMap.mp hk
    · cases heq
    · cases heq
    · cases hparse : backtrackSqueezeKey (δ := δ) (StaticCodec.toCodec schedule sc)
          (occurrenceTable log) input with
      | err => simp [firstBlockKey, hparse] at heq
      | noResult => simp [firstBlockKey, hparse] at heq
      | some recovered =>
        by_cases hb : recovered.block = 0
        · have he : .forward input reply ∈ occurrenceTable log := by
            apply List.mem_reverse.mpr
            exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩
          have hk' := hcover input reply he recovered hparse hb
          have heq' : (recovered.stmt, recovered.salt, recovered.node) = key :=
            Option.some.inj (by simpa [firstBlockKey, hparse, hb] using heq)
          rwa [← heq']
        · simp [firstBlockKey, hparse, hb] at heq
    · cases heq


section ExtractorCache

variable [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]

omit [SpongeSize U] [SpongeUnit U] [DecidableEq U] in
private theorem translatedKeyedCache_eq_of_entries
    (cache : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache)
    (log : QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)))
    (hsound : ∀ k a, ⟨.inr k, a⟩ ∈ log → cache k = some a)
    (hcomplete : ∀ k a, cache k = some a → ⟨.inr k, a⟩ ∈ log) :
    translatedKeyedCache log = cache := by
  let spec := keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)
  let update (C : spec.QueryCache) (e : Sigma (ambient + spec)) : spec.QueryCache :=
    match e with
    | ⟨.inl _, _⟩ => C
    | ⟨.inr k, a⟩ => C.cacheQuery k a
  have hfold (log : QueryLog (ambient + spec)) (initial : spec.QueryCache)
      (hinitial : initial ≤ cache)
      (hsound : ∀ k a, ⟨.inr k, a⟩ ∈ log → cache k = some a) :
      log.foldl update initial ≤ cache ∧
        ∀ k a, initial k = some a ∨ ⟨.inr k, a⟩ ∈ log →
          (log.foldl update initial) k = some a := by
    induction log generalizing initial with
    | nil =>
      exact ⟨hinitial, fun _ _ h => h.resolve_right (by simp)⟩
    | cons e rest ih =>
      have htail : ∀ k a, ⟨.inr k, a⟩ ∈ rest → cache k = some a := fun k a hm =>
        hsound k a (List.mem_cons_of_mem _ hm)
      rcases e with ⟨k | k, a⟩
      · have h := ih initial hinitial htail
        refine ⟨h.1, fun q b hq => h.2 q b ?_⟩
        rcases hq with hq | hq
        · exact Or.inl hq
        · rcases List.mem_cons.mp hq with heq | hmem
          · cases heq
          · exact Or.inr hmem
      · have ha := hsound k a List.mem_cons_self
        have hle : initial.cacheQuery k a ≤ cache := by
          intro q b hb
          by_cases heq : q = k
          · subst q
            rw [QueryCache.cacheQuery_self] at hb
            exact ha.trans hb
          · exact hinitial ((QueryCache.cacheQuery_of_ne initial a heq).symm.trans hb)
        have h := ih (initial.cacheQuery k a) hle htail
        refine ⟨h.1, fun q b hq => h.2 q b ?_⟩
        rcases hq with hq | hq
        · left
          by_cases heq : q = k
          · subst q
            rw [QueryCache.cacheQuery_self, ← ha]
            exact hinitial hq
          · exact (QueryCache.cacheQuery_of_ne initial a heq).trans hq
        · rcases List.mem_cons.mp hq with heq | hmem
          · cases heq
            exact Or.inl (QueryCache.cacheQuery_self initial k a)
          · exact Or.inr hmem
  obtain ⟨hle, hge⟩ := hfold log ∅ (bot_le (a := cache)) hsound
  have heq := le_antisymm hle (fun {k a} ha => hge k a (Or.inr (hcomplete k a ha)))
  rw [← heq]
  unfold translatedKeyedCache
  congr 1
  funext init e
  rcases e with ⟨k | k, a⟩ <;> rfl

omit [SpongeSize U] [SpongeUnit U] [DecidableEq U] in
/-- Reading the translated replies into the extractor's cache gives the source cache.
The result is independent of how caller tags group these consistent replies. -/
theorem translatedKeyedCache_eq_keyedCacheOf
    {codec : Codec protocol U} (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (translated : TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol))
    (replies : QueryLog (ambient + targetSpec StmtIn U δ protocol))
    (hmem : ∀ entry, entry ∈ replies ↔ ∃ tag, (tag, entry) ∈ translated)
    (hkeys : ∀ key, (cache key).isSome ↔ key ∈ translated.filterMap translatedWordKey)
    (hreply : ∀ tag key reply, (tag, ⟨.inr key, reply⟩) ∈ translated →
      (cache key).map Prod.fst = some reply) :
    translatedKeyedCache (saltedLog replies) = keyedCacheOf cache := by
  apply translatedKeyedCache_eq_of_entries
  · intro k a ha
    obtain ⟨⟨q | key, reply⟩, hm, heq⟩ := List.mem_map.mp ha
    · cases heq
    · cases heq
      obtain ⟨tag, htag⟩ := (hmem _).mp hm
      exact hreply tag key reply htag
  · rintro ⟨stmt, ⟨⟨⟩ | ⟨salt, node⟩, hn⟩⟩ a ha
    · cases ha
    · let key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol :=
        (stmt, salt, ⟨node, hn⟩)
      have ha' : (cache key).map Prod.fst = some a := ha
      have ha'' : (cache key).isSome := by
        cases h : cache key with
        | none => rw [h] at ha'; cases ha'
        | some reply => rfl
      obtain ⟨⟨tag, ⟨q | key', reply⟩⟩, hm, heq⟩ :=
        List.mem_filterMap.mp ((hkeys key).mp ha'')
      · cases heq
      · have hkey : key' = key := Option.some.inj heq
        subst key'
        have h := Option.some.inj ((hreply tag key reply hm).symm.trans ha')
        subst a
        exact List.mem_map.mpr ⟨⟨.inr key, reply⟩, (hmem _).mpr ⟨tag, hm⟩, rfl⟩

omit [SpongeSize U] [SpongeUnit U] [DecidableEq U] in
/-- Splitting a translated trace by phase preserves every reply used to seed the extractor. -/
theorem translatedKeyedCache_split_eq_keyedCacheOf
    {codec : Codec protocol U} (cache : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (translated : TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))
    (hkeys : ∀ key, (cache key).isSome ↔ key ∈ translated.filterMap translatedWordKey)
    (hreply : ∀ tag key reply, (tag, ⟨.inr key, reply⟩) ∈ translated →
      (cache key).map Prod.fst = some reply) :
    translatedKeyedCache
      (saltedLog (translated.filterMap fun (tag, entry) => if tag then none else some entry) ++
        saltedLog (translated.filterMap fun (tag, entry) => if tag then some entry else none)) =
      keyedCacheOf cache := by
  have hmem :
      ∀ entry, entry ∈
        (translated.filterMap (fun (tag, entry) => if tag then none else some entry) ++
          translated.filterMap (fun (tag, entry) => if tag then some entry else none)) ↔
        ∃ tag, (tag, entry) ∈ translated := by
    intro entry
    rw [List.mem_append]
    constructor
    · rintro (h | h)
      · obtain ⟨⟨tag, e⟩, he, hentry⟩ := List.mem_filterMap.mp h
        cases tag with
        | false =>
          change some e = some entry at hentry
          cases hentry
          exact ⟨false, he⟩
        | true => cases hentry
      · obtain ⟨⟨tag, e⟩, he, hentry⟩ := List.mem_filterMap.mp h
        cases tag with
        | false => cases hentry
        | true =>
          change some e = some entry at hentry
          cases hentry
          exact ⟨true, he⟩
    · rintro ⟨tag, htag⟩
      cases tag
      · exact Or.inl (List.mem_filterMap.mpr ⟨_, htag, rfl⟩)
      · exact Or.inr (List.mem_filterMap.mpr ⟨_, htag, rfl⟩)
  have heq := translatedKeyedCache_eq_keyedCacheOf cache translated _ hmem hkeys hreply
  simpa only [saltedLog, List.map_append] using heq

/-- A collision-free logged execution reads back the entire extractor cache from its translated
trace. The first-block requests keep their order in both phases, including repeated requests. -/
theorem traceFromCache_fillHistories
    (schedule : StaticProtocol) (sc : StaticCodec U schedule)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
    [∀ n, SampleableType (Vector U n)]
    (haligned : sc.ChallengesAligned)
    (log : TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U))
    (state : HistoryState StmtIn U δ schedule.toProtocol)
    (hstate : HistoryState.Valid schedule sc state) (hcf : state.table.CollisionFree)
    (hlog : state.occurrences = occurrenceTable log)
    {filled : (challengeWordSpec StmtIn U δ (StaticCodec.toCodec schedule sc)).QueryCache ×
      List (ProverTransform.RateOnlyCacheEntry (U := U))}
    (hf : filled ∈ support (fillHistories (StaticCodec.toCodec schedule sc) state.histories)) :
    ∃ translated,
      traceFromCache (StaticCodec.toCodec schedule sc) (occurrenceTable log) filled.1 log =
        some translated ∧
      translated.filterMap translatedWordKey =
        log.filterMap (firstBlockKey (StaticCodec.toCodec schedule sc) (occurrenceTable log)) ∧
      translatedKeyedCache
        (saltedLog (translated.filterMap fun (tag, entry) => if tag then none else some entry) ++
          saltedLog (translated.filterMap fun (tag, entry) => if tag then some entry else none)) =
        keyedCacheOf filled.1 := by
  let codec := StaticCodec.toCodec schedule sc
  obtain ⟨hrecord, hgood⟩ := hstate
  obtain ⟨hvalid, hcover⟩ := hgood hcf
  rw [hlog] at hrecord hcover
  have hkeys := fillHistories_keys_iff_firstBlockKeys schedule sc haligned log hrecord hcf
    state.histories hvalid.valid hcover hf
  obtain ⟨translated, ht, hkeys', hreply⟩ := traceFromCache_exists codec _ _ log
    (hrecord.backtrackSqueezeKey_ne_err codec hcf) (fun key hk => (hkeys key).mpr hk)
  refine ⟨translated, ht, hkeys', translatedKeyedCache_split_eq_keyedCacheOf filled.1 translated
    ?_ hreply⟩
  intro key
  rw [hkeys', hkeys]

local notation "KS" => keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)
local notation "Key" => StmtIn × Vector U δ × ChallengeNode plainRoles protocol
local notation "Tagged" => TaggedLog Tag (ambient + targetSpec StmtIn U δ protocol)

omit [SpongeSize U] [SpongeUnit U] [DecidableEq U] in
/-- The extractor cache contains exactly the keyed requests in the translated log. -/
private theorem translatedKeyedCache_isSome_iff (log : QueryLog (ambient + KS))
    (key : (KS).Domain) :
    (translatedKeyedCache log key).isSome ↔ key ∈ log.snd.map Sigma.fst := by
  let record (c : (KS).QueryCache) (e : Sigma (ambient + KS)) : (KS).QueryCache :=
    match e with
    | ⟨.inl _, _⟩ => c
    | ⟨.inr q, a⟩ => c.cacheQuery q a
  change (log.foldl record ∅ key).isSome ↔ key ∈ log.snd.map Sigma.fst
  suffices hr : ∀ (acc : (KS).QueryCache) (entries : QueryLog (ambient + KS)),
      (entries.foldl record acc key).isSome ↔
        (acc key).isSome ∨ key ∈ entries.snd.map Sigma.fst by
    simpa only [QueryCache.empty_apply, Option.isSome_none, Bool.false_eq_true, false_or]
      using hr ∅ log
  intro acc entries
  induction entries generalizing acc with
  | nil => simp [QueryLog.snd]
  | cons e tail ih =>
    rcases e with ⟨q | q, a⟩
    · exact ih acc
    · rw [List.foldl_cons, ih]
      let keys := (QueryLog.snd (spec₁ := ambient) (spec₂ := KS) tail).map Sigma.fst
      change ((acc.cacheQuery q a) key).isSome ∨ key ∈ keys ↔
        (acc key).isSome ∨ key ∈ q :: keys
      rw [QueryCache.isSome_cacheQuery_apply_iff, List.mem_cons]
      tauto

omit [SpongeSize U] [SpongeUnit U] [DecidableEq U] in
/-- The word cache and a trace that reconstructs its keyed cache have the same keys. -/
theorem wordCache_isSome_iff_translatedWordKey {codec : Codec protocol U}
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) (log : Tagged)
    (hcache : translatedKeyedCache (saltedLog (log.map Prod.snd)) = keyedCacheOf cache)
    (key : Key) :
    (cache key).isSome ↔ key ∈ log.filterMap translatedWordKey := by
  let encode (k : Key) : (KS).Domain := (k.1, saltedNode k.2.1 k.2.2)
  have hencode : Function.Injective encode := by
    rintro ⟨x, s, n⟩ ⟨x', s', n'⟩ h
    have hstmt : x = x' := congrArg Prod.fst h
    have hn : saltedNode s n = saltedNode s' n' := congrArg Prod.snd h
    have hn' := Sum.inr.inj (congrArg Subtype.val hn)
    obtain ⟨rfl, hs⟩ := Sigma.mk.inj_iff.mp hn'
    have hnode : n = n' := Subtype.ext (eq_of_heq hs)
    subst x' n'
    rfl
  have hkeys : (saltedLog (log.map Prod.snd)).snd.map Sigma.fst =
      (log.filterMap translatedWordKey).map encode := by
    clear hcache
    induction log with
    | nil => rfl
    | cons e tail ih =>
      rcases e with ⟨tag, ⟨q | q, a⟩⟩
      · exact ih
      · exact congrArg (List.cons (encode q)) ih
  have h := translatedKeyedCache_isSome_iff (saltedLog (log.map Prod.snd)) (encode key)
  rw [hcache, hkeys] at h
  change ((cache key).map Prod.fst).isSome ↔
    encode key ∈ (log.filterMap translatedWordKey).map encode at h
  have hsome : ((cache key).map Prod.fst).isSome = (cache key).isSome := by
    cases hc : cache key <;> rfl
  rw [hsome] at h
  exact h.trans (by simp only [List.mem_map, hencode.eq_iff, exists_eq_right])

end ExtractorCache

end Interactive.DuplexSponge.TraceTransform
