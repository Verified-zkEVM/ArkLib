/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionDirect
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionHybrids
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeExtractionTail
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeProverReplay
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeTraceReadout
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeVerifierLog
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HistoryReadout
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeDirect
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeHistorySupport

/-!
# The direct verifier in the concrete extraction game

On a collision-free execution without abort, the completed history supplies the cached verifier
messages used by the native prover and the DSFS verifier. The extractor reads its prover log from
the concrete source queries and its verifier log from replay of the completed view and the
ambient decision. The direct verifier obtains those same messages from the word cache.

## Main statements

* `prEvent_trackedExtraction_le_nativeWordGame` bounds the extraction event of the tracked
  DSFS run by the native prover and the direct verifier in the word game.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens D2SQuery

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]
  {δ : Nat} {schedule : StaticProtocol}
  [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
  [∀ n, SampleableType (Vector U n)]

variable (sc : StaticCodec U schedule)
local notation "C" => StaticCodec.toCodec schedule sc
local notation "Word" => challengeWordSpec StmtIn U δ C
local notation "Forward" => duplexSpongeForwardOracle StmtIn U
local notation "Full" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)
local notation "Tracked" => TrackedWordState StmtIn U δ C

/-- A forward verifier prefix can be erased once the client reads the view and relevant
cached words. The branch comparison may discard outcomes before the erasure. -/
theorem prEvent_trackedVerifier_le_wordView
    (world : StatefulOracle.{0, 0, 0, 0} unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol)
    (a : world.State) (start : Tracked)
    (keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles schedule.toProtocol))
    (hkeys : ∀ k, (start.cache k).isSome ∨
      k ∈ (schedule.pathNodes proof.2).map (fun q => (stmt, proof.1, q)) ↔ k ∈ keys)
    {β : Type} (program : OracleComp Forward β)
    (L : β × Tracked → ProbComp Prop)
    (G : TranscriptAt plainRoles schedule.toProtocol proof.2 → (Word).QueryCache → ProbComp Prop)
    (hlocal :
      ∀ r ∈ support ((simulateQ (trackedTotalImpl C (rawCachedWordSource C sampler))
        (simulateQ forwardSpongeToFull program)).run start),
        prEvent (L r) ≤ prEvent
          ((simulateQ sampler.withCaching (wordViewAndCacheProgram C stmt proof keys)).run
              r.2.cache >>= fun y => G y.1.1 y.1.2)) :
    prEvent (((simulateQ (trackedTotalImpl C (rawCachedWordSource C sampler))
        (simulateQ forwardSpongeToFull program)).run start) >>= L) ≤
    prEvent ((simulateQ sampler.withCaching (wordViewProgram C stmt proof)).run start.cache >>=
      fun y => G y.1 y.2) := by
  let client := wordViewAndCacheProgram C stmt proof keys
  let K (v : TranscriptAt plainRoles schedule.toProtocol proof.2 × (Word).QueryCache)
      (_ : world.State) :=
    G v.1 v.2
  refine (prEvent_bind_mono_of_support _ _ _ hlocal).trans (le_of_eq ?_)
  have h := simulateQ_trackedTotal_project C (rawCachedWordSource C sampler) world.impl
    (liftComp (simulateQ forwardSpongeToFull program) Full) (a, start)
  simp only [run_liftComp_sponge, Functor.map_map, Prod.map, id_eq] at h
  have h' := h.bind_left (fun r => (simulateQ sampler.withCaching client).run r.2.2.2 >>=
    fun y => K y.1 a)
  simp only [bind_map_left] at h'
  have he := cachedTotalRun_erase C sampler (rawCachedWordSource C sampler)
    (fun _ => rfl) (fun _ => rfl) world.impl (simulateQ forwardSpongeToFull program)
    client K (a, (⟨start.wrapper, start.aborted⟩, start.cache))
  rw [run_liftComp_sponge] at he
  simp only [bind_map_left] at he
  have hread := (run_wordViewAndCacheProgram_evalDistEq sc sampler stmt proof keys start.cache
    hkeys).bind_left (fun y => K y.1 a)
  simp only [bind_map_left] at hread
  simpa only [bind_assoc, K, client, LawfulFunctor.id_map] using
    (h'.symm.trans (he.trans hread)).prEvent_eq id

open TraceTransform

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] in
/-- The two tags on the split prefix preserve the chronological order of its three logs. -/
theorem taggedPrefixLogs_split
    (plog : (Full).QueryLog)
    (slog : (duplexSpongeForwardOracle StmtIn U).QueryLog)
    (dlog : ambient.QueryLog) :
    taggedPrefixLogs plog (QueryLog.inr (slog.map forwardSpongeLogEntry) ++ QueryLog.inl dlog) =
      plog.publicQueries.map (false, ·) ++ taggedVerifierLog true slog dlog := by
  simp only [taggedPrefixLogs, taggedVerifierLog, QueryLog.inr, QueryLog.inl,
    List.map_append, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  rintro ⟨stmt | input, answer⟩ _ <;> rfl

section Extraction

open TraceTransform

variable {StmtOut : Type}
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
  {ProverOut WitOut :
    Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
  {WitIn DecodedWit : Type}

local notation "Output" =>
  (StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn)
local notation "Adversary" =>
  AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
    (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut
local notation "Answer" =>
  (StmtIn × (proof : Proof U δ schedule.toProtocol) × ProverOut (Sigma.mk proof ()))
local notation "Init" => (TrackedWordState.mk [] {} ∅ false : Tracked)
local notation "SpongeLog" => QueryLog (ambient + duplexSpongeOracle StmtIn U)

variable
  (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
  (E : Extractor.StraightLine
    (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
    (ProtocolSpec.narg (Path (saltedProtocol U δ schedule.toProtocol))) StmtIn WitIn
        (saltedFamily WitOut))

/-- The logged prover execution keeps the exact source log and the original DSFS log. -/
private def nativeLoggedProverRun
    (world : StatefulOracle.{0, 0, 0, 0} unifSpec ambient)
    (adv : Adversary) (a : world.State) :
    ProbComp ((Answer × (Full).QueryLog) ×
      LoggedTrackedState ambient StmtIn δ C world.State) :=
  (simulateQ (trackedTotalLoggedImpl C world (wordSampler C)) adv.nargProgram.withQueryLog).run
    ((a, Init), [])

/-- After a collision-free successful run, replay the verifier and read both logs from
the final native cache. The output decoder and the extractor run in the same ambient state. -/
private theorem nativeExtraction_readback
    (haligned : sc.ChallengesAligned) (hpos : ∀ q, 0 < (C).challengeSize q)
    (world : StatefulOracle.{0, 0, 0, 0} unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : Adversary) (a : world.State)
    (p : (Answer × (Full).QueryLog) × LoggedTrackedState ambient StmtIn δ C world.State)
    (hp : p ∈ support (nativeLoggedProverRun sc world adv a))
    (v : ((TranscriptAt plainRoles schedule.toProtocol p.1.1.2.1.2 × CanonicalDuplexSponge U) ×
      (Forward).QueryLog) × Tracked)
    (hv : v ∈ support ((simulateQ (trackedTotalImpl C (uniformWordSource C))
      (simulateQ forwardSpongeToFull
        (completeFromStart schedule.toProtocol C p.1.1.1 p.1.1.2.1.1 p.1.1.2.1.2).withQueryLog)).run
      p.2.1.2))
    (d : (Option StmtOut × ambient.QueryLog) × world.State)
    (hd : d ∈ support ((simulateQ world.impl
      (V.verify p.1.1.1 v.1.1.1.val).run.withQueryLog).run p.2.1.1))
    (hgood : traceExtractionGood sc v.2) :
    let x := p.1.1
    let vl : SpongeLog := QueryLog.inr (v.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
    (completeWith schedule.toProtocol x.2.1.2
      (fun q => (v.2.cache (x.1, x.2.1.1, q)).map Prod.fst) = some v.1.1.1) ∧
    (∀ k, (v.2.cache k).isSome ↔ k ∈ p.2.2.filterMap (sourceWordKey C) ++
      (schedule.pathNodes x.2.1.2).map (fun q => (x.1, x.2.1.1, q))) ∧
    ((simulateQ world.withImports.impl
      (nativeCacheExtractionTail sc D E (p.1, (d.1.1, vl)) v.2.cache)).run' d.2 =ᵈ
      keyedExtractionTail D E world x (saltedLog (decodedWordLog C p.2.2)) d.1
        (d.2, keyedCacheOf v.2.cache)) := by
  dsimp only
  let x := p.1.1
  let vl : SpongeLog := QueryLog.inr (v.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
  let log := taggedPrefixLogs p.1.2 vl
  obtain ⟨hcf, habort, hrecord⟩ := hgood
  have hz := tracked_dsfsLoggedPrefix_mem_support_of_split world V C adv (a, Init) p v d hp hv hd
  obtain ⟨history, hh, hvalid, htable, hocc, hfill⟩ :=
    trackedTotalGame_good_mem_historyCompletion schedule sc haligned world.impl
      (dsfsLoggedPrefix V C adv) a _ hz hcf habort
  have hlog := stoppedHistoryImpl_run_dsfsLoggedPrefix_occurrences C world.impl V adv
    (a, {}) (by trivial) _ hh
  change history.occurrences = (occurrenceTable log) ++ [] at hlog
  rw [List.append_nil] at hlog
  have hhistoryCF : history.table.CollisionFree := htable.symm ▸ hcf
  obtain ⟨hvld, hcover⟩ := hvalid.2 hhistoryCF
  have hrates : CacheRatesAgree C v.2.table v.2.cache := htable ▸
    fillHistories_cacheRatesAgree schedule sc haligned hvalid.1 hhistoryCF hvld hcover hfill
  have hdecode := fillHistories_cacheDecodes C hvld.keys hfill
  obtain ⟨⟨newer, hnewer⟩, hle, habortMono⟩ := trackedTotal_uniform_forward_run_mono C _ _ hv
  have hpreCF : p.2.1.2.table.CollisionFree := by
    rw [hnewer] at hcf
    exact hcf.of_append
  have hpreAbort : p.2.1.2.aborted = false := by
    cases he : p.2.1.2.aborted
    · rfl
    · rw [habortMono he] at habort
      cases habort
  have hpre := trackedLogged_good_run schedule sc haligned world (wordSampler C)
    adv.nargProgram.withQueryLog ((a, Init), []) p (LoggedWrapperValid.empty schedule sc)
    hpreCF hpreAbort hp
  obtain ⟨_, _, hreplay⟩ := trackedTotal_forward_replay C (uniformWordSource C)
    (completeFromStart schedule.toProtocol C x.1 x.2.1.1 x.2.1.2).withQueryLog p.2.1.2
    hpre.records hpre.fresh hv habort hcf
  have hplain := congrArg (Option.map Prod.fst) hreplay
  change Prod.fst <$> (simulateQ (spongeTableImpl v.2.table) _ : Option _) = _ at hplain
  have herase : Prod.fst <$>
      (completeFromStart schedule.toProtocol C x.1 x.2.1.1 x.2.1.2).withQueryLog = _ :=
    loggingOracle.fst_map_run_simulateQ _
  rw [← simulateQ_map, herase] at hplain
  have hview := completeWith_of_cacheRatesAgree schedule sc haligned hpos v.2.table v.2.cache
    hrates hdecode x.1 x.2.1.1 x.2.1.2 hplain
  obtain ⟨translated, htrace, _, hcache⟩ :=
    traceFromCache_fillHistories schedule sc haligned log history hvalid hhistoryCF hlog hfill
  have hall : SpongeTable.Records (occurrenceTable log) v.2.table := by
    rw [← hlog, hocc]
    exact hrecord
  obtain ⟨pLog, vLog, hptrace, hvtrace, hsplit, hplog⟩ :=
    trackedLogged_run_trace schedule sc haligned world (wordSampler C) adv.nargProgram
      ((a, Init), []) p (LoggedWrapperValid.empty schedule sc) hpreCF hpreAbort hp
      (occurrenceTable log) newer (hnewer ▸ hall) (hnewer ▸ hcf) v.2.cache hle vl htrace
  have htag : vl.map (true, ·) = taggedVerifierLog true v.1.2 d.1.2 := by
    have hs := taggedPrefixLogs_split ([] : (Full).QueryLog) v.1.2 d.1.2
    exact hs
  have hvlog := saltedLog_traceFromCache_verifierLog schedule sc haligned hpos
    hall hcf x.1 x.2.1.1 x.2.1.2 hreplay v.2.cache hrates hdecode true d.1.2
  rw [← htag] at hvlog
  rw [hvtrace, Option.map_some] at hvlog
  have hvlog := Option.some.inj hvlog
  have hpTag := traceFromCache_uniformTag C _ _ false _ hptrace
  have hvTag := traceFromCache_uniformTag C _ _ true _ hvtrace
  change decodedWordLog C p.2.2 = [] ++ pLog.map Prod.snd at hplog
  rw [List.nil_append] at hplog
  have hpkeys := translatedWordKeys_eq_sourceWordKeys C p.2.2 pLog hplog
  have hchallenge := (completeWith_eq_some_iff _ _ _ _).mp hview
  have hvkeys := traceFromCache_verifierLog schedule sc haligned hpos
    hall hcf x.1 x.2.1.1 x.2.1.2 hreplay v.2.cache hchallenge true d.1.2
  rw [← htag, hvtrace] at hvkeys
  have hvkeys := Option.some.inj hvkeys
  have htraceKeys : translated.filterMap translatedWordKey = p.2.2.filterMap (sourceWordKey C) ++
        (schedule.pathNodes x.2.1.2).map (fun q => (x.1, x.2.1.1, q)) := by
    rw [hsplit, List.filterMap_append, hpkeys, hvkeys, verifierTrace_filterMap_wordKeys]
    congr 1
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (fun q => (x.1, x.2.1.1, q)))
        ((schedule.challengeEntries_keys v.1.1.1.val).trans (congrArg _ v.1.1.1.property))
  have htc : translated = (pLog.map Prod.snd).map (false, ·) ++
      (vLog.map Prod.snd).map (true, ·) :=
    hsplit.trans (congrArg₂ List.append hpTag hvTag)
  have hcache' : translatedKeyedCache (saltedLog (pLog.map Prod.snd) ++
      saltedLog (vLog.map Prod.snd)) = keyedCacheOf v.2.cache := by
    rw [htc] at hcache
    simpa [List.filterMap_map, Function.comp_def] using hcache
  have htrace' := htrace.trans (congrArg some htc)
  refine ⟨hview, fun k => ?_, ?_⟩
  · rw [← htraceKeys]
    exact wordCache_isSome_iff_translatedWordKey _ _ (by
      rw [htc]
      simpa only [saltedLog, List.map_append, List.map_map, Function.comp_def] using hcache') k
  · change (simulateQ world.withImports.impl
      (extractionTailWithTranslation D E (p.1, (d.1.1, vl))
        (pure (traceFromCache C (occurrenceTable log) v.2.cache log)))).run' d.2 =ᵈ _
    have htail := run_nativeCacheExtractionTail_evalDistEq_keyed D E C world x p.1.2 vl d.1 d.2
      v.2.cache (pLog.map Prod.snd) (vLog.map Prod.snd) v.1.1.1 hcache' hview hvlog
    rw [htrace']
    rw [hplog]
    exact htail

/-- Outside collision and abort paths, the native extraction experiment is dominated by
the word game with the original prover log and the direct verifier decision. -/
theorem prEvent_trackedExtraction_le_nativeWordGame
    (haligned : sc.ChallengesAligned) (hpos : ∀ q, 0 < (C).challengeSize q)
    (world : StatefulOracle.{0, 0, 0, 0} unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : Adversary) (event : Output → Prop) :
    prEvent (world.init >>= fun a =>
      (simulateQ (gameImpl world.impl (trackedTotalImpl C (uniformWordSource C)))
        (dsfsLoggedPrefix V C adv)).run (a, Init) >>= fun z =>
      (fun outcome => event outcome ∧ traceExtractionGood sc z.2.2) <$>
        (simulateQ world.withImports.impl
          (nativeCacheExtractionTail sc D E z.1 z.2.2.cache)).run' z.2.1) ≤
    prEvent (event <$> nativeWordGameThen C world (wordSampler C) (nativeDirectLoggedPrefix V C adv)
      (nativeDirectExtractionPost D E world C)) := by
  have htarget := nativeWordGameThen_nativeDirectExtractionPost_evalDistEq D E world C
    (wordSampler C) V adv
  rw [htarget.prEvent_eq event]
  simp only [_root_.map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun a _ => ?_
  let start := (a, Init)
  have hlogged := run_tracked_dsfsLoggedPrefix_evalDistEq world V C adv start
  let L0 (z : ((Answer × (Full).QueryLog) × (Option StmtOut × SpongeLog)) ×
      (world.State × Tracked)) :=
    (fun outcome => event outcome ∧ traceExtractionGood sc z.2.2) <$>
      (simulateQ world.withImports.impl
        (nativeCacheExtractionTail sc D E z.1 z.2.2.cache)).run' z.2.1
  have hl := (hlogged.bind_left L0).prEvent_eq id
  simp only [LawfulFunctor.id_map] at hl
  rw [hl]
  dsimp only [L0]
  simp only [_root_.map_bind, bind_map_left, bind_assoc, LawfulMonad.pure_bind]
  have hprover := transformTotal_tracked_log_evalDistEq (δ := δ) C world (wordSampler C)
    adv.nargProgram.withQueryLog a
  have hnoLog : Prod.fst <$> adv.nargProgram.withQueryLog = adv.nargProgram :=
    loggingOracle.fst_map_run_simulateQ _
  have hunlog : transformTotal (δ := δ) C adv.nargProgram =
      Prod.fst <$> transformTotal (δ := δ) C adv.nargProgram.withQueryLog := by
    conv_lhs => rw [← hnoLog]
    simp only [transformTotal, simulateQ_map, StateT.run_map, Functor.map_map]
  have hmain := hprover.map (fun z => ((z.1.1.1, z.1.2), z.2))
  rw [hunlog, withQueryLog_map, simulateQ_map, StateT.run_map]
  simp only [Functor.map_map] at hmain ⊢
  let K0 (p : (Answer × QueryLog (unifSpec + (ambient + Word))) ×
      (world.State × (Word).QueryCache)) : ProbComp Prop := do
    let x := p.1.1
    let v ← (simulateQ (wordSampler C).withCaching (wordViewProgram C x.1 x.2.1)).run p.2.2
    let d ← (simulateQ world.impl (V.verify x.1 v.1.val).run.withQueryLog).run p.2.1
    event <$> keyedExtractionTail D E world x (saltedLog (decodedWordLog C p.1.2))
      d.1 (d.2, keyedCacheOf v.2)
  have hh := (hmain.bind_left K0).prEvent_eq id
  simp only [LawfulFunctor.id_map] at hh
  rw [hh]
  simp only [bind_map_left]
  dsimp only [K0]
  refine prEvent_bind_mono_of_support _ _ _ fun p hp => ?_
  let x := p.1.1
  let proverLog := saltedLog (decodedWordLog C p.2.2)
  let keys := p.2.2.filterMap (sourceWordKey C) ++
    (schedule.pathNodes x.2.1.2).map (fun q => (x.1, x.2.1.1, q))
  let G (view : TranscriptAt plainRoles schedule.toProtocol x.2.1.2)
      (cache : (Word).QueryCache) : ProbComp Prop := do
    let d ← (simulateQ world.impl (V.verify x.1 view.val).run.withQueryLog).run p.2.1.1
    event <$> keyedExtractionTail D E world x proverLog d.1 (d.2, keyedCacheOf cache)
  have hkeys : ∀ k, (p.2.1.2.cache k).isSome ∨
      k ∈ (schedule.pathNodes x.2.1.2).map (fun q => (x.1, x.2.1.1, q)) ↔ k ∈ keys := by
    intro k
    rw [trackedTotalLogged_run_empty_cache_isSome_iff C world (wordSampler C) _ a p hp]
    exact List.mem_append.symm
  let program := (completeFromStart schedule.toProtocol C x.1 x.2.1.1 x.2.1.2).withQueryLog
  let L (v : ((TranscriptAt plainRoles schedule.toProtocol x.2.1.2 × CanonicalDuplexSponge U) ×
      (Forward).QueryLog) × Tracked) : ProbComp Prop := do
    let d ← (simulateQ world.impl (V.verify x.1 v.1.1.1.val).run.withQueryLog).run p.2.1.1
    let vl : SpongeLog := QueryLog.inr (v.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
    (fun outcome => event outcome ∧ traceExtractionGood sc v.2) <$>
      (simulateQ world.withImports.impl (nativeCacheExtractionTail sc D E (p.1, (d.1.1, vl))
        v.2.cache)).run' d.2
  refine prEvent_trackedVerifier_le_wordView sc world (wordSampler C) x.1 x.2.1 p.2.1.1
    p.2.1.2 keys hkeys program L G ?_
  intro v hv
  dsimp only [L]
  by_cases hgood : traceExtractionGood sc v.2
  · let ambientDecision := (simulateQ world.impl
      (V.verify x.1 v.1.1.1.val).run.withQueryLog).run p.2.1.1
    obtain ⟨d, hd⟩ := OracleComp.support_nonempty ambientDecision
    obtain ⟨hview, hcache, _⟩ :=
      nativeExtraction_readback sc D E haligned hpos world V adv a p hp v hv d hd hgood
    rw [run_wordViewAndCacheProgram_of_cached C (wordSampler C) x.1 x.2.1 keys v.2.cache
      v.1.1.1 hview hcache, LawfulMonad.pure_bind]
    simp only [hgood, and_true]
    unfold G
    refine le_of_eq (prEvent_bind_congr_of_support _ _ _ fun d' hd' => ?_)
    have h := (nativeExtraction_readback sc D E haligned hpos world V adv a p hp
      v hv d' hd' hgood).2.2.prEvent_eq event
    simpa only [prEvent_map, Function.comp_def, id_eq] using h
  · rw [← _root_.map_bind, (prEvent_eq_zero_iff _ _).2 (fun _ _ h => hgood h.2)]
    exact zero_le

end Extraction

end Interactive.DuplexSponge
