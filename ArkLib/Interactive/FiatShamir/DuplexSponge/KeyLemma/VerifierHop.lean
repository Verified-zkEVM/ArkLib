/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeExtractionDirect
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.Canonical
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.WordGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.PartialRun
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.TotalVariation
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.NativeCollision
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionQueryBound

/-!
# The canonical verifier hop for duplex-sponge Fiat–Shamir

On a collision-free branch, the partial wrapper and the direct canonical verifier read the
same decoded verifier messages from the word cache. The resulting good subdistribution
retains the statement, proof, prover output, verdict, and both chronological public logs.

## Main results

* `ofReal_discreteTVDist_wordHybrid_directWordGameThen_le` bounds the verifier hop for any
  word sampler supported by uniform encoded words.
* `ofReal_discreteTVDist_hyb3_hyb4_le` gives the joint bound for Hyb₃ and Hyb₄.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Claim 5.24.
-/

@[expose] public section
namespace Interactive.DuplexSponge

section SamplerSupport

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open D2SQuery

/-- Pointwise inclusion of supports for the stateful query steps lifts to any adaptive program. -/
private theorem support_simulateQ_run_mono {κ α σ : Type} {spec : OracleSpec κ}
    (lhs rhs : QueryImpl spec (StateT σ ProbComp))
    (h : ∀ q s, support ((lhs q).run s) ⊆ support ((rhs q).run s))
    (program : OracleComp spec α) (s : σ) :
    support ((simulateQ lhs program).run s) ⊆ support ((simulateQ rhs program).run s) := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz ⊢
    obtain ⟨⟨ans, s'⟩, hstep, hrest⟩ := hz
    exact ⟨⟨ans, s'⟩, h q s hstep, ih ans s' hrest⟩

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : ProtocolSpec}
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)]
  (codec : Codec protocol U)

local notation "Words" => challengeWordSpec StmtIn U δ codec
local notation "Full" => unifSpec + (ambient + Words)
local notation "Public" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- Every encoded verifier message sampled by the decoder-fiber sampler is also in the
support of uniform word sampling. -/
private theorem challengeSampler_support_subset_wordSampler [Fintype U]
    [∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol))]
    (q : (Words).Domain) :
    support (challengeSampler codec q) ⊆ support (wordSampler codec q) := by
  intro z hz
  simp only [challengeSampler, QueryImpl.mk_apply, mem_support_bind_iff] at hz
  obtain ⟨decision, _, word, _, he⟩ := hz
  have heq := eq_of_mem_support_pure he
  subst z
  change (decision, word.1) ∈ support (($ᵗ (Vector U (codec.challengeSize q.2.2)) : ProbComp _) >>=
    fun w => pure (codec.decode q.2.2 w, w))
  rw [mem_support_bind_iff]
  refine ⟨word.1, ?_, ?_⟩
  · exact mem_support_uniformSample _
  · rw [word.2]
    simp

private theorem withCaching_support_mono {κ : Type} {spec : OracleSpec κ} [DecidableEq κ]
    (lhs rhs : QueryImpl spec ProbComp) (h : ∀ q, support (lhs q) ⊆ support (rhs q))
    (q : κ) (c : spec.QueryCache) :
    support ((lhs.withCaching q).run c) ⊆ support ((rhs.withCaching q).run c) := by
  cases hq : c q with
  | none =>
    rw [QueryImpl.withCaching_run_none _ hq, QueryImpl.withCaching_run_none _ hq]
    simp only [_root_.support_map]
    exact Set.image_mono (h q)
  | some x =>
    rw [QueryImpl.withCaching_run_some _ hq, QueryImpl.withCaching_run_some _ hq]

omit [SpongeSize U] [SpongeUnit U] in
/-- Switching the word law preserves the support inclusion through a cached source call. -/
private theorem rawCachedWordSource_support
    (sampler : QueryImpl Words ProbComp)
    (h : ∀ q, support (sampler q) ⊆ support (wordSampler codec q))
    (q : ((Words) + unifSpec).Domain)
    (c : (Words).QueryCache) :
    support ((rawCachedWordSource codec sampler q).run c) ⊆
      support ((rawCachedWordSource codec (wordSampler codec) q).run c) := by
  rcases q with key | coin
  · exact withCaching_support_mono _ _ h key c
  · exact le_rfl

omit [SpongeSize U] [SpongeUnit U] in
/-- The ambient world and its cache preserve the same inclusion on their source interface. -/
private theorem cachedWordSourceImpl_support (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl Words ProbComp)
    (h : ∀ q, support (sampler q) ⊆ support (wordSampler codec q))
    (q : (Full).Domain) (s : world.State × (Words).QueryCache) :
    support ((cachedWordSourceImpl codec world sampler q).run s) ⊆
      support ((cachedWordSourceImpl codec world (wordSampler codec) q).run s) := by
  rcases q with coin | q | key
  · exact le_rfl
  · exact le_rfl
  · rcases s with ⟨a, c⟩
    simp only [cachedWordSourceImpl, QueryImpl.mk_apply, StateT.run_mk, _root_.support_map]
    exact Set.image_mono
      (withCaching_support_mono _ _ h key c)

/-- The total native tracker records the same possible states when using the larger word law. -/
private theorem trackedTotalImpl_support
    (sampler : QueryImpl Words ProbComp)
    (h : ∀ q, support (sampler q) ⊆ support (wordSampler codec q))
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (s : TrackedWordState StmtIn U δ codec) :
    support ((trackedTotalImpl codec (rawCachedWordSource codec sampler) q).run s) ⊆
      support ((trackedTotalImpl codec
        (rawCachedWordSource codec (wordSampler codec)) q).run s) := by
  simp only [trackedTotalImpl, cachedTotalImpl, QueryImpl.mk_apply, StateT.run_mk,
    _root_.support_map, Set.image_image]
  exact Set.image_mono (support_simulateQ_run_mono _ _ (rawCachedWordSource_support codec sampler h)
    ((totalImpl codec q).run ⟨s.wrapper, s.aborted⟩) s.cache)

/-- The logged tracker preserves the inclusion jointly with its chronological source log. -/
private theorem trackedTotalLoggedImpl_support (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl Words ProbComp)
    (h : ∀ q, support (sampler q) ⊆ support (wordSampler codec q))
    (q : (Public).Domain) (s : LoggedTrackedState ambient StmtIn δ codec world.State) :
    support ((trackedTotalLoggedImpl codec world sampler q).run s) ⊆
      support ((trackedTotalLoggedImpl codec world (wordSampler codec) q).run s) := by
  simp only [trackedTotalLoggedImpl, QueryImpl.mk_apply, StateT.run_mk, _root_.support_map]
  apply Set.image_mono
  simp only [loggedTotalImpl, QueryImpl.mk_apply, StateT.run_mk, LawfulMonad.bind_pure_comp,
    _root_.support_map]
  exact Set.image_mono (support_simulateQ_run_mono _ _
    (cachedWordSourceImpl_support codec world sampler h) (((totalHandler codec) q).run
    (projectLoggedTracked codec s).1).withQueryLog (projectLoggedTracked codec s).2.1)

end SamplerSupport

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens D2SQuery

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]
  {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ n, SampleableType (Vector U n)]

variable (codec : Codec protocol U)
local notation "Word" => challengeWordSpec StmtIn U δ codec
local notation "Forward" => duplexSpongeForwardOracle StmtIn U
local notation "Full" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)
local notation "Tracked" => TrackedWordState StmtIn U δ codec

open TraceTransform

section Replay

variable {StmtOut : Type}
  {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}

local notation "Adversary" =>
  AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
    (ProtocolSpec.narg (Proof U δ protocol)) ProverOut
local notation "Answer" =>
  (StmtIn × (proof : Proof U δ protocol) × ProverOut (Sigma.mk proof ()))
local notation "Init" => (TrackedWordState.mk [] {} ∅ false : Tracked)
local notation "SpongeLog" => QueryLog (ambient + duplexSpongeOracle StmtIn U)

/-- The logged prover execution keeps the exact source log and the original DSFS log. -/
private def sampledLoggedProverRun
    (world : StatefulOracle.{0, 0, 0, 0} unifSpec ambient)
    (sampler : QueryImpl Word ProbComp) (adv : Adversary) (a : world.State) :
    ProbComp ((Answer × (Full).QueryLog) ×
      LoggedTrackedState ambient StmtIn δ codec world.State) :=
  (simulateQ (trackedTotalLoggedImpl codec world sampler) adv.nargProgram.withQueryLog).run
    ((a, Init), [])

/-- On a collision-free successful branch, the final word cache determines the verifier
view, and reading the recorded rounds yields the canonical verifier log. -/
private theorem nativeHybrid_readback
    (haligned : codec.ChallengesAligned) (hpos : ∀ q, 0 < codec.challengeSize q)
    (world : StatefulOracle.{0, 0, 0, 0} unifSpec ambient)
    (sampler : QueryImpl Word ProbComp)
    (hsampler : ∀ q, support (sampler q) ⊆ support (wordSampler codec q))
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) (a : world.State)
    (p : (Answer × (Full).QueryLog) × LoggedTrackedState ambient StmtIn δ codec world.State)
    (hp : p ∈ support (sampledLoggedProverRun codec world sampler adv a))
    (v : ((TranscriptAt plainRoles protocol p.1.1.2.1.2 × CanonicalDuplexSponge U) ×
      (Forward).QueryLog) × Tracked)
    (hv : v ∈ support ((simulateQ (trackedTotalImpl codec (rawCachedWordSource codec sampler))
      (simulateQ forwardSpongeToFull
        (completeFromStart protocol codec p.1.1.1 p.1.1.2.1.1 p.1.1.2.1.2).withQueryLog)).run
      p.2.1.2))
    (d : (Option StmtOut × ambient.QueryLog) × world.State)
    (hd : d ∈ support ((simulateQ world.impl
      (V.verify p.1.1.1 v.1.1.1.1).run.withQueryLog).run p.2.1.1))
    (hgood : traceExtractionGood codec v.2) :
    let x := p.1.1
    let vl : SpongeLog := QueryLog.inr (v.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
    (completeWith protocol x.2.1.2
      (fun q => (v.2.cache (x.1, x.2.1.1, q)).map Prod.fst) = some v.1.1.1) ∧
    (∀ k, (v.2.cache k).isSome ↔ k ∈ p.2.2.filterMap (sourceWordKey codec) ++
      (pathNodes protocol x.2.1.2).map (fun q => (x.1, x.2.1.1, q))) ∧
    SpongeTable.Records (occurrenceTable (taggedPrefixLogs p.1.2 vl)) v.2.table ∧
    (traceFromCache codec (occurrenceTable (taggedPrefixLogs p.1.2 vl)) v.2.cache
        (vl.map (false, ·))).map (saltedLog ∘ List.map Prod.snd) =
      some (FiatShamir.verifierLog x.1
        (TranscriptAt.prepend (a := .message (Vector U δ))
          (rest := fun _ => protocol) x.2.1.1 v.1.1.1) d.1.2) := by
  let : DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol)) := Classical.decEq _
  dsimp only
  let x := p.1.1
  let vl : SpongeLog := QueryLog.inr (v.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
  let log := taggedPrefixLogs p.1.2 vl
  obtain ⟨hcf, habort, hrecord⟩ := hgood
  have hp' : p ∈ support (sampledLoggedProverRun codec world (wordSampler codec) adv a) :=
    support_simulateQ_run_mono _ _ (trackedTotalLoggedImpl_support codec world sampler hsampler)
      _ _ hp
  have hv' : v ∈ support ((simulateQ (trackedTotalImpl codec (uniformWordSource codec))
      (simulateQ forwardSpongeToFull
        (completeFromStart protocol codec x.1 x.2.1.1 x.2.1.2).withQueryLog)).run
      p.2.1.2) :=
    support_simulateQ_run_mono _ _ (trackedTotalImpl_support codec sampler hsampler) _ _ hv
  have hz := tracked_dsfsLoggedPrefix_mem_support_of_split world V codec adv (a, Init) p v d
    hp' hv' hd
  obtain ⟨history, hh, hvalid, htable, hocc, hfill⟩ :=
    trackedTotalGame_good_mem_historyCompletion codec haligned world.impl
      (dsfsLoggedPrefix V codec adv) a _ hz hcf habort
  have hlog := stoppedHistoryImpl_run_dsfsLoggedPrefix_occurrences codec world.impl V adv
    (a, {}) (by trivial) _ hh
  change history.occurrences = (occurrenceTable log) ++ [] at hlog
  rw [List.append_nil] at hlog
  have hhistoryCF : history.table.CollisionFree := htable.symm ▸ hcf
  obtain ⟨hvld, hcover⟩ := hvalid.2 hhistoryCF
  have hrates : CacheRatesAgree codec v.2.table v.2.cache := htable ▸
    fillHistories_cacheRatesAgree codec haligned hvalid.1 hhistoryCF hvld hcover hfill
  have hdecode := fillHistories_cacheDecodes codec hvld.keys hfill
  obtain ⟨⟨newer, hnewer⟩, hle, habortMono⟩ := trackedTotal_uniform_forward_run_mono codec _ _ hv'
  have hpreCF : p.2.1.2.table.CollisionFree := by
    rw [hnewer] at hcf
    exact hcf.of_append
  have hpreAbort : p.2.1.2.aborted = false := by
    cases he : p.2.1.2.aborted
    · rfl
    · rw [habortMono he] at habort
      cases habort
  have hpre := trackedLogged_good_run codec haligned world (wordSampler codec)
    adv.nargProgram.withQueryLog ((a, Init), []) p (LoggedWrapperValid.empty codec)
    hpreCF hpreAbort hp'
  obtain ⟨_, _, hreplay⟩ := trackedTotal_forward_replay codec (uniformWordSource codec)
    (completeFromStart protocol codec x.1 x.2.1.1 x.2.1.2).withQueryLog p.2.1.2
    hpre.records hpre.fresh hv' habort hcf
  have hplain := congrArg (Option.map Prod.fst) hreplay
  change Prod.fst <$> (simulateQ (spongeTableImpl v.2.table) _ : Option _) = _ at hplain
  have herase : Prod.fst <$>
      (completeFromStart protocol codec x.1 x.2.1.1 x.2.1.2).withQueryLog = _ :=
    loggingOracle.fst_map_run_simulateQ _
  rw [← simulateQ_map, herase] at hplain
  have hview := Codec.completeWith_of_cacheRatesAgree codec haligned hpos v.2.table v.2.cache
    hrates hdecode x.1 x.2.1.1 x.2.1.2 hplain
  obtain ⟨translated, htrace, _, hcache⟩ :=
    traceFromCache_fillHistories codec haligned log history hvalid hhistoryCF hlog hfill
  have hall : SpongeTable.Records (occurrenceTable log) v.2.table := by
    rw [← hlog, hocc]
    exact hrecord
  obtain ⟨pLog, vLog, hptrace, hvtrace, hsplit, hplog⟩ :=
    trackedLogged_run_trace codec haligned world (wordSampler codec) adv.nargProgram
      ((a, Init), []) p (LoggedWrapperValid.empty codec) hpreCF hpreAbort hp'
      (occurrenceTable log) newer (hnewer ▸ hall) (hnewer ▸ hcf) v.2.cache hle vl htrace
  have htag : vl.map (true, ·) = taggedVerifierLog true v.1.2 d.1.2 := by
    have hs := taggedPrefixLogs_split ([] : (Full).QueryLog) v.1.2 d.1.2
    exact hs
  have hvlog := saltedLog_traceFromCache_verifierLog codec haligned hpos
    hall hcf x.1 x.2.1.1 x.2.1.2 hreplay v.2.cache hrates hdecode false d.1.2
  have hpTag := traceFromCache_uniformTag codec _ _ false _ hptrace
  have hvTag := traceFromCache_uniformTag codec _ _ true _ hvtrace
  change decodedWordLog codec p.2.2 = [] ++ pLog.map Prod.snd at hplog
  rw [List.nil_append] at hplog
  have hpkeys := translatedWordKeys_eq_sourceWordKeys codec p.2.2 pLog hplog
  have hchallenge := (completeWith_eq_some_iff _ _ _ _).mp hview
  have hvkeys := traceFromCache_verifierLog codec haligned hpos
    hall hcf x.1 x.2.1.1 x.2.1.2 hreplay v.2.cache hchallenge true d.1.2
  rw [← htag, hvtrace] at hvkeys
  have hvkeys := Option.some.inj hvkeys
  have htraceKeys : translated.filterMap translatedWordKey = p.2.2.filterMap (sourceWordKey codec)
        ++ (pathNodes protocol x.2.1.2).map (fun q => (x.1, x.2.1.1, q)) := by
    rw [hsplit, List.filterMap_append, hpkeys, hvkeys, verifierTrace_filterMap_wordKeys]
    congr 1
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (fun q => (x.1, x.2.1.1, q)))
        ((challengeEntries_keys protocol v.1.1.1.1).trans (congrArg _ v.1.1.1.2))
  have htc : translated = (pLog.map Prod.snd).map (false, ·) ++
      (vLog.map Prod.snd).map (true, ·) :=
    hsplit.trans (congrArg₂ List.append hpTag hvTag)
  have hcache' : translatedKeyedCache (saltedLog (pLog.map Prod.snd) ++
      saltedLog (vLog.map Prod.snd)) = keyedCacheOf v.2.cache := by
    rw [htc] at hcache
    simpa [List.filterMap_map, Function.comp_def] using hcache
  have htrace' := htrace.trans (congrArg some htc)
  refine ⟨hview, fun k => ?_, hall, ?_⟩
  · rw [← htraceKeys]
    exact wordCache_isSome_iff_translatedWordKey _ _ (by
      rw [htc]
      simpa only [saltedLog, List.map_append, List.map_map, Function.comp_def] using hcache') k
  · have hf : vl.map (false, ·) = taggedVerifierLog false v.1.2 d.1.2 := by
      simp only [vl, taggedVerifierLog, QueryLog.inr, QueryLog.inl, List.map_append,
        List.map_map, Function.comp_def]
      congr 1
      apply List.map_congr_left
      rintro ⟨stmt | input, ans⟩ _ <;> rfl
    change (traceFromCache codec (occurrenceTable log) v.2.cache (vl.map (false, ·))).map _ = _
    rw [hf]
    exact hvlog

end Replay

section LoggedVerifier

variable {StmtOut : Type}
  {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
local notation "Adversary" => AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
    (ProtocolSpec.narg (Proof U δ protocol)) ProverOut
local notation "Answer" =>
  (StmtIn × (proof : Proof U δ protocol) × ProverOut (Sigma.mk proof ()))
local notation "Init" => (TrackedWordState.mk [] {} ∅ false : Tracked)
local notation "SpongeLog" => QueryLog (ambient + duplexSpongeOracle StmtIn U)
local notation "Output" => KeyLemma.Output ambient StmtIn StmtOut U δ protocol ProverOut
local notation "LiftedLog" => QueryLog Full
local notation "TrackedState" τ => LoggedTrackedState ambient StmtIn δ codec τ

private def verifierProgram
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (x : Answer) : OracleComp Full (Option StmtOut) :=
  let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) := ⟨x.2.1, ()⟩
  liftComp (((Verifier.duplexSpongeFiatShamir V codec δ).verify x.1 tr).run) Full

private theorem run_verifierProgram_withQueryLog_eq_split
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (x : Answer) (start : world.State × Tracked) :
    let spongeImpl := trackedTotalImpl codec (rawCachedWordSource codec sampler)
    (simulateQ (gameImpl world.impl spongeImpl) (verifierProgram codec V x).withQueryLog).run
      start =
      (do
        let v ← (simulateQ spongeImpl (simulateQ forwardSpongeToFull
          (completeFromStart protocol codec x.1 x.2.1.1 x.2.1.2).withQueryLog)).run start.2
        let d ← (simulateQ world.impl (V.verify x.1 v.1.1.1.1).run.withQueryLog).run start.1
        let log : SpongeLog := QueryLog.inr (v.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
        pure ((d.1.1, QueryLog.inr log), (d.2, v.2))) := by
  intro impl
  unfold verifierProgram
  simp only [withQueryLog_liftComp_right, simulateQ_map, StateT.run_map]
  rw [duplexSpongeFiatShamir_verify_run_eq_completeFromStart V codec x.1 x.2.1,
    withQueryLog_bind, withQueryLog_liftComp_right, withQueryLog_forwardSpongeToFull]
  simp only [withQueryLog_liftComp_left, liftComp_bind, liftComp_map, bind_map_left,
    Functor.map_map, Prod.map, id_eq, simulateQ_bind, StateT.run_bind]
  rw [liftComp_liftComp (spec₁ := duplexSpongeOracle StmtIn U)
    (spec₂ := ambient + duplexSpongeOracle StmtIn U) (spec₃ := Full)
    (i₁₂ := inferInstance) (i₂₃ := inferInstance) (i₁₃ := inferInstance)
    (fun _ => rfl), run_liftComp_sponge]
  simp only [bind_map_left, _root_.map_bind]
  apply bind_congr
  rintro ⟨⟨v, slog⟩, sf⟩
  dsimp only
  rw [liftComp_liftComp (spec₁ := ambient)
    (spec₂ := ambient + duplexSpongeOracle StmtIn U) (spec₃ := Full)
    (i₁₂ := inferInstance) (i₂₃ := inferInstance) (i₁₃ := inferInstance)
    (fun _ => rfl), simulateQ_map, StateT.run_map, run_liftComp_ambient]
  simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]

private def nativeVerifierRun
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (x : Answer) (start : TrackedState(world.State)) :
    ProbComp ((Option StmtOut × LiftedLog) × TrackedState(world.State)) :=
  (simulateQ (trackedTotalLoggedImpl codec world sampler)
    (verifierProgram codec V x).withQueryLog).run start

private def nativeJointRun
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) : ProbComp (((Answer × LiftedLog) × TrackedState(world.State)) ×
      ((Option StmtOut × LiftedLog) × TrackedState(world.State))) := do
  let a ← world.init
  let p ← sampledLoggedProverRun codec world sampler adv a
  let v ← nativeVerifierRun codec world sampler V p.1.1 (p.2.1, [])
  pure (p, v)

open TraceTransform

local notation "ProverRun" w => (Answer × LiftedLog) × TrackedState w
local notation "VerifierRun" w => (Option StmtOut × LiftedLog) × TrackedState w

private def nativeJointObserve {σ : Type} (z : (ProverRun σ) × (VerifierRun σ)) : Option Output :=
  let p := z.1.1.1
  some ⟨p.1, p.2.1, p.2.2, z.2.1.1,
    saltedLog (decodedWordLog codec z.1.2.2), saltedLog (decodedWordLog codec z.2.2.2)⟩

private def verifierBad {σ : Type} (z : (ProverRun σ) × (VerifierRun σ)) : Prop :=
  ¬ z.2.2.1.2.table.CollisionFree ∨ z.2.2.1.2.aborted = true

private theorem nativeVerifier_noAbort_readback
    (haligned : codec.ChallengesAligned) (hpos : ∀ q, 0 < codec.challengeSize q)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl Word ProbComp)
    (hsampler : ∀ q, support (sampler q) ⊆ support (wordSampler codec q))
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) (a : world.State)
    (p : ProverRun(world.State))
    (hp : p ∈ support (sampledLoggedProverRun codec world sampler adv a))
    (r : VerifierRun(world.State))
    (hr : r ∈ support (nativeVerifierRun codec world sampler V p.1.1 (p.2.1, [])))
    (hgood : ¬ verifierBad codec (p, r)) :
    (traceFromCache codec (occurrenceTable (taggedPrefixLogs p.1.2 r.1.2.publicQueries))
      r.2.1.2.cache (r.1.2.publicQueries.map (false, ·))).map (saltedLog ∘ List.map Prod.snd) =
      some (saltedLog (decodedWordLog codec r.2.2)) := by
  let x := p.1.1
  obtain ⟨hcf, habort⟩ := not_or.mp hgood
  have hcf := not_not.mp hcf
  have habort : r.2.1.2.aborted = false := Bool.eq_false_iff.mpr habort
  let p0 := (p.2.1, ([] : QueryLog (unifSpec + (ambient + Word))))
  obtain ⟨⟨newer, hnewer⟩, _, hpersist⟩ :=
    trackedLogged_run_mono codec world sampler _ p0 r hr
  have hpreCF : p.2.1.2.table.CollisionFree := by
    rw [hnewer] at hcf
    exact hcf.of_append
  have hpreAbort : p.2.1.2.aborted = false := Bool.eq_false_iff.mpr fun h => by
    rw [hpersist h] at habort
    contradiction
  have hpre := trackedLogged_good_run codec haligned world sampler
    adv.nargProgram.withQueryLog ((a, Init), []) p (LoggedWrapperValid.empty codec)
    hpreCF hpreAbort hp
  have hpost := trackedLogged_good_run codec haligned world sampler
    (verifierProgram codec V x).withQueryLog p0 r hpre hcf habort hr
  have hforget := trackedTotalLogged_forget_evalDistEq codec world sampler
    (verifierProgram codec V x).withQueryLog p0
  have hr' : (r.1, r.2.1) ∈ support
      ((simulateQ (gameImpl world.impl (trackedTotalImpl codec (rawCachedWordSource codec
          sampler))) (verifierProgram codec V x).withQueryLog).run p.2.1) := by
    rw [support_eq_of_evalDistEq hforget, _root_.support_map]
    exact ⟨r, hr, rfl⟩
  rw [run_verifierProgram_withQueryLog_eq_split codec world sampler V x p.2.1] at hr'
  simp only [mem_support_bind_iff, mem_support_pure_iff] at hr'
  obtain ⟨v, hv, d, hd, he⟩ := hr'
  let vl : SpongeLog := QueryLog.inr (v.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
  have hvstate : v.2 = r.2.1.2 := congrArg (Prod.snd ∘ Prod.snd) he.symm
  have hvlog : r.1.2.publicQueries = vl := by
    simpa only [Function.comp_def, QueryLog.publicQueries, QueryLog.snd_inr] using
      congrArg (QueryLog.publicQueries ∘ Prod.snd ∘ Prod.fst) he
  obtain ⟨_, _, hrecords, hcanon⟩ :=
    nativeHybrid_readback codec haligned hpos world sampler hsampler V adv a p hp v hv d hd
      ⟨hvstate ▸ hcf, hvstate ▸ habort, hvstate ▸ hpost.records⟩
  let all := occurrenceTable (taggedPrefixLogs p.1.2 r.1.2.publicQueries)
  let trace := traceFromCache codec all r.2.1.2.cache (r.1.2.publicQueries.map (false, ·))
  have hcanon' : trace.map (saltedLog ∘ List.map Prod.snd) =
      some (FiatShamir.verifierLog x.1
        (TranscriptAt.prepend (a := .message (Vector U δ))
          (rest := fun _ => protocol) x.2.1.1 v.1.1.1) d.1.2) := by
    dsimp only [trace, all]
    rw [hvlog, ← hvstate]
    exact hcanon
  obtain ⟨t, ht⟩ : ∃ t, trace = some t := by
    cases he : trace with
    | none => rw [he] at hcanon'; contradiction
    | some t => exact ⟨t, rfl⟩
  have hrec : all.Records r.2.1.2.table := by
    dsimp only [all]
    rw [hvlog, ← hvstate]
    exact hrecords
  have htrace : traceFromCache codec all r.2.1.2.cache
      (r.1.2.publicQueries.map (false, ·) ++ ([] : SpongeLog).map (true, ·)) = some t := by
    simpa only [List.map_nil, List.append_nil] using ht
  obtain ⟨pLog, vLog, hpt, _, _, hs⟩ := trackedLogged_run_trace codec haligned world
    sampler (verifierProgram codec V x) p0 r hpre hcf habort hr all []
    (by simpa only [List.nil_append] using hrec) (by simpa only [List.nil_append] using hcf)
    r.2.1.2.cache le_rfl [] htrace
  change decodedWordLog codec r.2.2 = [] ++ pLog.map Prod.snd at hs
  rw [List.nil_append] at hs
  change trace = some pLog at hpt
  change trace.map _ = _
  rw [hpt, Option.map_some, hs]
  rfl

local notation "CanonicalLog" =>
  QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))

private def verifierLogReadback {σ : Type} (p : ProverRun σ) (v : (Option StmtOut × LiftedLog) ×
    (σ × Tracked)) : CanonicalLog :=
  let entries := v.1.2.publicQueries.map (false, ·)
  let all := occurrenceTable (taggedPrefixLogs p.1.2 v.1.2.publicQueries)
  ((traceFromCache codec all v.2.2.cache entries).map (saltedLog ∘ List.map Prod.snd)).getD []

private def canonicalWordVerifier
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (x : Answer) (plog : CanonicalLog) (a : world.State) (cache : (Word).QueryCache) :
    ProbComp (Option Output) := do
  let v ← (simulateQ sampler.withCaching (wordViewProgram codec x.1 x.2.1)).run cache
  let d ← (simulateQ world.impl (V.verify x.1 v.1.1).run.withQueryLog).run a
  let view := TranscriptAt.prepend (a := .message (Vector U δ))
    (rest := fun _ => protocol) x.2.1.1 v.1
  pure (some ⟨x.1, x.2.1, x.2.2, d.1.1, plog, FiatShamir.verifierLog x.1 view d.1.2⟩)

private theorem prEvent_nativeVerifier_good_le_canonical
    (haligned : codec.ChallengesAligned) (hpos : ∀ q, 0 < codec.challengeSize q)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl Word ProbComp)
    (hsampler : ∀ q, support (sampler q) ⊆ support (wordSampler codec q))
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) (a : world.State)
    (p : ProverRun(world.State))
    (hp : p ∈ support (sampledLoggedProverRun codec world sampler adv a))
    (event : Option Output → Prop) :
    prEvent ((fun r => event (nativeJointObserve codec (p, r)) ∧ ¬verifierBad codec (p, r)) <$>
      nativeVerifierRun codec world sampler V p.1.1 (p.2.1, [])) ≤
    prEvent (event <$> canonicalWordVerifier codec world sampler V p.1.1
      (saltedLog (decodedWordLog codec p.2.2)) p.2.1.1 p.2.1.2.cache) := by
  let x := p.1.1
  let plog := saltedLog (decodedWordLog codec p.2.2)
  let read (r : (Option StmtOut × LiftedLog) × (world.State × Tracked)) :=
    some (⟨x.1, x.2.1, x.2.2, r.1.1, plog, verifierLogReadback codec p r⟩ : Output)
  let candidate (r : (Option StmtOut × LiftedLog) × (world.State × Tracked)) :=
    event (read r) ∧ ¬(¬r.2.2.table.CollisionFree ∨ r.2.2.aborted = true)
  let vRun := nativeVerifierRun codec world sampler V x (p.2.1, [])
  have hgoodEvent := prEvent_congr_of_support vRun
    (fun r => event (nativeJointObserve codec (p, r)) ∧ ¬verifierBad codec (p, r))
    (fun r => candidate (r.1, r.2.1)) (fun r hr => by
      by_cases hg : ¬verifierBad codec (p, r)
      · have he := nativeVerifier_noAbort_readback codec haligned hpos world sampler hsampler
          V adv a p hp r hr hg
        dsimp only [candidate, read, verifierLogReadback, Prod.fst, Prod.snd]
        rw [he]
        rfl
      · change (_ ∧ ¬verifierBad codec (p, r)) ↔ (_ ∧ ¬verifierBad codec (p, r))
        simp [hg])
  rw [hgoodEvent]
  have hforget := (trackedTotalLogged_forget_evalDistEq codec world sampler
    (verifierProgram codec V x).withQueryLog (p.2.1, [])).prEvent_eq candidate
  simp only [prEvent_map, Prod.map, id_eq] at hforget
  dsimp only [vRun, nativeVerifierRun]
  rw [← hforget, run_verifierProgram_withQueryLog_eq_split codec world sampler V x]
  let source := rawCachedWordSource codec sampler
  let keys := p.2.2.filterMap (sourceWordKey codec) ++
    (pathNodes protocol x.2.1.2).map (fun q => (x.1, x.2.1.1, q))
  have hkeys : ∀ k, (p.2.1.2.cache k).isSome ∨
      k ∈ (pathNodes protocol x.2.1.2).map (fun q => (x.1, x.2.1.1, q)) ↔ k ∈ keys := by
    intro k
    rw [trackedTotalLogged_run_empty_cache_isSome_iff codec world sampler _ a p hp]
    exact List.mem_append.symm
  let program := (completeFromStart protocol codec x.1 x.2.1.1 x.2.1.2).withQueryLog
  let phase (view : TranscriptAt plainRoles protocol x.2.1.2) :=
    (simulateQ world.impl (V.verify x.1 view.1).run.withQueryLog).run p.2.1.1
  let make (v : TranscriptAt plainRoles protocol x.2.1.2)
      (d : Option StmtOut × ambient.QueryLog) :=
    let view := TranscriptAt.prepend (a := .message (Vector U δ))
      (rest := fun _ => protocol) x.2.1.1 v
    some (⟨x.1, x.2.1, x.2.2, d.1, plog, FiatShamir.verifierLog x.1 view d.2⟩ : Output)
  let G (view : TranscriptAt plainRoles protocol x.2.1.2) (_ : (Word).QueryCache) :=
    (fun d => event (make view d.1)) <$> phase view
  let L (v : ((TranscriptAt plainRoles protocol x.2.1.2 × CanonicalDuplexSponge U) ×
      (Forward).QueryLog) × Tracked) :=
    (fun d =>
      let log := QueryLog.inr (v.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
      candidate ((d.1.1, QueryLog.inr log), (d.2, v.2))) <$> phase v.1.1.1
  simp only [canonicalWordVerifier, _root_.map_bind, LawfulApplicative.map_pure]
  have hmain := prEvent_trackedVerifier_le_wordView codec world sampler x.1 x.2.1 p.2.1.1
    p.2.1.2 keys hkeys program L G ?_
  · simpa only [L, G, phase, make, plog, program, map_eq_pure_bind, bind_assoc,
      LawfulMonad.pure_bind] using hmain
  intro v hv
  by_cases hg : v.2.table.CollisionFree ∧ v.2.aborted = false
  · have hv' := support_simulateQ_run_mono _ _ (trackedTotalImpl_support codec sampler hsampler)
      _ _ hv
    obtain ⟨⟨newer, hnewer⟩, _, hpersist⟩ := trackedTotal_uniform_forward_run_mono codec program
      p.2.1.2 hv'
    have hpreCF : p.2.1.2.table.CollisionFree := by
      have hf := hg.1
      rw [hnewer] at hf
      exact hf.of_append
    have hpreAbort : p.2.1.2.aborted = false := Bool.eq_false_iff.mpr fun ha => by
      have he := hg.2
      rw [hpersist ha] at he
      contradiction
    have hpre := trackedLogged_good_run codec haligned world sampler
      adv.nargProgram.withQueryLog ((a, Init), []) p (LoggedWrapperValid.empty codec)
      hpreCF hpreAbort hp
    obtain ⟨hrecord, _, _⟩ := trackedTotal_forward_replay codec source program p.2.1.2
      hpre.records hpre.fresh hv hg.2 hg.1
    have hgood : traceExtractionGood codec v.2 := ⟨hg.1, hg.2, hrecord⟩
    obtain ⟨d, hd⟩ := OracleComp.support_nonempty (phase v.1.1.1)
    obtain ⟨hview, hcache, _, _⟩ := nativeHybrid_readback codec haligned hpos world sampler hsampler
      V adv a p hp v hv d hd hgood
    rw [run_wordViewAndCacheProgram_of_cached codec sampler x.1 x.2.1 keys v.2.cache
      v.1.1.1 hview hcache, LawfulMonad.pure_bind]
    apply le_of_eq
    simp only [L, G]
    apply prEvent_congr_of_support
    intro d' hd'
    obtain ⟨_, _, _, hlog⟩ := nativeHybrid_readback codec haligned hpos world sampler hsampler
      V adv a p hp v hv d' hd' hgood
    unfold candidate read verifierLogReadback make
    have hNotBad : ¬ (¬v.2.table.CollisionFree ∨ v.2.aborted = true) := by
      simp [hg.1, hg.2]
    simp only [QueryLog.publicQueries, QueryLog.snd_inr, hlog, hNotBad, not_false_eq_true, and_true]
    rfl
  · have he : prEvent (L v) = 0 := by
      unfold L
      refine prEvent_eq_zero_of_forall_mem_support _ _ ?_
      rintro d _ ⟨_, h⟩
      exact hg ⟨not_not.mp (not_or.mp h).1, Bool.eq_false_iff.mpr (not_or.mp h).2⟩
    rw [he]
    exact zero_le

private theorem prEvent_nativeJoint_bad_eq (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) :
    prEvent (verifierBad codec <$> nativeJointRun codec world sampler V adv) =
    prEvent (world.init >>= fun a =>
      (fun z => ¬z.2.2.table.CollisionFree ∨ z.2.2.aborted = true) <$>
        (simulateQ (gameImpl world.impl (trackedTotalImpl codec
          (rawCachedWordSource codec sampler))) (dsfsLoggedPrefix V codec adv)).run (a, Init)) := by
  let impl := trackedTotalImpl codec (rawCachedWordSource codec sampler)
  let bad (s : Tracked) := ¬s.table.CollisionFree ∨ s.aborted = true
  let finish (p : (Answer × LiftedLog) × world.State × Tracked) : ProbComp Prop :=
    (fun r => bad r.2.2) <$> (simulateQ (gameImpl world.impl impl)
      (verifierProgram codec V p.1.1).withQueryLog).run p.2
  have hp (a : world.State) := (trackedTotalLogged_forget_evalDistEq codec world sampler
    adv.nargProgram.withQueryLog ((a, Init), [])).bind_left finish
  have hv (p : ProverRun(world.State)) :
      finish (p.1, p.2.1) =ᵈ
        (fun r : VerifierRun(world.State) => bad r.2.1.2) <$>
          nativeVerifierRun codec world sampler V p.1.1 (p.2.1, []) := by
    have h := (trackedTotalLogged_forget_evalDistEq codec world sampler
      (verifierProgram codec V p.1.1).withQueryLog (p.2.1, [])).map (fun r => bad r.2.2)
    simpa only [finish, nativeVerifierRun, impl, Functor.map_map, Function.comp_def,
      Prod.map, id_eq] using h
  have he : (verifierBad codec <$> nativeJointRun codec world sampler V adv) =ᵈ
      (world.init >>= fun a => (simulateQ (gameImpl world.impl impl)
        adv.nargProgram.withQueryLog).run (a, Init) >>= finish) := by
    simp only [nativeJointRun, _root_.map_bind, LawfulApplicative.map_pure]
    refine EvalDistEq.bind_right _ fun a => ?_
    refine EvalDistEq.trans ?_ (hp a).symm
    simp only [sampledLoggedProverRun, bind_map_left, Prod.map, id_eq]
    refine EvalDistEq.bind_right _ fun p => ?_
    simpa only [map_eq_pure_bind, verifierBad, bad] using (hv p).symm
  have hs := he.prEvent_eq id
  simp only [LawfulFunctor.id_map] at hs
  rw [hs]
  have hr : (world.init >>= fun a => (simulateQ (gameImpl world.impl impl)
      adv.nargProgram.withQueryLog).run (a, Init) >>= finish) =
      (world.init >>= fun a => (fun z => bad z.2.2) <$>
        (simulateQ (gameImpl world.impl impl) (dsfsLoggedPrefix V codec adv)).run (a, Init)) := by
    apply bind_congr
    intro a
    rw [run_dsfsLoggedPrefix_eq_split]
    simp only [_root_.map_bind, LawfulApplicative.map_pure]
    apply bind_congr
    intro p
    unfold finish
    rw [run_verifierProgram_withQueryLog_eq_split]
    simp only [_root_.map_bind, LawfulApplicative.map_pure, bad, impl]
  rw [hr]

local notation "PartialReply" τ =>
  Option (Answer × D2SQuery.State StmtIn U × (τ × OracleSpec.QueryCache Word) ×
    QueryLog (unifSpec + (ambient + Word)))

private def partialProver (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl Word ProbComp) (adv : Adversary) (a : world.State) :
    ProbComp (PartialReply(world.State)) :=
  (fun z => z.1.1.map fun v => (v.1, v.2, z.2, z.1.2)) <$>
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (KeyLemma.proverWordPhase codec adv).withQueryLog).run (a, ∅)

private def projectProver {σ : Type} (p : ProverRun σ) : PartialReply σ :=
  if p.2.1.2.aborted then none else
    some (p.1.1, p.2.1.2.wrapper, (p.2.1.1, p.2.1.2.cache), p.2.2)

private theorem sampledLoggedProverRun_evalDistEq_partial
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (adv : Adversary) (a : world.State) :
    projectProver codec <$> sampledLoggedProverRun codec world sampler adv a =ᵈ
      partialProver codec world sampler adv a := by
  unfold projectProver sampledLoggedProverRun partialProver KeyLemma.proverWordPhase
  simpa only [List.nil_append] using
    trackedTotalLogged_withQueryLog_partial_evalDistEq codec world sampler adv.nargProgram
      ((a, Init), []) rfl

private def finishWordHybrid (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) :
    (PartialReply(world.State)) → ProbComp (Option Output)
  | none => pure none
  | some (x, w, s, plog) =>
    (fun v => some ⟨x.1, x.2.1, x.2.2, v.1.1, saltedLog (decodedWordLog codec plog),
      saltedLog (decodedWordLog codec v.1.2)⟩) <$>
      (simulateQ (cachedWordSourceImpl codec world sampler)
        (KeyLemma.verifierWordPhase V codec (some (x, w))).withQueryLog).run s

private theorem wordHybrid_eq_partialProver
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) :
    KeyLemma.wordHybrid world V codec sampler adv = (do
      let a ← world.init
      let p ← partialProver codec world sampler adv a
      finishWordHybrid codec world sampler V p) := by
  unfold KeyLemma.wordHybrid wordLoggedPhases partialProver
  simp only [bind_map_left, _root_.map_bind, LawfulApplicative.map_pure]
  apply bind_congr
  intro a
  apply bind_congr
  rintro ⟨⟨z, plog⟩, s⟩
  cases z <;> simp [finishWordHybrid, KeyLemma.outputOfLoggedPhases, KeyLemma.verifierWordPhase]

private def finishCanonical (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut) :
    (PartialReply(world.State)) → ProbComp (Option Output)
  | none => pure none
  | some (x, _, s, plog) => canonicalWordVerifier codec world sampler V x
      (saltedLog (decodedWordLog codec plog)) s.1 s.2

private def canonicalWordGame (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) : ProbComp (Option Output) := do
  let a ← world.init
  let p ← partialProver codec world sampler adv a
  finishCanonical codec world sampler V p

private theorem canonicalWordGame_eq_directWordGameThen
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) : canonicalWordGame codec world sampler V adv =
      nativeWordGameThen codec world sampler (KeyLemma.directWordProgram codec V adv)
        (fun x _ _ => pure x) := by
  rw [KeyLemma.directWordGameThen_eq_run]
  unfold canonicalWordGame partialProver
  apply bind_congr
  intro a
  have hproj : (D2SQuery.transform (δ := δ) codec adv.nargProgram).run =
      Option.map Prod.fst <$> KeyLemma.proverWordPhase codec adv := by
    simp only [D2SQuery.transform, OptionT.run_map, KeyLemma.proverWordPhase]
  rw [hproj]
  simp only [withQueryLog_map, simulateQ_map, StateT.run_map, bind_map_left]
  apply bind_congr
  rintro ⟨⟨z, plog⟩, s⟩
  cases z <;> rfl

private theorem prEvent_nativeVerifier_good_le_partial
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (p : ProverRun(world.State)) (hpa : p.2.1.2.aborted = false)
    (event : Option Output → Prop) :
    prEvent ((fun r => event (nativeJointObserve codec (p, r)) ∧ ¬verifierBad codec (p, r)) <$>
      nativeVerifierRun codec world sampler V p.1.1 (p.2.1, [])) ≤
    prEvent (event <$> finishWordHybrid codec world sampler V (projectProver codec p)) := by
  let x := p.1.1
  let plog := saltedLog (decodedWordLog codec p.2.2)
  let p0 := (p.2.1, ([] : QueryLog (unifSpec + (ambient + Word))))
  let output (d : Option StmtOut) (l : QueryLog (unifSpec + (ambient + Word))) :=
    some (⟨x.1, x.2.1, x.2.2, d, plog, saltedLog (decodedWordLog codec l)⟩ : Output)
  let condition (r : Option (Option StmtOut × D2SQuery.State StmtIn U ×
      (world.State × (Word).QueryCache) × QueryLog (unifSpec + (ambient + Word)))) :=
    match r with
    | none => False
    | some (d, _, _, l) => event (output d l)
  have h := (trackedTotalLogged_withQueryLog_partial_evalDistEq codec world sampler
    (verifierProgram codec V x) p0 hpa).prEvent_eq condition
  simp only [prEvent_map] at h
  refine le_trans ?_ (le_trans h.le ?_)
  · unfold nativeVerifierRun
    apply prEvent_mono
    intro r hr
    have ha : r.2.1.2.aborted ≠ true := (not_or.mp hr.2).2
    simp only [ha, condition]
    exact hr.1
  · rw [projectProver, hpa]
    unfold finishWordHybrid
    simp only [Bool.false_eq_true, ↓reduceIte, KeyLemma.verifierWordPhase, withQueryLog_map,
      simulateQ_map, StateT.run_map, Functor.map_map]
    apply prEvent_mono
    rintro ⟨⟨z, log⟩, s⟩ h
    cases z with
    | none => exact False.elim h
    | some z => exact h

private theorem prEvent_nativeJoint_good_le_finish
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) (event : Option Output → Prop)
    (finish : (PartialReply(world.State)) → ProbComp (Option Output))
    (hfinish : ∀ a p, p ∈ support (sampledLoggedProverRun codec world sampler adv a) →
      p.2.1.2.aborted = false →
      prEvent ((fun r => event (nativeJointObserve codec (p, r)) ∧ ¬verifierBad codec (p, r)) <$>
        nativeVerifierRun codec world sampler V p.1.1 (p.2.1, [])) ≤
      prEvent (event <$> finish (projectProver codec p))) :
    prEvent ((fun r => event (nativeJointObserve codec r) ∧ ¬verifierBad codec r) <$>
      nativeJointRun codec world sampler V adv) ≤
    prEvent (world.init >>= fun a => partialProver codec world sampler adv a >>= fun p =>
      event <$> finish p) := by
  let good (p : ProverRun(world.State)) (r : VerifierRun(world.State)) :=
    event (nativeJointObserve codec (p, r)) ∧ ¬verifierBad codec (p, r)
  let phase (p : ProverRun(world.State)) :=
    nativeVerifierRun codec world sampler V p.1.1 (p.2.1, [])
  have hrun : (fun r => event (nativeJointObserve codec r) ∧ ¬verifierBad codec r) <$>
      nativeJointRun codec world sampler V adv = (world.init >>= fun a =>
        sampledLoggedProverRun codec world sampler adv a >>= fun p => good p <$> phase p) := by
    simp only [nativeJointRun, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, good, phase]
  rw [hrun]
  refine prEvent_bind_mono_of_support world.init _ _ fun a _ => ?_
  let q (p : PartialReply(world.State)) := event <$> finish p
  have he := ((sampledLoggedProverRun_evalDistEq_partial codec world sampler adv a).bind_left q)
    |>.prEvent_eq id
  simp only [bind_map_left, LawfulFunctor.id_map] at he
  change prEvent (_ >>= fun p => good p <$> phase p) ≤ prEvent (_ >>= q)
  rw [← he]
  refine prEvent_bind_mono_of_support (sampledLoggedProverRun codec world sampler adv a) _ _
    fun p hp => ?_
  by_cases hpa : p.2.1.2.aborted = true
  · have hz := prEvent_eq_zero_of_forall_mem_support (phase p) (good p) (fun r hr h => by
      have hmono := (trackedLogged_run_mono codec world sampler
        (verifierProgram codec V p.1.1).withQueryLog (p.2.1, []) r hr).2.2
      exact h.2 (Or.inr (hmono hpa)))
    rw [hz]
    exact zero_le
  · exact hfinish a p hp (Bool.eq_false_iff.mpr hpa)

private theorem ofReal_discreteTVDist_wordHybrid_directWordGameThen_le_bad
    (haligned : codec.ChallengesAligned) (hpos : ∀ q, 0 < codec.challengeSize q)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (hsampler : ∀ q, support (sampler q) ⊆ support (wordSampler codec q))
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) :
    ENNReal.ofReal (discreteTVDist (KeyLemma.wordHybrid world V codec sampler adv)
      (nativeWordGameThen codec world sampler (KeyLemma.directWordProgram codec V adv)
        (fun x _ _ => pure x))) ≤
      prEvent (verifierBad codec <$> nativeJointRun codec world sampler V adv) := by
  rw [wordHybrid_eq_partialProver,
    ← canonicalWordGame_eq_directWordGameThen codec world sampler V adv]
  refine KeyLemma.ofReal_discreteTVDist_le_of_common_good _ _
    (nativeJointRun codec world sampler V adv) (nativeJointObserve codec) (verifierBad codec) ?_ ?_
  · intro P
    simp only [_root_.map_bind]
    exact prEvent_nativeJoint_good_le_finish codec world sampler V adv P
      (finishWordHybrid codec world sampler V) fun _ p _ hpa =>
        prEvent_nativeVerifier_good_le_partial codec world sampler V p hpa P
  · intro P
    unfold canonicalWordGame
    simp only [_root_.map_bind]
    refine prEvent_nativeJoint_good_le_finish codec world sampler V adv P
      (finishCanonical codec world sampler V) fun a p hp hpa => ?_
    rw [projectProver, hpa]
    exact prEvent_nativeVerifier_good_le_canonical codec haligned hpos world sampler hsampler
      V adv a p hp P

namespace KeyLemma

open scoped ENNReal

/-- Replacing the wrapper verifier by the direct verifier changes the joint law only on a
capacity collision or abort in the tracked wrapper run. -/
theorem ofReal_discreteTVDist_wordHybrid_directWordGameThen_le [Fintype U]
    (haligned : codec.ChallengesAligned) (hpos : ∀ q, 0 < codec.challengeSize q)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl Word ProbComp)
    (hsampler : ∀ q, support (sampler q) ⊆ support (wordSampler codec q))
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP publicQueryCounts Q) :
    ENNReal.ofReal (discreteTVDist (wordHybrid world V codec sampler adv)
      (nativeWordGameThen codec world sampler (directWordProgram codec V adv)
        (fun x _ _ => pure x))) ≤
      ((Q + verifierQueryBound U δ H : ℕ) : ENNReal) ^ 2 / (Fintype.card U : ENNReal) ^
        SpongeSize.C U := by
  refine (ofReal_discreteTVDist_wordHybrid_directWordGameThen_le_bad codec haligned hpos world
    sampler hsampler V adv).trans ?_
  rw [prEvent_nativeJoint_bad_eq codec world sampler V adv]
  let f (a : world.State) : ProbComp Prop :=
    (fun z => ¬z.2.2.table.CollisionFree ∨ z.2.2.aborted = true) <$>
      (simulateQ (gameImpl world.impl (trackedTotalImpl codec (rawCachedWordSource codec sampler)))
        (dsfsLoggedPrefix V codec adv)).run (a, Init)
  change prEvent (world.init >>= f) ≤ _
  have hb (a : world.State) : prEvent (f a) ≤
      ((Q + verifierQueryBound U δ H : ℕ) : ENNReal) ^ 2 / (Fintype.card U : ENNReal) ^
        SpongeSize.C U := by
    exact trackedTotalGame_bad_le codec (rawCachedWordSource codec sampler) (fun _ => rfl)
      world.impl hpos (dsfsLoggedPrefix V codec adv) _
      (isQueryBoundP_dsfsLoggedPrefix codec hBudget V adv hQ) a
  simpa only [LawfulFunctor.id_map] using
    prEvent_bind_le_of_forall_le (m := ProbComp) world.init f id (fun a => by
      simpa only [LawfulFunctor.id_map] using hb a)

/-- The capacity-collision bound applies to the proof, verdict and
both chronological logs jointly when moving from the wrapper to the canonical verifier. -/
theorem ofReal_discreteTVDist_hyb3_hyb4_le [Fintype U]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    (haligned : codec.ChallengesAligned) (hpos : ∀ q, 0 < codec.challengeSize q)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : Adversary) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP publicQueryCounts Q) :
    ENNReal.ofReal (discreteTVDist (hyb3 world V codec adv) (hyb4 codec world V adv)) ≤
      ((Q + verifierQueryBound U δ H : ℕ) : ENNReal) ^ 2 / (Fintype.card U : ENNReal) ^
        SpongeSize.C U := by
  let : ∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol)) :=
    ‹∀ q, SampleableType (challengeSpec plainRoles protocol q)›
  rw [discreteTVDist.congr_evalDistEq (hyb2_hyb3_evalDistEq world V codec adv).symm
    (hyb4_evalDistEq_directWord codec world V adv)]
  exact ofReal_discreteTVDist_wordHybrid_directWordGameThen_le codec haligned hpos hBudget world
    (challengeSampler codec) (challengeSampler_support_subset_wordSampler codec) V adv hQ

end KeyLemma

end LoggedVerifier

end Interactive.DuplexSponge
