/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.PartialRun
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.TotalVariation
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KeyLemma.WordGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionHybrids
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeExtractionTail

/-!
# The ideal sponge and the first logged hybrid

The ideal sponge experiment runs D2STrace on the original query logs. On collision-free paths,
the completed history gives the partial wrapper with the same source replies and ordered logs.
The capacity collision estimate covers the adversary and verifier together.

## Main results

* `hyb0_hyb1_tv_le` bounds the distance between the ideal observation and the partial wrapper
  with cached uniform words.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25],
  Claim 5.21.
-/

@[expose] public section

namespace Interactive.DuplexSponge.KeyLemma

open OracleComp OracleSpec Interaction PFunctor FreeM TraceTransform D2SQuery
open scoped ENNReal

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} {δ : Nat}
  {schedule : StaticProtocol}
  {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
  [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U]
  [SampleableType U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

variable (sc : StaticCodec U schedule)


local notation "C" => StaticCodec.toCodec schedule sc
local notation "RawPublic" => ambient + duplexSpongeOracle StmtIn U
local notation "Raw" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)
local notation "ProverResult" =>
  (StmtIn × (proof : Proof U δ schedule.toProtocol) × ProverOut (Sigma.mk proof ()))
local notation "Observed" => Output ambient StmtIn StmtOut U δ schedule.toProtocol ProverOut
local notation "Prefix" =>
  ((ProverResult × QueryLog Raw) × (Option StmtOut × QueryLog RawPublic))
local notation "Tracked" => TrackedWordState StmtIn U δ C
local notation "Init" => (TrackedWordState.mk [] (D2SQuery.State.mk [] []) ∅ false : Tracked)
local notation "Logged" w => LoggedTrackedState ambient StmtIn δ C (StatefulOracle.State w)
local notation "ProverRun" w => (ProverResult × QueryLog Raw) × (Logged w)
local notation "VerifierRun" w => (Option StmtOut × QueryLog Raw) × (Logged w)

/-- Read the observation from the tagged input log and the final source cache. -/
private def outputFromCache (p : Prefix) (cache : (challengeWordSpec StmtIn U δ C).QueryCache) :
    Observed :=
  let log := taggedPrefixLogs p.1.2 p.2.2
  outputOfTrace p.1.1 p.2.1 (traceFromCache C (occurrenceTable log) cache log)

variable (world : StatefulOracle unifSpec ambient)
  (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
  (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
    (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut)

private def rawVerifier (x : ProverResult) : OracleComp Raw (Option StmtOut) :=
  let tr : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) := ⟨x.2.1, ()⟩
  liftComp (((Verifier.duplexSpongeFiatShamir V C δ).verify x.1 tr).run) Raw

private def loggedProver (a : world.State) : ProbComp (ProverRun world) :=
  (simulateQ (trackedTotalLoggedImpl C world (wordSampler C)) adv.nargProgram.withQueryLog).run
    ((a, Init), [])

private def loggedVerifier (p : ProverRun world) : ProbComp (VerifierRun world) :=
  (simulateQ (trackedTotalLoggedImpl C world (wordSampler C))
    (rawVerifier sc V p.1.1).withQueryLog).run (p.2.1, [])

private def projectPrefix (p : ProverResult × QueryLog Raw) (v : Option StmtOut × QueryLog Raw) :
    Prefix := (p, (v.1, v.2.publicQueries))

omit [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
 in
private theorem rawVerifier_log (x : ProverResult) :
    let tr : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) :=
      ⟨x.2.1, ()⟩
    liftComp (((Verifier.duplexSpongeFiatShamir V C δ).verify x.1 tr).run.withQueryLog) Raw =
      (fun z => (z.1, z.2.publicQueries)) <$> (rawVerifier sc V x).withQueryLog := by
  dsimp only [rawVerifier]
  rw [withQueryLog_liftComp_right, Functor.map_map]
  have h (log : QueryLog RawPublic) :
      (QueryLog.inr (spec₁ := unifSpec) log).publicQueries = log := by
    induction log with
    | nil => rfl
    | cons q log ih =>
      rcases q with ⟨key, answer⟩
      exact congrArg (List.cons ⟨key, answer⟩) ih
  have he : (fun z : Option StmtOut × QueryLog RawPublic => (z.1,
      (QueryLog.inr (spec₁ := unifSpec) z.2).publicQueries)) = id := by
    funext z
    rw [h, Prod.eta, id_eq]
  rw [he, LawfulFunctor.id_map]

omit [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
 in
private theorem dsfsLoggedPrefix_eq_phases :
    dsfsLoggedPrefix V C adv = (do
      let p ← adv.nargProgram.withQueryLog
      let v ← (rawVerifier sc V p.1).withQueryLog
      pure (projectPrefix p v)) := by
  unfold dsfsLoggedPrefix
  refine bind_congr fun p => ?_
  rcases p with ⟨x, log⟩
  dsimp only
  rw [rawVerifier_log sc V x, bind_map_left]
  rfl

omit [SampleableType U] in
private theorem trackedPrefix_evalDistEq (a : world.State) :
    (simulateQ (gameImpl world.impl (trackedTotalImpl C (uniformWordSource C)))
      (dsfsLoggedPrefix V C adv)).run (a, Init) =ᵈ
      (do
        let p ← loggedProver sc world adv a
        let v ← loggedVerifier sc world V p
        pure (projectPrefix p.1 v.1, v.2.1)) := by
  rw [dsfsLoggedPrefix_eq_phases sc V adv]
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
  have hp := trackedTotalLogged_forget_evalDistEq C world (wordSampler C)
    adv.nargProgram.withQueryLog ((a, Init), [])
  refine (hp.bind_left _).trans ?_
  simp only [bind_map_left, Prod.map, id_eq]
  refine EvalDistEq.bind_right _ fun p => ?_
  have hv := trackedTotalLogged_forget_evalDistEq C world (wordSampler C)
    (rawVerifier sc V p.1.1).withQueryLog (p.2.1, [])
  refine (hv.bind_left _).trans ?_
  simp only [bind_map_left, Prod.map, id_eq]
  exact EvalDistEq.rfl

omit [SampleableType U] in
private theorem outputFromCache_eq_loggedPhases
    (haligned : sc.ChallengesAligned) (a : world.State)
    (p : ProverRun world) (v : VerifierRun world)
    (hp : p ∈ support (loggedProver sc world adv a))
    (hv : v ∈ support (loggedVerifier sc world V p))
    (hgood : traceExtractionGood sc v.2.1.2) :
    some (outputFromCache sc (projectPrefix p.1 v.1) v.2.1.2.cache) =
      outputOfLoggedPhases
        (some (p.1.1, p.2.1.2.wrapper), saltedLog (decodedWordLog C p.2.2))
        (v.1.1, saltedLog (decodedWordLog C v.2.2)) := by
  classical
  let z := (projectPrefix p.1 v.1, v.2.1)
  have hz : z ∈ support ((simulateQ
      (gameImpl world.impl (trackedTotalImpl C (uniformWordSource C)))
      (dsfsLoggedPrefix V C adv)).run (a, Init)) := by
    rw [support_eq_of_evalDistEq (trackedPrefix_evalDistEq sc world V adv a)]
    simp only [mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨p, hp, v, hv, rfl⟩
  obtain ⟨hcf, habort, hrecords⟩ := hgood
  obtain ⟨history, hh, hvalid, htable, hocc, hfill⟩ :=
    trackedTotalGame_good_mem_historyCompletion schedule sc haligned world.impl
      (dsfsLoggedPrefix V C adv) a z hz hcf habort
  have hlog := stoppedHistoryImpl_run_dsfsLoggedPrefix_occurrences C world.impl V adv
    (a, {}) (by trivial) _ hh
  let log := taggedPrefixLogs p.1.2 v.1.2.publicQueries
  change history.occurrences = occurrenceTable log ++ [] at hlog
  rw [List.append_nil] at hlog
  have hhistoryCF : history.table.CollisionFree := htable.symm ▸ hcf
  obtain ⟨translated, htrace, _, _⟩ :=
    traceFromCache_fillHistories schedule sc haligned log history hvalid hhistoryCF hlog hfill
  have hall : SpongeTable.Records (occurrenceTable log) v.2.1.2.table := by
    rw [← hlog, hocc]
    exact hrecords
  obtain ⟨⟨newer, hnewer⟩, hcache, hmono⟩ := trackedLogged_run_mono C world (wordSampler C)
    (rawVerifier sc V p.1.1).withQueryLog (p.2.1, []) v hv
  have hpreCF : p.2.1.2.table.CollisionFree := by
    rw [hnewer] at hcf
    exact hcf.of_append
  have hpreAbort : p.2.1.2.aborted = false := by
    cases ha : p.2.1.2.aborted
    · rfl
    · rw [hmono ha] at habort
      cases habort
  have hpre := trackedLogged_good_run schedule sc haligned world (wordSampler C)
    adv.nargProgram.withQueryLog ((a, Init), []) p (LoggedWrapperValid.empty schedule sc)
    hpreCF hpreAbort hp
  obtain ⟨plog, vlog, hptrace, hvtrace, hsplit⟩ :=
    traceFromCache_split C (occurrenceTable log) v.2.1.2.cache _ _ htrace
  have hplog := trackedLogged_run_trace_readback schedule sc haligned world (wordSampler C)
    adv.nargProgram ((a, Init), []) p (LoggedWrapperValid.empty schedule sc) hpreCF hpreAbort hp
    (occurrenceTable log) newer (hnewer ▸ hall) (hnewer ▸ hcf) v.2.1.2.cache hcache
    false hptrace
  have hvlog := trackedLogged_run_trace_readback schedule sc haligned world (wordSampler C)
    (rawVerifier sc V p.1.1) (p.2.1, []) v hpre hcf habort hv (occurrenceTable log) []
    (by simpa only [List.nil_append] using hall) (by simpa only [List.nil_append] using hcf)
    v.2.1.2.cache le_rfl true hvtrace
  have hpTag := traceFromCache_uniformTag C _ _ false _ hptrace
  have hvTag := traceFromCache_uniformTag C _ _ true _ hvtrace
  change decodedWordLog C p.2.2 = plog.map Prod.snd at hplog
  change decodedWordLog C v.2.2 = vlog.map Prod.snd at hvlog
  have htr : translated = (decodedWordLog C p.2.2).map (false, ·) ++
      (decodedWordLog C v.2.2).map (true, ·) := by
    rw [hsplit, hpTag, hvTag, ← hplog, ← hvlog]
  change some (outputOfTrace p.1.1 v.1.1
      (traceFromCache C (occurrenceTable log) v.2.1.2.cache log)) = _
  rw [htrace, htr]
  simp [outputOfTrace, outputOfLoggedPhases, List.filterMap_append, List.filterMap_map]

private theorem prEvent_hyb0_le_totalTrace
    (haligned : sc.ChallengesAligned)
    (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q)
    (event : Option Observed → Prop) :
    Pr{let y ← hyb0 world V C adv}[event y] ≤
      Pr{let a ← world.init
         let z ← (simulateQ (gameImpl world.impl (trackedTotalImpl C (uniformWordSource C)))
           (dsfsLoggedPrefix V C adv)).run (a, Init)}[
        event (some (outputFromCache sc z.1 z.2.2.cache)) ∧ traceExtractionGood sc z.2.2] +
        ((Q + sc.verifierQueryCount δ : ℕ) : ENNReal) ^ 2 /
          (Fintype.card U : ENNReal) ^ SpongeSize.C U := by
  let program := dsfsLoggedPrefix V C adv
  have hbudget := isQueryBoundP_liftPublic (δ := δ) (codec := C)
    (isQueryBoundP_hyb0Program sc V adv hQ)
  have h := prEvent_idealProgram_le_historyGame schedule sc world _
    (Q + sc.verifierQueryCount δ) hbudget event
  refine h.trans (add_le_add ?_ le_rfl)
  unfold playGame hyb0Program
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, run_simulateQ_gameImpl_liftComp_coins,
    prEvent_norm]
  refine prEvent_bind_mono_of_support world.init _ _ fun a _ => ?_
  let K (z : Prefix × (world.State × Tracked)) : ProbComp (Observed × Tracked) :=
    pure (outputFromCache sc z.1 z.2.2.cache, z.2.2)
  let P (z : Observed × Tracked) := event (some z.1) ∧ traceExtractionGood sc z.2
  have hbound := completedHistoryGame_prEvent_and_collisionFree_le schedule sc haligned world.impl
    program a K P
  refine le_trans ?_ (by simpa [K, P, prEvent_norm] using hbound)
  refine le_of_eq (prEvent_bind_congr_of_support _ _ _ fun z hz => ?_)
  by_cases hc : z.2.2.table.CollisionFree
  · have hv := historyImpl_run_valid schedule sc haligned world.impl program a z hz
    have hlog := historyImpl_run_dsfsLoggedPrefix_occurrences C world.impl V adv
      (a, ({} : HistoryState StmtIn U δ schedule.toProtocol)) z hz
    simp only [List.append_nil] at hlog
    obtain ⟨hvalid, hcover⟩ := hv.2 hc
    rw [hlog] at hcover
    have hr : SpongeTable.Records (occurrenceTable (taggedPrefixLogs z.1.1.2 z.1.2.2))
        z.2.2.table := hlog ▸ hv.1
    have hcov := HistoriesCover.of_historyKeysCover schedule sc haligned
      (taggedPrefixLogs z.1.1.2 z.1.2.2) hr hc z.2.2.histories hvalid.valid hcover
    have hread := observeD2STrace_evalDistEq_fillHistories C z.1.1.1 z.1.2.1
      (taggedPrefixLogs z.1.1.2 z.1.2.2) hr hc z.2.2.histories hvalid.valid hvalid.keys hcov
    have heq := hread.prEvent_eq (fun b => event (some b))
    simpa [hc, K, P, outputFromCache, completeHistoryState, traceExtractionGood,
      hv.1, prEvent_norm] using heq
  · simp [hc, prEvent_norm]


local notation "Words" => challengeWordSpec StmtIn U δ C
local notation "Src" => unifSpec + (ambient + Words)
private abbrev PhaseResult (β : Type) :=
  β × D2SQuery.State StmtIn U × (world.State × OracleSpec.QueryCache Words) × QueryLog Src

private def projectPhaseResult {β : Type} (z : (β × QueryLog Raw) × Logged world) :
    Option (PhaseResult (StmtIn := StmtIn) (δ := δ) sc world β) :=
  if z.2.1.2.aborted then none else
    some (z.1.1, z.2.1.2.wrapper, (z.2.1.1, z.2.1.2.cache), z.2.2)

omit [SampleableType U] in
private theorem projectPhaseResult_evalDistEq {β : Type} (program : OracleComp Raw β)
    (start : Logged world) (hstart : start.1.2.aborted = false) :
    projectPhaseResult (StmtIn := StmtIn) (δ := δ) sc world <$>
      (simulateQ (trackedTotalLoggedImpl C world (wordSampler C)) program.withQueryLog).run
        start =ᵈ
    (fun z => z.1.1.map fun v => (v.1, v.2, z.2, start.2 ++ z.1.2)) <$>
      (simulateQ (cachedWordSourceImpl C world (wordSampler C))
        ((simulateQ (partialHandler (δ := δ) C) program).run
          start.1.2.wrapper).run.withQueryLog).run
        (start.1.1, start.1.2.cache) := by
  exact trackedTotalLogged_withQueryLog_partial_evalDistEq C world (wordSampler C)
    program start hstart

omit [SampleableType U] in
private theorem prEvent_totalTrace_le_hyb1
    (haligned : sc.ChallengesAligned)
    (event : Option Observed → Prop) :
    Pr{let a ← world.init
       let z ← (simulateQ (gameImpl world.impl (trackedTotalImpl C (uniformWordSource C)))
         (dsfsLoggedPrefix V C adv)).run (a, Init)}[
      event (some (outputFromCache sc z.1 z.2.2.cache)) ∧ traceExtractionGood sc z.2.2] ≤
    Pr{let y ← hyb1 world V C adv}[event y] := by
  unfold hyb1 wordHybrid wordLoggedPhases
  simp only [_root_.map_bind, LawfulApplicative.map_pure]
  refine prEvent_bind_mono_of_support world.init _ _ fun a _ => ?_
  let good (z : Prefix × (world.State × Tracked)) :=
    event (some (outputFromCache sc z.1 z.2.2.cache)) ∧ traceExtractionGood sc z.2.2
  let retained (out : Option Observed) := out.isSome = true ∧ event out
  let source := cachedWordSourceImpl (StmtIn := StmtIn) (δ := δ) C world (wordSampler C)
  let prover := (simulateQ source (proverWordPhase C adv).withQueryLog).run (a, ∅)
  let fromLogs (p : PhaseResult (StmtIn := StmtIn) (δ := δ) sc world ProverResult)
      (verdict : Option StmtOut) (log : QueryLog Src) : Option Observed :=
    outputOfLoggedPhases (some (p.1, p.2.1), saltedLog (decodedWordLog C p.2.2.2))
      (verdict, saltedLog (decodedWordLog C log))
  let resume (p : Option (PhaseResult (StmtIn := StmtIn) (δ := δ) sc world ProverResult)) :
      ProbComp (Option Observed) :=
    match p with
    | none => pure none
    | some r =>
      (fun z => z.1.1.bind fun v => fromLogs r v.1 z.1.2) <$>
        (simulateQ source
          ((simulateQ (partialHandler C) (rawVerifier sc V r.1)).run r.2.1).run.withQueryLog).run
            r.2.2.1
  calc
    _ = Pr{let p ← loggedProver sc world adv a
            let v ← loggedVerifier sc world V p}[good (projectPrefix p.1 v.1, v.2.1)] := by
          simpa only [prEvent_norm] using
            (trackedPrefix_evalDistEq sc world V adv a).prEvent_eq good
    _ ≤ Pr{let p ← loggedProver sc world adv a
            let out ← resume (projectPhaseResult sc world p)}[retained out] := by
          refine prEvent_bind_mono_of_support _ _ _ fun p hp => ?_
          by_cases habort : p.2.1.2.aborted = true
          · refine (prEvent_eq_zero_of_forall_mem_support _ _ fun v hv h => ?_).le.trans zero_le
            have hmono := (trackedLogged_run_mono C world (wordSampler C)
              (rawVerifier sc V p.1.1).withQueryLog (p.2.1, []) v hv).2.2
            have hbad := hmono habort
            have hgood : v.2.1.2.aborted = false := h.2.2.1
            rw [hbad] at hgood
            cases hgood
          · have he := projectPhaseResult_evalDistEq sc world (rawVerifier sc V p.1.1)
              (p.2.1, []) (by simpa using habort)
            let r : PhaseResult (StmtIn := StmtIn) (δ := δ) sc world ProverResult :=
              (p.1.1, p.2.1.2.wrapper, (p.2.1.1, p.2.1.2.cache), p.2.2)
            let observe : Option (PhaseResult (StmtIn := StmtIn) (δ := δ) sc world
                (Option StmtOut)) → Option Observed :=
              fun x => x.bind fun v => fromLogs r v.1 v.2.2.2
            have he' := (he.map observe).prEvent_eq retained
            simp only [Functor.map_map] at he'
            have hcont : (resume (projectPhaseResult sc world p)) =
                observe <$> (fun z => z.1.1.map fun v => (v.1, v.2, z.2, [] ++ z.1.2)) <$>
                  (simulateQ source
                    ((simulateQ (partialHandler C) (rawVerifier sc V p.1.1)).run
                      p.2.1.2.wrapper).run.withQueryLog).run (p.2.1.1, p.2.1.2.cache) := by
              simp only [resume, projectPhaseResult, habort, Bool.false_eq_true, ite_false,
                Functor.map_map, r, observe, List.nil_append]
              congr 1
              funext z
              cases z.1.1 <;> rfl
            rw [hcont]
            simp only [Functor.map_map]
            rw [← he']
            refine prEvent_mono_of_support _ _ _ fun v hv h => ?_
            have hobs := outputFromCache_eq_loggedPhases sc world V adv haligned a p v hp hv h.2
            have hvg : v.2.1.2.aborted = false := h.2.2.1
            simp only [projectPhaseResult, hvg, Bool.false_eq_true, ite_false, observe,
              Option.bind_some, fromLogs, r]
            rw [← hobs]
            exact ⟨rfl, h.1⟩
    _ = Pr{let p ← prover
            let out ← resume (p.1.1.map fun v => (v.1, v.2, p.2, p.1.2))}[retained out] := by
          have he := projectPhaseResult_evalDistEq sc world adv.nargProgram ((a, Init), []) rfl
          have h := (he.bind_left resume).prEvent_eq retained
          simpa only [bind_map_left, List.nil_append, prEvent_norm, prover, loggedProver,
            proverWordPhase, source] using h
    _ ≤ _ := by
          refine prEvent_bind_mono_of_support prover _ _ fun p _ => ?_
          cases hp : p.1.1 with
          | none =>
            simp [resume, retained, prEvent_norm]
          | some r =>
            rcases r with ⟨x, state⟩
            simp only [resume, Option.map_some, verifierWordPhase, withQueryLog_map,
              simulateQ_map, StateT.run_map, Functor.map_map, prEvent_norm, rawVerifier]
            refine prEvent_mono_of_support _ _ _ fun v _ h => ?_
            cases hv : v.1.1 with
            | none => simp [hv, retained] at h
            | some _ =>
              simpa only [hv, Option.bind_some, fromLogs] using h.2


/-- The first hybrid changes the joint observation by at most
`(Q + sc.verifierQueryCount δ)² / |U|^C`. Here `Q` bounds the adversary's sponge queries
on every execution, and the additional queries are those of the compiled verifier. -/
theorem hyb0_hyb1_tv_le
    (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut)
    (Q : ℕ) (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    ENNReal.ofReal (discreteTVDist (hyb0 world V C adv) (hyb1 world V C adv)) ≤
      ((Q + sc.verifierQueryCount δ : ℕ) : ENNReal) ^ 2 /
        (Fintype.card U : ENNReal) ^ SpongeSize.C U := by
  apply ofReal_discreteTVDist_le_of_prEvent_le
  intro event
  exact (prEvent_hyb0_le_totalTrace sc world V adv haligned Q hQ event).trans
    (add_le_add (prEvent_totalTrace_le_hyb1 sc world V adv haligned event) le_rfl)

end Interactive.DuplexSponge.KeyLemma
