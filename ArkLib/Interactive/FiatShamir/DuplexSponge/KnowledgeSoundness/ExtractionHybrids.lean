/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.SimulatorReplay
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.HistoryGame

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionQueryBound
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeHistorySupport

/-!
# Fresh blocks with the extractor's words and the word game

The DSFS extraction program in normal form (`dsfsExtractionNormal`) runs the logged prefix, draws
the extractor's words with `fillWords` at the replayed simulator state, and runs a sponge-free
tail. In the fresh-block game the replayed state is the final simulator state, so the drawn words
are `fillWordState` of the final game state. Since `fillWordState` intertwines the fresh-block
game with the word game (`intertwines_fillWordState`), the fresh-block game with the extractor's
words has the law of the word game followed by the tail reading the final word cache.

## Main statements

* `playGame_freshBlock_extraction_evalDistEq`: the fresh-block game of the normal form has the
  joint law of output and simulator table of `wordGameThen` over the word sampler with the
  extraction tail.
* `D2SQuery.historyImpl_run_dsfsLoggedPrefix_occurrences` identifies the history game's
  occurrence list with the tagged prover and verifier log supplied to D2STrace.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]

omit [SpongeUnit U] in
/-- A sponge-free program runs in a game as in the ambient world, on an unchanged sponge
state. -/
private theorem run_simulateQ_gameImpl_liftComp {τ α : Type}
    (world : StatefulOracle unifSpec ambient)
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT τ ProbComp))
    (oa : OracleComp (unifSpec + ambient) α) (s : world.State × τ) :
    (simulateQ (gameImpl world.impl spongeImpl)
        (liftComp oa (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s =
      (fun z => (z.1, (z.2, s.2))) <$> (simulateQ world.withImports.impl oa).run s.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t k ih =>
    rw [liftComp_bind, liftComp_query, simulateQ_bind, StateT.run_bind, simulateQ_bind,
      StateT.run_bind, _root_.map_bind]
    simp only [OracleQuery.cont_query, OracleQuery.input_query, ih]
    rcases t with n | q
    · change (simulateQ (gameImpl world.impl spongeImpl) (liftM ((unifSpec + (ambient +
        duplexSpongeOracle StmtIn U)).query (.inl n)))).run s >>= _ = _
      simp [gameImpl]
    · change (simulateQ (gameImpl world.impl spongeImpl) (liftM ((unifSpec + (ambient +
        duplexSpongeOracle StmtIn U)).query (.inr (.inl q))))).run s >>= _ = _
      simp [gameImpl]

variable [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  {δ : Nat} {protocol : ProtocolSpec}

/-- In a game whose sponge handler is the simulator with a source that forwards private coins,
replaying the log of a lifted world program gives the final simulator state. -/
private theorem replaySpongeLog_eq_of_mem_support_liftComp {σ τ α : Type} (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (oa : OracleComp (ambient + duplexSpongeOracle StmtIn U) α)
    (s : σ × (SimulatorState StmtIn U δ protocol × τ)) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (simulatorWith codec source))
        (liftComp oa.withQueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s),
      replaySpongeLog codec s.2.1 z.1.2 = z.2.2.1 := by
  intro z hz
  have h := replaySpongeLog_eq_of_mem_support codec ambientImpl source hcoins
    (liftComp oa (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) s
    ((z.1.1, QueryLog.inr z.1.2), z.2) (by
      rw [withQueryLog_liftComp_right, simulateQ_map, StateT.run_map, _root_.support_map]
      exact ⟨z, hz, rfl⟩)
  simpa [QueryLog.publicQueries, QueryLog.snd_inr] using h

/-- The word game runs a lifted public program as the game whose simulator reads its blocks from
the cached word oracle. -/
private theorem simulateQ_wordGameImpl_liftPublic (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles protocol)]
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp) {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    simulateQ (wordGameImpl codec world.impl sampler) (liftPublic program) =
      simulateQ (gameImpl world.impl
        (simulatorWith codec (challengeWordSource codec sampler.withCaching))) program := by
  unfold liftPublic
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) program
  rcases t with n | q | q <;> simp <;> rfl

/-- In a game whose sponge handler is the simulator with a source that forwards private coins,
replaying the prover's and then the verifier's log of the logged DSFS prefix gives the final
simulator state. -/
private theorem replaySpongeLog_dsfsLoggedPrefix_of_mem_support {σ τ StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp))
    (hcoins : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (s : σ × (SimulatorState StmtIn U δ protocol × τ)) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (simulatorWith codec source))
        (dsfsLoggedPrefix V codec adv)).run s),
      replaySpongeLog codec (replaySpongeLog codec s.2.1 z.1.1.2.publicQueries) z.1.2.2 =
        z.2.2.1 := by
  intro z hz
  unfold dsfsLoggedPrefix at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, w, hw, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  rw [replaySpongeLog_eq_of_mem_support codec ambientImpl source hcoins _ s y hy]
  exact replaySpongeLog_eq_of_mem_support_liftComp codec ambientImpl source hcoins _ y.2 w hw

section Extraction

variable [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  {StmtOut : Type}
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  {WitIn DecodedWit : Type}
  (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
  (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))

/-- Fresh blocks with the extractor's filled words have the joint law of output and simulator
table of the word game followed by the extraction tail reading the final word cache. -/
theorem playGame_freshBlock_extraction_evalDistEq [Finite U]
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    (fun z => (z.1, z.2.1.table)) <$>
        playGame world (simulatorWith (δ := δ) codec freshBlockSource) ({}, ())
          (dsfsExtractionNormal V codec D E adv) =ᵈ
      (fun z => (z.1, z.2.1.table)) <$> wordGameThen codec world (wordSampler codec)
        (spongeLoggedPrefix V codec adv) (dsfsExtractionTail codec D E) := by
  let prog := dsfsLoggedPrefix V codec adv
  let F := fun (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
        QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
        (Option StmtOut × QueryLog (ambient + duplexSpongeOracle StmtIn U)))
      (s' : world.State × WordState StmtIn U δ codec) =>
    (fun y => (y, s'.2.1.table)) <$> (simulateQ world.withImports.impl
      (dsfsExtractionTail codec D E (p.1, (p.2.1, p.2.2.fst)) s'.2.2)).run' s'.1
  simp only [playGame, wordGameThen, spongeLoggedPrefix, _root_.map_bind]
  refine EvalDistEq.bind_right _ fun a => ?_
  let : MeasurableSpace ((StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut ×
    Option WitIn) × SpongeTable StmtIn U) := ⊤
  have key := EvalDistEq.of_evalDist_eq
    ((intertwines_fillWordState (δ := δ) codec world.impl).evalDist_simulateQ_run prog
      (a, ({}, ())) F)
  have hstart : fillWordState codec (a, (({} : SimulatorState StmtIn U δ protocol), ())) =
      pure (a, ({}, ∅)) := by
    simp only [fillWordState, fillWords, sampleWords, List.map_nil, LawfulApplicative.map_pure]
    congr
  rw [hstart, LawfulMonad.pure_bind] at key
  refine EvalDistEq.trans ?_ (key.trans ?_)
  · unfold dsfsExtractionNormal
    simp only [simulateQ_bind, StateT.run_bind, bind_assoc, run_simulateQ_gameImpl_liftComp_coins,
      run_simulateQ_gameImpl_liftComp, bind_map_left]
    refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
    rw [replaySpongeLog_dsfsLoggedPrefix_of_mem_support codec world.impl freshBlockSource
      (fun _ => rfl) V adv _ z hz]
    simp [fillWordState, F]
  · simp only [simulateQ_map, StateT.run_map, simulateQ_wordGameImpl_liftPublic, bind_map_left]
    simp only [F, StateT.run'_eq, LawfulApplicative.map_pure, LawfulMonad.bind_pure_comp,
      Functor.map_map]
    exact _root_.EvalDistEq.refl _

end Extraction

end Interactive.DuplexSponge

/-! ## Matching the history game with the extraction prefix -/

namespace Interactive.DuplexSponge.D2SQuery

open OracleComp OracleSpec Interaction PFunctor FreeM

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U)

section Occurrences

variable {ι σ α : Type} {ambient : OracleSpec ι}

private theorem historyGame_step_occurrences
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (q : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain)
    (s : σ × HistoryState StmtIn U δ protocol)
    (z : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Range q ×
      (σ × HistoryState StmtIn U δ protocol))
    (hz : z ∈ support (((gameImpl ambientImpl (historyImpl codec)) q).run s)) :
    z.2.2.occurrences = appendGameOccurrence s.2.occurrences ⟨q, z.1⟩ := by
  rcases q with coin | ambientQuery | spongeQuery
  · simp only [gameImpl, StateT.run_lift, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  · simp only [gameImpl, StateT.run_mk, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  · simp only [gameImpl, StateT.run_mk, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact (historyStep_recorded codec spongeQuery s.2 w hw).2.1

/-- The internal occurrence list equals the sponge projection of the returned query log.
The equality retains repetitions and both permutation directions. -/
theorem historyImpl_run_withQueryLog_occurrences
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × HistoryState StmtIn U δ protocol) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (historyImpl codec))
        program.withQueryLog).run start),
      z.2.2.occurrences = z.1.2.foldl appendGameOccurrence start.2.occurrences := by
  induction program using OracleComp.inductionOn generalizing start with
  | pure a =>
    intro z hz
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    rfl
  | query_bind q next ih =>
    intro z hz
    rw [withQueryLog_bind, withQueryLog_query] at hz
    simp only [bind_assoc, simulateQ_bind, simulateQ_map, simulateQ_query,
      OracleQuery.cont_query, OracleQuery.input_query, LawfulFunctor.id_map, StateT.run_bind,
      StateT.run_map, mem_support_bind_iff, _root_.support_map, Set.mem_image] at hz
    obtain ⟨y, hy, w, hw, x, hx, rfl⟩ := hz
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hw
    subst w
    rw [ih y.1 y.2 x hx, historyGame_step_occurrences codec ambientImpl q start y hy]
    rfl


/-- Lifting a logged public program through the private-coin slot preserves its occurrence
projection. -/
theorem historyImpl_run_liftComp_withQueryLog_occurrences
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (ambient + duplexSpongeOracle StmtIn U) α)
    (start : σ × HistoryState StmtIn U δ protocol) (tag : Bool) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (historyImpl codec))
        (liftComp program.withQueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run
          start),
      z.2.2.occurrences = TraceTransform.occurrenceTable (z.1.2.map (tag, ·)) ++
        start.2.occurrences := by
  intro z hz
  have h := historyImpl_run_withQueryLog_occurrences codec ambientImpl
    (liftComp program (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) start
    ((z.1.1, QueryLog.inr z.1.2), z.2) (by
      rw [withQueryLog_liftComp_right, simulateQ_map, StateT.run_map, _root_.support_map]
      exact ⟨z, hz, rfl⟩)
  simpa [foldl_appendGameOccurrence (tag := tag), QueryLog.publicQueries, QueryLog.snd_inr] using h

/-- The occurrence state of the extraction prefix matches the tagged input to D2STrace. -/
theorem historyImpl_run_dsfsLoggedPrefix_occurrences
    {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (start : σ × HistoryState StmtIn U δ protocol) :
    ∀ z ∈ support ((simulateQ (gameImpl ambientImpl (historyImpl codec))
        (dsfsLoggedPrefix V codec adv)).run start),
      z.2.2.occurrences =
        TraceTransform.occurrenceTable
          (z.1.1.2.publicQueries.map (false, ·) ++ z.1.2.2.map (true, ·)) ++
          start.2.occurrences := by
  intro z hz
  unfold dsfsLoggedPrefix at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨y, hy, w, hw, hz⟩ := hz
  simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
  subst z
  rw [historyImpl_run_liftComp_withQueryLog_occurrences codec ambientImpl _ y.2 true w hw,
    historyImpl_run_withQueryLog_occurrences codec ambientImpl _ start y hy,
    foldl_appendGameOccurrence (tag := false)]
  simp [TraceTransform.occurrenceTable, List.filterMap_append, List.reverse_append,
    List.append_assoc]

/-- A stopped history also retains exactly the tagged input to D2STrace. -/
theorem stoppedHistoryImpl_run_dsfsLoggedPrefix_occurrences
    {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (start : σ × HistoryState StmtIn U δ protocol) (hstart : start.2.table.CollisionFree) :
    ∀ z ∈ support ((simulateQ (optionGameImpl ambientImpl (stoppedHistoryImpl codec))
        (dsfsLoggedPrefix V codec adv)).run start),
      z.2.2.occurrences = TraceTransform.occurrenceTable (taggedPrefixLogs z.1.1.2 z.1.2.2) ++
        start.2.occurrences := by
  intro z hz
  exact historyImpl_run_dsfsLoggedPrefix_occurrences codec ambientImpl V adv start z
    (stoppedHistoryGame_mem_support codec ambientImpl _ start hstart z hz)

end Occurrences

end Interactive.DuplexSponge.D2SQuery

/-! ## Native extraction from completed histories -/

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]

open D2SQuery TraceTransform
open scoped ENNReal

variable {δ : Nat} {schedule : StaticProtocol}
  [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
  [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
  {WitIn DecodedWit : Type}


variable [∀ n, SampleableType (Vector U n)]

local notation "PrefixOutput" =>
  (((StmtIn × (proof : Proof U δ schedule.toProtocol) × ProverOut (Sigma.mk proof ())) ×
    QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
    (Option StmtOut × QueryLog (ambient + duplexSpongeOracle StmtIn U)))

local notation "ExtractionOutput" =>
  (StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn)

variable (sc : StaticCodec U schedule)


local notation "C" => StaticCodec.toCodec schedule sc

variable (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
  (E : Extractor.StraightLine
    (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
    (ProtocolSpec.narg (Path (saltedProtocol U δ schedule.toProtocol))) StmtIn WitIn
        (saltedFamily WitOut))

/-- Run the concrete trace's extractor tail from the final source cache. -/
def nativeCacheExtractionTail (p : PrefixOutput)
    (cache : (challengeWordSpec StmtIn U δ C).QueryCache) :
    OracleComp (unifSpec + ambient) ExtractionOutput :=
  let log := taggedPrefixLogs p.1.2 p.2.2
  extractionTailWithTranslation D E p (pure (traceFromCache C (occurrenceTable log) cache log))

/-- Under the final history invariant, the concrete tail has the cache-readback law. -/
theorem run_nativeExtractionTail_evalDistEq_cache
    (haligned : sc.ChallengesAligned) (world : StatefulOracle unifSpec ambient) (a : world.State)
    (p : PrefixOutput) (state : HistoryState StmtIn U δ schedule.toProtocol)
    (hv : HistoryState.Valid schedule sc state) (hcf : state.table.CollisionFree)
    (hlog : state.occurrences = occurrenceTable (taggedPrefixLogs p.1.2 p.2.2)) :
    (simulateQ world.withImports.impl (nativeExtractionTail C D E p)).run a =ᵈ
      (do
        let filled ← completeHistoryState C state
        (simulateQ world.withImports.impl (nativeCacheExtractionTail sc D E p filled.cache)).run
          a) := by
  obtain ⟨hvalid, hcover⟩ := hv.2 hcf
  rw [hlog] at hcover
  have hr : SpongeTable.Records (occurrenceTable (taggedPrefixLogs p.1.2 p.2.2)) state.table :=
    hlog ▸ hv.1
  have hc := HistoriesCover.of_historyKeysCover schedule sc haligned
    (taggedPrefixLogs p.1.2 p.2.2) hr hcf state.histories hvalid.valid hcover
  refine (run_nativeExtractionTail_evalDistEq_fillHistories world a C D E p hr hcf
    state.histories hvalid.valid hvalid.keys hc).trans ?_
  unfold nativeCacheExtractionTail completeHistoryState
  simp only [bind_map_left, ← map_eq_pure_bind]
  exact run_extractionTailWithTranslation_sample world a D E p _ _


def traceExtractionGood (state : TrackedWordState StmtIn U δ C) : Prop :=
  state.table.CollisionFree ∧ state.aborted = false ∧ state.wrapper.table.Records state.table

/-- Bound the concrete extraction tail on collision-free history runs by the native
oracle wrapper run with the same final-cache trace readout. -/
theorem prEvent_historyExtraction_le_native
    (haligned : sc.ChallengesAligned)
    (world : StatefulOracle unifSpec ambient) (a : world.State)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut)
    (event : ExtractionOutput → Prop) :
    prEvent ((simulateQ (gameImpl world.impl (historyImpl (δ := δ) C))
          (dsfsLoggedPrefix V C adv)).run (a, {}) >>= fun z =>
      (fun outcome => event outcome ∧ z.2.2.table.CollisionFree) <$>
        (simulateQ world.withImports.impl (nativeExtractionTail C D E z.1)).run' z.2.1) ≤
    prEvent ((simulateQ (gameImpl world.impl (trackedTotalImpl (δ := δ) C (uniformWordSource C)))
        (dsfsLoggedPrefix V C adv)).run (a, ⟨[], {}, ∅, false⟩) >>= fun z =>
      (fun outcome => event outcome ∧ traceExtractionGood sc z.2.2) <$>
        (simulateQ world.withImports.impl
          (nativeCacheExtractionTail sc D E z.1 z.2.2.cache)).run' z.2.1) := by
  let program := dsfsLoggedPrefix V C adv
  let A := (simulateQ (gameImpl world.impl (historyImpl (δ := δ) C)) program).run (a, {})
  let K (z : PrefixOutput × (world.State × TrackedWordState StmtIn U δ C)) := do
    let outcome ← (simulateQ world.withImports.impl
      (nativeCacheExtractionTail sc D E z.1 z.2.2.cache)).run' z.2.1
    pure (outcome, z.2.2)
  have hbound := completedHistoryGame_prEvent_and_collisionFree_le schedule sc haligned
    world.impl program a K (fun z => event z.1 ∧ traceExtractionGood sc z.2)
  have heq : prEvent (A >>= fun z =>
      (fun result => event result ∧ z.2.2.table.CollisionFree) <$>
        (simulateQ world.withImports.impl (nativeExtractionTail C D E z.1)).run' z.2.1) =
      prEvent (A >>= fun z => completeHistoryState C z.2.2 >>= fun filled =>
        (fun result => (event result.1 ∧ traceExtractionGood sc result.2) ∧
          z.2.2.table.CollisionFree) <$>
          K (z.1, (z.2.1, filled))) := by
    refine prEvent_bind_congr_of_support _ _ _ fun z hz => ?_
    by_cases hc : z.2.2.table.CollisionFree
    · have hv := historyImpl_run_valid schedule sc haligned world.impl program a z hz
      have hlog := historyImpl_run_dsfsLoggedPrefix_occurrences C world.impl V adv
        (a, ({} : HistoryState StmtIn U δ schedule.toProtocol)) z hz
      simp only [List.append_nil] at hlog
      have h := run_nativeExtractionTail_evalDistEq_cache sc D E haligned world z.2.1
        z.1 z.2.2 hv hc hlog
      have h' := h.prEvent_eq (fun result => event result.1)
      simp only [prEvent_map, hc, and_true, StateT.run'_eq]
      rw [h']
      simp only [K, completeHistoryState, traceExtractionGood,
        StateT.run'_eq, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind, hv.1, hc,
        and_true]
    · simp [hc, prEvent_norm]
  simp only [K, A, program, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] at heq hbound ⊢
  exact heq.le.trans hbound


/-- The ideal extraction event is bounded by the native logged game with the same D2STrace
readout, together with the capacity collision bound. -/
theorem prEvent_idealExtraction_le_native
    [VCVCompatible StmtIn] [VCVCompatible U]
    (haligned : sc.ChallengesAligned) (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : Nat)
    (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q)
    (event : ExtractionOutput → Prop) :
    Pr{let z ← ((idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
      (NARG.extractionProgram (Verifier.duplexSpongeFiatShamir V C δ)
        (fun stmt => (D stmt).reader) (d2sExtractor C E) adv))}[event z] ≤
      prEvent (world.init >>= fun a =>
        (simulateQ (gameImpl world.impl (trackedTotalImpl (δ := δ) C (uniformWordSource C)))
          (dsfsLoggedPrefix V C adv)).run (a, ⟨[], {}, ∅, false⟩) >>= fun z =>
        (fun outcome => event outcome ∧ traceExtractionGood sc z.2.2) <$>
          (simulateQ world.withImports.impl
            (nativeCacheExtractionTail sc D E z.1 z.2.2.cache)).run' z.2.1) +
      ((Q + sc.verifierQueryCount δ : ℕ) : ENNReal) ^ 2 /
        (Fintype.card U : ENNReal) ^ SpongeSize.C U := by
  have hbudget := isQueryBoundP_liftPublic_d2sExtractionProgram D E sc V adv hQ
  have h := prEvent_idealProgram_le_historyGame schedule sc world _ _ hbudget event
  refine h.trans (add_le_add ?_ le_rfl)
  rw [extractionProgram_eq_nativeExtractionTail]
  unfold playGame
  simp only [simulateQ_bind, StateT.run_bind, bind_assoc, LawfulMonad.pure_bind,
    run_simulateQ_gameImpl_liftComp, map_eq_pure_bind, StateT.run'_eq]
  refine prEvent_bind_mono_of_support _ _ _ fun a _ => ?_
  have hstep := prEvent_historyExtraction_le_native sc D E haligned world a V adv event
  simp only [StateT.run'_eq, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind,
    StatefulOracle.withImports] at hstep
  refine le_trans ?_ hstep
  apply le_of_eq
  congr 1
  congr 1
  -- The ideal history handler uses the equality instances from `VCVCompatible`.
  congr 5 <;> apply Subsingleton.elim

end Interactive.DuplexSponge
