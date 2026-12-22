/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionBias
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionGames
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeProverLog
public import ArkLib.Interactive.FiatShamir.DuplexSponge.StaticCodec
public import ArkLib.Interactive.FiatShamir.KnowledgeSoundness

/-!
# The last extraction hybrid is the salted Fiat–Shamir extraction game

The last word hybrid with the extraction tail runs the adversary against the simulator
programmed from uniform challenges (`challengeSampler`), the direct verifier, and the extraction
tail on the final word cache. This file shows that it has the output law of the salted
Fiat–Shamir extraction program of the concrete D2S prover (`d2sProver`), in the Fiat–Shamir world.
The salted output decoder `saltedDecoder` reads the prover's output through `proofOutcome`.

The extractor's keyed handler, run in the world, is the Fiat–Shamir game handler. The keyed cache
of the Fiat–Shamir game only grows, so the challenges on the proof path keep their values when the
extractor runs.

## Main statements

* `nativeWordGameThen_challenge_eq_fiatShamirExtraction` identifies the native direct
  extraction game with the salted Fiat–Shamir experiment against the concrete D2S prover.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}

/-! ## Decoders on salted Fiat–Shamir outcomes -/

section Decoders

variable
  {DecodedWit : Type}
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}

/-- A salted Fiat–Shamir outcome as a DSFS outcome: the same proof, output and verdict. -/
def proofOutcome
    (obs : Outcome plainRoles (ProtocolSpec.narg (Path (saltedProtocol U δ protocol)))
      (saltedFamily ProverOut) StmtOut) :
    Outcome plainRoles (ProtocolSpec.narg (Proof U δ protocol)) ProverOut StmtOut :=
  ⟨proofTranscript obs.1, obs.2.1, obs.2.2⟩

/-- The salted Fiat–Shamir output decoder of a DSFS output decoder. It retains
the proof, output and verdict. -/
def saltedDecoder
    (D : Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit) :
    Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Path (saltedProtocol U δ protocol)))
      (ProverOut := saltedFamily ProverOut) (WitOut := saltedFamily WitOut)
      StmtOut DecodedWit where
  claim tr out := D.claim (proofTranscript tr) out
  witness obs t h := D.witness (proofOutcome obs) t h
  convert tr t w := D.convert (proofTranscript tr) t w

end Decoders

/-! ## The translated prover with output -/

/-! ## Logged runs -/

/-! ## The Fiat–Shamir game -/

section FiatShamirGame

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]

/-- The extractor's keyed handler in the world is the Fiat–Shamir game handler. -/
theorem run'_extractorKeyedImpl_evalDistEq (world : StatefulOracle unifSpec ambient)
    {α : Type}
    (prog : OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn
      (saltedProtocol U δ protocol))) α)
    (keyed : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache)
    (a : world.State) :
    (simulateQ world.withImports.impl
        ((simulateQ (extractorKeyedImpl (ambient := ambient)) prog).run' keyed)).run' a =ᵈ
      Prod.fst <$> (simulateQ (fsGameImpl (U := U) (δ := δ) (protocol := protocol) world)
        prog).run (a, keyed) := by
  have h := run_simulateQ_run_evalDistEq_of_step world.withImports.impl
    (extractorKeyedImpl (ambient := ambient)) (fsGameImpl world) Prod.snd Prod.fst ?_ prog
    (a, keyed)
  · have h' := h.map (fun z => z.1.1)
    simp only [Functor.map_map] at h'
    simpa only [StateT.run'_eq, simulateQ_map, StateT.run_map, Functor.map_map] using h'
  · rintro (n | q | key) ⟨a', c⟩
    · change (simulateQ world.withImports.impl
        ((StateT.lift (query (spec := unifSpec + ambient) (.inl n)) :
          StateT _ (OracleComp (unifSpec + ambient)) _).run c)).run a' =ᵈ _
      rw [fsGameImpl_run_coin]
      simp
    · change (simulateQ world.withImports.impl
        ((StateT.lift (query (spec := unifSpec + ambient) (.inr q)) :
          StateT _ (OracleComp (unifSpec + ambient)) _).run c)).run a' =ᵈ _
      rw [fsGameImpl_run_ambient]
      simp
    · change (simulateQ world.withImports.impl
        (((keyedUniform (ambient := ambient)).withCaching key).run c)).run a' =ᵈ _
      rw [fsGameImpl_run_keyed]
      cases h : c key with
      | some u =>
        rw [QueryImpl.withCaching_run_some _ h, QueryImpl.withCaching_run_some _ h]
        simp
      | none =>
        rw [QueryImpl.withCaching_run_none _ h, QueryImpl.withCaching_run_none _ h]
        have hl := QueryImpl.Stateful.simulateQ_liftComp_run_of_query world.withImports.impl
          (M₀ := unifSpec + ambient) (fun _ _ => rfl)
          ($ᵗ (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol) key)) a'
        simp only [keyedUniform, simulateQ_map, StateT.run_map, hl,
          Functor.map_map]
        exact EvalDistEq.rfl

/-- A step of the Fiat–Shamir game never removes or changes a keyed cache entry. -/
private theorem fsGameImpl_cacheGrows (world : StatefulOracle unifSpec ambient)
    (t : (unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))).Domain)
    (s : world.State × (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) :
    ∀ z ∈ support (((fsGameImpl (U := U) (δ := δ) (protocol := protocol) world) t).run s),
      s.2 ≤ z.2.2 := by
  intro z hz
  rcases s with ⟨a, c⟩
  rcases t with n | q | key
  · rw [fsGameImpl_run_coin, _root_.support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact le_rfl
  · rw [fsGameImpl_run_ambient, _root_.support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact le_rfl
  · rw [fsGameImpl_run_keyed, _root_.support_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact QueryImpl.withCaching_cache_le _ _ _ _ hu

/-- A run of the Fiat–Shamir game never removes or changes a keyed cache entry. -/
private theorem fsGame_run_cacheGrows (world : StatefulOracle unifSpec ambient) {β : Type}
    (prog : OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn
      (saltedProtocol U δ protocol))) β)
    (s : world.State × (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) :
    ∀ z ∈ support ((simulateQ (fsGameImpl (U := U) (δ := δ) (protocol := protocol) world)
      prog).run s), s.2 ≤ z.2.2 :=
  cacheGrows_simulateQ (get := Prod.snd) (fsGameImpl world)
    (fun q => fsGameImpl_cacheGrows world q) prog s

omit [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)] in
/-- A completion from a keyed cache persists in every larger keyed cache. -/
private theorem keyedView_mono
    {c c' : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache}
    (h : c ≤ c') {stmt : StmtIn} {path : Path (saltedProtocol U δ protocol)}
    {view : TranscriptAt plainRoles (saltedProtocol U δ protocol) path}
    (hv : keyedView c stmt path = some view) :
    keyedView c' stmt path = some view := by
  unfold keyedView at hv ⊢
  rw [completeWith_eq_some_iff] at hv ⊢
  exact fun e he => h (hv e he)

/-- After completing a path in the Fiat–Shamir game, the keyed cache completes the
path to the returned view. -/
private theorem fsGame_complete_keyedView (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (path : Path (saltedProtocol U δ protocol))
    (s : world.State × (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) :
    ∀ z ∈ support ((simulateQ (fsGameImpl (U := U) (δ := δ) (protocol := protocol) world)
      (simulateQ QueryImpl.challengeWithCoins (complete stmt path))).run s),
        keyedView z.2.2 stmt path = some z.1 := by
  intro z hz
  unfold fsGameImpl at hz
  rw [StatefulOracle.runStage_complete, _root_.support_map] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact (completeWith_eq_some_iff _ path _ y.1).mpr
    (complete_cache_hits stmt path uniformSampleImpl s.2 y hy)

end FiatShamirGame

/-! ## The translated prover's Fiat–Shamir log -/

section TranslatedLog

local notation "FSSpec" =>
  unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [Fintype U] [∀ n, SampleableType (Vector U n)]

end TranslatedLog

/-! ## Coupling the word game with the Fiat–Shamir game -/

/-! ## The extraction hybrid -/

section Extraction

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [Fintype U] [∀ n, SampleableType (Vector U n)]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  {WitIn DecodedWit : Type}
  (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
  (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))

/-- The extraction tail in the Fiat–Shamir game, from a game state: on acceptance with a
decoded output witness, complete the salted path from the keyed cache and run `E` in the
Fiat–Shamir game on the given prover log and the verifier log of the completed view. -/
noncomputable def keyedExtractionTail (world : StatefulOracle unifSpec ambient)
    (x : StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
    (proveLog : QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)))
    (d : Option StmtOut × QueryLog ambient)
    (state : world.State × (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache) :
    ProbComp (StmtIn ×
        DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn) := do
  let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) := ⟨x.2.1, ()⟩
  let obs : DuplexSpongeOutcome (δ := δ) StmtOut ProverOut := ⟨tr, x.2.2, d.1⟩
  let wit ← match h : obs.2.2 with
    | none => pure none
    | some t => ((D x.1).reader obs t h).elim (pure none) fun out =>
        match keyedView state.2 x.1 (saltedPath tr.1) with
        | none => pure none
        | some view => Prod.fst <$> (simulateQ (fsGameImpl (U := U) (δ := δ) world)
            (E x.1 (saltedTranscript tr) out proveLog
              (FiatShamir.verifierLog x.1 view d.2)).run).run state
  pure ⟨x.1, obs, wit⟩

omit [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)] [Fintype U]
  [∀ n, SampleableType (Vector U n)] [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))] in
/-- The word view and the logged source decision are the logged salted Fiat–Shamir
completion and decision routed into the hybrid interface. -/
private theorem directDecision_eq
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    (do
      let view ← wordView codec stmt proof
      liftAmbientHybrid codec (V.verify stmt view.1).run.withQueryLog) =
    Prod.snd <$> simulateQ (directRoute codec) (do
      let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt (saltedPath proof))
      let z ← simulateQ QueryImpl.verifierWithCoins
        ((prependSaltVerifier (U := U) V δ).verify stmt view.1).run.withQueryLog
      pure (view, z)) := by
  simp only [simulateQ_bind, simulateQ_pure, _root_.map_bind, LawfulApplicative.map_pure,
    wordView, wordViewProgram, liftWord, simulateQ_map, bind_map_left]
  congr 1
  · simp only [← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    intro q
    simp only [QueryImpl.apply_compose]
    change _ = simulateQ (directRoute codec) (query (spec := unifSpec + (ambient +
      keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))) (.inr (.inr q)))
    simp only [HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, LawfulFunctor.id_map]
    rfl
  · funext view
    simp only [← QueryImpl.simulateQ_compose, liftAmbientHybrid, prependSaltVerifier,
      _root_.bind_pure]
    congr 1

/-- The word view and the logged source decision in the word game have the law of the
logged salted Fiat–Shamir completion and decision in the Fiat–Shamir game. -/
private theorem directDecision_evalDistEq (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (stmt : StmtIn) (proof : Proof U δ protocol)
    (s : world.State × WordState StmtIn U δ codec) :
    Prod.map id (fun s => (s.1, keyedCacheOf s.2.2)) <$>
        (simulateQ (wordGameImpl codec world.impl (challengeSampler codec)) (do
          let view ← wordView codec stmt proof
          liftAmbientHybrid codec (V.verify stmt view.1).run.withQueryLog)).run s =ᵈ
      (fun p => (p.1.2, p.2)) <$> (simulateQ (fsGameImpl (U := U) (δ := δ) world) (do
        let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt (saltedPath proof))
        let z ← simulateQ QueryImpl.verifierWithCoins
          ((prependSaltVerifier (U := U) V δ).verify stmt view.1).run.withQueryLog
        pure (view, z))).run (s.1, keyedCacheOf s.2.2) := by
  rw [directDecision_eq, simulateQ_map, StateT.run_map, Functor.map_map,
    ← QueryImpl.simulateQ_compose]
  refine EvalDistEq.trans ?_ ((evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (wordGameImpl codec world.impl (challengeSampler codec) ∘ₛ directRoute codec)
    (fsGameImpl world) (fun s => (s.1, keyedCacheOf s.2.2))
    (directRoute_evalDistEq (δ := δ) (StmtIn := StmtIn) world codec) _ s).map _)
  rw [Functor.map_map]
  exact EvalDistEq.rfl

/-! ## Identifying the native extraction game -/

local notation "Words" c => unifSpec + (ambient + challengeWordSpec StmtIn U δ c)
local notation "WordCache" c => OracleSpec.QueryCache (challengeWordSpec StmtIn U δ c)
local notation "KeyedCache" =>
  OracleSpec.QueryCache (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))

private theorem nativeDirectDecision_evalDistEq (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn)
    (proof : Proof U δ protocol) (s : world.State × WordCache codec) :
    (fun z => ((z.1.1, z.1.2.publicQueries.fst), (z.2.1, keyedCacheOf z.2.2))) <$>
      (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
        (nativeDirectDecide V codec stmt proof).withQueryLog).run s =ᵈ
      (fun p => (p.1.2, p.2)) <$> (simulateQ (fsGameImpl (U := U) (δ := δ) world) (do
        let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt (saltedPath proof))
        let z ← simulateQ QueryImpl.verifierWithCoins
          ((prependSaltVerifier (U := U) V δ).verify stmt view.1).run.withQueryLog
        pure (view, z))).run (s.1, keyedCacheOf s.2) := by
  refine EvalDistEq.trans ?_ (directDecision_evalDistEq world V codec stmt proof
    (s.1, ({}, s.2)))
  rcases s with ⟨a, cache⟩
  rw [run_nativeDirectDecide_withQueryLog_eq]
  simp only [wordView, simulateQ_bind, StateT.run_bind, run_liftWord, run_liftAmbientHybrid,
    bind_map_left, _root_.map_bind, Functor.map_map]
  have hforget : Prod.fst <$> (wordViewProgram codec stmt proof).withQueryLog =
      wordViewProgram codec stmt proof := loggingOracle.fst_map_run_simulateQ _
  have hrun := congrArg (fun p =>
    (simulateQ (challengeSampler codec).withCaching p).run cache) hforget
  simp only [simulateQ_map, StateT.run_map] at hrun
  rw [← hrun, bind_map_left]
  simp only [QueryLog.publicQueries, QueryLog.snd_append, QueryLog.snd_inr,
    QueryLog.fst_append, QueryLog.fst_inr, QueryLog.fst_inl, List.nil_append,
    LawfulApplicative.map_pure]
  simp only [map_eq_pure_bind, Prod.map, id_eq]
  rfl

omit [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))] in
private theorem d2sProver_nargProgram_map (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    (d2sProver codec adv).nargProgram =
      (fun z => (z.1, ⟨saltedPath z.2.1, z.2.2⟩)) <$> d2sProgram codec adv.nargProgram := by
  simp only [AdaptiveProver.nargProgram, d2sProver, map_eq_bind_pure_comp, Function.comp_def]
  rfl

local notation "Extracted" => StmtIn ×
  DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn
local notation "ProveLog" => QueryLog (ambient + keyedChallengeSpec StmtIn
  (saltedProtocol U δ protocol))

/-- Invoke the canonical extractor on the native direct game's actual logs and word cache. -/
noncomputable def nativeDirectExtractionPost (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      QueryLog (Words codec)) × (Option StmtOut × QueryLog (Words codec)))
    (a : world.State) (cache : WordCache codec) : ProbComp Extracted :=
  keyedExtractionTail D E world p.1.1 (saltedLog (decodedWordLog codec p.1.2))
    (p.2.1, p.2.2.publicQueries.fst) (a, keyedCacheOf cache)

omit [Fintype U] [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))] in
/-- Split native direct extraction into the logged translated prover, cached view construction,
and logged ambient decision. The extraction tail receives the final keyed cache. -/
theorem nativeWordGameThen_nativeDirectExtractionPost_evalDistEq
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    nativeWordGameThen codec world sampler (nativeDirectLoggedPrefix V codec adv)
      (nativeDirectExtractionPost D E world codec) =ᵈ (do
        let a ← world.init
        let p ← (simulateQ (cachedWordSourceImpl codec world sampler)
          (D2SQuery.transformTotal codec adv.nargProgram).withQueryLog).run (a, ∅)
        let x := p.1.1
        let v ← (simulateQ sampler.withCaching (wordViewProgram codec x.1 x.2.1)).run p.2.2
        let d ← (simulateQ world.impl (V.verify x.1 v.1.1).run.withQueryLog).run p.2.1
        keyedExtractionTail D E world x (saltedLog (decodedWordLog codec p.1.2))
          d.1 (d.2, keyedCacheOf v.2)) := by
  simp only [nativeWordGameThen, nativeDirectLoggedPrefix, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, bind_assoc, LawfulMonad.pure_bind]
  refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun p => ?_
  have h := congrArg
    (fun run : ProbComp ((Option StmtOut × QueryLog ambient) × (world.State × WordCache codec)) =>
      run >>= fun d => keyedExtractionTail D E world p.1.1
        (saltedLog (decodedWordLog codec p.1.2)) d.1 (d.2.1, keyedCacheOf d.2.2))
    (run_nativeDirectDecide_ambientLog_eq codec world sampler V p.1.1.1 p.1.1.2.1 p.2.1 p.2.2)
  simp only [bind_map_left, bind_assoc, LawfulMonad.pure_bind] at h
  rw [← h]
  exact EvalDistEq.rfl

/-- Running the concrete DSFS adversary and the logged direct verifier in the uniform challenge
hybrid has the law of adaptive extraction for the canonical Fiat–Shamir argument. -/
theorem nativeWordGameThen_challenge_eq_fiatShamirExtraction
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    nativeWordGameThen codec world (challengeSampler codec) (nativeDirectLoggedPrefix V codec adv)
      (nativeDirectExtractionPost D E world codec) =ᵈ
      (fun z => (⟨z.1, proofOutcome z.2.1, z.2.2⟩ : Extracted)) <$>
        (world.prod (.cached _)).experiment
          (NARG.extractionProgram (prependSaltVerifier (U := U) V δ).fiatShamir
            (fun stmt => (saltedDecoder (D stmt)).reader) E
            (d2sProver codec adv)) := by
  simp only [nativeWordGameThen, nativeDirectLoggedPrefix, StatefulOracle.experiment,
    StatefulOracle.runGame, StatefulOracle.prod, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure,
    _root_.map_bind, bind_assoc, LawfulMonad.pure_bind, StateT.run'_eq]
  refine EvalDistEq.bind_right _ fun a => ?_
  change _ =ᵈ _ <$> Prod.fst <$> (simulateQ (fsGameImpl world) _).run
    (a, (∅ : KeyedCache))
  let next (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      ProveLog) × (world.State × KeyedCache)) : ProbComp Extracted := do
    let x := p.1.1
    let d ← (simulateQ (fsGameImpl (U := U) (δ := δ) world) (do
      let view ← simulateQ QueryImpl.challengeWithCoins (complete x.1 (saltedPath x.2.1))
      let z ← simulateQ QueryImpl.verifierWithCoins
        ((prependSaltVerifier (U := U) V δ).verify x.1 view.1).run.withQueryLog
      pure (view, z))).run p.2
    keyedExtractionTail D E world x p.1.2 d.1.2 d.2
  have hProve := (d2sProgram_logged_evalDistEq codec world adv.nargProgram a).symm.bind_left next
  refine EvalDistEq.trans ?_ (EvalDistEq.trans hProve ?_)
  · rw [bind_map_left]
    refine EvalDistEq.bind_right _ fun p => ?_
    have hdec := nativeDirectDecision_evalDistEq world V codec p.1.1.1 p.1.1.2.1 p.2
    have h := hdec.bind_left (fun d => keyedExtractionTail D E world p.1.1
      (saltedLog (decodedWordLog codec p.1.2)) d.1 d.2)
    simpa only [nativeDirectExtractionPost, next, bind_map_left] using h
  · unfold NARG.extractionProgram
    rw [d2sProver_nargProgram_map]
    simp only [next, withQueryLog_map, bind_map_left, FiatShamir.liftComp_logged_verify,
      simulateQ_map, StateT.run_map, simulateQ_bind, StateT.run_bind,
      bind_assoc, simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind, _root_.map_bind]
    refine EvalDistEq.bind_right _ fun z => ?_
    refine EvalDistEq.bind_congr_of_support _ fun v hv => ?_
    refine EvalDistEq.bind_congr_of_support _ fun w hw => ?_
    have hK := keyedView_mono (fsGame_run_cacheGrows world _ v.2 w hw)
      (fsGame_complete_keyedView world _ _ z.2 v hv)
    rcases z with ⟨⟨⟨stmt, ⟨salt, path⟩, out⟩, fslog⟩, st⟩
    rcases w with ⟨⟨_ | t, dlog⟩, st'⟩
    · simp only [keyedExtractionTail, LawfulMonad.pure_bind, simulateQ_pure, StateT.run_pure,
        LawfulApplicative.map_pure]
      rfl
    · dsimp only at hK ⊢
      unfold keyedExtractionTail
      simp only [Extractor.OutputDecoder.reader, saltedDecoder, proofOutcome, proofTranscript]
      generalize (D stmt).witness _ t _ = r
      rcases r with _ | wout
      · simp only [Option.map_none, Option.elim_none, LawfulMonad.pure_bind]
        exact EvalDistEq.rfl
      · simp only [Option.map_some, Option.elim_some, hK, simulateQ_bind, StateT.run_bind,
          _root_.map_bind, simulateQ_pure, StateT.run_pure, LawfulApplicative.map_pure,
          bind_map_left]
        exact EvalDistEq.rfl

end Extraction

end Interactive.DuplexSponge
