/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunExtractionIdeal

/-!
# Generic knowledge soundness reduction (no `ChallengesAligned`, no `hpos`)

Completes the ideal-to-Fiat–Shamir extraction reduction for arbitrary `ProtocolSpec` trees and
`Codec`s on top of `RunExtractionIdeal`:

* `lazyDirectLoggedPrefix` / `isChargeBound_lazyDirectLoggedPrefix`: logged lazy prover and
  direct verifier on the original protocol, charged at most `(min R k * Q) * bias.max + bias.total`
  on the original `bias : Codec.PathBias protocol codec`.
* `nativeWordGameThen_challenge_eq_fiatShamirExtraction_lazy`: identifies the uniform-challenge
  hybrid with canonical salted Fiat–Shamir extraction against `LazyRun.lazyD2SProver`.
* `prEvent_packTracked_le_lazyWordGame`: couples the tracked packed game to the lazy word game.
* `prEvent_extractionProgram_duplexSpongeFiatShamir_run_le`: full ideal-to-FS extraction event
  bound with zero `ChallengesAligned` and zero `hpos` assumptions.
-/

@[expose] public section

namespace Interactive.DuplexSponge.RunExtraction

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open DuplexSpongeFS ProverTransform DSTraceStorage D2SQuery TraceTransform LazyRun
open RunTraceReplay
open scoped NNReal ENNReal

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec}

local notation "Word" c => challengeWordSpec StmtIn U δ c
local notation "Forward" => duplexSpongeForwardOracle StmtIn U
local notation "Full" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)
local notation "Words" c => unifSpec + (ambient + challengeWordSpec StmtIn U δ c)
local notation "SpongeLog" => QueryLog (ambient + duplexSpongeOracle StmtIn U)
local notation "TargetLog" => QueryLog (ambient + targetSpec StmtIn U δ protocol)

section Hops

variable [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  {WitIn DecodedWit : Type}

/-- Logged lazy prover and direct verifier prefix on the original protocol. -/
def lazyDirectLoggedPrefix
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (Words codec)
      (((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
          QueryLog (Words codec)) × (Option StmtOut × QueryLog (Words codec))) := do
  let p ← (LazyRun.transformTotal codec adv.nargProgram).withQueryLog
  let d ← (nativeDirectDecide V codec p.1.1 p.1.2.1).withQueryLog
  pure (p, d)

omit [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)] in
/-- The lazy logged prefix has bias charge at most `(min R k * Q) * bias.max + bias.total`
directly on the original `bias : Codec.PathBias protocol codec`. -/
theorem isChargeBound_lazyDirectLoggedPrefix
    (codec : Codec protocol U) {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k)
    (bias : Codec.PathBias protocol codec)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : Nat}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U))
      Q) :
    IsChargeBound (lazyDirectLoggedPrefix V codec adv)
      (nativeWordCharge (ambient := ambient) bias)
      ((min (SpongeSize.R U) k * Q) * bias.max + bias.total) := by
  have hcb_log {κ α : Type} {spec : OracleSpec κ} {program : OracleComp spec α}
      {charge : κ → ℝ≥0} {budget : ℝ≥0} (h : IsChargeBound program charge budget) :
      IsChargeBound program.withQueryLog charge budget := by
    apply (isChargeBound_map_iff' Prod.fst program.withQueryLog).1
    have hforget : Prod.fst <$> program.withQueryLog = program :=
      loggingOracle.fst_map_run_simulateQ program
    rwa [hforget]
  refine IsChargeBound.bind (hcb_log
    (LazyRun.isChargeBound_transformTotal (δ := δ) codec hK bias _ hQ)) fun p => ?_
  exact (IsChargeBound.bind (B₂ := 0)
    (hcb_log (isChargeBound_nativeDirectDecide bias V p.1.1 p.1.2.1))
    fun _ => isChargeBound_pure _).mono (add_zero _).le

omit [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- Split `nativeWordGameThen` with `lazyDirectLoggedPrefix` into logged prover, cached view
construction, and logged ambient decision. -/
theorem nativeWordGameThen_lazyDirectExtractionPost_evalDistEq
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (sampler : QueryImpl (Word codec) ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    nativeWordGameThen codec world sampler (lazyDirectLoggedPrefix V codec adv)
      (nativeDirectExtractionPost D E world codec) =ᵈ (do
        let a ← world.init
        let p ← (simulateQ (cachedWordSourceImpl codec world sampler)
          (LazyRun.transformTotal codec adv.nargProgram).withQueryLog).run (a, ∅)
        let x := p.1.1
        let v ← (simulateQ sampler.withCaching (wordViewProgram codec x.1 x.2.1)).run p.2.2
        let d ← (simulateQ world.impl (V.verify x.1 v.1.1).run.withQueryLog).run p.2.1
        keyedExtractionTail D E world x (saltedLog (decodedWordLog codec p.1.2))
          d.1 (d.2, keyedCacheOf v.2)) := by
  simp only [nativeWordGameThen, lazyDirectLoggedPrefix, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, bind_assoc, LawfulMonad.pure_bind]
  refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun p => ?_
  have h := congrArg
    (fun run => run >>= fun d => keyedExtractionTail D E world p.1.1
      (saltedLog (decodedWordLog codec p.1.2)) d.1 (d.2.1, keyedCacheOf d.2.2))
    (run_nativeDirectDecide_ambientLog_eq codec world sampler V p.1.1.1 p.1.1.2.1 p.2.1 p.2.2)
  simp only [bind_map_left, bind_assoc, LawfulMonad.pure_bind] at h
  rw [← h]
  exact EvalDistEq.rfl

omit [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- Under `challengeSampler`, `nativeWordGameThen` with `lazyDirectLoggedPrefix` has the exact
law of salted Fiat–Shamir extraction against `LazyRun.lazyD2SProver`. -/
theorem nativeWordGameThen_challenge_eq_fiatShamirExtraction_lazy
    [Fintype U]
    [∀ node : ChallengeNode plainRoles protocol,
      DecidableEq (Move plainRoles (node.val.position protocol))]
    [∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol))]
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    nativeWordGameThen codec world (challengeSampler codec) (lazyDirectLoggedPrefix V codec adv)
      (nativeDirectExtractionPost D E world codec) =ᵈ
      (fun z => (⟨z.1, proofOutcome z.2.1, z.2.2⟩ :
        StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn)) <$>
        (world.prod (.cached _)).experiment
          (NARG.extractionProgram (prependSaltVerifier (U := U) V δ).fiatShamir
            (fun stmt => (saltedDecoder (D stmt)).reader) E
            (LazyRun.lazyD2SProver codec adv)) := by
  simp only [nativeWordGameThen, lazyDirectLoggedPrefix, StatefulOracle.experiment,
    StatefulOracle.runGame, StatefulOracle.prod, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, _root_.map_bind, bind_assoc, LawfulMonad.pure_bind,
    StateT.run'_eq]
  refine EvalDistEq.bind_right _ fun a => ?_
  change _ =ᵈ _ <$> Prod.fst <$> (simulateQ (fsGameImpl world) _).run
    (a, (∅ : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache))
  let next (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      QueryLog (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))) ×
      (world.State × (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache)) :
      ProbComp (StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn) := do
    let x := p.1.1
    let d ← (simulateQ (fsGameImpl (U := U) (δ := δ) world) (do
      let view ← simulateQ QueryImpl.challengeWithCoins (complete x.1 (saltedPath x.2.1))
      let z ← simulateQ QueryImpl.verifierWithCoins
        ((prependSaltVerifier (U := U) V δ).verify x.1 view.1).run.withQueryLog
      pure (view, z))).run p.2
    keyedExtractionTail D E world x p.1.2 d.1.2 d.2
  let hraw := codecTransform_saltedSource_logged_evalDistEq (δ := δ) codec world
    (LazyRun.transformTotal codec adv.nargProgram) a
  have hlog : (simulateQ (fsGameImpl world) ((fun z => (z.1, z.2.publicQueries)) <$>
      (LazyRun.lazyD2SProgram (δ := δ) codec adv.nargProgram).withQueryLog)).run (a, ∅) =ᵈ
      (fun z => ((z.1.1, saltedLog (decodedWordLog codec z.1.2)),
        (z.2.1, keyedCacheOf z.2.2))) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          (LazyRun.transformTotal codec adv.nargProgram).withQueryLog).run (a, ∅) := by
    unfold LazyRun.lazyD2SProgram
    have hdc : ∀ (d₁ d₂ : ∀ node : ChallengeNode plainRoles protocol,
        DecidableEq (Move plainRoles (node.val.position protocol))),
        @codecTransform ι StmtIn U ambient _ _ δ protocol _ _ d₁ codec
          (StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
          (LazyRun.transformTotal codec adv.nargProgram) =
        @codecTransform ι StmtIn U ambient _ _ δ protocol _ _ d₂ codec
          (StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
          (LazyRun.transformTotal codec adv.nargProgram) :=
      fun d₁ d₂ => by rw [show d₁ = d₂ from funext fun _ => Subsingleton.elim _ _]
    rw [hdc _ (fun node a b => Classical.propDecidable (a = b))]
    exact hraw
  have hProve := hlog.symm.bind_left next
  refine EvalDistEq.trans ?_ (EvalDistEq.trans hProve ?_)
  · rw [bind_map_left]
    refine EvalDistEq.bind_right _ fun p => ?_
    have hdec := nativeDirectDecision_evalDistEq world V codec p.1.1.1 p.1.1.2.1 p.2
    have h := hdec.bind_left (fun d => keyedExtractionTail D E world p.1.1
      (saltedLog (decodedWordLog codec p.1.2)) d.1 d.2)
    simpa only [nativeDirectExtractionPost, next, bind_map_left] using h
  · have hmap : (LazyRun.lazyD2SProver codec adv).nargProgram =
        (fun z => (z.1, ⟨saltedPath z.2.1, z.2.2⟩)) <$>
          LazyRun.lazyD2SProgram codec adv.nargProgram := by
      simp only [AdaptiveProver.nargProgram, LazyRun.lazyD2SProver, map_eq_bind_pure_comp,
        Function.comp_def]
      rfl
    unfold NARG.extractionProgram
    rw [hmap]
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

/-! ## Step 2: packed tracked execution to lazy word game -/

omit [∀ node, SampleableType (challengeSpec plainRoles protocol node)] in
/-- **Step 2 (packed tracked → lazy word game):** couples the tracked `packCodec` extraction
run with `gameEagerLazyTraceImpl`, erases the verifier sponge prefix using
`saltedLog_restoreZeroVerifierLog_traceFromCacheRun_verifier` and `cleanExtractionTail`, drops
ghost state and dummy `laterEntries` fills, and identifies the result with
`lazyDirectLoggedPrefix`. -/
theorem prEvent_packTracked_le_lazyWordGame
    (codec : Codec protocol U)
    [DecidableEq (ChallengeNode plainRoles (packSpec protocol codec))]
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (event : StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn → Prop) :
    prEvent (world.init >>= fun a =>
      (simulateQ (gameImpl world.impl (trackedTotalImpl (packCodec protocol codec)
          (uniformWordSource (StmtIn := StmtIn) (U := U) (δ := δ)
            (protocol := packSpec protocol codec) (packCodec protocol codec))))
        (dsfsLoggedPrefix (packVerifier codec V) (packCodec protocol codec)
          (packAdversary codec adv))).run (a, ⟨[], {}, ∅, false⟩) >>= fun z =>
      let pOg := (((z.1.1.1.1, ⟨⟨z.1.1.1.2.1.1, (packPathEquiv protocol codec).symm
        z.1.1.1.2.1.2⟩, z.1.1.1.2.2⟩), z.1.1.2), z.1.2)
      (fun outcome => event outcome ∧ traceExtractionGood (packCodec protocol codec) z.2.2) <$>
        (simulateQ world.withImports.impl
          (nativeCacheExtractionTailRun codec D E pOg
            (slicePackCacheAll codec z.2.2.cache))).run' z.2.1) ≤
    prEvent (event <$> nativeWordGameThen codec world (wordSampler codec)
      (lazyDirectLoggedPrefix V codec adv) (nativeDirectExtractionPost D E world codec)) := by
  have htarget := nativeWordGameThen_lazyDirectExtractionPost_evalDistEq D E world codec
    (wordSampler codec) V adv
  rw [htarget.prEvent_eq event]
  simp only [_root_.map_bind]
  refine prEvent_bind_mono_of_support _ _ _ fun a _ => ?_
  -- Clean tail probability given `(x, pOcLog, view, st)`.
  let cleanTailPr (x : StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
      (pOcLog : TargetLog) (view : TranscriptAt plainRoles protocol x.2.1.2)
      (st : world.State) : ProbComp Prop := do
    let d ← (simulateQ world.impl (V.verify x.1 view.1).run.withQueryLog).run st
    event <$> cleanExtractionTail D E world x pOcLog view d.1.1 d.1.2 d.2
  -- Step 2a: split LHS into prover + verifier and couple prover with `gameEagerLazyTraceImpl`.
  let packImpl := trackedTotalImpl (δ := δ) (packCodec protocol codec)
    (uniformWordSource (StmtIn := StmtIn) (U := U) (δ := δ)
      (protocol := packSpec protocol codec) (packCodec protocol codec))
  let packStart : TrackedWordState StmtIn U δ (packCodec protocol codec) :=
    ⟨[], {}, ∅, false⟩
  let verifCont (r : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      (Full).QueryLog) × (world.State × TrackedWordState StmtIn U δ (packCodec protocol codec))) :
      ProbComp Prop := do
    let x := r.1.1
    let s ← (simulateQ packImpl (simulateQ forwardSpongeToFull
      (completeFromStart (packSpec protocol codec) (packCodec protocol codec) x.1 x.2.1.1
        (packPathEquiv protocol codec x.2.1.2)).withQueryLog)).run r.2.2
    let d ← (simulateQ world.impl
      (V.verify x.1 (unpackView protocol codec x.2.1.2 s.1.1.1).1).run.withQueryLog).run r.2.1
    let vl : SpongeLog := QueryLog.inr (s.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
    (fun outcome => event outcome ∧ traceExtractionGood (packCodec protocol codec) s.2) <$>
      (simulateQ world.withImports.impl
        (nativeCacheExtractionTailRun codec D E (r.1, (d.1.1, vl))
          (slicePackCacheAll codec s.2.cache))).run' d.2
  have hlhs_eq : (simulateQ (gameImpl world.impl packImpl)
        (dsfsLoggedPrefix (packVerifier codec V) (packCodec protocol codec)
          (packAdversary codec adv))).run (a, packStart) >>= (fun z =>
      let pOg := (((z.1.1.1.1, ⟨⟨z.1.1.1.2.1.1, (packPathEquiv protocol codec).symm
        z.1.1.1.2.1.2⟩, z.1.1.1.2.2⟩), z.1.1.2), z.1.2)
      (fun outcome => event outcome ∧ traceExtractionGood (packCodec protocol codec) z.2.2) <$>
        (simulateQ world.withImports.impl
          (nativeCacheExtractionTailRun codec D E pOg
            (slicePackCacheAll codec z.2.2.cache))).run' z.2.1) =
      (simulateQ (gameImpl world.impl packImpl) adv.nargProgram.withQueryLog).run (a, packStart) >>=
        verifCont := by
    rw [run_dsfsLoggedPrefix_eq_split, packAdversary_nargProgram, withQueryLog_map,
      simulateQ_map, StateT.run_map, bind_map_left]
    simp only [bind_assoc, LawfulMonad.pure_bind]
    refine bind_congr fun r => ?_
    refine bind_congr fun s => ?_
    have hvp : (packVerifier codec V).verify r.1.1.1 s.1.1.1.1 =
        V.verify r.1.1.1 (unpackView protocol codec r.1.1.2.1.2 s.1.1.1).1 := by
      dsimp only [packVerifier]
      have haux : ∀ (p₁ p₂ : Path protocol) (_ : p₁ = p₂)
          (t : Generic.Transcript plainRoles (packSpec protocol codec))
          (h₁ : t.path = packPathEquiv protocol codec p₁)
          (h₂ : t.path = packPathEquiv protocol codec p₂),
          (unpackView protocol codec p₁ ⟨t, h₁⟩).1 =
            (unpackView protocol codec p₂ ⟨t, h₂⟩).1 := by
        rintro _ _ rfl _ _ _; rfl
      rw [haux _ _ (by rw [s.1.1.1.2]; exact Equiv.symm_apply_apply _ _) s.1.1.1.1
        (Equiv.apply_symm_apply _ s.1.1.1.1.path).symm s.1.1.1.2]
    rw [hvp]
    have hsigma : ∀ {salt : Vector U δ} {p₁ p₂ : Path protocol} (_ : p₁ = p₂)
        (h : ProverOut ⟨(salt, p₁), ()⟩ = ProverOut ⟨(salt, p₂), ()⟩)
        (pr : ProverOut ⟨(salt, p₁), ()⟩),
        (⟨(salt, p₂), cast h pr⟩ :
          (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) = ⟨(salt, p₁), pr⟩ := by
      rintro _ _ _ rfl _ _; rfl
    refine bind_congr fun d => ?_
    rw [hsigma (Equiv.symm_apply_apply (packPathEquiv protocol codec) r.1.1.2.1.2).symm]
  change prEvent ((simulateQ (gameImpl world.impl packImpl)
        (dsfsLoggedPrefix (packVerifier codec V) (packCodec protocol codec)
          (packAdversary codec adv))).run (a, packStart) >>= _) ≤ _
  rw [hlhs_eq]
  have hcouple := simulateQ_trackedPack_evalDistEq_eagerLazyTrace (δ := δ) codec world.impl
    adv.nargProgram a {} ∅ ∅ [] [] []
    (EagerLazyTraceInv.empty (ι := ι) (ambient := ambient) (δ := δ) codec).ghost
  have hempty : samplePending codec (∅ : (Word (packCodec protocol codec)).QueryCache) [] =
      pure [] := rfl
  simp only [hempty, LawfulMonad.pure_bind] at hcouple
  have hpack_eq := (hcouple.bind_left verifCont).prEvent_eq id
  simp only [LawfulFunctor.id_map] at hpack_eq
  dsimp only [packImpl, packStart]
  rw [show ({ table := [], wrapper := {}, cache := ∅ } :
        TrackedWordState StmtIn U δ (packCodec protocol codec)) =
      { table := [], wrapper := (toPackState ({} : LazyTotalState StmtIn U δ codec) []).wrapper,
        cache := ∅ } from rfl, hpack_eq]
  -- Step 2b: for every prover state `r`, erase `p'` and the packed verifier prefix.
  have hstep1 : prEvent ((simulateQ (gameEagerLazyTraceImpl codec world.impl)
        adv.nargProgram.withQueryLog).run (a, ({}, ∅, ∅, [], [], [])) >>= fun r =>
      samplePending codec r.2.2.2.1 r.2.2.1.wrapper.pending >>= fun p' =>
      verifCont (r.1, (r.2.1, ⟨r.2.2.2.2.2.1, (toPackState r.2.2.1 p').wrapper,
        r.2.2.2.1, r.2.2.1.aborted⟩))) ≤
    prEvent ((simulateQ (gameEagerLazyTraceImpl codec world.impl)
        adv.nargProgram.withQueryLog).run (a, ({}, ∅, ∅, [], [], [])) >>= fun r =>
      (simulateQ (wordSampler (packCodec protocol codec)).withCaching
        (wordViewProgram (packCodec protocol codec) r.1.1.1
          ⟨r.1.1.2.1.1, packPathEquiv protocol codec r.1.1.2.1.2⟩)).run r.2.2.2.1 >>= fun y =>
      cleanTailPr r.1.1 r.2.2.2.2.2.2.2 (unpackView protocol codec r.1.1.2.1.2 y.1) r.2.1) := by
    refine prEvent_bind_mono_of_support _ _ _ fun r hr => ?_
    have hinv := simulateQ_eagerLazyTrace_preserves_invs codec world.impl adv.nargProgram
      a {} ∅ ∅ [] [] [] [] (EagerLazyTraceInv.empty codec) hr
    have hoc_in := simulateQ_eagerLazyTrace_oc_in_packNodes codec world.impl
      adv.nargProgram.withQueryLog a {} ∅ ∅ [] [] []
      (fun _ h => by simp [QueryCache.empty_apply] at h) hr
    have hpr_const : ∀ p' ∈ support (samplePending codec r.2.2.2.1 r.2.2.1.wrapper.pending),
        prEvent (verifCont (r.1, (r.2.1, ⟨r.2.2.2.2.2.1, (toPackState r.2.2.1 p').wrapper,
          r.2.2.2.1, r.2.2.1.aborted⟩))) ≤
        prEvent ((simulateQ (wordSampler (packCodec protocol codec)).withCaching
          (wordViewProgram (packCodec protocol codec) r.1.1.1
            ⟨r.1.1.2.1.1, packPathEquiv protocol codec r.1.1.2.1.2⟩)).run r.2.2.2.1 >>= fun y =>
          cleanTailPr r.1.1 r.2.2.2.2.2.2.2 (unpackView protocol codec r.1.1.2.1.2 y.1) r.2.1) := by
      intro p' hp'
      have hstart_mem : (r.1, (r.2.1, ⟨r.2.2.2.2.2.1, (toPackState r.2.2.1 p').wrapper,
          r.2.2.2.1, r.2.2.1.aborted⟩)) ∈
          support ((simulateQ (gameImpl world.impl packImpl) adv.nargProgram.withQueryLog).run
            (a, packStart)) := by
        dsimp only [packImpl, packStart]
        rw [show ({ table := [], wrapper := {}, cache := ∅ } :
              TrackedWordState StmtIn U δ (packCodec protocol codec)) =
            { table := [],
              wrapper := (toPackState ({} : LazyTotalState StmtIn U δ codec) []).wrapper,
              cache := ∅ } from rfl, support_eq_of_evalDistEq hcouple]
        simp only [mem_support_bind_iff, mem_support_pure_iff]
        exact ⟨r, hr, p', hp', rfl⟩
      dsimp only [verifCont, packImpl]
      have hsrc_eq : uniformWordSource (StmtIn := StmtIn) (U := U) (δ := δ)
          (protocol := packSpec protocol codec) (packCodec protocol codec) =
          rawCachedWordSource (packCodec protocol codec) (wordSampler (packCodec protocol codec)) :=
        rfl
      rw [hsrc_eq]
      refine prEvent_trackedVerifier_le_wordView_drop (packCodec protocol codec) world
        (wordSampler (packCodec protocol codec)) r.1.1.1
        ⟨r.1.1.2.1.1, packPathEquiv protocol codec r.1.1.2.1.2⟩ r.2.1
        ⟨r.2.2.2.2.2.1, (toPackState r.2.2.1 p').wrapper, r.2.2.2.1, r.2.2.1.aborted⟩
        (completeFromStart (packSpec protocol codec) (packCodec protocol codec) r.1.1.1
          r.1.1.2.1.1 (packPathEquiv protocol codec r.1.1.2.1.2)).withQueryLog
        (fun s => do
          let d ← (simulateQ world.impl
            (V.verify r.1.1.1 (unpackView protocol codec r.1.1.2.1.2 s.1.1.1).1).run.withQueryLog
            ).run r.2.1
          let vl : SpongeLog :=
            QueryLog.inr (s.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
          (fun outcome => event outcome ∧ traceExtractionGood (packCodec protocol codec) s.2) <$>
            (simulateQ world.withImports.impl
              (nativeCacheExtractionTailRun codec D E (r.1, (d.1.1, vl))
                (slicePackCacheAll codec s.2.cache))).run' d.2)
        (fun y => cleanTailPr r.1.1 r.2.2.2.2.2.2.2 (unpackView protocol codec r.1.1.2.1.2 y) r.2.1)
        ?_
      intro s hs
      by_cases hgood : traceExtractionGood (packCodec protocol codec) s.2
      · have ⟨hcfAll, habortAll, hrecAll⟩ := hgood
        obtain ⟨⟨newer, hnewer⟩, hlePC, habortMono⟩ :=
          trackedTotal_uniform_forward_run_mono (packCodec protocol codec) _ _ hs
        have habPre : r.2.2.1.aborted = false := by
          cases he : r.2.2.1.aborted
          · rfl
          · rw [habortMono he] at habortAll; cases habortAll
        have hcfPre : r.2.2.2.2.2.1.CollisionFree := by
          rw [hnewer] at hcfAll; exact hcfAll.of_append
        obtain ⟨_, _, _, _, hagree⟩ := (hinv.good habPre).2 hcfPre
        have hagree' := hagree s.2.wrapper.table newer (slicePackCacheAll codec s.2.cache)
          (hnewer ▸ hrecAll) (hnewer ▸ hcfAll) (fun k v hv => by
            obtain ⟨q, e, he, hnode⟩ := hoc_in k (by simp [hv])
            rcases k with ⟨ks, ksl, knd⟩
            dsimp only at hnode; subst hnode
            rcases hinv.ghost.1 ks ksl q with ⟨_, hocNone⟩ | ⟨w, hpcW, hslices⟩
            · rw [hocNone e he] at hv; cases hv
            · have hsW : s.2.cache (ks, ksl, q) = some ((packCodec protocol codec).decode q w, w) :=
                hlePC hpcW
              have hle_e := contiguous_end_le_total (packNodeEntries_contiguous protocol codec q)
                e he
              have hex : ∃ (q₀ : ChallengeNode plainRoles (packSpec protocol codec))
                  (e₀ : RunEntry codec), e₀ ∈ packNodeEntries protocol codec q₀ ∧
                    e₀.node = e.node := ⟨q, e, he, rfl⟩
              have hqeq : hex.choose = q :=
                packNodeEntries_disjoint hex.choose_spec.choose_spec.1 he
                  hex.choose_spec.choose_spec.2
              have heeq : hex.choose_spec.choose = e := by
                have hm' : hex.choose_spec.choose ∈ packNodeEntries protocol codec q := by
                  simpa only [hqeq] using hex.choose_spec.choose_spec.1
                have hnd := packNodeEntries_nodup protocol codec q
                have hgen : ∀ (es : List (RunEntry codec)) (x y : RunEntry codec),
                    (es.map RunEntry.node).Nodup → x ∈ es → y ∈ es → x.node = y.node → x = y := by
                  intro es; induction es with
                  | nil => intro _ _ _ h; cases h
                  | cons hd tl ih =>
                    intro x y hnd' h1 h2 heq
                    simp only [List.map_cons, List.nodup_cons] at hnd'
                    rcases List.mem_cons.mp h1 with rfl | h1' <;>
                      rcases List.mem_cons.mp h2 with rfl | h2'
                    · rfl
                    · exact False.elim (hnd'.1 (heq ▸ List.mem_map_of_mem h2'))
                    · exact False.elim (hnd'.1 (heq.symm ▸ List.mem_map_of_mem h1'))
                    · exact ih x y hnd'.2 h1' h2' heq
                exact hgen _ _ _ hnd hm' he hex.choose_spec.choose_spec.2
              have haux : ∀ (q₀ : ChallengeNode plainRoles (packSpec protocol codec))
                  (e₀ : RunEntry codec) (_ : q₀ = q) (_ : e₀ = e) (hn : e₀.node = e.node),
                  (match s.2.cache (ks, ksl, q₀) with
                    | none => none
                    | some (_, w₀) => sliceOneEntry codec q₀ e₀ e.node hn w₀) = some v := by
                intro q₀ e₀ hq₀ he₀ hn; subst hq₀; subst he₀
                rw [hsW]; simp only [sliceOneEntry, dite_eq_left hle_e]
                obtain ⟨_, hval⟩ := hslices e₀ he
                simpa only [entrySlice] using hval.symm.trans hv
              dsimp only [slicePackCacheAll]
              rw [dite_eq_left hex]
              convert haux _ _ hqeq heeq hex.choose_spec.choose_spec.2
              cases s.2.cache.toFn (ks, ksl, hex.choose) <;> rfl)
        have hvp_eq : ∀ (p₁ p₂ : Path protocol) (_ : p₁ = p₂)
            (t : Generic.Transcript plainRoles (packSpec protocol codec))
            (h₁ : t.path = packPathEquiv protocol codec p₁)
            (h₂ : t.path = packPathEquiv protocol codec p₂),
            (unpackView protocol codec p₁ ⟨t, h₁⟩).1 =
              (unpackView protocol codec p₂ ⟨t, h₂⟩).1 := by
          rintro _ _ rfl _ _ _; rfl
        obtain ⟨d0, hd0⟩ := OracleComp.support_nonempty
          ((simulateQ world.impl
            (V.verify r.1.1.1
              (unpackView protocol codec r.1.1.2.1.2 s.1.1.1).1).run.withQueryLog).run
            r.2.1)
        let pPack : (((StmtIn × (proof : Proof U δ (packSpec protocol codec)) ×
            ProverOut ⟨⟨proof.1, (packPathEquiv protocol codec).symm proof.2⟩, ()⟩) ×
            (Full).QueryLog) × (Option StmtOut × SpongeLog)) ×
            (world.State × TrackedWordState StmtIn U δ (packCodec protocol codec)) :=
          ((((r.1.1.1, ⟨⟨r.1.1.2.1.1, packPathEquiv protocol codec r.1.1.2.1.2⟩,
              cast (congrArg (fun p => ProverOut ⟨(r.1.1.2.1.1, p), ()⟩)
                (Equiv.symm_apply_apply _ _).symm) r.1.1.2.2⟩),
            r.1.2),
            (d0.1.1, QueryLog.inr (s.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d0.1.2)),
            (d0.2, s.2))
        have hmem : pPack ∈ support ((simulateQ (gameImpl world.impl packImpl)
            (dsfsLoggedPrefix (packVerifier codec V) (packCodec protocol codec)
              (packAdversary codec adv))).run (a, packStart)) := by
          rw [run_dsfsLoggedPrefix_eq_split, packAdversary_nargProgram, withQueryLog_map,
            simulateQ_map, StateT.run_map, bind_map_left]
          simp only [mem_support_bind_iff, mem_support_pure_iff]
          refine ⟨(r.1, (r.2.1, ⟨r.2.2.2.2.2.1, (toPackState r.2.2.1 p').wrapper,
            r.2.2.2.1, r.2.2.1.aborted⟩)), hstart_mem, s, hs, d0, ?_, ?_⟩
          · dsimp only [packVerifier]
            rw [hvp_eq _ _ (by rw [s.1.1.1.2]; exact Equiv.symm_apply_apply _ _) s.1.1.1.1
              (Equiv.apply_symm_apply _ s.1.1.1.1.path).symm s.1.1.1.2]
            exact hd0
          · rfl
        obtain ⟨hist, hstop, hvHist, htblHist, hoccHist, hfill⟩ :=
          trackedTotalGame_good_mem_historyCompletion (packCodec protocol codec)
            (packCodec_challengesAligned protocol codec) world.impl _ a pPack hmem
            hcfAll habortAll
        have hhist_mem := stoppedHistoryGame_mem_support (packCodec protocol codec) world.impl _
          (a, {}) trivial (pPack.1, pPack.2.1, hist) hstop
        have hocc_pPack := historyImpl_run_dsfsLoggedPrefix_occurrences (packCodec protocol codec)
          world.impl (packVerifier codec V) (packAdversary codec adv) (a, {})
          (pPack.1, pPack.2.1, hist) hhist_mem
        simp only [List.append_nil] at hocc_pPack
        have hocc_eq : ∀ dlog : ambient.QueryLog,
            occurrenceTable (taggedPrefixLogs r.1.2
              (QueryLog.inr (s.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl dlog)) =
            s.2.wrapper.table := fun dlog => by
          rw [← hoccHist, hocc_pPack]
          simp only [taggedPrefixLogs, occurrenceTable, pPack, List.map_append,
            List.reverse_append, List.filterMap_append, List.filterMap_map]
          congr 1
          have hinl : ∀ dl : ambient.QueryLog,
              List.filterMap (fun x : Σ q : (ambient + duplexSpongeOracle StmtIn U).Domain,
                  (ambient + duplexSpongeOracle StmtIn U).Range q =>
                match x with
                | ⟨Sum.inr q, answer⟩ => some (SpongeTableEntry.ofQuery q answer)
                | _ => none) (QueryLog.inl dl) = [] := by
            intro dl; induction dl with
            | nil => rfl
            | cons _ _ ih => simp [QueryLog.inl]
          congr 1
          exact congrArg List.reverse ((hinl dlog).trans (hinl d0.1.2).symm)
        obtain ⟨hvld, hcov⟩ := hvHist.2 (htblHist.symm ▸ hcfAll)
        have hrates := htblHist ▸ fillHistories_cacheRatesAgree (packCodec protocol codec)
          (packCodec_challengesAligned protocol codec) hvHist.1 (htblHist.symm ▸ hcfAll)
          hvld hcov hfill
        have hdecP := fillHistories_cacheDecodes (packCodec protocol codec) hvld.keys hfill
        have hpfPre := trackedTotalGame_run_preserves_records_pendingFresh
          (packCodec protocol codec)
          (uniformWordSource (StmtIn := StmtIn) (U := U) (δ := δ)
            (protocol := packSpec protocol codec) (packCodec protocol codec))
          world.impl adv.nargProgram.withQueryLog a packStart
          (fun _ _ => ⟨SpongeTable.Records.nil, PendingFresh.nil []⟩) hstart_mem habPre hcfPre
        have hreplay0 : simulateQ (spongeTableImpl s.2.table)
            (completeFromStart (packSpec protocol codec) (packCodec protocol codec)
              r.1.1.1 r.1.1.2.1.1 (packPathEquiv protocol codec r.1.1.2.1.2)).withQueryLog =
            some (s.1.1, s.1.2) := by
          obtain ⟨_, _, hrep⟩ := trackedTotal_forward_replay (packCodec protocol codec)
            (uniformWordSource (StmtIn := StmtIn) (U := U) (δ := δ)
              (protocol := packSpec protocol codec) (packCodec protocol codec)) _ _
            hpfPre.1 hpfPre.2 hs habortAll hcfAll
          exact hrep
        have hview : completeWith (packSpec protocol codec)
            (packPathEquiv protocol codec r.1.1.2.1.2)
            (fun q => (s.2.cache (r.1.1.1, r.1.1.2.1.1, q)).map Prod.fst) = some s.1.1.1 := by
          have hp : Prod.fst <$> simulateQ (spongeTableImpl s.2.table)
              (completeFromStart (packSpec protocol codec) (packCodec protocol codec)
                r.1.1.1 r.1.1.2.1.1 (packPathEquiv protocol codec r.1.1.2.1.2)).withQueryLog =
              some s.1.1 := by
            simpa [Option.map_eq_map] using congrArg (Option.map Prod.fst) hreplay0
          have her : Prod.fst <$> (completeFromStart (packSpec protocol codec)
              (packCodec protocol codec) r.1.1.1 r.1.1.2.1.1
              (packPathEquiv protocol codec r.1.1.2.1.2)).withQueryLog = _ :=
            loggingOracle.fst_map_run_simulateQ _
          rw [← simulateQ_map, her] at hp
          exact Codec.completeWith_of_cacheRatesAgree (packCodec protocol codec)
            (packCodec_challengesAligned protocol codec)
            (packCodec_pos protocol codec) s.2.table s.2.cache hrates hdecP
            r.1.1.1 r.1.1.2.1.1 (packPathEquiv protocol codec r.1.1.2.1.2) hp
        rw [run_wordViewProgram_of_cached (packCodec protocol codec)
          (wordSampler (packCodec protocol codec)) r.1.1.1
          ⟨r.1.1.2.1.1, packPathEquiv protocol codec r.1.1.2.1.2⟩ s.2.cache s.1.1.1 hview,
          LawfulMonad.pure_bind]
        simp only [hgood, and_true]
        refine le_of_eq (prEvent_bind_congr_of_support _ _ _ fun d hd => ?_)
        let vl : SpongeLog := QueryLog.inr (s.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
        let log := taggedPrefixLogs r.1.2 vl
        have hocc_log : occurrenceTable log = s.2.wrapper.table := hocc_eq d.1.2
        have htvl_eq : taggedVerifierLog true s.1.2 d.1.2 = vl.map (true, ·) := by
          simp only [taggedVerifierLog, vl, List.map_append, List.map_map, QueryLog.inr,
            QueryLog.inl]
          congr 1
          · induction s.1.2 with
            | nil => rfl
            | cons e es ih =>
              rcases e with ⟨stmt | inp, out⟩ <;> exact congrArg (_ :: ·) ih
        have hraw_eq : traceFromCacheRun codec (occurrenceTable log)
            (slicePackCacheAll codec s.2.cache) log [] =
            (traceFromCacheRun codec (occurrenceTable log)
              (slicePackCacheAll codec s.2.cache)
              (taggedVerifierLog true s.1.2 d.1.2) []).map
              (fun v => r.2.2.2.2.2.2.2.map (false, ·) ++ v) := by
          rw [show log = r.1.2.publicQueries.map (false, ·) ++
            taggedVerifierLog true s.1.2 d.1.2 from taggedPrefixLogs_split r.1.2 s.1.2 d.1.2,
            traceFromCacheRun_append_of_some codec _ _ _ _ _ _ _
              (by rw [← taggedPrefixLogs_split r.1.2 s.1.2 d.1.2, hocc_log]
                  simpa only [List.nil_append] using hagree'),
            htvl_eq, traceFromCacheRun_true_seen_irrel _ _ _ _ _ []]
        have htr_eq : ((traceFromCacheRun codec (occurrenceTable log)
            (slicePackCacheAll codec s.2.cache) log []).bind (fun raw =>
              restoreZeroVerifierLog codec r.1.1.1 r.1.1.2.1.1 r.1.1.2.1.2
                (raw.filterMap fun (tag, e) => if tag then some e else none))).map saltedLog =
            some (FiatShamir.verifierLog r.1.1.1
              (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
                r.1.1.2.1.1 (unpackView protocol codec r.1.1.2.1.2 s.1.1.1)) d.1.2) := by
          rw [hraw_eq]
          have hcacheV : ∀ e ∈ (unpackView protocol codec r.1.1.2.1.2 s.1.1.1).1.challengeEntries,
              0 < codec.challengeSize e.1 →
              (slicePackCacheAll codec s.2.cache (r.1.1.1, r.1.1.2.1.1, e.1)).map Prod.fst =
                some e.2 := fun e hm hpos =>
            slicePackCacheAll_completeWith_agree codec s.2.cache hdecP s.1.1.1 hview e hm hpos
          have hreplayOg : simulateQ (spongeTableImpl s.2.table)
              (completeFromStart protocol codec r.1.1.1 r.1.1.2.1.1 r.1.1.2.1.2).withQueryLog =
              some ((unpackView protocol codec r.1.1.2.1.2 s.1.1.1, s.1.1.2), s.1.2) := by
            rw [completeFromStart_eq_pack, withQueryLog_map, simulateQ_map, hreplay0]
            rfl
          have hv := saltedLog_restoreZeroVerifierLog_traceFromCacheRun_verifier codec
            hrecAll hcfAll r.1.1.1 r.1.1.2.1.1 r.1.1.2.1.2 hreplayOg _ hcacheV d.1.2
          rw [hocc_log]
          cases htv : traceFromCacheRun codec s.2.wrapper.table
              (slicePackCacheAll codec s.2.cache)
              (taggedVerifierLog true s.1.2 d.1.2) [] with
          | none => rw [htv] at hv; simp at hv
          | some vLog =>
            rw [htv] at hv
            simp only [Option.map_some, Option.bind_some] at hv ⊢
            have hallT := traceFromCacheRun_all_tag codec s.2.wrapper.table
              (slicePackCacheAll codec s.2.cache) true vl [] (by rwa [← htvl_eq])
            have hfT : (r.2.2.2.2.2.2.2.map (false, ·) ++ vLog).filterMap
                (fun (tag, e) => if tag then some e else none) = vLog.map Prod.snd := by
              rw [List.filterMap_append, List.filterMap_map]
              have hnil : List.filterMap ((fun x => if x.1 then some x.2 else none) ∘
                  fun x => (false, x)) r.2.2.2.2.2.2.2 = [] := by
                induction r.2.2.2.2.2.2.2 with
                | nil => rfl
                | cons _ _ ih => exact ih
              have hmap : vLog.filterMap (fun (tag, e) => if tag then some e else none) =
                  vLog.map Prod.snd := by
                clear htv hraw_eq hv
                induction vLog with
                | nil => rfl
                | cons hd tl ih =>
                  have hh := hallT hd List.mem_cons_self
                  simp only [List.filterMap_cons, List.map_cons, hh, ↓reduceIte,
                    ih (fun x hx => hallT x (List.mem_cons_of_mem _ hx))]
              rw [hnil, List.nil_append, hmap]
            rw [hfT]; exact hv
        have htail_eq : (simulateQ world.withImports.impl
            (nativeCacheExtractionTailRun codec D E (r.1, (d.1.1, vl))
              (slicePackCacheAll codec s.2.cache))).run' d.2 =
            cleanExtractionTail D E world r.1.1 r.2.2.2.2.2.2.2
              (unpackView protocol codec r.1.1.2.1.2 s.1.1.1) d.1.1 d.1.2 d.2 := by
          simp only [nativeCacheExtractionTailRun, extractionTailWithRunTranslation,
            cleanExtractionTail]
          cases hd1 : d.1.1 with
          | none => simp [StateT.run'_eq]
          | some t =>
            dsimp only
            cases (D r.1.1.1).reader ⟨⟨r.1.1.2.1, ()⟩, r.1.1.2.2, some t⟩ t rfl with
            | none => simp [StateT.run'_eq]
            | some out =>
              simp only [Option.elim_some, LawfulMonad.pure_bind, extractFromRunTranslatedLogs]
              cases htv : traceFromCacheRun codec (occurrenceTable log)
                  (slicePackCacheAll codec s.2.cache)
                  (taggedVerifierLog true s.1.2 d.1.2) [] with
              | none => rw [hraw_eq, htv] at htr_eq; simp at htr_eq
              | some vLog =>
                have hraw_some : traceFromCacheRun codec (occurrenceTable log)
                    (slicePackCacheAll codec s.2.cache) log [] =
                    some (r.2.2.2.2.2.2.2.map (false, ·) ++ vLog) := by
                  rw [hraw_eq, htv]; rfl
                rw [hraw_some] at htr_eq ⊢
                dsimp only [Option.map_some, Option.bind_some] at htr_eq ⊢
                have hallT := traceFromCacheRun_all_tag codec (occurrenceTable log)
                  (slicePackCacheAll codec s.2.cache) true vl [] (by rwa [← htvl_eq])
                have hfF : (r.2.2.2.2.2.2.2.map (false, ·) ++ vLog).filterMap
                    (fun x => if x.1 = true then none else some x.2) = r.2.2.2.2.2.2.2 := by
                  rw [List.filterMap_append, List.filterMap_map]
                  have hnil : vLog.filterMap (fun x => if x.1 = true then none else some x.2) =
                      [] := by
                    clear htv hraw_eq hraw_some htr_eq
                    induction vLog with
                    | nil => rfl
                    | cons hd tl ih =>
                      have hh := hallT hd List.mem_cons_self
                      simp only [List.filterMap_cons, hh, ↓reduceIte,
                        ih (fun x hx => hallT x (List.mem_cons_of_mem _ hx))]
                  rw [hnil, List.append_nil]
                  clear htv hraw_eq hraw_some htr_eq hnil hallT
                  induction r.2.2.2.2.2.2.2 with
                  | nil => rfl
                  | cons _ _ ih => simp
                have hfT : (r.2.2.2.2.2.2.2.map (false, ·) ++ vLog).filterMap
                    (fun x => if x.1 = true then some x.2 else none) =
                    vLog.filterMap (fun x => if x.1 = true then some x.2 else none) := by
                  rw [List.filterMap_append, List.filterMap_map]
                  have hnil : List.filterMap ((fun x => if x.1 = true then some x.2 else none) ∘
                      fun x => (false, x)) r.2.2.2.2.2.2.2 = [] := by
                    induction r.2.2.2.2.2.2.2 with
                    | nil => rfl
                    | cons _ _ ih => exact ih
                  rw [hnil, List.nil_append]
                simp only [hfF, hfT] at htr_eq ⊢
                cases hrz : restoreZeroVerifierLog codec r.1.1.1 r.1.1.2.1.1 r.1.1.2.1.2
                    (vLog.filterMap fun x => if x.1 = true then some x.2 else none) with
                | none => rw [hrz] at htr_eq; simp at htr_eq
                | some rv =>
                  have hrv : saltedLog rv = FiatShamir.verifierLog r.1.1.1
                      (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
                        r.1.1.2.1.1 (unpackView protocol codec r.1.1.2.1.2 s.1.1.1)) d.1.2 := by
                    rw [hrz] at htr_eq; exact Option.some.inj htr_eq
                  have hlift_id : ∀ {α : Type} (p : OracleComp (unifSpec + ambient) α),
                      p.liftComp (unifSpec + ambient) = p := fun p => by
                    induction p using OracleComp.inductionOn with
                    | pure _ => rfl
                    | query_bind t _ ih =>
                      rw [liftComp_bind, liftComp_query]; exact congrArg _ (funext ih)
                  simp only [StateT.run'_eq, hlift_id, simulateQ_bind, StateT.run_bind,
                    simulateQ_pure, StateT.run_pure, bind_assoc, LawfulMonad.pure_bind,
                    hrv,
                    map_eq_pure_bind]
                  rfl
        rw [htail_eq]
      · rw [← _root_.map_bind, (prEvent_eq_zero_iff _ _).2 (fun _ _ h => hgood h.2)]
        exact zero_le
    refine (prEvent_bind_mono_of_support _ _ _ hpr_const).trans ?_
    simp
  -- Step 2c: swap packed view → original view, drop ghost state, drop dummy fills, and swap
  -- `cleanExtractionTail` → `keyedExtractionTail`.
  simp only [bind_assoc, LawfulMonad.pure_bind]
  refine hstep1.trans ?_
  have hstep2 : prEvent ((simulateQ (gameEagerLazyTraceImpl codec world.impl)
        adv.nargProgram.withQueryLog).run (a, ({}, ∅, ∅, [], [], [])) >>= fun r =>
      (simulateQ (wordSampler (packCodec protocol codec)).withCaching
        (wordViewProgram (packCodec protocol codec) r.1.1.1
          ⟨r.1.1.2.1.1, packPathEquiv protocol codec r.1.1.2.1.2⟩)).run r.2.2.2.1 >>= fun y =>
      cleanTailPr r.1.1 r.2.2.2.2.2.2.2 (unpackView protocol codec r.1.1.2.1.2 y.1) r.2.1) =
    prEvent ((simulateQ (gameEagerLazyTraceImpl codec world.impl)
        adv.nargProgram.withQueryLog).run (a, ({}, ∅, ∅, [], [], [])) >>= fun r =>
      (simulateQ (wordSampler codec).withCaching
        (wordViewProgram codec r.1.1.1 r.1.1.2.1)).run r.2.2.2.2.1 >>= fun y =>
      cleanTailPr r.1.1 r.2.2.2.2.2.2.2 y.1 r.2.1) := by
    refine prEvent_bind_congr_of_support _ _ _ fun r hr => ?_
    have hinv := simulateQ_eagerLazyTrace_preserves_invs codec world.impl adv.nargProgram
      a {} ∅ ∅ [] [] [] [] (EagerLazyTraceInv.empty codec) hr
    have hvw := wordViewProgram_pack_evalDistEq_og codec r.1.1.1 r.1.1.2.1.1 r.1.1.2.1.2
      r.2.2.2.1 r.2.2.2.2.1 hinv.ghost.1 hinv.decodes
    have h := (hvw.symm.bind_left (fun view => cleanTailPr r.1.1 r.2.2.2.2.2.2.2 view r.2.1)
      ).prEvent_eq id
    simpa only [bind_map_left, LawfulFunctor.id_map] using h
  rw [hstep2]
  have hfst_log : ∀ {α' : Type}
      (prog : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α')
      (s : world.State × (LazyTotalState StmtIn U δ codec × (Word codec).QueryCache × TargetLog)),
      (fun r => (r.1.1, r.2)) <$>
        (simulateQ (gameEagerLazyLogImpl codec world.impl) prog.withQueryLog).run s =
      (simulateQ (gameEagerLazyLogImpl codec world.impl) prog).run s := by
    intro α' prog s
    induction prog using OracleComp.inductionOn generalizing s with
    | pure x => simp
    | query_bind t next ih =>
      rw [withQueryLog_bind, withQueryLog_query]
      simp only [simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
        _root_.map_bind, Functor.map_map,
        bind_assoc, LawfulMonad.pure_bind]
      exact bind_congr fun r => ih r.1 r.2
  let client (x : StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
      (pOcLog : TargetLog) : OracleComp (Words codec) Prop := do
    let v ← liftComp (wordViewProgram codec x.1 x.2.1) (Words codec)
    let d ← liftComp (V.verify x.1 v.1).run.withQueryLog (Words codec)
    liftComp (match d.1 with
      | none => pure (event (x.1, ⟨⟨x.2.1, ()⟩, x.2.2, none⟩, none))
      | some t =>
        match (D x.1).reader ⟨⟨x.2.1, ()⟩, x.2.2, some t⟩ t rfl with
        | none => pure (event (x.1, ⟨⟨x.2.1, ()⟩, x.2.2, some t⟩, none))
        | some out =>
          let proverLog :
              (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryLog :=
            saltedLog pOcLog
          let verifierLog :
              (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryLog :=
            FiatShamir.verifierLog x.1
              (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
                x.2.1.1 v) d.2
          let cClean := translatedKeyedCache (proverLog ++ verifierLog)
          (fun r => event (x.1, ⟨⟨x.2.1, ()⟩, x.2.2, some t⟩, r)) <$>
            (simulateQ (extractorKeyedImpl (ambient := ambient))
              (E x.1 (saltedTranscript ⟨x.2.1, ()⟩) out proverLog verifierLog).run).run' cClean)
      (Words codec)
  have hclient_eq : ∀ (x : StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
      (pOcLog : TargetLog) (st : world.State)
      (c : (challengeWordSpec StmtIn U δ codec).QueryCache),
      ((simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (client x pOcLog)).run (st, c) >>= fun y => pure y.1) =
      ((simulateQ (wordSampler codec).withCaching
        (wordViewProgram codec x.1 x.2.1)).run c >>= fun y =>
        cleanTailPr x pOcLog y.1 st) := by
    intro x pOcLog st c
    dsimp only [client, cleanTailPr]
    simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
    rw [run_cachedWordSource_lift_view, bind_map_left]
    refine bind_congr fun v => ?_
    rw [run_cachedWordSource_lift_ambient, bind_map_left]
    refine bind_congr fun d => ?_
    rw [run_cachedWordSource_lift_unifAmbient, bind_map_left]
    simp only
    cases d.1.1 with
    | none => simp [cleanExtractionTail, simulateQ_pure, StateT.run_pure]
    | some t =>
      dsimp only
      cases hr : (D x.1).reader ⟨⟨x.2.1, ()⟩, x.2.2, some t⟩ t rfl with
      | none =>
        simp only [cleanExtractionTail, hr, simulateQ_pure, StateT.run_pure,
          LawfulMonad.pure_bind, LawfulApplicative.map_pure]
      | some out =>
        simp only [cleanExtractionTail, hr, StateT.run'_eq, simulateQ_bind, StateT.run_bind,
          simulateQ_pure, StateT.run_pure, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
  have hdrop := simulateQ_eagerLazyTrace_drop (δ := δ) codec world.impl adv.nargProgram.withQueryLog
    a {} ∅ ∅ [] [] []
  have hclean := simulateQ_eagerLazyLog_client_evalDistEq (δ := δ) codec world adv.nargProgram
    a {} ∅ [] client
  have hbridge := lazyTransformTotal_logged_cachedWordSource_evalDistEq (δ := δ) codec world
    adv.nargProgram a ∅
  have hlhs_client : prEvent ((simulateQ (gameEagerLazyTraceImpl codec world.impl)
        adv.nargProgram.withQueryLog).run (a, ({}, ∅, ∅, [], [], [])) >>= fun r =>
      (simulateQ (wordSampler codec).withCaching
        (wordViewProgram codec r.1.1.1 r.1.1.2.1)).run r.2.2.2.2.1 >>= fun y =>
      cleanTailPr r.1.1 r.2.2.2.2.2.2.2 y.1 r.2.1) =
    prEvent ((simulateQ (gameEagerLazyLogImpl codec world.impl) adv.nargProgram).run
        (a, ({}, ∅, [])) >>= fun r =>
      (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
        (client r.1 r.2.2.2.2)).run (r.2.1, r.2.2.2.1) >>= fun y => pure y.1) := by
    have h1 := congrArg (fun m => m >>= fun r =>
      (simulateQ (wordSampler codec).withCaching
        (wordViewProgram codec r.1.1.1 r.1.1.2.1)).run r.2.2.2.1 >>= fun y =>
      cleanTailPr r.1.1 r.2.2.2.2 y.1 r.2.1) hdrop
    simp only [bind_map_left] at h1
    rw [h1]
    have h2 := congrArg (fun m => m >>= fun r =>
      (simulateQ (wordSampler codec).withCaching
        (wordViewProgram codec r.1.1 r.1.2.1)).run r.2.2.2.1 >>= fun y =>
      cleanTailPr r.1 r.2.2.2.2 y.1 r.2.1) (hfst_log adv.nargProgram (a, ({}, ∅, [])))
    simp only [bind_map_left] at h2
    rw [h2]
    congr 1; refine bind_congr fun r => (hclient_eq r.1 r.2.2.2.2 r.2.1 r.2.2.2.1).symm
  rw [hlhs_client]
  have hbridge' := hbridge.symm.bind_left fun p =>
    (simulateQ (cachedWordSourceImpl codec world (wordSampler codec))
      (client p.1.1 p.1.2)).run p.2 >>= fun y => pure y.1
  simp only [bind_map_left] at hbridge'
  have hchain := hclean.trans hbridge'
  have hcp := hchain.prEvent_eq id
  simp only [LawfulFunctor.id_map] at hcp
  refine le_of_eq (hcp.trans ?_)
  refine prEvent_bind_congr_of_support _ _ _ fun p hp => ?_
  have hag := cachedWordSource_run_log_entries_agree codec world
    (LazyRun.transformTotal codec adv.nargProgram) (a, ∅) p hp
  rw [hclient_eq]
  refine prEvent_bind_congr_of_support _ _ _ fun v hv => ?_
  have hv_dom := wordViewProgram_run_cache_dom codec p.1.1.1 p.1.1.2.1.1 p.1.1.2.1.2 p.2.2 hv
  refine prEvent_bind_congr_of_support _ _ _ fun d hd => ?_
  have hck := translatedKeyedCache_eq_keyedCacheOf_of_logs codec p.2.2 v.2
    (decodedWordLog codec p.1.2) hag.2.1
    (fun k hk => by simpa [QueryCache.empty_apply] using (hag.2.2 k).mp hk)
    hv_dom.1 hv_dom.2.1 hv_dom.2.2 d.1.2
  simp only [cleanExtractionTail, keyedExtractionTail, hck]
  cases d.1.1 with
  | none => simp
  | some t =>
    dsimp only
    cases (D p.1.1.1).reader ⟨⟨p.1.1.2.1, ()⟩, p.1.1.2.2, some t⟩ t rfl with
    | none => simp
    | some out =>
      simp only [Option.elim_some, _root_.map_bind, StateT.run'_eq,
        simulateQ_map, StateT.run_map, Functor.map_map]
      have hkv : keyedView (keyedCacheOf v.2) p.1.1.1 (saltedPath p.1.1.2.1) =
          some (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
            p.1.1.2.1.1 v.1) := by
        change ((TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
          p.1.1.2.1.1) <$>
            completeWith protocol p.1.1.2.1.2
              (fun q => (v.2 (p.1.1.1, p.1.1.2.1.1, q)).map Prod.fst)) = _
        rw [hv_dom.2.1]; rfl
      rw [hkv]
      have hrun := (run'_extractorKeyedImpl_evalDistEq (U := U) (δ := δ) world
        (E p.1.1.1 (saltedTranscript ⟨p.1.1.2.1, ()⟩) out
          (saltedLog (decodedWordLog codec p.1.2))
          (FiatShamir.verifierLog p.1.1.1
            (TranscriptAt.prepend (a := .message (Vector U δ)) (rest := fun _ => protocol)
              p.1.1.2.1.1 v.1) d.1.2)).run
        (keyedCacheOf v.2) d.2).prEvent_eq
        (fun w => event (p.1.1.1, ⟨⟨p.1.1.2.1, ()⟩, (p.1.1.2.2, some t)⟩, w))
      simpa only [StateT.run'_eq, prEvent_map, Function.comp_def, map_eq_pure_bind,
        simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc,
        LawfulMonad.pure_bind] using hrun

end Hops

section Main

variable [VCVCompatible StmtIn] [VCVCompatible U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  {WitIn DecodedWit : Type}

/-- **Complete ideal-to-FS extraction event bound for arbitrary `ProtocolSpec` trees and
`Codec`s.** Zero `ChallengesAligned`, zero `hpos`, zero RBR premise. -/
theorem prEvent_extractionProgram_duplexSpongeFiatShamir_run_le
    [∀ node : ChallengeNode plainRoles protocol,
      DecidableEq (Move plainRoles (node.val.position protocol))]
    (codec : Codec protocol U)
    {H k : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (hK : Codec.HasMaxPosRunLen protocol codec k)
    (bias : Codec.PathBias protocol codec)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn → Prop) :
    Pr{let z ← (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
        (NARG.extractionProgram (Verifier.duplexSpongeFiatShamir V codec δ)
          (fun stmt => (D stmt).reader) (d2sExtractor codec E) adv)}[event z] ≤
      Pr{let z ← (world.prod (.cached _)).experiment
          (NARG.extractionProgram (prependSaltVerifier (U := U) V δ).fiatShamir
            (fun stmt => (saltedDecoder (D stmt)).reader) E
            (LazyRun.lazyD2SProver codec adv))}[event ⟨z.1, proofOutcome z.2.1, z.2.2⟩] +
        ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
        (min (SpongeSize.R U) k * Q : ℕ) * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) := by
  let _ : DecidableEq (ChallengeNode plainRoles (packSpec protocol codec)) := Classical.decEq _
  let : ∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol)) :=
    ‹∀ node, SampleableType (challengeSpec plainRoles protocol node)›
  have hideal := prEvent_idealExtraction_le_packTracked codec hBudget world V D E adv Q hQ event
  have hpack := prEvent_packTracked_le_lazyWordGame codec world V D E adv event
  have hbias := prEvent_nativeWordGameThen_word_le_challenge bias world
    (lazyDirectLoggedPrefix V codec adv) (nativeDirectExtractionPost D E world codec)
    (isChargeBound_lazyDirectLoggedPrefix codec hK bias V adv hQ) event
  have hfs := (nativeWordGameThen_challenge_eq_fiatShamirExtraction_lazy D E world codec V adv
    ).prEvent_eq event
  simp only [prEvent_map] at hfs
  rw [hfs] at hbias
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] at hbias
  refine hideal.trans ((add_le_add (hpack.trans hbias) le_rfl).trans_eq ?_)
  push_cast; ring

end Main

end Interactive.DuplexSponge.RunExtraction
