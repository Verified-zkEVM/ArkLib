/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeProverReplay
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.SimulatorReplay
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazySpongeEquiv

/-!
# The DSFS extraction games

The extraction program of the DSFS verifier with the extractor `d2sExtractor E` runs the
adversary and the DSFS decision with logging (`dsfsLoggedPrefix`), and then, on acceptance with
a decoded output witness, the extractor. The extractor makes no sponge query, so the program
factors into the logged prefix and a sponge-free tail (`nativeExtractionTail`).

## Main statements

* `extractionProgram_eq_nativeExtractionTail` factors the D2STrace-based extractor through
  the logged prefix.
* `run_nativeExtractionTail_evalDistEq_fillHistories` reads its translated log from the
  completed word cache.
* `dsfsLoggedPrefix_eq_split` identifies the full log of the DSFS prefix, including the
  ordered sponge and source decision queries.
* `run_tracked_dsfsLoggedPrefix_evalDistEq` retains the source log of the adversary.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]

/-! ## Coin programs in a game -/

omit [SpongeUnit U] in
/-- A coin program runs in a game on an unchanged state. -/
theorem run_simulateQ_gameImpl_liftComp_coins {σ τ β : Type}
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT τ ProbComp))
    (pc : ProbComp β) (s : σ × τ) :
    (simulateQ (gameImpl ambientImpl spongeImpl)
        (liftComp pc (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))).run s =
      (·, s) <$> pc :=
  QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun _ _ => rfl) pc s

/-! ## The logged prefix and the extraction tail -/

section Programs

variable {δ : Nat} {protocol : ProtocolSpec}
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}

/-- The DSFS outcome type. -/
abbrev DuplexSpongeOutcome (StmtOut : Type) (ProverOut :
    Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type) :=
  Outcome plainRoles (ProtocolSpec.narg (Proof U δ protocol)) ProverOut StmtOut

/-- The logged prefix of the DSFS extraction program: the adversary with its query log, then the
DSFS decision with its query log. -/
def dsfsLoggedPrefix (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
        QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
        (Option StmtOut × QueryLog (ambient + duplexSpongeOracle StmtIn U))) := do
  let (z, log) ← adv.nargProgram.withQueryLog
  let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) := ⟨z.2.1, ()⟩
  let d ← liftComp ((Verifier.duplexSpongeFiatShamir V codec δ).verify z.1 tr).run.withQueryLog
    (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
  pure ((z, log), d)

/-- Embed a forward sponge query and its answer into the full sponge log. -/
def forwardSpongeLogEntry :
    Sigma (duplexSpongeForwardOracle StmtIn U) → Sigma (duplexSpongeOracle StmtIn U)
  | ⟨.inl stmt, ans⟩ => ⟨.inl stmt, ans⟩
  | ⟨.inr input, ans⟩ => ⟨.inr (.inl input), ans⟩

omit [SpongeUnit U] in
/-- Embed a forward sponge program while preserving the order and answers of its queries. -/
theorem withQueryLog_forwardSpongeToFull {α : Type}
    (program : OracleComp (duplexSpongeForwardOracle StmtIn U) α) :
    (simulateQ forwardSpongeToFull program).withQueryLog =
      (fun p => (p.1, p.2.map forwardSpongeLogEntry)) <$>
        simulateQ forwardSpongeToFull program.withQueryLog := by
  apply withQueryLog_simulateQ_of_query _ forwardSpongeLogEntry _ program
  rintro (stmt | input)
  · simp only [simulateQ_spec_query, withQueryLog_query, simulateQ_bind, simulateQ_pure,
      _root_.map_bind, LawfulApplicative.map_pure]
    change (query (spec := duplexSpongeOracle StmtIn U) (.inl stmt) :
      OracleComp (duplexSpongeOracle StmtIn U) _).withQueryLog = _
    erw [withQueryLog_query]
    rfl
  · simp only [simulateQ_spec_query, withQueryLog_query, simulateQ_bind, simulateQ_pure,
      _root_.map_bind, LawfulApplicative.map_pure]
    change (query (spec := duplexSpongeOracle StmtIn U) (.inr (.inl input)) :
      OracleComp (duplexSpongeOracle StmtIn U) _).withQueryLog = _
    erw [withQueryLog_query]
    rfl

/-- The prefix logs the adversary, then completes the proof path through the sponge, and finally
logs the source decision. The DSFS decision log concatenates the last two logs in execution
order. -/
theorem dsfsLoggedPrefix_eq_split
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    dsfsLoggedPrefix V codec adv = (do
      let (z, log) ← adv.nargProgram.withQueryLog
      let (view, slog) ← liftComp (liftComp
        (simulateQ forwardSpongeToFull
          (completeFromStart protocol codec z.1 z.2.1.1 z.2.1.2).withQueryLog)
        (ambient + duplexSpongeOracle StmtIn U))
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      let (d, dlog) ← liftComp (liftComp (V.verify z.1 view.1.1).run.withQueryLog
        (ambient + duplexSpongeOracle StmtIn U))
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      pure ((z, log),
        (d, QueryLog.inr (slog.map forwardSpongeLogEntry) ++ QueryLog.inl dlog))) := by
  unfold dsfsLoggedPrefix
  refine bind_congr fun ⟨z, log⟩ => ?_
  dsimp only
  rw [duplexSpongeFiatShamir_verify_run_eq_completeFromStart V codec z.1 z.2.1,
    withQueryLog_bind,
    withQueryLog_liftComp_right, withQueryLog_forwardSpongeToFull]
  simp only [withQueryLog_liftComp_left, liftComp_bind, liftComp_map, bind_map_left,
    bind_assoc, Functor.map_map, Prod.map, id_eq]

local notation "Public" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)

/-- The two parts of the DSFS decision update only their respective states. -/
theorem run_dsfsLoggedPrefix_eq_split {α σ : Type}
    (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ ProbComp))
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (start : α × σ) :
    (simulateQ (gameImpl ambientImpl spongeImpl) (dsfsLoggedPrefix V codec adv)).run start = (do
      let a ← (simulateQ (gameImpl ambientImpl spongeImpl) adv.nargProgram.withQueryLog).run start
      let stmt := a.1.1.1
      let proof := a.1.1.2.1
      let s ← (simulateQ spongeImpl (simulateQ forwardSpongeToFull
        (completeFromStart protocol codec stmt proof.1 proof.2).withQueryLog)).run a.2.2
      let d ← (simulateQ ambientImpl (V.verify stmt s.1.1.1.1).run.withQueryLog).run a.2.1
      let decisionLog := QueryLog.inr (s.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
      pure ((a.1, (d.1.1, decisionLog)), (d.2, s.2))) := by
  rw [dsfsLoggedPrefix_eq_split]
  simp only [simulateQ_bind, StateT.run_bind]
  apply bind_congr
  rintro ⟨⟨z, log⟩, a, s⟩
  dsimp only
  rw [liftComp_liftComp (spec₁ := duplexSpongeOracle StmtIn U)
    (spec₂ := ambient + duplexSpongeOracle StmtIn U) (spec₃ := Public)
    (i₁₂ := inferInstance) (i₂₃ := inferInstance) (i₁₃ := inferInstance)
    (fun _ => rfl), run_liftComp_sponge, bind_map_left]
  apply bind_congr
  rintro ⟨⟨view, slog⟩, sf⟩
  dsimp only
  rw [liftComp_liftComp (spec₁ := ambient)
    (spec₂ := ambient + duplexSpongeOracle StmtIn U) (spec₃ := Public)
    (i₁₂ := inferInstance) (i₂₃ := inferInstance) (i₁₃ := inferInstance)
    (fun _ => rfl), run_liftComp_ambient, bind_map_left]
  apply bind_congr
  rintro ⟨⟨d, dlog⟩, af⟩
  rfl

section TrackedRun

open D2SQuery

variable [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Keep the exact source log only while the adversary runs. Erasing that log recovers the
native DSFS prefix with the same decision log and final ambient and sponge states. -/
theorem run_tracked_dsfsLoggedPrefix_evalDistEq
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (start : world.State × TrackedWordState StmtIn U δ codec) :
    let spongeImpl := trackedTotalImpl (δ := δ) codec (uniformWordSource codec)
    (simulateQ (gameImpl world.impl spongeImpl) (dsfsLoggedPrefix V codec adv)).run start =ᵈ
      Prod.fst <$> (do
        let a ← (simulateQ (trackedTotalLoggedImpl codec world (wordSampler codec))
          adv.nargProgram.withQueryLog).run (start, [])
        let stmt := a.1.1.1
        let proof := a.1.1.2.1
        let s ← (simulateQ spongeImpl (simulateQ forwardSpongeToFull
          (completeFromStart protocol codec stmt proof.1 proof.2).withQueryLog)).run a.2.1.2
        let d ← (simulateQ world.impl
          (V.verify stmt s.1.1.1.1).run.withQueryLog).run a.2.1.1
        let decisionLog := QueryLog.inr (s.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2
        pure (((a.1, (d.1.1, decisionLog)), (d.2, s.2)), a.2.2)) := by
  intro spongeImpl
  rw [run_dsfsLoggedPrefix_eq_split]
  have h := trackedTotalLogged_forget_evalDistEq codec world (wordSampler codec)
    adv.nargProgram.withQueryLog (start, [])
  refine (h.bind_left _).trans ?_
  simp only [_root_.map_bind, bind_map_left, LawfulApplicative.map_pure, Prod.map, id_eq]
  exact EvalDistEq.rfl

/-- Combining possible adversary and verifier runs gives a possible tracked DSFS prefix. -/
theorem tracked_dsfsLoggedPrefix_mem_support_of_split
    (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut)
    (start : world.State × TrackedWordState StmtIn U δ codec)
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      (Public).QueryLog) × LoggedTrackedState ambient StmtIn δ codec world.State)
    (s : ((TranscriptAt plainRoles protocol p.1.1.2.1.2 × CanonicalDuplexSponge U) ×
      (duplexSpongeForwardOracle StmtIn U).QueryLog) × TrackedWordState StmtIn U δ codec)
    (d : (Option StmtOut × ambient.QueryLog) × world.State)
    (hp : p ∈ support ((simulateQ (trackedTotalLoggedImpl codec world (wordSampler codec))
      adv.nargProgram.withQueryLog).run (start, [])))
    (hs : s ∈ support ((simulateQ (trackedTotalImpl codec (uniformWordSource codec))
      (simulateQ forwardSpongeToFull (completeFromStart protocol codec p.1.1.1
        p.1.1.2.1.1 p.1.1.2.1.2).withQueryLog)).run p.2.1.2))
    (hd : d ∈ support ((simulateQ world.impl
      (V.verify p.1.1.1 s.1.1.1.1).run.withQueryLog).run p.2.1.1)) :
    ((p.1, (d.1.1, QueryLog.inr (s.1.2.map forwardSpongeLogEntry) ++ QueryLog.inl d.1.2)),
      (d.2, s.2)) ∈ support ((simulateQ
        (gameImpl world.impl (trackedTotalImpl codec (uniformWordSource codec)))
        (dsfsLoggedPrefix V codec adv)).run start) := by
  rw [support_eq_of_evalDistEq (run_tracked_dsfsLoggedPrefix_evalDistEq world V codec adv start)]
  simp only [_root_.support_map, Set.mem_image, mem_support_bind_iff, mem_support_pure_iff]
  exact ⟨_, ⟨p, hp, s, hs, d, hd, rfl⟩, rfl⟩

end TrackedRun

variable [DecidableEq StmtIn] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]

/-- Read the words at a list of keys into a cache. -/
def readWords (codec : Codec protocol U)
    (keys : List (StmtIn × Vector U δ × ChallengeNode plainRoles protocol)) :
    OracleComp (challengeWordSpec StmtIn U δ codec)
      (challengeWordSpec StmtIn U δ codec).QueryCache :=
  keys.foldlM (fun cache key => do
    let word ← query (spec := challengeWordSpec StmtIn U δ codec) key
    pure (cache.cacheQuery key word)) ∅

variable [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  {WitIn DecodedWit : Type}

variable [∀ n, SampleableType (Vector U n)]

end Programs

/-! ## The logged prefix in the hybrid interface -/

/-! ## Extraction with D2STrace -/

open D2SQuery TraceTransform

variable {δ : Nat} {protocol : ProtocolSpec}
  [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [SampleableType U]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  {WitIn DecodedWit : Type}

/-- Translate the prover and verifier slices separately and seed the extractor's reply cache. -/
def extractFromTranslatedLogs
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (stmt : StmtIn) (tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)))
    (out : WitOut tr)
    (translated : Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))) :
    OracleComp (unifSpec + ambient) (Option WitIn) := do
  match translated with
  | none => pure none
  | some log =>
    let proverLog := saltedLog
      (log.filterMap fun (tag, entry) => if tag then none else some entry)
    let verifierLog := saltedLog
      (log.filterMap fun (tag, entry) => if tag then some entry else none)
    let cache := translatedKeyedCache (proverLog ++ verifierLog)
    (simulateQ extractorKeyedImpl (E stmt (saltedTranscript tr) out proverLog verifierLog).run).run'
      cache

/-- The two logs of the DSFS execution carry distinct tags through trace translation. -/
def taggedPrefixLogs
    (plog : QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))
    (vlog : QueryLog (ambient + duplexSpongeOracle StmtIn U)) :
    TaggedLog Bool (ambient + duplexSpongeOracle StmtIn U) :=
  plog.publicQueries.map (false, ·) ++ vlog.map (true, ·)

/-- Form the extraction outcome and consult the translated logs only on acceptance. -/
def extractionTailWithTranslation
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
      (Option StmtOut × QueryLog (ambient + duplexSpongeOracle StmtIn U)))
    (translation : OracleComp (unifSpec + ambient)
      (Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol)))) :
    OracleComp (unifSpec + ambient)
      (StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn) := do
  let z := p.1.1
  let tr : Transcript (ProtocolSpec.narg (Proof U δ protocol)) := ⟨z.2.1, ()⟩
  let obs : DuplexSpongeOutcome (δ := δ) StmtOut ProverOut := ⟨tr, z.2.2, p.2.1⟩
  let wit ← match h : obs.2.2 with
    | none => pure none
    | some t => ((D z.1).reader obs t h).elim (pure none) fun out => do
        let translated ← translation
        extractFromTranslatedLogs E z.1 tr out translated
  pure ⟨z.1, obs, wit⟩

/-- The native extraction tail only uses private coins and ambient queries. -/
def nativeExtractionTail (codec : Codec protocol U)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
      (Option StmtOut × QueryLog (ambient + duplexSpongeOracle StmtIn U))) :
    OracleComp (unifSpec + ambient)
      (StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn) :=
  let unitSampler : QueryImpl (Unit →ₒ U) ProbComp := ⟨fun _ => $ᵗ U⟩
  extractionTailWithTranslation D E p (liftComp
    (simulateQ unitSampler (d2sTrace (δ := δ) codec (taggedPrefixLogs p.1.2 p.2.2)).run) _)

/-- The concrete extractor runs after the same logged prefix, with a sponge-free tail. -/
theorem extractionProgram_eq_nativeExtractionTail
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    NARG.extractionProgram (Verifier.duplexSpongeFiatShamir V codec δ)
        (fun stmt => (D stmt).reader) (d2sExtractor codec E) adv =
      (do
        let p ← dsfsLoggedPrefix V codec adv
        liftComp (nativeExtractionTail codec D E p)
          (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) := by
  unfold NARG.extractionProgram dsfsLoggedPrefix
  simp only [bind_assoc, LawfulMonad.pure_bind]
  apply bind_congr
  rintro ⟨⟨stmt, proof, out⟩, plog⟩
  apply bind_congr
  rintro ⟨verdict, vlog⟩
  cases verdict with
  | none => simp [nativeExtractionTail, extractionTailWithTranslation]; rfl
  | some t =>
    simp only [nativeExtractionTail, extractionTailWithTranslation]
    cases (D stmt).reader ⟨⟨proof, ()⟩, out, some t⟩ t rfl with
    | none => simp; rfl
    | some wit =>
      simp only [Option.elim_some, d2sExtractor, taggedPrefixLogs, OptionT.run_mk, liftComp_bind,
        liftComp_pure, bind_assoc]
      rw [liftComp_liftComp (spec₁ := unifSpec) (spec₂ := unifSpec + ambient)
        (spec₃ := unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (fun _ => rfl)]
      apply bind_congr
      intro translated
      cases translated <;> rfl

variable [∀ n, SampleableType (Vector U n)]

omit [SpongeUnit U] [∀ n, SampleableType (Vector U n)] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [SampleableType U] in
/-- Changing the translation sampler by an equal distribution preserves the full extraction
outcome and continuing ambient state. -/
theorem run_extractionTailWithTranslation_evalDistEq
    (world : StatefulOracle unifSpec ambient) (a : world.State)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
      (Option StmtOut × QueryLog (ambient + duplexSpongeOracle StmtIn U)))
    (t t' : ProbComp (Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))))
    (h : t =ᵈ t') :
    (simulateQ world.withImports.impl
        (extractionTailWithTranslation D E p (liftComp t (unifSpec + ambient)))).run a =ᵈ
      (simulateQ world.withImports.impl
        (extractionTailWithTranslation D E p (liftComp t' (unifSpec + ambient)))).run a := by
  rcases p with ⟨⟨⟨stmt, proof, out⟩, _⟩, verdict, _⟩
  cases verdict with
  | none => exact EvalDistEq.rfl
  | some r =>
    simp only [extractionTailWithTranslation]
    cases (D stmt).reader ⟨⟨proof, ()⟩, out, some r⟩ r rfl with
    | none => exact EvalDistEq.rfl
    | some wit =>
      have hcoins {α : Type} (pc : ProbComp α) :
          (simulateQ world.withImports.impl
            (liftComp pc (unifSpec + ambient))).run a = (·, a) <$> pc :=
        QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun _ _ => rfl) pc a
      simp only [Option.elim_some, bind_assoc, simulateQ_bind, StateT.run_bind, hcoins,
        bind_map_left]
      exact h.bind_left _

/-- On a collision-free log, the concrete extractor can read its translated log from the
completed word cache, jointly with the continuing ambient state. -/
theorem run_nativeExtractionTail_evalDistEq_fillHistories
    (world : StatefulOracle unifSpec ambient) (a : world.State)
    (codec : Codec protocol U)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
      (Option StmtOut × QueryLog (ambient + duplexSpongeOracle StmtIn U)))
    {table : SpongeTable StmtIn U}
    (hr : SpongeTable.Records (occurrenceTable (taggedPrefixLogs p.1.2 p.2.2)) table)
    (hcf : table.CollisionFree)
    (histories : List (SqueezeHistory StmtIn U δ protocol))
    (hvalid : ∀ history ∈ histories, history.Valid codec table)
    (hkeys : (histories.map SqueezeHistory.key).Nodup)
    (hcover : HistoriesCover codec (occurrenceTable (taggedPrefixLogs p.1.2 p.2.2))
      (taggedPrefixLogs p.1.2 p.2.2) [] histories) :
    (simulateQ world.withImports.impl (nativeExtractionTail codec D E p)).run a =ᵈ
      (simulateQ world.withImports.impl (extractionTailWithTranslation D E p
        (liftComp (do
          let filled ← fillHistories codec histories
          let log := taggedPrefixLogs p.1.2 p.2.2
          pure (traceFromCache codec (occurrenceTable log) filled.1 log)) _))).run a := by
  exact run_extractionTailWithTranslation_evalDistEq world a D E p _ _
    (d2sTrace_evalDistEq_fillHistories codec (taggedPrefixLogs p.1.2 p.2.2)
      hr hcf histories hvalid hkeys hcover)

omit [SpongeUnit U] [DecidableEq U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [SampleableType U] [∀ n, SampleableType (Vector U n)] in
/-- Moving the translation's private sampling before the extraction tail preserves the outcome
and ambient state, including on branches where the extractor is skipped. -/
theorem run_extractionTailWithTranslation_sample {T : Type}
    (world : StatefulOracle unifSpec ambient) (a : world.State)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn (saltedFamily WitOut))
    (p : ((StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩) ×
      QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) ×
      (Option StmtOut × QueryLog (ambient + duplexSpongeOracle StmtIn U)))
    (sample : ProbComp T)
    (translate : T → Option (TaggedLog Bool (ambient + targetSpec StmtIn U δ protocol))) :
    (simulateQ world.withImports.impl (extractionTailWithTranslation D E p
      (liftComp (translate <$> sample) (unifSpec + ambient)))).run a =ᵈ
      (do
        let t ← sample
        (simulateQ world.withImports.impl
          (extractionTailWithTranslation D E p (pure (translate t)))).run a) := by
  rcases p with ⟨⟨⟨stmt, proof, out⟩, plog⟩, verdict, vlog⟩
  have hdrop (x : (StmtIn ×
      DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn) × world.State) :
      (pure x : ProbComp _) =ᵈ (sample >>= fun _ => pure x) := by
    simpa only [map_eq_pure_bind] using (EvalDistEq.map_const sample x).symm
  cases verdict with
  | none =>
    simp only [extractionTailWithTranslation, LawfulMonad.pure_bind,
      simulateQ_pure, StateT.run_pure]
    exact hdrop _
  | some r =>
    simp only [extractionTailWithTranslation]
    cases (D stmt).reader ⟨⟨proof, ()⟩, out, some r⟩ r rfl with
    | none =>
      simp only [Option.elim_none, LawfulMonad.pure_bind, simulateQ_pure, StateT.run_pure]
      exact hdrop _
    | some wit =>
      have hcoins {α : Type} (pc : ProbComp α) :
          (simulateQ world.withImports.impl
            (liftComp pc (unifSpec + ambient))).run a = (·, a) <$> pc :=
        QueryImpl.Stateful.simulateQ_liftComp_run_of_query _ (fun _ _ => rfl) pc a
      simp only [Option.elim_some, bind_assoc, simulateQ_bind, StateT.run_bind,
        hcoins, Functor.map_map, bind_map_left, simulateQ_pure, StateT.run_pure,
        LawfulMonad.pure_bind]
      exact EvalDistEq.rfl

end Interactive.DuplexSponge
