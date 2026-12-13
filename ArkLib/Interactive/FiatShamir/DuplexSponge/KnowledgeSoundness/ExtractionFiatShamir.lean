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
Fiat–Shamir extraction program of the translated prover with outputs
(`translatedProverWithOutput`), in the Fiat–Shamir world. The translated prover with outputs runs
the DSFS adversary against the simulator as `translatedProver` does and also returns the
adversary's output, which the salted output decoder `saltedDecoder` reads through
`proofOutcome`.

The translated prover's Fiat–Shamir log is read off its sponge log by `fiatShamirProverLog`
with the final keyed cache: a translated sponge step logs exactly the keyed entry of the first
programmed word key of the step, and every later keyed cache agrees on it. The extractor's keyed
handler run in the world is the Fiat–Shamir game handler, and the keyed cache of the
Fiat–Shamir game stays the keyed cache of the translated prover's word cache.

## Main statements

* `translatedProverWithOutput_isQueryBound`: the translated prover with outputs makes at most as
  many keyed queries as the adversary makes sponge queries.
* `wordGameThen_challenge_eq_fiatShamirExtraction`: the last hybrid with the extraction tail is
  the salted Fiat–Shamir extraction program of the translated prover with outputs.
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

section Translated

variable [Fintype U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [SpongeSize U] [SpongeUnit U]
  [∀ n, SampleableType (Vector U n)]

/-- The translated salted Fiat–Shamir prover that also returns the DSFS adversary's output. Its
chooser runs the DSFS adversary against its own simulator, as `translatedProver` does, and keeps
the proof and the output. Key recovery runs BackTrack and the supplied message parser;
classical key equality and finite decoder-fiber enumeration remain noncomputable. -/
noncomputable def translatedProverWithOutput
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    AdaptiveProver (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)) StmtIn
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) (saltedFamily ProverOut) where
  State := (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩
  choose := do
    let (z, _) ← (simulateQ (translatedImpl codec) adv.nargProgram).run ({}, ∅)
    pure z
  prover _ state := pure ⟨saltedPath state.1, pure state.2⟩

/-- The translated prover with output makes at most as many keyed queries as the DSFS adversary
makes sponge queries. -/
theorem translatedProverWithOutput_isQueryBound
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) {Q : ℕ}
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q) :
    (translatedProverWithOutput codec adv).nargProgram.IsQueryBoundP fsKeyedCounts Q := by
  have hrun := hQ.simulateQ_run_StateT_of_step (impl := translatedImpl (δ := δ) codec)
    (fun t s => isQueryBoundP_translatedImpl codec t s) ({}, ∅)
  unfold AdaptiveProver.nargProgram translatedProverWithOutput
  simp only [bind_assoc, LawfulMonad.pure_bind]
  exact isQueryBoundP_bind (m := 0) hrun fun _ _ => by
    simp only [owner_plain_message, LawfulMonad.bind_pure_comp, LawfulMonad.pure_bind,
      isQueryBoundP_map_iff]
    exact isQueryBoundP_pure _ _ _

end Translated

/-! ## Logged runs -/

/-- A logged output of a bind is a logged output of the first program followed by a
logged output of the continuation, with the concatenated log. -/
private theorem mem_support_withQueryLog_bind {κ α β : Type} {spec : OracleSpec.{0, 0} κ}
    {X : OracleComp spec α} {f : α → OracleComp spec β} {y : β × QueryLog spec}
    (hy : y ∈ support (X >>= f).withQueryLog) :
    ∃ y₁ ∈ support X.withQueryLog, ∃ y₂ ∈ support (f y₁.1).withQueryLog,
      y = (y₂.1, y₁.2 ++ y₂.2) := by
  rw [withQueryLog_bind, mem_support_bind_iff] at hy
  obtain ⟨y₁, h₁, hy⟩ := hy
  rw [_root_.support_map] at hy
  obtain ⟨y₂, h₂, rfl⟩ := hy
  exact ⟨y₁, h₁, y₂, h₂, rfl⟩

/-- A logged output of a mapped program is a mapped logged output. -/
private theorem mem_support_withQueryLog_map {κ α β : Type} {spec : OracleSpec.{0, 0} κ}
    {X : OracleComp spec α} {f : α → β} {y : β × QueryLog spec}
    (hy : y ∈ support (f <$> X).withQueryLog) :
    ∃ y' ∈ support X.withQueryLog, y = (f y'.1, y'.2) := by
  rw [withQueryLog_map, _root_.support_map] at hy
  obtain ⟨y', h', rfl⟩ := hy
  exact ⟨y', h', rfl⟩

/-- A continuation of the first component of a run follows a program with the law of that
component. -/
private theorem bind_fst_evalDistEq_of_map {β σ γ : Type} {X : OracleComp unifSpec (β × σ)}
    {Y : OracleComp unifSpec β} (h : Prod.fst <$> X =ᵈ Y) (k : β → OracleComp unifSpec γ) :
    (X >>= fun p => k p.1) =ᵈ (Y >>= k) := by
  have h' := h.bind_left k
  rwa [bind_map_left] at h'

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

/-- A source whose coins are the Fiat–Shamir coins runs a lifted coin program on its
coins and keeps its state. -/
private theorem run_simulateQ_liftComp_fiatShamir {ι' : Type} {spec' : OracleSpec ι'} {τ β : Type}
    (source : QueryImpl (spec' + unifSpec) (StateT τ (OracleComp FSSpec)))
    (hsource : ∀ n, source (.inr n) = StateT.lift (query (spec := FSSpec) (.inl n)))
    (program : ProbComp β) (state : τ) :
    (simulateQ source (liftComp program (spec' + unifSpec))).run state =
      (·, state) <$> liftComp program FSSpec := by
  rw [QueryImpl.simulateQ_liftComp_right_eq_of_apply source
    ⟨fun n => StateT.lift (query (spec := FSSpec) (.inl n))⟩ hsource]
  induction program using OracleComp.inductionOn generalizing state with
  | pure x => simp
  | query_bind q k ih =>
      simp only [simulateQ_bind, StateT.run_bind, HasQuery.instOfMonadLift_query,
        simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        StateT.run_lift, bind_map_left, liftComp_bind]
      rw [liftComp_query]
      simp only [bind_assoc]
      exact bind_congr fun a => ih a state

/-- Lifted coins log no public Fiat–Shamir query. -/
private theorem snd_eq_nil_of_mem_support_liftM {β : Type} (program : ProbComp β) :
    ∀ y ∈ support (liftM program : OracleComp FSSpec β).withQueryLog, y.2.publicQueries = [] := by
  intro y hy
  have h := snd_withQueryLog_liftComp_left (publicSpec := ambient + keyedChallengeSpec StmtIn
    (saltedProtocol U δ protocol)) program
  rw [liftComp_eq_liftM] at h
  have hmem : (y.1, y.2.snd) ∈ support ((fun r => (r.1, r.2.snd)) <$>
      (liftM program : OracleComp FSSpec β).withQueryLog) := by
    rw [_root_.support_map]
    exact Set.mem_image_of_mem _ hy
  rw [h, _root_.support_map] at hmem
  obtain ⟨_, _, he⟩ := hmem
  exact (Prod.mk.inj he).2.symm

/-- The keyed cache of a word cache is monotone in the word cache. -/
private theorem keyedCacheOf_mono {codec : Codec protocol U}
    {c₁ c₂ : (challengeWordSpec StmtIn U δ codec).QueryCache} (h : c₁ ≤ c₂) :
    keyedCacheOf c₁ ≤ keyedCacheOf c₂ := by
  rintro ⟨stmt, ⟨⟨⟩ | ⟨salt, node⟩, hn⟩⟩ u hu
  · change none = some u at hu
    cases hu
  · change (c₁ (stmt, salt, ⟨node, hn⟩)).map Prod.fst = some u at hu
    change (c₂ (stmt, salt, ⟨node, hn⟩)).map Prod.fst = some u
    cases hc : c₁ (stmt, salt, ⟨node, hn⟩) with
    | none => rw [hc] at hu; cases hu
    | some v => rw [hc] at hu; rw [h hc]; exact hu

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [Fintype U] [∀ n, SampleableType (Vector U n)]

/-- The translated source runs lifted coins on the Fiat–Shamir coins. -/
private theorem run_translatedSource_liftComp (codec : Codec protocol U) {β : Type}
    (program : ProbComp β)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (translatedSource (ambient := ambient) codec)
        (liftM program : SimulatorSource StmtIn U δ protocol β)).run cache =
      (·, cache) <$> (liftM program : OracleComp FSSpec β) := by
  rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
  exact run_simulateQ_liftComp_fiatShamir _ (fun _ => rfl) program cache

/-- The translated run of a simulator hash query. -/
private theorem run_translatedSource_simulatorHash (codec : Codec protocol U) (stmt : StmtIn)
    (sim : SimulatorState StmtIn U δ protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (translatedSource (ambient := ambient) codec)
        ((simulatorHash (δ := δ) (protocol := protocol) stmt).run sim)).run cache =
      (match sim.table.hashLookup stmt with
      | some value => pure ((value, sim), cache)
      | none => (fun value => ((value, { sim with table := .hash stmt value :: sim.table }),
          cache)) <$> (liftM ($ᵗ (Vector U (SpongeSize.C U))) : OracleComp FSSpec _)) := by
  rcases h : sim.table.hashLookup stmt with _ | value
  · simp [simulatorHash, h, simulatorUniform, run_translatedSource_liftComp]
  · simp [simulatorHash, h]

/-- The translated run of a simulator inverse query. -/
private theorem run_translatedSource_simulatorInverse (codec : Codec protocol U)
    (output : CanonicalSpongeState U) (sim : SimulatorState StmtIn U δ protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (translatedSource (ambient := ambient) codec)
        ((simulatorInverse (δ := δ) (protocol := protocol) output).run sim)).run cache =
      (match sim.table.inverseLookup output with
      | some input => pure ((input, sim), cache)
      | none => (fun input =>
          ((input, { sim with table := .inverse input output :: sim.table }), cache)) <$>
          (liftM ($ᵗ (Vector U (SpongeSize.N U))) : OracleComp FSSpec _)) := by
  rcases h : sim.table.inverseLookup output with _ | input
  · simp [simulatorInverse, h, simulatorUniform, run_translatedSource_liftComp]
  · simp [simulatorInverse, h]

/-- The translated run of a simulator forward query. -/
private theorem run_translatedSource_simulatorForward (codec : Codec protocol U)
    (input : CanonicalSpongeState U) (sim : SimulatorState StmtIn U δ protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (simulateQ (translatedSource (ambient := ambient) codec)
        ((simulatorForward codec input).run sim)).run cache =
      (match sim.table.forwardLookup input with
      | some output => pure ((output, sim), cache)
      | none =>
        match freshSqueezeKey codec sim input with
        | some key => do
            let z ← (translatedSource (ambient := ambient) codec (.inl key)).run cache
            let capacity ← (liftM ($ᵗ (Vector U (SpongeSize.C U))) : OracleComp FSSpec _)
            pure ((joinSpongeState z.1 capacity,
              { table := .forward input (joinSpongeState z.1 capacity) :: sim.table
                programmed := (key, joinSpongeState z.1 capacity) :: sim.programmed }), z.2)
        | none => (fun output =>
            ((output, { sim with table := .forward input output :: sim.table }), cache)) <$>
            (liftM ($ᵗ (Vector U (SpongeSize.N U))) : OracleComp FSSpec _)) := by
  rcases h : sim.table.forwardLookup input with _ | output
  · rcases hk : freshSqueezeKey codec sim input with _ | key
    · simp [simulatorForward, h, hk, simulatorUniform, run_translatedSource_liftComp]
    · simp [simulatorForward, h, hk, simulatorUniform, run_translatedSource_liftComp]
  · simp [simulatorForward, h]

/-- The translated run of a block query reads the cached word and pads it with coins. -/
private theorem run_translatedSource_block (codec : Codec protocol U)
    (key : SqueezeKey StmtIn U δ protocol)
    (cache : (challengeWordSpec StmtIn U δ codec).QueryCache) :
    (translatedSource (ambient := ambient) codec (.inl key)).run cache =
      ((translatedWord (ambient := ambient) codec).withCaching key.wordKey).run cache >>=
        fun z => (fun pad => (readBlock key.block (answerWord z.1) pad, z.2)) <$>
          (liftM ($ᵗ (Vector U (SpongeSize.R U))) : OracleComp FSSpec _) := by
  have h₂ := run_simulateQ_liftComp_fiatShamir
    (spec' := challengeWordSpec StmtIn U δ codec) (β := Vector U (SpongeSize.R U))
    ((translatedWord (ambient := ambient) codec).withCaching +
      ({ toFun := fun n => StateT.lift (query (spec := FSSpec) (.inl n)) } :
        QueryImpl unifSpec (StateT (challengeWordSpec StmtIn U δ codec).QueryCache
          (OracleComp FSSpec))))
    (fun _ => by rw [QueryImpl.add_apply_inr])
  simp only [translatedSource, challengeWordBlock, simulateQ_bind, StateT.run_bind, h₂,
    bind_map_left]
  simp only [HasQuery.instOfMonadLift_query, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, QueryImpl.add_apply_inl]
  rw [LawfulFunctor.id_map]
  refine bind_congr fun z => ?_
  simp only [liftComp_eq_liftM, map_eq_bind_pure_comp]
  rfl

/-- The word keys of the programmed blocks are exactly the keys of the word cache. -/
private def WordKeysProgrammed {codec : Codec protocol U} (w : WordState StmtIn U δ codec) : Prop :=
  ∀ key, (w.1.programmed.any fun entry => decide (entry.1.wordKey = key)) = (w.2 key).isSome

/-- A translated hash step replays its answer, keeps the word cache, and logs no
public query. -/
private theorem translatedSimulator_hash_support (codec : Codec protocol U)
    (stmt : StmtIn)
    (sim : SimulatorState StmtIn U δ protocol)
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hw : WordKeysProgrammed (codec := codec) (sim, c)) :
    ∀ y ∈ support ((simulateQ (translatedSource (ambient := ambient) codec)
        ((simulatorImpl codec (.inl stmt)).run sim)).run c).withQueryLog,
      replaySpongeEntry codec sim (.inl stmt) y.1.1.1 = y.1.1.2 ∧
        WordKeysProgrammed (codec := codec) (y.1.1.2, y.1.2) ∧ c ≤ y.1.2 ∧
        ∀ K, keyedCacheOf y.1.2 ≤ K → y.2.publicQueries =
          ((firstProgrammedWordKey codec sim (.inl stmt)).bind (keyedEntry K)).toList := by
  intro y hy
  change y ∈ support ((simulateQ (translatedSource (ambient := ambient) codec)
    ((simulatorHash (δ := δ) (protocol := protocol) stmt).run sim)).run c).withQueryLog at hy
  rw [run_translatedSource_simulatorHash] at hy
  rcases h : sim.table.hashLookup stmt with _ | value <;> rw [h] at hy <;> dsimp only at hy
  · rw [withQueryLog_map, _root_.support_map] at hy
    obtain ⟨y', hy', rfl⟩ := hy
    refine ⟨by simp [replaySpongeEntry, h], hw, le_rfl, fun K _ => ?_⟩
    exact snd_eq_nil_of_mem_support_liftM _ y' hy'
  · simp only [withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨by simp [replaySpongeEntry, h], hw, le_rfl, fun K _ => rfl⟩

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- A cached translated word query logs no public query. -/
private theorem translatedWord_withCaching_support_some (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    {c : (challengeWordSpec StmtIn U δ codec).QueryCache}
    {v : (challengeWordSpec StmtIn U δ codec).Range key}
    (hc : c key = some v) :
    ∀ y ∈ support (((translatedWord (ambient := ambient) codec).withCaching key).run
      c).withQueryLog,
      y.1.2 = c ∧ y.2.publicQueries = [] := by
  intro y hy
  rw [QueryImpl.withCaching_run_some _ hc, withQueryLog_pure, support_pure,
    Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨rfl, rfl⟩

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- A missing translated word query caches its answer and logs its keyed challenge. -/
private theorem translatedWord_withCaching_support_none (codec : Codec protocol U)
    (key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol)
    {c : (challengeWordSpec StmtIn U δ codec).QueryCache} (hc : c key = none) :
    ∀ y ∈ support (((translatedWord (ambient := ambient) codec).withCaching key).run
      c).withQueryLog,
      y.1.2 = c.cacheQuery key y.1.1 ∧ y.2.publicQueries =
        [⟨.inr (key.1, saltedNode key.2.1 key.2.2), keyedOfChallenge key y.1.1.1⟩] := by
  intro y hy
  rw [QueryImpl.withCaching_run_none _ hc] at hy
  obtain ⟨y₁, h₁, rfl⟩ := mem_support_withQueryLog_map hy
  obtain ⟨y₂, h₂, y₃, h₃, rfl⟩ := mem_support_withQueryLog_bind h₁
  simp only [HasQuery.instOfMonadLift_query] at h₂
  rw [withQueryLog_query, mem_support_bind_iff] at h₂
  obtain ⟨ch, -, h₂⟩ := h₂
  rw [support_pure, Set.mem_singleton_iff] at h₂
  subst h₂
  obtain ⟨y₄, h₄, y₅, h₅, rfl⟩ := mem_support_withQueryLog_bind h₃
  simp only [withQueryLog_pure, support_pure, Set.mem_singleton_iff] at h₅
  subst h₅
  rw [liftComp_eq_liftM] at h₄
  have hpre := snd_eq_nil_of_mem_support_liftM _ y₄ h₄
  refine ⟨rfl, ?_⟩
  simp only [QueryLog.snd_append, hpre]
  rfl

/-- A translated forward step replays its answer, keeps the word keys programmed, grows
the word cache, and logs the keyed entry of its first programmed word key. -/
private theorem translatedSimulator_forward_support (codec : Codec protocol U)
    (input : CanonicalSpongeState U)
    (sim : SimulatorState StmtIn U δ protocol)
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hw : WordKeysProgrammed (codec := codec) (sim, c)) :
    ∀ y ∈ support ((simulateQ (translatedSource (ambient := ambient) codec)
        ((simulatorImpl codec (.inr (.inl input))).run sim)).run c).withQueryLog,
      replaySpongeEntry codec sim (.inr (.inl input)) y.1.1.1 = y.1.1.2 ∧
        WordKeysProgrammed (codec := codec) (y.1.1.2, y.1.2) ∧ c ≤ y.1.2 ∧
        ∀ K, keyedCacheOf y.1.2 ≤ K → y.2.publicQueries =
          ((firstProgrammedWordKey codec sim (.inr (.inl input))).bind
            (keyedEntry K)).toList := by
  classical
  intro y hy
  change y ∈ support ((simulateQ (translatedSource (ambient := ambient) codec)
    ((simulatorForward codec input).run sim)).run c).withQueryLog at hy
  rw [run_translatedSource_simulatorForward] at hy
  rcases h : sim.table.forwardLookup input with _ | output <;> rw [h] at hy <;> dsimp only at hy
  · rcases hk : freshSqueezeKey codec sim input with _ | key <;> rw [hk] at hy <;>
      dsimp only at hy
    · rw [withQueryLog_map, _root_.support_map] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      refine ⟨by simp [replaySpongeEntry, h, hk], hw, le_rfl, fun K _ => ?_⟩
      rw [snd_eq_nil_of_mem_support_liftM _ y' hy']
      simp [firstProgrammedWordKey, h, hk]
    · obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := mem_support_withQueryLog_bind hy
      obtain ⟨y₃, h₃, y₄, h₄, rfl⟩ := mem_support_withQueryLog_bind h₂
      simp only [withQueryLog_pure, support_pure, Set.mem_singleton_iff] at h₄
      subst h₄
      have hcap := snd_eq_nil_of_mem_support_liftM _ y₃ h₃
      rw [run_translatedSource_block] at h₁
      obtain ⟨y₅, h₅, y₆, h₆, rfl⟩ := mem_support_withQueryLog_bind h₁
      obtain ⟨y₇, h₇, rfl⟩ := mem_support_withQueryLog_map h₆
      have hpad := snd_eq_nil_of_mem_support_liftM _ y₇ h₇
      have hfresh : firstProgrammedWordKey codec sim (.inr (.inl input)) =
          if sim.programmed.any (fun entry => decide (entry.1.wordKey = key.wordKey)) then none
          else some key.wordKey := by
        simp [firstProgrammedWordKey, h, hk]
      cases hc : c key.wordKey with
      | some v =>
        obtain ⟨hc₅, hpub⟩ := translatedWord_withCaching_support_some codec key.wordKey hc y₅ h₅
        have hany := hw key.wordKey
        rw [hc] at hany
        refine ⟨by simp [replaySpongeEntry, h, hk], ?_, ?_, fun K _ => ?_⟩
        · intro k
          by_cases hkk : key.wordKey = k
          · subst hkk
            simp [hc₅, hc]
          · simpa [hc₅, hkk] using hw k
        · simp [hc₅]
        · simp [hfresh, hany, hpub, hpad, hcap]
      | none =>
        obtain ⟨hc₅, hpub⟩ := translatedWord_withCaching_support_none codec key.wordKey hc y₅ h₅
        have hany := hw key.wordKey
        rw [hc] at hany
        refine ⟨by simp [replaySpongeEntry, h, hk], ?_, ?_, fun K hK => ?_⟩
        · intro k
          by_cases hkk : key.wordKey = k
          · subst hkk
            simp [hc₅]
          · simpa [hc₅, hkk, QueryCache.cacheQuery_of_ne _ _ (Ne.symm hkk)] using hw k
        · simpa [hc₅] using QueryCache.le_cacheQuery c hc
        · have hK' : K (key.wordKey.1, saltedNode key.wordKey.2.1 key.wordKey.2.2) =
              some (keyedOfChallenge key.wordKey y₅.1.1.1) := by
            apply hK
            rw [hc₅, keyedCacheOf_cacheQuery]
            exact QueryCache.cacheQuery_self _ _ _
          simp [hfresh, hany, hpub, hpad, hcap, keyedEntry, hK']
  · simp only [withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨by simp [replaySpongeEntry, h], hw, le_rfl, fun K _ => by
      simp [firstProgrammedWordKey, h, QueryLog.snd]⟩

/-- A translated inverse step replays its answer, keeps the word cache, and logs no
public query. -/
private theorem translatedSimulator_inverse_support (codec : Codec protocol U)
    (output : CanonicalSpongeState U)
    (sim : SimulatorState StmtIn U δ protocol)
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hw : WordKeysProgrammed (codec := codec) (sim, c)) :
    ∀ y ∈ support ((simulateQ (translatedSource (ambient := ambient) codec)
        ((simulatorImpl codec (.inr (.inr output))).run sim)).run c).withQueryLog,
      replaySpongeEntry codec sim (.inr (.inr output)) y.1.1.1 = y.1.1.2 ∧
        WordKeysProgrammed (codec := codec) (y.1.1.2, y.1.2) ∧ c ≤ y.1.2 ∧
        ∀ K, keyedCacheOf y.1.2 ≤ K → y.2.publicQueries =
          ((firstProgrammedWordKey codec sim (.inr (.inr output))).bind
            (keyedEntry K)).toList := by
  intro y hy
  change y ∈ support ((simulateQ (translatedSource (ambient := ambient) codec)
    ((simulatorInverse (δ := δ) (protocol := protocol) output).run sim)).run c).withQueryLog at hy
  rw [run_translatedSource_simulatorInverse] at hy
  rcases h : sim.table.inverseLookup output with _ | input <;> rw [h] at hy <;> dsimp only at hy
  · obtain ⟨y', hy', rfl⟩ := mem_support_withQueryLog_map hy
    refine ⟨by simp [replaySpongeEntry, h], hw, le_rfl, fun K _ => ?_⟩
    exact snd_eq_nil_of_mem_support_liftM _ y' hy'
  · simp only [withQueryLog_pure, support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨by simp [replaySpongeEntry, h], hw, le_rfl, fun K _ => rfl⟩

/-- A translated sponge step replays its answer, keeps the word keys programmed, grows
the word cache, and logs the keyed entry of its first programmed word key, read in every
larger keyed cache. -/
private theorem translatedSimulator_support (codec : Codec protocol U)
    (q : (duplexSpongeOracle StmtIn U).Domain)
    (sim : SimulatorState StmtIn U δ protocol)
    (c : (challengeWordSpec StmtIn U δ codec).QueryCache)
    (hw : WordKeysProgrammed (codec := codec) (sim, c)) :
    ∀ y ∈ support ((simulateQ (translatedSource (ambient := ambient) codec)
        ((simulatorImpl codec q).run sim)).run c).withQueryLog,
      replaySpongeEntry codec sim q y.1.1.1 = y.1.1.2 ∧
        WordKeysProgrammed (codec := codec) (y.1.1.2, y.1.2) ∧ c ≤ y.1.2 ∧
        ∀ K, keyedCacheOf y.1.2 ≤ K → y.2.publicQueries =
          ((firstProgrammedWordKey codec sim q).bind (keyedEntry K)).toList := by
  rcases q with stmt | input | output
  · exact translatedSimulator_hash_support codec stmt sim c hw
  · exact translatedSimulator_forward_support codec input sim c hw
  · exact translatedSimulator_inverse_support codec output sim c hw

omit [Fintype U] [∀ n, SampleableType (Vector U n)] in
/-- The Fiat–Shamir log of a sponge entry is its keyed entry followed by the log of the
replayed rest. -/
private theorem fiatShamirProverLog_cons_sponge (codec : Codec protocol U)
    (keyed : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache)
    (sim : SimulatorState StmtIn U δ protocol) (q : (duplexSpongeOracle StmtIn U).Domain)
    (u : (duplexSpongeOracle StmtIn U).Range q)
    (log : QueryLog (ambient + duplexSpongeOracle StmtIn U)) :
    fiatShamirProverLog codec keyed sim (⟨.inr q, u⟩ :: log) =
      ((firstProgrammedWordKey codec sim q).bind (keyedEntry keyed)).toList ++
        fiatShamirProverLog codec keyed (replaySpongeEntry codec sim q u) log := by
  simp only [fiatShamirProverLog]
  split <;> simp_all

/-- One step of the translated prover's handler: its public Fiat–Shamir log is the entry
that `fiatShamirProverLog` reads off the step's query and answer. -/
private theorem translatedImpl_step_support (codec : Codec protocol U)
    (t : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain)
    (w : WordState StmtIn U δ codec) (hw : WordKeysProgrammed w) :
    ∀ y ∈ support (((translatedImpl codec) t).run w).withQueryLog,
      WordKeysProgrammed y.1.2 ∧ w.2 ≤ y.1.2.2 ∧
        ∀ K, keyedCacheOf y.1.2.2 ≤ K → ∀ log : QueryLog (unifSpec + (ambient +
          duplexSpongeOracle StmtIn U)),
          fiatShamirProverLog codec K w.1 (QueryLog.publicQueries (⟨t, y.1.1⟩ :: log)) =
            y.2.publicQueries ++ fiatShamirProverLog codec K y.1.2.1 log.publicQueries := by
  intro y hy
  rcases t with n | q | q
  · change y ∈ support ((StateT.lift (query (spec := FSSpec) (.inl n)) :
      StateT _ (OracleComp FSSpec) _).run w).withQueryLog at hy
    simp only [StateT.run_lift, HasQuery.instOfMonadLift_query] at hy
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := mem_support_withQueryLog_bind hy
    rw [withQueryLog_query, mem_support_bind_iff] at h₁
    obtain ⟨u, -, h₁⟩ := h₁
    rw [support_pure, Set.mem_singleton_iff] at h₁
    subst h₁
    simp only [withQueryLog_pure, support_pure, Set.mem_singleton_iff] at h₂
    subst h₂
    exact ⟨hw, le_rfl, fun K _ log => rfl⟩
  · change y ∈ support ((StateT.lift (query (spec := FSSpec) (.inr (.inl q))) :
      StateT _ (OracleComp FSSpec) _).run w).withQueryLog at hy
    simp only [StateT.run_lift, HasQuery.instOfMonadLift_query] at hy
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := mem_support_withQueryLog_bind hy
    rw [withQueryLog_query, mem_support_bind_iff] at h₁
    obtain ⟨u, -, h₁⟩ := h₁
    rw [support_pure, Set.mem_singleton_iff] at h₁
    subst h₁
    simp only [withQueryLog_pure, support_pure, Set.mem_singleton_iff] at h₂
    subst h₂
    exact ⟨hw, le_rfl, fun K _ log => rfl⟩
  · change y ∈ support ((simulateQ (translatedSource codec) ((simulatorImpl codec q).run w.1)).run
      w.2 >>= fun x => pure (x.1.1, (x.1.2, x.2))).withQueryLog at hy
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := mem_support_withQueryLog_bind hy
    simp only [withQueryLog_pure, support_pure, Set.mem_singleton_iff] at h₂
    subst h₂
    obtain ⟨hreplay, hw', hle, hlog⟩ := translatedSimulator_support codec q w.1 w.2 hw y₁ h₁
    refine ⟨hw', hle, fun K hK log => ?_⟩
    change fiatShamirProverLog codec K w.1 (⟨.inr q, y₁.1.1.1⟩ :: log.publicQueries) = _
    rw [fiatShamirProverLog_cons_sponge, hreplay]
    dsimp only
    rw [List.append_nil, hlog K hK]

/-- The public Fiat–Shamir log of the translated prover is `fiatShamirProverLog` of its
sponge log, read in every keyed cache above the final one. -/
private theorem translatedImpl_support (codec : Codec protocol U)
 {α : Type}
    (oa : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    ∀ (w : WordState StmtIn U δ codec), WordKeysProgrammed w →
    ∀ y ∈ support ((simulateQ (translatedImpl codec) oa.withQueryLog).run w).withQueryLog,
      WordKeysProgrammed y.1.2 ∧ w.2 ≤ y.1.2.2 ∧
        ∀ K, keyedCacheOf y.1.2.2 ≤ K →
          y.2.publicQueries = fiatShamirProverLog codec K w.1 y.1.1.2.publicQueries := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro w hw y hy
    simp only [withQueryLog_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hw, le_rfl, fun K _ => rfl⟩
  | query_bind t f ih =>
    intro w hw y hy
    rw [withQueryLog_bind, withQueryLog_query] at hy
    simp only [bind_assoc, simulateQ_bind, simulateQ_map, simulateQ_query,
      StateT.run_bind, StateT.run_map, bind_map_left, simulateQ_pure, StateT.run_pure,
      ] at hy
    change y ∈ support (((translatedImpl codec) t).run w >>= fun p =>
      (fun q => ((q.1.1, ⟨t, p.1⟩ :: q.1.2), q.2)) <$>
        (simulateQ (translatedImpl codec) (f p.1).withQueryLog).run p.2).withQueryLog at hy
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := mem_support_withQueryLog_bind hy
    obtain ⟨y₃, h₃, rfl⟩ := mem_support_withQueryLog_map h₂
    obtain ⟨hw₁, hle₁, hlog₁⟩ := translatedImpl_step_support codec t w hw y₁ h₁
    obtain ⟨hw₃, hle₃, hlog₃⟩ := ih y₁.1.1 y₁.1.2 hw₁ y₃ h₃
    refine ⟨hw₃, le_trans hle₁ hle₃, fun K hK => ?_⟩
    change (y₁.2 ++ y₃.2).publicQueries = fiatShamirProverLog codec K w.1
      (QueryLog.publicQueries (⟨t, y₁.1.1⟩ :: y₃.1.1.2))
    rw [hlog₁ K (le_trans (keyedCacheOf_mono hle₃) hK), ← hlog₃ K hK]
    exact QueryLog.snd_append _ _

omit [SpongeUnit U] [Fintype U] [∀ n, SampleableType (Vector U n)] in
/-- The empty simulator state and word cache have their word keys programmed. -/
private theorem wordKeysProgrammed_empty (codec : Codec protocol U) :
    WordKeysProgrammed (({}, ∅) : WordState StmtIn U δ codec) := fun _ => rfl

end TranslatedLog

/-! ## Coupling the word game with the Fiat–Shamir game -/

section Coupling

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [Fintype U] [∀ n, SampleableType (Vector U n)]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]

/-- In the Fiat–Shamir game of the translated prover, the keyed cache is the keyed cache
of the translated prover's word cache. -/
private theorem fsGame_translated_lockstep (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
 {α : Type}
    (oa : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) (a : world.State)
    (w : WordState StmtIn U δ codec) :
    ∀ z ∈ support ((simulateQ (fsGameImpl world) ((simulateQ (translatedImpl codec) oa).run w)).run
      (a, keyedCacheOf w.2)), z.2.2 = keyedCacheOf z.1.2.2 := by
  intro z hz
  rw [support_eq_of_evalDistEq (run_simulateQ_run_evalDistEq_of_step (fsGameImpl world)
    (translatedImpl codec) (wordGameImpl codec world.impl (challengeSampler codec) ∘ₛ
      publicRoute codec) (fun s => s.2) (fun s => (s.1, keyedCacheOf s.2.2))
    (translatedImpl_evalDistEq world codec) oa (a, w)), _root_.support_map] at hz
  obtain ⟨y, -, rfl⟩ := hz
  rfl

/-- The logged word game of a program followed by a continuation agrees with the logged
Fiat–Shamir game of its translation followed by a continuation, when the continuations agree
on the keyed cache and the Fiat–Shamir continuation only grows the keyed cache. The prover's
Fiat–Shamir log is rebuilt from the keyed cache at the end of the continuation. -/
private theorem wordGame_withQueryLog_bind_evalDistEq_translated
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
 {α β : Type}
    (oa : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) (a : world.State)
    (contL : α → world.State × WordState StmtIn U δ codec →
      ProbComp (β × (world.State × WordState StmtIn U δ codec)))
    (contR : α →
      world.State × (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache →
      ProbComp (β × (world.State ×
        (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache)))
    (hcont : ∀ x s, Prod.map id (fun s => (s.1, keyedCacheOf s.2.2)) <$> contL x s =ᵈ
      contR x (s.1, keyedCacheOf s.2.2))
    (hgrow : ∀ x r, ∀ v ∈ support (contR x r), r.2 ≤ v.2.2) :
    (do
      let z ← (simulateQ (wordGameImpl codec world.impl (challengeSampler codec))
        (liftPublic oa.withQueryLog)).run (a, ({}, ∅))
      let v ← contL z.1.1 z.2
      pure ((z.1.1, fiatShamirProverLog codec (keyedCacheOf v.2.2.2) {} z.1.2.publicQueries, v.1),
        (v.2.1, keyedCacheOf v.2.2.2))) =ᵈ
    (do
      let z ← (simulateQ (fsGameImpl (U := U) (δ := δ) (protocol := protocol) world)
        ((simulateQ (translatedImpl codec) oa).run ({}, ∅)).withQueryLog).run (a, ∅)
      let v ← contR z.1.1.1 z.2
      pure ((z.1.1.1, z.1.2.publicQueries, v.1), v.2)) := by
  have hfst : (simulateQ (translatedImpl codec) oa).run (({}, ∅) : WordState StmtIn U δ codec) =
      (fun p => (p.1.1, p.2)) <$>
        (simulateQ (translatedImpl codec) oa.withQueryLog).run ({}, ∅) := by
    conv_lhs => rw [← loggingOracle.fst_map_run_simulateQ oa]
    rw [simulateQ_map, StateT.run_map]
    rfl
  rw [hfst, withQueryLog_map, simulateQ_map, StateT.run_map, bind_map_left]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_congr_of_support _
    (f := fun z => do
      let v ← contR z.1.1.1.1 z.2
      pure ((z.1.1.1.1, fiatShamirProverLog codec v.2.2 {} z.1.1.1.2.publicQueries, v.1), v.2))
    fun z hz => ?_)
  rotate_left
  · -- the prover's Fiat–Shamir log is the replayed log on the support
    refine EvalDistEq.bind_congr_of_support _ fun v hv => ?_
    have hz₁ := mem_support_of_mem_support_simulateQ_run _ _ _ hz
    have hlock : z.2.2 = keyedCacheOf z.1.1.2.2 := by
      have hz' : (z.1.1, z.2) ∈ support ((simulateQ (fsGameImpl world)
          ((simulateQ (translatedImpl codec) oa.withQueryLog).run ({}, ∅))).run
            (a, keyedCacheOf (∅ : (challengeWordSpec StmtIn U δ codec).QueryCache))) := by
        rw [keyedCacheOf_empty, ← loggingOracle.fst_map_run_simulateQ
          ((simulateQ (translatedImpl codec) oa.withQueryLog).run ({}, ∅)), simulateQ_map,
          StateT.run_map, _root_.support_map]
        exact ⟨z, hz, rfl⟩
      exact fsGame_translated_lockstep world codec _ a ({}, ∅) _ hz'
    obtain ⟨-, -, hlog⟩ := translatedImpl_support codec oa ({}, ∅)
      (wordKeysProgrammed_empty codec) z.1 hz₁
    dsimp only
    rw [hlog v.2.2 (hlock ▸ hgrow _ _ v hv)]
  -- drop the Fiat–Shamir log and couple the two games
  have hdrop := bind_map_left (fun z => (z.1.1, z.2))
    ((simulateQ (fsGameImpl world) ((simulateQ (translatedImpl codec)
      oa.withQueryLog).run ({}, ∅)).withQueryLog).run (a, ∅)) (fun z => do
        let v ← contR z.1.1.1 z.2
        pure ((z.1.1.1, fiatShamirProverLog codec v.2.2 {} z.1.1.2.publicQueries, v.1), v.2))
  beta_reduce at hdrop
  rw [← hdrop, ← StateT.run_map, ← simulateQ_map]
  have hfm : Prod.fst <$> ((simulateQ (translatedImpl codec) oa.withQueryLog).run
      (({}, ∅) : WordState StmtIn U δ codec)).withQueryLog =
      (simulateQ (translatedImpl codec) oa.withQueryLog).run ({}, ∅) :=
    loggingOracle.fst_map_run_simulateQ _
  rw [hfm,
    ← keyedCacheOf_empty (codec := codec) (StmtIn := StmtIn) (δ := δ)]
  refine EvalDistEq.trans ?_ ((run_simulateQ_run_evalDistEq_of_step (fsGameImpl world)
    (translatedImpl codec) (wordGameImpl codec world.impl (challengeSampler codec) ∘ₛ
      publicRoute codec) (fun s => s.2) (fun s => (s.1, keyedCacheOf s.2.2))
    (translatedImpl_evalDistEq world codec) oa.withQueryLog (a, ({}, ∅))).bind_left _).symm
  rw [bind_map_left, liftPublic_eq, ← QueryImpl.simulateQ_compose]
  refine EvalDistEq.bind_right _ fun z => ?_
  refine EvalDistEq.trans ?_ ((hcont z.1.1 z.2).bind_left _)
  rw [bind_map_left]
  exact EvalDistEq.rfl

end Coupling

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

omit [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))] in
/-- The program of the translated prover with outputs is the translated run of the
adversary, with the salted path of its proof. -/
private theorem translatedProverWithOutput_nargProgram (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    (translatedProverWithOutput codec adv).nargProgram =
      (fun z => (z.1.1, ⟨saltedPath z.1.2.1, z.1.2.2⟩)) <$>
        (simulateQ (translatedImpl codec) adv.nargProgram).run ({}, ∅) := by
  simp only [AdaptiveProver.nargProgram, translatedProverWithOutput, bind_assoc,
    LawfulMonad.pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  rfl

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

omit [Fintype U] [∀ n, SampleableType (Vector U n)] [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))] in
/-- The extraction tail in the world, on a word cache, is the Fiat–Shamir extraction
tail on its keyed cache, with the Fiat–Shamir log of the prover's sponge log. -/
private theorem run'_dsfsExtractionTail_evalDistEq (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (x : StmtIn × (proof : Proof U δ protocol) × ProverOut ⟨proof, ()⟩)
    (log : QueryLog (unifSpec + (ambient + duplexSpongeOracle StmtIn U)))
    (d : Option StmtOut × QueryLog ambient)
    (words : (challengeWordSpec StmtIn U δ codec).QueryCache) (a : world.State) :
    (simulateQ world.withImports.impl (dsfsExtractionTail codec D E ((x, log), d) words)).run' a =ᵈ
      keyedExtractionTail D E world x
        (fiatShamirProverLog codec (keyedCacheOf words) {} log.publicQueries) d
        (a, keyedCacheOf words) := by
  rcases d with ⟨_ | t, dlog⟩
  · simp only [dsfsExtractionTail, keyedExtractionTail, LawfulMonad.pure_bind, simulateQ_pure,
      StateT.run'_eq, StateT.run_pure, LawfulApplicative.map_pure]
    exact EvalDistEq.rfl
  · simp only [dsfsExtractionTail, keyedExtractionTail]
    generalize (D x.1).reader _ t _ = r
    rcases r with _ | out
    · simp only [Option.elim_none, LawfulMonad.pure_bind, simulateQ_pure,
        StateT.run'_eq, StateT.run_pure, LawfulApplicative.map_pure]
      exact EvalDistEq.rfl
    · simp only [Option.elim_some, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
        _root_.map_bind, simulateQ_pure, StateT.run_pure, LawfulApplicative.map_pure]
      unfold extractWithWords
      dsimp only
      cases hv : keyedView (keyedCacheOf words) x.1 (saltedPath x.2.1) with
      | none =>
        simp only [simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
        exact EvalDistEq.rfl
      | some view =>
        dsimp only
        refine bind_fst_evalDistEq_of_map ?_
          (fun w => pure (⟨x.1, ⟨⟨x.2.1, ()⟩, x.2.2, some t⟩, w⟩ :
          StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn))
        exact run'_extractorKeyedImpl_evalDistEq (U := U) (δ := δ) world _ (keyedCacheOf words) a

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

/-- The last hybrid with the extraction tail, for any codec, is the salted Fiat–Shamir
extraction program of the translated prover with outputs, in the Fiat–Shamir world. -/
private theorem wordGameThen_challenge_eq_fiatShamirExtraction_of_codec
    (world : StatefulOracle unifSpec ambient)
    (codec : Codec protocol U)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    Prod.fst <$> wordGameThen codec world (challengeSampler codec)
        (directLoggedPrefix V codec adv) (dsfsExtractionTail codec D E) =ᵈ
      (fun z => (⟨z.1, proofOutcome z.2.1, z.2.2⟩ :
          StmtIn ×
              DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn)) <$>
        (world.prod (.cached _)).experiment
          (NARG.extractionProgram (prependSaltVerifier (U := U) V δ).fiatShamir
            (fun stmt => (saltedDecoder (D stmt)).reader) E
            (translatedProverWithOutput codec adv)) := by
  simp only [wordGameThen, StatefulOracle.experiment, StatefulOracle.runGame, StatefulOracle.prod,
    _root_.map_bind, bind_assoc, LawfulMonad.pure_bind, LawfulApplicative.map_pure,
    StateT.run'_eq]
  refine EvalDistEq.bind_right _ fun a => ?_
  change _ =ᵈ _ <$> Prod.fst <$> (simulateQ (fsGameImpl world) _).run
    (a, (∅ : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache))
  have hGL := wordGame_withQueryLog_bind_evalDistEq_translated world codec adv.nargProgram a
    (fun x s => (simulateQ (wordGameImpl codec world.impl (challengeSampler codec)) (do
      let view ← wordView codec x.1 x.2.1
      liftAmbientHybrid codec (V.verify x.1 view.1).run.withQueryLog)).run s)
    (fun x r => (fun p => (p.1.2, p.2)) <$> (simulateQ (fsGameImpl (U := U) (δ := δ) world) (do
        let view ← simulateQ QueryImpl.challengeWithCoins (complete x.1 (saltedPath x.2.1))
        let z ← simulateQ QueryImpl.verifierWithCoins
          ((prependSaltVerifier (U := U) V δ).verify x.1 view.1).run.withQueryLog
        pure (view, z))).run r)
    (fun x s => directDecision_evalDistEq world V codec x.1 x.2.1 s)
    (fun x r v hv => by
      rw [_root_.support_map] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      exact fsGame_run_cacheGrows world _ r p hp)
  refine EvalDistEq.trans ?_ (EvalDistEq.trans (hGL.bind_left (fun p =>
    keyedExtractionTail D E world p.1.1 p.1.2.1 p.1.2.2 p.2)) ?_)
  · simp only [directLoggedPrefix, simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_pure,
      StateT.run_pure, LawfulMonad.pure_bind]
    refine EvalDistEq.bind_right _ fun x => EvalDistEq.bind_right _ fun y =>
      EvalDistEq.bind_right _ fun w => ?_
    rw [_root_.bind_pure]
    exact run'_dsfsExtractionTail_evalDistEq D E world codec x.1.1 x.1.2 w.1 w.2.2.2 w.2.1
  · unfold NARG.extractionProgram
    rw [translatedProverWithOutput_nargProgram]
    simp only [withQueryLog_map, bind_map_left, FiatShamir.liftComp_logged_verify,
      simulateQ_bind, StateT.run_bind, bind_assoc, simulateQ_pure, StateT.run_pure,
      LawfulMonad.pure_bind, _root_.map_bind]
    refine EvalDistEq.bind_right _ fun z => ?_
    refine EvalDistEq.bind_congr_of_support _ fun v hv => ?_
    refine EvalDistEq.bind_congr_of_support _ fun w hw => ?_
    have hK := keyedView_mono (fsGame_run_cacheGrows world _ v.2 w hw)
      (fsGame_complete_keyedView world _ _ z.2 v hv)
    rcases z with ⟨⟨⟨⟨stmt, ⟨salt, path⟩, out⟩, ws⟩, fslog⟩, st⟩
    rcases w with ⟨⟨_ | t, dlog⟩, st'⟩
    · simp only [keyedExtractionTail, LawfulMonad.pure_bind, simulateQ_pure, StateT.run_pure,
        LawfulApplicative.map_pure]
      rfl
    · dsimp only at hK ⊢
      unfold keyedExtractionTail
      simp only [Extractor.OutputDecoder.reader, saltedDecoder, proofOutcome, proofTranscript]
      generalize (D stmt).witness _ t _ = r
      rcases r with _ | wout
      · simp only [Option.map_none, Option.elim_none, LawfulMonad.pure_bind,
          ]
        exact EvalDistEq.rfl
      · simp only [Option.map_some, Option.elim_some, hK, simulateQ_bind, StateT.run_bind,
          _root_.map_bind, simulateQ_pure, StateT.run_pure, LawfulApplicative.map_pure,
          bind_map_left]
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

/-! ## Static codecs -/

section Static

variable {schedule : StaticProtocol}
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
  {WitIn DecodedWit : Type}
  (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)

variable [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U] [Fintype U]
  [∀ n, SampleableType (Vector U n)]
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
  [∀ node : ChallengeNode plainRoles schedule.toProtocol,
    SampleableType (Move plainRoles (node.val.position schedule.toProtocol))]
  (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ schedule.toProtocol))) StmtIn WitIn
        (saltedFamily WitOut))

/-- The last hybrid with the extraction tail is the salted Fiat–Shamir extraction program of
the translated prover with outputs, in the Fiat–Shamir world. -/
theorem wordGameThen_challenge_eq_fiatShamirExtraction (world : StatefulOracle unifSpec ambient)
    (sc : StaticCodec U schedule)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) :
    Prod.fst <$> wordGameThen (StaticCodec.toCodec schedule sc) world
        (challengeSampler (StaticCodec.toCodec schedule sc))
        (directLoggedPrefix V (StaticCodec.toCodec schedule sc) adv)
        (dsfsExtractionTail (StaticCodec.toCodec schedule sc) D E) =ᵈ
      (fun z => (⟨z.1, proofOutcome z.2.1, z.2.2⟩ :
          StmtIn ×
              DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn)) <$>
        (world.prod (.cached _)).experiment
          (NARG.extractionProgram (prependSaltVerifier (U := U) V δ).fiatShamir
            (fun stmt => (saltedDecoder (D stmt)).reader) E
            (translatedProverWithOutput (StaticCodec.toCodec schedule sc) adv)) :=
  wordGameThen_challenge_eq_fiatShamirExtraction_of_codec D E world
    (StaticCodec.toCodec schedule sc) V adv

end Static

end Interactive.DuplexSponge
