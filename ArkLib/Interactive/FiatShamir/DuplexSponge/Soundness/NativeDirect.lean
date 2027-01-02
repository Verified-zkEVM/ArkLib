/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DecoderBiasHop

/-!
# The native D2S word game and the canonical Fiat–Shamir verifier

`D2SQuery.transformTotal` runs the DSFS adversary through BackTrack and the pending rate cache.
The direct verifier reads the resulting cached words through the salted canonical
Fiat–Shamir interface. The adversary and verifier share the ambient oracle and word cache.

## Main definitions

* `nativeWordDirectProgram` runs the concrete D2S adversary and then the direct verifier.
* `playNativeWordGame` runs a source-only program with the ambient world and a cached sampler.

## Main results

* `prEvent_nativeWordDirect_word_le_challenge` bounds the decoder-bias hop by
  `Q * bias.max + bias.total`, with at most `Q` source queries from the adversary and at most
  one additional query per verifier-message position.
* `discreteTVDist_nativeWordGameThen_word_challenge_le` bounds the decoder-bias hop for
  a logged native prefix followed by any common continuation.
* `cachedTotalRun_erase` removes a sponge-only prefix before a client of the word cache.
* `playNativeWordGame_challenge_eq_fiatShamir` identifies the resulting soundness outcome with
  the canonical Fiat–Shamir experiment against `d2sProver`.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped NNReal ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]
  {δ : Nat} {protocol : ProtocolSpec} {schedule : StaticProtocol}

local notation "Public" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)
local notation "Words" c => unifSpec + (ambient + challengeWordSpec StmtIn U δ c)
local notation "FS" =>
  unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))

/-- Route salted canonical Fiat–Shamir verifier queries to a word source. -/
def nativeDirectRoute (codec : Codec protocol U) : QueryImpl FS (OracleComp (Words codec)) where
  toFun
  | .inl n => query (spec := Words codec) (.inl n)
  | .inr (.inl q) => query (spec := Words codec) (.inr (.inl q))
  | .inr (.inr q) => simulateQ (⟨fun key =>
      query (spec := Words codec) (.inr (.inr key))⟩ : QueryImpl _ _) (saltedKeyRoute codec q)

/-- Interpret the direct verifier without a public sponge-query slot. -/
def nativeDirectDecide {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    OracleComp (Words codec) (Option StmtOut) :=
  simulateQ (nativeDirectRoute codec) (saltedDirectDecide V stmt proof)

/-- Embed a word-source program into the hybrid interface. -/
def liftNativeWord (codec : Codec protocol U) {α : Type}
    (program : OracleComp (Words codec) α) :
    OracleComp (hybridSpec ambient StmtIn U δ codec) α :=
  simulateQ (⟨fun
    | .inl n => query (spec := hybridSpec ambient StmtIn U δ codec) (.inl n)
    | .inr (.inl q) => query (spec := hybridSpec ambient StmtIn U δ codec) (.inr (.inl q))
    | .inr (.inr key) => query (spec := hybridSpec ambient StmtIn U δ codec)
        (.inr (.inr (.inr key)))⟩ : QueryImpl _ _) program

omit [SpongeUnit U] in
/-- The two direct verifiers differ only in which interface their queries are routed through. -/
theorem liftNativeWord_nativeDirectDecide {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    liftNativeWord codec (nativeDirectDecide V codec stmt proof) =
      directDecide V codec stmt proof := by
  unfold liftNativeWord nativeDirectDecide directDecide liftDirect saltedDirectDecide
  dsimp only
  refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) _
  rcases t with n | q | key
  · simp [nativeDirectRoute]
  · simp [nativeDirectRoute]
  · simp only [nativeDirectRoute, QueryImpl.mk_apply]
    refine QueryImpl.simulateQ_simulateQ_eq_of_apply (fun t => ?_) _
    simp

variable [DecidableEq StmtIn] [DecidableEq U] [∀ n, SampleableType (Vector U n)]

/-- Run the native adversary translation, preserving its chosen proof, then use the direct
verifier with the same word source. -/
def nativeWordDirectProgram {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (Words codec) (Option (StmtIn × StmtOut)) := do
  let (stmt, ⟨proof, _⟩) ← D2SQuery.transformTotal codec adv.nargProgram
  let verdict ← nativeDirectDecide V codec stmt proof
  pure (verdict.map (stmt, ·))

section Budget

variable [SampleableType U]
  [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]

/-- Charge each source word request by the bound of its verifier-message position. -/
def nativeWordCharge {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec) : (Words codec).Domain → ℝ≥0 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    fun key => bias.bound (schedule.challengePosition key.2.2))

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] in
/-- The native direct verifier reads each verifier-message position of the proof path once. -/
theorem isChargeBound_nativeDirectDecide {StmtOut : Type}
    {codec : Codec schedule.toProtocol U} (bias : Codec.PositionBias schedule codec)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ schedule.toProtocol) :
    IsChargeBound (nativeDirectDecide V codec stmt proof)
      (nativeWordCharge (ambient := ambient) bias) bias.total := by
  let charge : (unifSpec + (ambient + keyedChallengeSpec StmtIn
      (saltedProtocol U δ schedule.toProtocol))).Domain → ℝ≥0 :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun key => saltedNodeCharge bias key.2)
  unfold nativeDirectDecide saltedDirectDecide
  dsimp only
  rw [liftComp_fiatShamir_verify]
  refine isChargeBound_simulateQ (c := charge) (fun q => ?_) ?_
  · rcases q with n | q | ⟨stmt, ⟨_ | ⟨salt, node⟩, h⟩⟩
    · exact isChargeBound_query _ le_rfl
    · exact isChargeBound_query _ le_rfl
    · cases h
    · refine isChargeBound_simulateQ
        (c := fun key : StmtIn × Vector U δ × ChallengeNode plainRoles schedule.toProtocol =>
          bias.bound (schedule.challengePosition key.2.2))
        (fun _ => isChargeBound_query _ le_rfl) ?_
      exact (isChargeBound_map_iff' _ _).2 (isChargeBound_query _ le_rfl)
  · rw [← add_zero bias.total]
    refine IsChargeBound.bind ?_ fun _ => ?_
    · refine isChargeBound_simulateQ (c := fun key => saltedNodeCharge bias key.2)
        (fun _ => isChargeBound_query _ le_rfl) ?_
      exact isChargeBound_complete_salted bias stmt _
    · exact isChargeBound_simulateQ (c := fun _ => 0)
        (fun _ => isChargeBound_query _ le_rfl) (isChargeBound_zero _ le_rfl)

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] in
/-- A bound on source word queries gives a charge bound at the maximum decoder bias. -/
theorem isChargeBound_of_wordQueryBound {α : Type} {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec) (program : OracleComp (Words codec) α)
    (Q : ℕ) (hQ : program.IsQueryBoundP D2SQuery.queryCounts Q) :
    IsChargeBound program (nativeWordCharge (ambient := ambient) bias) (Q * bias.max) := by
  let scale : ℕ →+o ℝ≥0 :=
    { toFun := fun n => n * bias.max
      map_zero' := by simp
      map_add' := fun a b => by push_cast; ring
      monotone' := fun a b h => mul_le_mul_left (Nat.cast_le.2 h) _ }
  have hscale : ∀ n, scale n = n * bias.max := fun _ => rfl
  have h := (((isQueryBoundP_iff_isChargeBound _ _ _).1 hQ).map scale).mono_charge
    (c' := nativeWordCharge (ambient := ambient) bias) fun t => by
      rcases t with n | q | key
      · simp [nativeWordCharge, D2SQuery.queryCounts]
      · simp [nativeWordCharge, D2SQuery.queryCounts]
      · simpa [nativeWordCharge, D2SQuery.queryCounts, Codec.PositionBias.max, hscale] using
          (Finset.le_sup (f := bias.bound) (Finset.mem_univ
            (schedule.challengePosition key.2.2)))
  simpa only [map_zero, hscale, Nat.cast_zero, zero_mul] using h

/-- Every source word request in the native adversary is charged at most the maximum bias. -/
theorem isChargeBound_transformTotal {α : Type}
    {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec)
    (program : OracleComp Public α) (Q : ℕ)
    (hQ : program.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    IsChargeBound (D2SQuery.transformTotal (δ := δ) codec program)
      (nativeWordCharge (ambient := ambient) bias) (Q * bias.max) := by
  have hc : IsQueryBoundP program D2SQuery.queryCounts Q := by
    exact (isQueryBoundP_congr_pred (by rintro (coin | ambientQuery | spongeQuery) <;> rfl)).mp hQ
  have hbound := D2SQuery.transformTotal_isQueryBound (δ := δ) codec program hc
  exact isChargeBound_of_wordQueryBound bias _ Q hbound

/-- The source-query budget of the native adversary and the direct verifier. -/
theorem isChargeBound_nativeWordDirectProgram {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q) :
    IsChargeBound (nativeWordDirectProgram V codec adv)
      (nativeWordCharge (ambient := ambient) bias) (Q * bias.max + bias.total) := by
  refine IsChargeBound.bind (isChargeBound_transformTotal bias _ Q hQ) fun x => ?_
  obtain ⟨stmt, proof, _⟩ := x
  exact (IsChargeBound.bind (B₂ := 0) (isChargeBound_nativeDirectDecide bias V stmt proof) fun _ =>
    isChargeBound_pure _).mono (add_zero _).le

end Budget


section WordGame

variable [Fintype U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]

/-- Run the native word game and postprocess its output, continuing ambient state and cache. -/
def nativeWordGameThen {α β : Type} (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (pre : OracleComp (Words codec) α)
    (post : α → world.State → (challengeWordSpec StmtIn U δ codec).QueryCache → ProbComp β) :
    ProbComp β := do
  let a ← world.init
  let z ← (simulateQ (cachedWordSourceImpl codec world sampler) pre).run (a, ∅)
  post z.1 z.2.1 z.2.2

/-- Run a source-only program against a cached word sampler in a fresh ambient world. -/
def playNativeWordGame {α : Type} (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)
    (program : OracleComp (Words codec) α) : ProbComp α := do
  let a ← world.init
  (simulateQ (cachedWordSourceImpl codec world sampler) program).run' (a, ∅)

omit [SpongeSize U] [SpongeUnit U] in
/-- The cached source charges only a fresh word lookup, by its verifier-message position. -/
private theorem discreteTVDist_cachedWordSourceImpl_le [SampleableType U]
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    [∀ node : ChallengeNode plainRoles schedule.toProtocol,
      SampleableType (Move plainRoles (node.val.position schedule.toProtocol))]
    {codec : Codec schedule.toProtocol U} (bias : Codec.PositionBias schedule codec)
    (world : StatefulOracle unifSpec ambient) (t : (Words codec).Domain)
    (s : world.State × (challengeWordSpec StmtIn U δ codec).QueryCache) :
    discreteTVDist ((cachedWordSourceImpl codec world (wordSampler codec) t).run s)
      ((cachedWordSourceImpl codec world (challengeSampler codec) t).run s) ≤
        nativeWordCharge bias t := by
  rcases t with n | q | key
  · simp [cachedWordSourceImpl, nativeWordCharge, discreteTVDist.self]
  · simp [cachedWordSourceImpl, nativeWordCharge, discreteTVDist.self]
  · rcases s with ⟨a, cache⟩
    refine (discreteTVDist.map_le _ _ _).trans ?_
    exact discreteTVDist_withCaching_run_le _ _ _ _ (discreteTVDist_wordSampler_challengeSampler_le
      bias key)

omit [SpongeSize U] [SpongeUnit U] in
/-- The decoder-bias hop charges the native prefix. Postprocessing can keep its exact query log
and use its final state and cache without making further calls to the swapped oracle. -/
theorem discreteTVDist_nativeWordGameThen_word_challenge_le [SampleableType U]
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    [∀ node : ChallengeNode plainRoles schedule.toProtocol,
      SampleableType (Move plainRoles (node.val.position schedule.toProtocol))]
    {α β : Type} {codec : Codec schedule.toProtocol U} (bias : Codec.PositionBias schedule codec)
    (world : StatefulOracle unifSpec ambient) (pre : OracleComp (Words codec) α)
    (post : α → world.State → (challengeWordSpec StmtIn U δ codec).QueryCache → ProbComp β)
    {budget : ℝ≥0}
    (hprefix : IsChargeBound pre (nativeWordCharge (ambient := ambient) bias) budget) :
    discreteTVDist (nativeWordGameThen codec world (wordSampler codec) pre post)
      (nativeWordGameThen codec world (challengeSampler codec) pre post) ≤ (budget : ℝ) := by
  unfold nativeWordGameThen
  refine discreteTVDist.bind_bind_le_of_forall_le _ _ _ (by positivity) fun a => ?_
  refine (discreteTVDist.bind_le _ _ _).trans ?_
  exact discreteTVDist_simulateQ_run_le _ _ _ (discreteTVDist_cachedWordSourceImpl_le bias world)
    _ hprefix (a, ∅)

omit [SpongeSize U] [SpongeUnit U] in
/-- Event probability transfer across the decoder-bias hop. -/
theorem prEvent_nativeWordGameThen_word_le_challenge [SampleableType U]
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    [∀ node : ChallengeNode plainRoles schedule.toProtocol,
      SampleableType (Move plainRoles (node.val.position schedule.toProtocol))]
    {α β : Type} {codec : Codec schedule.toProtocol U} (bias : Codec.PositionBias schedule codec)
    (world : StatefulOracle unifSpec ambient) (pre : OracleComp (Words codec) α)
    (post : α → world.State → (challengeWordSpec StmtIn U δ codec).QueryCache → ProbComp β)
    {budget : ℝ≥0} (hprefix : IsChargeBound pre (nativeWordCharge (ambient := ambient) bias) budget)
    (event : β → Prop) :
    Pr{let z ← nativeWordGameThen codec world (wordSampler codec) pre post}[event z] ≤
      Pr{let z ← nativeWordGameThen codec world (challengeSampler codec) pre post}[event z] +
        (budget : ℝ≥0∞) := by
  have hTV := discreteTVDist_nativeWordGameThen_word_challenge_le bias world pre post hprefix
  refine (prEvent_le_prEvent_add_ofReal_discreteTVDist _
    (nativeWordGameThen codec world (challengeSampler codec) pre post) event).trans ?_
  gcongr
  exact (ENNReal.ofReal_le_ofReal hTV).trans_eq ENNReal.ofReal_coe_nnreal

/-- The native D2S adversary and direct verifier pay the same decoder-bias allowance as the
block-hybrid proof. -/
theorem prEvent_nativeWordDirect_word_le_challenge [SampleableType U]
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    [∀ node : ChallengeNode plainRoles schedule.toProtocol,
      SampleableType (Move plainRoles (node.val.position schedule.toProtocol))]
    {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    {codec : Codec schedule.toProtocol U}
    (bias : Codec.PositionBias schedule codec) (world : StatefulOracle unifSpec ambient)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) Q)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← playNativeWordGame codec world (wordSampler codec)
        (nativeWordDirectProgram V codec adv)}[event z] ≤
      Pr{let z ← playNativeWordGame codec world (challengeSampler codec)
          (nativeWordDirectProgram V codec adv)}[event z] +
          Q * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) := by
  have h := prEvent_nativeWordGameThen_word_le_challenge bias world
    (nativeWordDirectProgram V codec adv) (fun out _ _ => pure out)
    (isChargeBound_nativeWordDirectProgram bias V adv Q hQ) event
  simpa only [nativeWordGameThen, playNativeWordGame, StateT.run'_eq, map_eq_pure_bind,
    ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, ← add_assoc] using h

end WordGame


section SoundnessGame

variable [Fintype U] [DecidableEq (ChallengeNode plainRoles protocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node : ChallengeNode plainRoles protocol,
    SampleableType (Move plainRoles (node.val.position protocol))]

/-- A direct-verifier query from a cached word source projects to the canonical FS query. -/
theorem nativeDirectRoute_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (q : (FS).Domain)
    (s : world.State × (challengeWordSpec StmtIn U δ codec).QueryCache) :
    Prod.map id (fun s => (s.1, keyedCacheOf s.2)) <$>
        ((cachedWordSourceImpl codec world (challengeSampler codec) ∘ₛ
          nativeDirectRoute codec) q).run s =ᵈ
      ((fsGameImpl world) q).run (s.1, keyedCacheOf s.2) := by
  have hroute := directRoute_evalDistEq world codec q (s.1, ({}, s.2))
  have heq : Prod.map id (fun s => (s.1, keyedCacheOf s.2)) <$>
        ((cachedWordSourceImpl codec world (challengeSampler codec) ∘ₛ
          nativeDirectRoute codec) q).run s =
      Prod.map id (fun s => (s.1, keyedCacheOf s.2.2)) <$>
        ((wordGameImpl codec world.impl (challengeSampler codec) ∘ₛ directRoute codec) q).run
          (s.1, ({}, s.2)) := by
    rcases s with ⟨a, c⟩
    rcases q with n | q | ⟨stmt, ⟨⟨⟩ | ⟨salt, node⟩, h⟩⟩
    · rfl
    · simp [nativeDirectRoute, directRoute, cachedWordSourceImpl, wordGameImpl]
      rfl
    · exact nomatch h
    · let key : StmtIn × Vector U δ × ChallengeNode plainRoles protocol := (stmt, salt, ⟨node, h⟩)
      change (Prod.map id (fun s => (s.1, keyedCacheOf s.2)) <$>
        (((fun ans => (ans.1, (a, ans.2))) <$>
          ((challengeSampler codec).withCaching key).run c) >>= fun p =>
            pure (keyedOfChallenge key p.1.1, p.2))) =
        (Prod.map id (fun s => (s.1, keyedCacheOf s.2.2)) <$>
          ((((challengeSampler codec).withCaching key).run c >>= fun ans =>
            pure (ans.1, (a, ({} : SimulatorState StmtIn U δ protocol), ans.2))) >>= fun p =>
              pure (keyedOfChallenge key p.1.1, p.2)))
      simp only [map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      rfl
  rw [heq]
  exact hroute

/-- A native direct-verifier execution with the challenge sampler has the canonical FS joint
outcome and keyed-cache law. -/
theorem nativeDirectDecide_challenge_evalDistEq {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn) (proof : Proof U δ protocol)
    (s : world.State × (challengeWordSpec StmtIn U δ codec).QueryCache) :
    Prod.map id (fun s => (s.1, keyedCacheOf s.2)) <$>
        (simulateQ (cachedWordSourceImpl codec world (challengeSampler codec))
          (nativeDirectDecide V codec stmt proof)).run s =ᵈ
      (simulateQ (fsGameImpl world) (saltedDirectDecide V stmt proof)).run
        (s.1, keyedCacheOf s.2) := by
  unfold nativeDirectDecide
  rw [← QueryImpl.simulateQ_compose]
  exact evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq _ _ _
    (nativeDirectRoute_evalDistEq codec world) _ _

/-- With a lawful challenge sampler, the native direct game has the salted canonical FS soundness
outcome against the concrete D2S adversary. -/
theorem playNativeWordGame_challenge_eq_fiatShamir {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    (hsampler : SamplesUniformPreimages codec sampler)
    (world : StatefulOracle unifSpec ambient)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    playNativeWordGame codec world (challengeSampler codec) (nativeWordDirectProgram V codec adv)
      =ᵈ
      NARG.Verifier.soundnessProgram (prependSaltVerifier (U := U) V δ).fiatShamir
        (world.prod (.cached _)) (d2sProver codec sampler adv) := by
  have hnarg : (d2sProver codec sampler adv).nargProgram = (do
      let (stmt, ⟨proof, out⟩) ← d2sProgram codec sampler adv.nargProgram
      pure (stmt, ⟨saltedPath proof, out⟩)) := by
    simp only [AdaptiveProver.nargProgram, d2sProver, LawfulMonad.bind_pure_comp]
    rw [map_eq_pure_bind]
    exact bind_congr fun _ => rfl
  unfold NARG.Verifier.soundnessProgram
  rw [NARG.adaptiveRun_eq,
    ProtocolSpec.narg.experiment_prod (world.prod (.cached _)) (.fresh _) PUnit.unit rfl,
    ← StatefulOracle.experiment_map]
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, playNativeWordGame,
    StatefulOracle.prod, _root_.map_bind, bind_assoc, LawfulMonad.pure_bind,
    LawfulApplicative.map_pure, StateT.run'_eq]
  refine EvalDistEq.bind_right _ fun a => ?_
  change _ =ᵈ Prod.fst <$> (simulateQ (fsGameImpl world) _).run
    (a, (∅ : (keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)).QueryCache))
  simp only [nativeWordDirectProgram, hnarg, simulateQ_bind, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, bind_assoc, LawfulMonad.pure_bind, _root_.map_bind]
  refine EvalDistEq.trans ?_
    ((d2sProgram_saltedSource_evalDistEq codec sampler hsampler world adv.nargProgram a).bind_left
      _).symm
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun z => ?_
  dsimp only
  have hd := nativeDirectDecide_challenge_evalDistEq V codec world z.1.1 z.1.2.1 z.2
  simpa only [Functor.map_map, Function.comp_apply, Prod.map_fst, id_eq, map_eq_pure_bind,
    LawfulMonad.pure_bind, bind_assoc, saltedDirectDecide, NARG.soundnessOutcome] using
    (hd.map fun w => w.1.map (z.1.1, ·))

end SoundnessGame

/-! ## Erasing the sponge view and reading the same cached word view -/

section VerifierErasure

open D2SQuery

variable [DecidableEq (ChallengeNode plainRoles protocol)]

local notation "Word" c => challengeWordSpec StmtIn U δ c
local notation "NativeState" c => TotalState StmtIn U × OracleSpec.QueryCache (Word c)

/-- A sponge-only prefix can be discarded before a client of the word cache and the
ambient state. The client receives the same distribution of replies. -/
theorem cachedTotalRun_erase (codec : Codec protocol U)
    (sampler : QueryImpl (Word codec) ProbComp)
    (source : QueryImpl ((Word codec) + unifSpec) (StateT (Word codec).QueryCache ProbComp))
    (hword : ∀ key, source (.inl key) = sampler.withCaching key)
    (hcoin : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    {α β σ γ : Type} (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (duplexSpongeOracle StmtIn U) α)
    (client : OracleComp (Word codec) β) (cont : β → σ → ProbComp γ)
    (s : σ × NativeState codec) :
    (do
      let p ← (simulateQ (gameImpl ambientImpl (cachedTotalImpl codec source))
        (liftComp program Public)).run s
      let y ← (simulateQ sampler.withCaching client).run p.2.2.2
      cont y.1 p.2.1) =ᵈ
    (do
      let y ← (simulateQ sampler.withCaching client).run s.2.2
      cont y.1 s.1) := by
  have h := cachedTotalRun_presample codec sampler source hword hcoin program
  rw [run_liftComp_sponge, bind_map_left]
  exact evalDistEq_prefix_withCaching
    (put := fun (w : NativeState codec) c => (w.1, c))
    (fun w => (simulateQ (cachedTotalImpl codec source) program).run w)
    h.1 h.2 (fun _ _ => rfl) client (fun v => cont v s.1) s.2

/-- Reconstructing the sponge view before reading the cached word view does not change
the decision distribution. The decision runs from the original ambient state. -/
theorem nativeSpongeView_erase (codec : Codec protocol U)
    (sampler : QueryImpl (Word codec) ProbComp)
    (source : QueryImpl ((Word codec) + unifSpec) (StateT (Word codec).QueryCache ProbComp))
    (hword : ∀ key, source (.inl key) = sampler.withCaching key)
    (hcoin : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    {σ β : Type} (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (stmt : StmtIn) (proof : Proof U δ protocol)
    (cont : TranscriptAt plainRoles protocol proof.2 → σ → ProbComp β) (s : σ × NativeState codec) :
    (do
      let p ← (simulateQ (gameImpl ambientImpl (cachedTotalImpl codec source))
        (liftComp (Prod.fst <$> simulateQ forwardSpongeToFull
          (completeFromStart protocol codec stmt proof.1 proof.2)) Public)).run s
      let view ← (simulateQ sampler.withCaching (wordViewProgram codec stmt proof)).run p.2.2.2
      cont view.1 p.2.1) =ᵈ
    (do
      let view ← (simulateQ sampler.withCaching (wordViewProgram codec stmt proof)).run s.2.2
      cont view.1 s.1) :=
  cachedTotalRun_erase codec sampler source hword hcoin ambientImpl
    (Prod.fst <$> simulateQ forwardSpongeToFull
      (completeFromStart protocol codec stmt proof.1 proof.2))
    (wordViewProgram codec stmt proof) cont s

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] [DecidableEq (ChallengeNode plainRoles protocol)] in
/-- The word view and source decision form the native direct verifier. -/
theorem nativeDirectDecide_eq {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    nativeDirectDecide V codec stmt proof =
      (liftComp (wordViewProgram codec stmt proof) (Words codec) >>= fun view =>
        liftComp (V.verify stmt view.val).run (Words codec)) := by
  simp only [nativeDirectDecide, saltedDirectDecide, Interactive.Verifier.fiatShamir,
    OptionT.run_mk, liftComp_bind, simulateQ_bind, wordViewProgram, liftComp_map,
    bind_map_left]
  congr 1
  · simp only [liftComp_def, ← QueryImpl.simulateQ_compose]
    congr 1
    apply QueryImpl.ext
    intro q
    simp only [QueryImpl.apply_compose, QueryImpl.restrictRight_apply, QueryImpl.id'_apply,
      simulateQ_spec_query]
    exact simulateQ_spec_query
      (spec := unifSpec + (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol)))
      _ (.inr (.inr q))
  · funext x
    simp only [liftComp_def, ← QueryImpl.simulateQ_compose, prependSaltVerifier]
    congr 1


omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- Word-view reconstruction only uses the word cache. -/
theorem run_cachedWordSource_lift_word (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (program : OracleComp (Word codec) β)
    (s : world.State × (Word codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (liftComp program (Words codec))).run s =
      (fun z => (z.1, (s.1, z.2))) <$> (simulateQ sampler.withCaching program).run s.2 := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q next ih =>
    rw [liftComp_bind]
    change (simulateQ (cachedWordSourceImpl codec world sampler)
      (query (spec := Words codec) (.inr (.inr q)) >>=
        fun a => liftComp (next a) (Words codec))).run s = _
    have hstep : ((cachedWordSourceImpl codec world sampler) (.inr (.inr q))).run s =
        (fun z => (z.1, (s.1, z.2))) <$> (sampler.withCaching q).run s.2 := rfl
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_HasQuery_query, StateT.run_bind,
      hstep, _root_.map_bind, bind_map_left]
    exact bind_congr fun z => ih z.1 (s.1, z.2)

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- The source decision only uses the ambient state. -/
theorem run_cachedWordSource_lift_ambient (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp)
    {β : Type} (program : OracleComp ambient β)
    (s : world.State × (Word codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (liftComp program (Words codec))).run s =
      (fun z => (z.1, (z.2, s.2))) <$> (simulateQ world.impl program).run s.1 := by
  induction program using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q next ih =>
    rw [liftComp_bind]
    change (simulateQ (cachedWordSourceImpl codec world sampler)
      (query (spec := Words codec) (.inr (.inl q)) >>=
        fun a => liftComp (next a) (Words codec))).run s = _
    have hstep : ((cachedWordSourceImpl codec world sampler) (.inr (.inl q))).run s =
        (fun z => (z.1, (z.2, s.2))) <$> (world.impl q).run s.1 := rfl
    simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_HasQuery_query, StateT.run_bind,
      hstep, _root_.map_bind, bind_map_left]
    exact bind_congr fun z => ih z.1 (z.2, s.2)

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- The direct verifier reads its view from the word cache, then decides in the same ambient
world. -/
theorem run_nativeDirectDecide_wordView {StmtOut : Type}
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) (a : world.State)
    (cache : (Word codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (nativeDirectDecide V codec stmt proof)).run' (a, cache) =
    (do
      let view ← (simulateQ sampler.withCaching (wordViewProgram codec stmt proof)).run cache
      (simulateQ world.impl (V.verify stmt view.1.val).run).run' a) := by
  simp only [nativeDirectDecide_eq, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    run_cachedWordSource_lift_word, run_cachedWordSource_lift_ambient, bind_map_left,
    _root_.map_bind, Functor.map_map]


/-- The native translated computation runs in the same ambient world and word cache as the
ordinary total wrapper. -/
theorem transformTotal_cachedWordSource_evalDistEq (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp)
    (source : QueryImpl ((Word codec) + unifSpec) (StateT (Word codec).QueryCache ProbComp))
    (hword : ∀ key, source (.inl key) = sampler.withCaching key)
    (hcoin : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    {α : Type} (program : OracleComp Public α) (a : world.State)
    (cache : (Word codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (transformTotal codec program)).run (a, cache) =ᵈ
    (fun z => (z.1, z.2.1, z.2.2.2)) <$>
      (simulateQ (gameImpl world.impl (cachedTotalImpl codec source)) program).run
        (a, ({}, cache)) := by
  simp only [transformTotal, simulateQ_map, StateT.run_map]
  refine ((run_simulateQ_run_evalDistEq_of_step (cachedWordSourceImpl codec world sampler) _
    (gameImpl world.impl (cachedTotalImpl codec source))
    (fun s => s.2.1) (fun s => (s.1, s.2.2)) ?_ program (a, ({}, cache))).map
      (fun z => (z.1.1, z.2))).trans ?_
  · rintro (n | q | q) ⟨a', state, c⟩
    · rw [StateT.run_lift, LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run_map,
        simulateQ_HasQuery_query]
      simp only [cachedWordSourceImpl, gameImpl, StateT.run_lift,
        LawfulMonad.bind_pure_comp, Functor.map_map]
      exact EvalDistEq.rfl
    · rw [StateT.run_lift, LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run_map,
        simulateQ_HasQuery_query]
      simp only [cachedWordSourceImpl, gameImpl, StateT.run_mk,
        map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
      exact EvalDistEq.rfl
    · let route : QueryImpl ((Word codec) + unifSpec) (OracleComp (Words codec)) :=
          ⟨fun
            | .inl key => query (spec := Words codec) (.inr (.inr key))
            | .inr n => query (spec := Words codec) (.inl n)⟩
      change (simulateQ (cachedWordSourceImpl codec world sampler)
        (simulateQ route ((totalImpl codec q).run state))).run (a', c) =ᵈ _
      rw [← QueryImpl.simulateQ_compose]
      refine (OracleComp.evalDistEq_simulateQ_run_map _ source (a', ·) ?_
        ((totalImpl codec q).run state) c).trans ?_
      · rintro (key | n) c'
        · change (simulateQ (cachedWordSourceImpl codec world sampler)
            (query (spec := Words codec) (.inr (.inr key)))).run (a', c') =ᵈ _
          rw [simulateQ_HasQuery_query, hword]
          exact EvalDistEq.rfl
        · change (simulateQ (cachedWordSourceImpl codec world sampler)
            (query (spec := Words codec) (.inl n))).run (a', c') =ᵈ _
          rw [simulateQ_HasQuery_query, hcoin]
          simp only [cachedWordSourceImpl, StateT.run_lift,
            LawfulMonad.bind_pure_comp, Functor.map_map]
          exact EvalDistEq.rfl
      · simp only [gameImpl, cachedTotalImpl, QueryImpl.mk_apply, StateT.run_mk,
          map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
        exact EvalDistEq.rfl
  · simp only [Functor.map_map]
    exact EvalDistEq.rfl


/-- The native word game executes the total wrapper adversary, then reads the verifier view
from the same word cache, then calls the source decision in the updated ambient world. -/
theorem playNativeWordGame_nativeWordDirect_eq_run {StmtOut : Type}
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (codec : Codec protocol U)
    (world : StatefulOracle unifSpec ambient) (sampler : QueryImpl (Word codec) ProbComp)
    (source : QueryImpl ((Word codec) + unifSpec) (StateT (Word codec).QueryCache ProbComp))
    (hword : ∀ key, source (.inl key) = sampler.withCaching key)
    (hcoin : ∀ n, source (.inr n) = StateT.lift (query (spec := unifSpec) n))
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) :
    playNativeWordGame codec world sampler (nativeWordDirectProgram V codec adv) =ᵈ (do
      let a ← world.init
      let z ← (simulateQ (gameImpl world.impl (cachedTotalImpl codec source))
        adv.nargProgram).run (a, ({}, ∅))
      let stmt := z.1.1
      let proof := z.1.2.1
      let view ← (simulateQ sampler.withCaching (wordViewProgram codec stmt proof)).run z.2.2.2
      let verdict ← (simulateQ world.impl (V.verify stmt view.1.val).run).run' z.2.1
      pure (verdict.map (stmt, ·))) := by
  simp only [playNativeWordGame, nativeWordDirectProgram, simulateQ_bind, StateT.run_bind,
    StateT.run'_eq, _root_.map_bind, simulateQ_pure, StateT.run_pure,
    LawfulApplicative.map_pure]
  refine EvalDistEq.bind_right _ fun a => ?_
  refine ((transformTotal_cachedWordSource_evalDistEq codec world sampler source
    hword hcoin adv.nargProgram a ∅).bind_left _).trans ?_
  simp only [bind_map_left]
  refine EvalDistEq.bind_right _ fun z => ?_
  have h := congrArg (fun comp : ProbComp (Option StmtOut) =>
    Option.map (z.1.1, ·) <$> comp)
    (run_nativeDirectDecide_wordView codec world sampler V z.1.1 z.1.2.1 z.2.1 z.2.2.2)
  simp only [StateT.run'_eq, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind] at h ⊢
  rw [h]

end VerifierErasure

/-! ## Logs of the direct verifier -/

section VerifierLogs

local notation "Word" c => challengeWordSpec StmtIn U δ c

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] in
private theorem withQueryLog_lift_words (codec : Codec protocol U) {α : Type}
    (program : OracleComp (Word codec) α) :
    (liftComp program (Words codec)).withQueryLog =
      (fun z => (z.1, QueryLog.inr (QueryLog.inr z.2))) <$>
        liftComp program.withQueryLog (Words codec) := by
  simp only [QueryLog.inr, List.map_map, Function.comp_def, liftComp_def]
  refine withQueryLog_simulateQ_of_query _ _ (fun q => ?_) program
  simp only [simulateQ_spec_query, withQueryLog_query,
    simulateQ_bind, simulateQ_pure, _root_.map_bind, LawfulApplicative.map_pure]
  change (liftM ((Words codec).query (.inr (.inr q))) :
    OracleComp (Words codec) _).withQueryLog = _
  rw [withQueryLog_query]
  rfl

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] in
private theorem withQueryLog_lift_ambient (codec : Codec protocol U) {α : Type}
    (program : OracleComp ambient α) :
    (liftComp program (Words codec)).withQueryLog =
      (fun z => (z.1, QueryLog.inr (QueryLog.inl z.2))) <$>
        liftComp program.withQueryLog (Words codec) := by
  simp only [QueryLog.inr, QueryLog.inl, List.map_map, Function.comp_def, liftComp_def]
  refine withQueryLog_simulateQ_of_query _ _ (fun q => ?_) program
  simp only [simulateQ_spec_query, withQueryLog_query,
    simulateQ_bind, simulateQ_pure, _root_.map_bind, LawfulApplicative.map_pure]
  change (liftM ((Words codec).query (.inr (.inl q))) :
    OracleComp (Words codec) _).withQueryLog = _
  rw [withQueryLog_query]
  rfl

omit [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] in
/-- The logged direct verifier reads the cached word view once and then calls the
source decision once. Its full log is the ordered concatenation of those two logs. -/
theorem nativeDirectDecide_withQueryLog_eq {StmtOut : Type}
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (codec : Codec protocol U) (stmt : StmtIn) (proof : Proof U δ protocol) :
    (nativeDirectDecide V codec stmt proof).withQueryLog = (do
      let view ← liftComp (wordViewProgram codec stmt proof).withQueryLog (Words codec)
      let decision ← liftComp (V.verify stmt view.1.val).run.withQueryLog (Words codec)
      pure (decision.1, QueryLog.inr (QueryLog.inr view.2) ++
        QueryLog.inr (QueryLog.inl decision.2))) := by
  simp only [nativeDirectDecide_eq, withQueryLog_bind, withQueryLog_lift_words,
    withQueryLog_lift_ambient, map_eq_pure_bind, bind_assoc, LawfulMonad.pure_bind]
  rfl


variable [DecidableEq (ChallengeNode plainRoles protocol)]

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- In the native word game the word-view log and ambient decision log are obtained in order,
without rerunning the verifier. -/
theorem run_nativeDirectDecide_withQueryLog_eq {StmtOut : Type}
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) (a : world.State)
    (cache : (Word codec).QueryCache) :
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (nativeDirectDecide V codec stmt proof).withQueryLog).run (a, cache) = (do
      let v ← (simulateQ sampler.withCaching (wordViewProgram codec stmt proof).withQueryLog).run
        cache
      let d ← (simulateQ world.impl (V.verify stmt v.1.1.val).run.withQueryLog).run a
      pure ((d.1.1, QueryLog.inr (QueryLog.inr v.1.2) ++
        QueryLog.inr (QueryLog.inl d.1.2)), (d.2, v.2))) := by
  simp only [nativeDirectDecide_withQueryLog_eq, simulateQ_bind, StateT.run_bind,
    run_cachedWordSource_lift_word, run_cachedWordSource_lift_ambient, bind_map_left,
    simulateQ_pure, StateT.run_pure]

omit [SpongeSize U] [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
/-- With only ambient entries retained, the direct verifier logs its decision after reconstructing
the view from the word oracle. -/
theorem run_nativeDirectDecide_ambientLog_eq {StmtOut : Type}
    (codec : Codec protocol U) (world : StatefulOracle unifSpec ambient)
    (sampler : QueryImpl (Word codec) ProbComp)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (stmt : StmtIn) (proof : Proof U δ protocol) (a : world.State)
    (cache : (Word codec).QueryCache) :
    (fun z => ((z.1.1, z.1.2.publicQueries.fst), z.2)) <$>
    (simulateQ (cachedWordSourceImpl codec world sampler)
      (nativeDirectDecide V codec stmt proof).withQueryLog).run (a, cache) = (do
      let v ← (simulateQ sampler.withCaching (wordViewProgram codec stmt proof)).run cache
      let d ← (simulateQ world.impl (V.verify stmt v.1.val).run.withQueryLog).run a
      pure (d.1, (d.2, v.2))) := by
  rw [run_nativeDirectDecide_withQueryLog_eq]
  simp only [_root_.map_bind, LawfulApplicative.map_pure, QueryLog.publicQueries,
    QueryLog.snd_append, QueryLog.snd_inr, QueryLog.fst_append, QueryLog.fst_inr, QueryLog.fst_inl,
    List.nil_append]
  have h : (fun z => (z.1.1, z.2)) <$> (simulateQ sampler.withCaching
      (wordViewProgram codec stmt proof).withQueryLog).run cache =
      (simulateQ sampler.withCaching (wordViewProgram codec stmt proof)).run cache := by
    have herase : Prod.fst <$> (wordViewProgram codec stmt proof).withQueryLog = _ :=
      loggingOracle.fst_map_run_simulateQ _
    rw [← StateT.run_map, ← simulateQ_map, herase]
  rw [← h, bind_map_left]

end VerifierLogs

end Interactive.DuplexSponge
