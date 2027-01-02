/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Alexander Hicks
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeVerifierCoupling
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.VerifierQueryBound

/-!
# Soundness of duplex-sponge Fiat–Shamir

For a static codec, state-restoration soundness of `prependSaltVerifier V δ` implies soundness
of `Verifier.duplexSpongeFiatShamir V codec δ` in the ideal duplex-sponge world.

The event comparison uses at most `Q` adversary sponge queries and
`L = sc.verifierQueryCount δ` verifier sponge queries. It has four steps.

1. `prEvent_idealProgram_le_historyGame` bounds the ideal event probability by the history
   game probability plus the capacity collision term `(Q + L)² / |U|^C`.
2. On collision-free paths, completed word histories reproduce the verification view.
   `prEvent_historySoundness_le_nativeWordDirect` bounds the event probability by that of the
   native wrapper with the direct word verifier.
3. `prEvent_nativeWordDirect_word_le_challenge` switches to uniform challenges and uniform
   decoder preimages at cost `Q * bias.max + bias.total`.
4. `playNativeWordGame_challenge_eq_fiatShamir` identifies the final game with salted
   Fiat–Shamir against `d2sProver`. The prover makes at most `Q` keyed queries
   (`d2sProver_isQueryBound`).

## Main results

* `prEvent_soundnessProgram_duplexSpongeFiatShamir_le`: the event bound for one adversary.
* `Verifier.duplexSpongeFiatShamir_soundness`: DSFS soundness from state-restoration soundness of
  the salted verifier.
* `Verifier.duplexSpongeFiatShamir_soundness_of_rbrSoundness`,
  `Verifier.duplexSpongeFiatShamir_soundness_of_rbrSoundness_uniform`: DSFS soundness from
  round-by-round soundness of the verifier without the salt, through
  `srSoundness_prependSaltVerifier`.

## Differences from [CO25, Theorem 6.1]

* **Static codec.** `StaticCodec` fixes, at each position of a static schedule, the encoded size
  and the encoder or decoder function, independently of the earlier messages. The output
  statement type and the output language are independent of the transcript.
* **Finite statements.** `StmtIn` is finite and inhabited (`VCVCompatible`), because the ideal
  world samples the whole hash function eagerly.
* **Alignment.** `StaticCodec.ChallengesAligned` requires a prover message of positive encoded
  length between successive challenges. Each challenge therefore starts with an exhausted
  squeeze cursor. On schedules with inhabited messages,
  `StaticCodec.challengesAligned_of_nondegenerateRounds` derives alignment from alternation
  and positive encoded prover-message lengths. The paper assumes alternation. The length
  and alignment hypotheses belong to this formalization.
* **One salt.** In [CO25, Definitions 3.12–3.14] the prover chooses a salt in every round.
  Here `prependSaltVerifier V δ` takes one salt before the first move. Every challenge key
  includes that salt. Changing it lets a prover query distinct keys for the same statement
  and protocol path. The state-restoration premise therefore covers the salted verifier.
* **Budget.** `publicQueryCountsWith ambientCounts` charges the adversary for hash queries,
  permutation queries in either direction and selected ambient queries. The reduction
  charges keyed Fiat–Shamir queries and the same ambient queries to that budget
  (`fsKeyedCountsWith ambientCounts`). Private coins are free. The decoder-bias term is
  `Q * bias.max + bias.total`.
* **Collision term.** The one-sided event comparison pays `(Q + L)² / |U|^C` once.
  The verifier budget `L` includes one hash, `⌈δ / R⌉` salt blocks and `⌈size / R⌉` blocks
  per message and challenge. The salt blocks are absent from the paper's verifier count.
  The collision term here is at most the printed `25Q² / |U|^C` exactly when `L ≤ 4Q`.
  The [CO25 notes](https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/kb/papers/CO25.md)
  compare the two estimates.
* **Concrete recovery.** `Codec.parse` supplies the prover-message decoder and its
  round-trip law. The reduction runs BackTrack and cursor replay to recover each key. The translated
  prover uses classical equality on challenge values and a noncomputable sampler for finite
  decoder fibers. The theorem gives no running-time bound.
* **Instances.** The caller supplies `SampleableType` for the challenge types of the protocol and
  of the salted protocol and `DecidableEq` for the challenge nodes of the salted protocol, which
  appear in the statement. The proof chooses `DecidableEq` for the challenge nodes of the protocol
  classically. `Verifier.duplexSpongeFiatShamir_soundness_of_rbrSoundness` and its uniform form
  construct the salted samplers and node equality locally.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]
  [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]

section EventBound

variable {schedule : StaticProtocol} {δ : Nat}
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]

/-- Suppose the adversary makes at most `Q` public sponge queries. Compare any DSFS outcome
event in the ideal world with the same event against the D2S prover in salted Fiat–Shamir.
Its probability increases by at most `(Q + L)² / |U|^C + Q * bias.max + bias.total` when
passing from salted Fiat–Shamir to DSFS, where `L = sc.verifierQueryCount δ`. -/
theorem prEvent_soundnessProgram_duplexSpongeFiatShamir_le
    (sc : StaticCodec U schedule)
    (sampler : ChallengeSampler schedule.toProtocol (StaticCodec.toCodec schedule sc))
    (hsampler : SamplesUniformPreimages (StaticCodec.toCodec schedule sc) sampler)
    (haligned : sc.ChallengesAligned)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc))
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← NARG.Verifier.soundnessProgram
                (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
                (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle adv}[
        event z] ≤
      Pr{let z ← NARG.Verifier.soundnessProgram (prependSaltVerifier (U := U) V δ).fiatShamir
                  (world.prod (.cached _))
                  (d2sProver (StaticCodec.toCodec schedule sc) sampler adv)}[event z] +
        ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
        Q * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) := by
  let _ : ∀ node : ChallengeNode plainRoles schedule.toProtocol,
      SampleableType (Move plainRoles (node.val.position schedule.toProtocol)) :=
    fun node => (inferInstance : SampleableType (challengeSpec plainRoles schedule.toProtocol node))
  let codec := StaticCodec.toCodec schedule sc
  let core := dsfsSoundnessCore V codec adv
  have hi := (soundnessProgram_duplexSpongeFiatShamir_eq_lazy V codec world adv).trans
    (experiment_idealWorldWith_evalDistEq_lazy world core).symm
  rw [hi.prEvent_eq event]
  have hhistory := prEvent_idealProgram_le_historyGame (δ := δ) schedule sc world core
    (Q + sc.verifierQueryCount δ)
    (isQueryBoundP_liftPublic_dsfsSoundnessCore schedule sc V adv hQ) event
  have hword := prEvent_historySoundness_le_nativeWordDirect schedule sc haligned world V adv event
  have hbias := prEvent_nativeWordDirect_word_le_challenge bias world V adv Q hQ event
  have hFS := (playNativeWordGame_challenge_eq_fiatShamir V codec sampler hsampler world
    adv).prEvent_eq event
  refine hhistory.trans ((add_le_add (hword.trans hbias) le_rfl).trans (le_of_eq ?_))
  rw [hFS]
  ring

end EventBound

/-- **Soundness of duplex-sponge Fiat–Shamir.**

Assume `sc.ChallengesAligned` and decoder bias at most `bias.bound i` at each challenge
position `i`. Suppose `prependSaltVerifier V δ` has state-restoration soundness error `ε`
for provers making at most `Q` queries counted by `fsKeyedCountsWith ambientCounts`.

In `idealWorldWith world`, the DSFS verifier then has soundness error at most
`ε + (Q + L)² / |U|^C + Q * bias.max + bias.total`. Here `L = sc.verifierQueryCount δ`
bounds the verifier's sponge queries. The adversary may make at most `Q` queries counted by
`publicQueryCountsWith ambientCounts`. Both budgets include the same selected ambient queries. -/
theorem Verifier.duplexSpongeFiatShamir_soundness
    (schedule : StaticProtocol)
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc)) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srSoundness world
      (fsKeyedCountsWith ambientCounts) inputLanguage outputLanguage Q ε) :
    (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ).soundness
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputLanguage outputLanguage Q
      (ε + ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U
         + Q * bias.max + bias.total) := by
  classical
  let codec := StaticCodec.toCodec schedule sc
  let sampler : ChallengeSampler schedule.toProtocol codec :=
    ⟨fun node challenge => by
      let := UniformPreimage.preimage_nonempty _ (codec.decode_surjective node) challenge
      let : SampleableType {encoded // codec.decode node encoded = challenge} :=
        SampleableType.ofFintype _
      exact uniformSample _⟩
  have hsampler : SamplesUniformPreimages codec sampler := fun _ _ => EvalDistEq.rfl
  have hFS := ((prependSaltVerifier (U := U) V δ).fiatShamir_soundness_iff_sr
    (fsKeyedCountsWith ambientCounts) Q world inputLanguage outputLanguage ε).2 hSR
  unfold NARG.Verifier.soundness AdversaryModel.soundness
  intro Out adv
  have hEvent := prEvent_soundnessProgram_duplexSpongeFiatShamir_le sc sampler hsampler haligned
    bias V world adv.val Q (adv.property.of_imp fun _ => publicQueryCounts_of_withAmbient)
    (NARG.soundnessFailure inputLanguage outputLanguage)
  have hCanon : Pr{let z ← NARG.Verifier.soundnessProgram
                      (prependSaltVerifier (U := U) V δ).fiatShamir (world.prod (.cached _))
                      (d2sProver (StaticCodec.toCodec schedule sc) sampler adv.val)}[
      NARG.soundnessFailure inputLanguage outputLanguage z] ≤ ε := by
    rw [← NARG.Verifier.soundnessProgram_failureMass]
    exact hFS _ ⟨d2sProver _ sampler adv.val,
      d2sProver_isQueryBound_withAmbient ambientCounts _ sampler adv.val adv.property⟩
  have hDSFS := hEvent.trans
    (add_le_add_left (add_le_add_left (add_le_add_left hCanon _) _) _)
  rw [← NARG.Verifier.soundnessProgram_failureMass] at hDSFS
  exact hDSFS

/-- **DSFS soundness from round-by-round soundness.** If `V` is round-by-round sound with node
errors `ε` in `world`, the first term of `Verifier.duplexSpongeFiatShamir_soundness` is the
state-restoration error `Q * (⨆ c, ε c) + ⨆ path, ∑ c ∈ challengeNodesOn plainRoles _ path, ε c`
of `V` on the protocol without the salt. The samplers of the salted protocol are those of
`sampleableSaltedProtocol`. -/
theorem Verifier.duplexSpongeFiatShamir_soundness_of_rbrSoundness
    (schedule : StaticProtocol)
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc)) (δ : Nat)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut) (Q : ℕ)
    {ε : ChallengeNode plainRoles schedule.toProtocol → ℝ≥0∞}
    (h : V.rbrSoundness world inputLanguage outputLanguage ε) :
    (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ).soundness
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputLanguage outputLanguage Q
      ((Q * (⨆ c, ε c) +
          ⨆ path, ∑ c ∈ challengeNodesOn plainRoles schedule.toProtocol path, ε c) +
        ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U
         + Q * bias.max + bias.total) := by
  classical
  let : ∀ c, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) c) :=
    sampleableSaltedProtocol
  exact Verifier.duplexSpongeFiatShamir_soundness schedule sc haligned bias δ V world ambientCounts
    inputLanguage outputLanguage Q _ (srSoundness_prependSaltVerifier h fun _ => trivial)

/-- `Verifier.duplexSpongeFiatShamir_soundness_of_rbrSoundness` with node errors at most `e` and
at most `k` challenges on each path: the first term is `(Q + k) * e`. -/
theorem Verifier.duplexSpongeFiatShamir_soundness_of_rbrSoundness_uniform
    (schedule : StaticProtocol)
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc)) (δ : Nat)
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut) (Q k : ℕ) (e : ℝ≥0∞)
    {ε : ChallengeNode plainRoles schedule.toProtocol → ℝ≥0∞}
    (h : V.rbrSoundness world inputLanguage outputLanguage ε) (hε : ∀ c, ε c ≤ e)
    (hcount : ∀ path, (challengeNodesOn plainRoles schedule.toProtocol path).card ≤ k) :
    (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ).soundness
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputLanguage outputLanguage Q
      ((Q + k : ℕ) * e +
        ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U
         + Q * bias.max + bias.total) := by
  classical
  let : ∀ c, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) c) :=
    sampleableSaltedProtocol
  exact Verifier.duplexSpongeFiatShamir_soundness schedule sc haligned bias δ V world ambientCounts
    inputLanguage outputLanguage Q _
    (srSoundness_prependSaltVerifier_uniform h (fun _ => trivial) hε hcount)

end Interactive.DuplexSponge
