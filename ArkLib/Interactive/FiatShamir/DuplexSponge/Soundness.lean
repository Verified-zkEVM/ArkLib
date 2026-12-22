/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.LazyRunPackTheorem

/-!
# Soundness of duplex-sponge Fiat–Shamir

State-restoration soundness of `prependSaltVerifier V δ` implies soundness of
`Verifier.duplexSpongeFiatShamir V codec δ` in the ideal duplex-sponge world. The codec may
describe any protocol tree. It needs no challenge alignment and no positive challenge lengths.

The event comparison uses at most `Q` adversary sponge queries and
`L = verifierQueryBound U δ H` verifier sponge queries, where
`Codec.HasHonestBudget protocol codec H` holds. `Codec.HasMaxPosRunLen protocol codec k` bounds
the consecutive positive-length challenges on every path. The comparison has three steps.

1. `LazyRun.prEvent_soundnessProgram_duplexSpongeFiatShamir_le_lazyWordDirect` packs each
   challenge run into one node. It bounds the ideal event probability by the probability for
   `LazyRun.wordDirectProgram` on the original verifier and codec plus the capacity collision
   term `(Q + L)² / |U|^C`.
2. `prEvent_nativeWordGameThen_word_le_challenge` and `LazyRun.isChargeBound_wordDirectProgram`
   switch to uniform challenges and uniform decoder preimages at cost
   `(min R k * Q) * bias.max + bias.total`.
3. `LazyRun.playLazyWordGame_challenge_eq_fiatShamir` identifies the final game with salted
   Fiat–Shamir against `LazyRun.lazyD2SProver codec adv`. The prover makes at most
   `max 1 (min R k) * Q` keyed queries (`LazyRun.lazyD2SProver_isQueryBound_withAmbient`).

If `k ≤ 1`, for example when `codec.ChallengesAligned` holds, the keyed budget is `Q` and the
decoder-bias term is `Q * bias.max + bias.total`.

## Main results

* `prEvent_soundnessProgram_duplexSpongeFiatShamir_le`: the event bound for one adversary.
* `Verifier.duplexSpongeFiatShamir_soundness`: DSFS soundness for arbitrary protocol schedules and
  codecs from state-restoration soundness of the salted verifier.
* `Verifier.duplexSpongeFiatShamir_soundness_of_maxPosRunLen_le_one`: specialization for `k ≤ 1`
  with budget `Q` and bias `Q * bias.max + bias.total`.
* `Verifier.duplexSpongeFiatShamir_soundness_of_challengesAligned`: specialization for
  `codec.ChallengesAligned` with budget `Q` and bias `Q * bias.max + bias.total`.

## Differences from [CO25, Theorem 6.1]

* **Arbitrary protocol trees and schedules.** `Codec protocol U` allows message-dependent protocol
  branching, arbitrary prover/verifier schedules (including consecutive verifier messages,
  zero-length prover messages, and zero-length challenges), and encoded sizes/encoders/decoders
  depending on earlier prover messages. The output statement type and output language remain
  independent of the transcript.
* **Finite statements.** `StmtIn` is finite and inhabited (`VCVCompatible`), because the ideal
  world samples the whole hash function eagerly.
* **Run lengths.** `Codec.HasMaxPosRunLen protocol codec k` bounds the consecutive
  positive-length challenges on every path. Inhabited zero-length prover messages and
  zero-length challenges do not end a run. One forward permutation query fills one rate block,
  so it triggers at most `min R k` keyed queries of the original challenges. The
  state-restoration premise therefore uses budget `max 1 (min R k) * Q`. If `k ≤ 1`, for
  example under `codec.ChallengesAligned`, this budget is `Q`. The paper assumes alternating
  rounds and needs no multiplier.
* **One salt.** In [CO25, Definitions 3.12–3.14] the prover chooses a salt in every round.
  Here `prependSaltVerifier V δ` takes one salt before the first move. Every challenge key
  includes that salt. Changing it lets a prover query distinct keys for the same statement
  and protocol path. The state-restoration premise therefore covers the salted verifier.
* **Budget.** `publicQueryCountsWith ambientCounts` charges the adversary for hash queries,
  permutation queries in either direction and selected ambient queries. The reduction
  charges keyed Fiat–Shamir queries and the same ambient queries to that budget
  (`fsKeyedCountsWith ambientCounts`). Private coins are free. The decoder-bias term is
  `(min R k * Q) * bias.max + bias.total`.
* **Collision term.** The one-sided event comparison pays `(Q + L)² / |U|^C` once.
  The verifier budget `L = verifierQueryBound U δ H` includes one hash and `⌈δ / R⌉` salt
  blocks. `Codec.HasHonestBudget protocol codec H` bounds the `⌈size / R⌉` blocks per message
  and challenge on every path. The salt blocks are absent from the paper's verifier count.
  The collision term here is at most the printed `25Q² / |U|^C` exactly when `L ≤ 4Q`.
  The [CO25 notes](https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/kb/papers/CO25.md)
  compare the two estimates.
* **Concrete recovery.** `Codec.parse` supplies the prover-message decoder and its
  round-trip law. The reduction runs BackTrack on an internal codec that packs each challenge
  run into one node, and it queries the original challenges lazily. The translated prover uses
  classical equality on challenge values and a noncomputable sampler for finite decoder fibers.
  The theorem gives no running-time bound.
* **Instances.** The caller supplies `SampleableType` for the challenge types of the protocol and
  of the salted protocol and `DecidableEq` for the challenge nodes of the salted protocol, which
  appear in the statement. The proof chooses `DecidableEq` for the challenge nodes and moves of the
  protocol classically.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal

variable {ι StmtIn StmtOut U : Type} {ambient : OracleSpec ι} [SpongeUnit U] [SpongeSize U]
  [VCVCompatible StmtIn] [VCVCompatible U] [SampleableType U]

section EventBound

variable {protocol : ProtocolSpec} {δ H k : Nat}
  [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ node : ChallengeNode plainRoles protocol,
    DecidableEq (Move plainRoles (node.val.position protocol))]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]

/-- Suppose the adversary makes at most `Q` public sponge queries and the codec satisfies
`Codec.HasMaxPosRunLen protocol codec k`. Compare any DSFS outcome event in the ideal world with
the same event against `LazyRun.lazyD2SProver codec adv` in salted Fiat–Shamir. Its probability
increases by at most `(Q + L)² / |U|^C + (min R k * Q) * bias.max + bias.total` when passing
from salted Fiat–Shamir to DSFS, where `L = verifierQueryBound U δ H`. -/
theorem prEvent_soundnessProgram_duplexSpongeFiatShamir_le
    (codec : Codec protocol U)
    (hK : Codec.HasMaxPosRunLen protocol codec k)
    (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← NARG.Verifier.soundnessProgram
                (Verifier.duplexSpongeFiatShamir V codec δ)
                (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle adv}[
        event z] ≤
      Pr{let z ← NARG.Verifier.soundnessProgram (prependSaltVerifier (U := U) V δ).fiatShamir
                  (world.prod (.cached _))
                  (LazyRun.lazyD2SProver codec adv)}[event z] +
        ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
        ((min (SpongeSize.R U) k * Q : ℕ) : ℝ≥0∞) * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) := by
  let _ : ∀ node : ChallengeNode plainRoles protocol,
      SampleableType (Move plainRoles (node.val.position protocol)) :=
    fun node => (inferInstance : SampleableType (challengeSpec plainRoles protocol node))
  let _ : ∀ n, SampleableType (Vector U n) := fun _ => inferInstance
  have hlazy := LazyRun.prEvent_soundnessProgram_duplexSpongeFiatShamir_le_lazyWordDirect
    codec hBudget V world adv Q hQ event
  have hbias := prEvent_nativeWordGameThen_word_le_challenge bias world
    (LazyRun.wordDirectProgram V codec adv) (fun out _ _ => pure out)
    (LazyRun.isChargeBound_wordDirectProgram codec hK bias V adv hQ) event
  simp only [nativeWordGameThen, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] at hbias
  have hFS := (LazyRun.playLazyWordGame_challenge_eq_fiatShamir V codec world adv).prEvent_eq event
  have hbias' :
      Pr{let z ← playNativeWordGame codec world (wordSampler codec)
          (LazyRun.wordDirectProgram V codec adv)}[event z] ≤
        Pr{let z ← playNativeWordGame codec world (challengeSampler codec)
            (LazyRun.wordDirectProgram V codec adv)}[event z] +
          (((min (SpongeSize.R U) k * Q : ℕ) : ℝ≥0∞) * (bias.max : ℝ≥0∞) +
            (bias.total : ℝ≥0∞)) := by
    simpa only [playNativeWordGame, StateT.run'_eq, map_eq_pure_bind, bind_assoc,
      LawfulMonad.pure_bind, Nat.cast_mul] using hbias
  refine hlazy.trans ((add_le_add hbias' le_rfl).trans (le_of_eq ?_))
  rw [hFS]
  ring

end EventBound

/-- **Soundness of duplex-sponge Fiat–Shamir for arbitrary protocol schedules.**

Assume `Codec.HasMaxPosRunLen protocol codec k` and decoder bias at most `bias.bound node` at
each challenge node. The codec may describe any protocol tree. Suppose `prependSaltVerifier V δ`
has state-restoration soundness error `ε` for provers making at most `max 1 (min R k) * Q`
queries counted by `fsKeyedCountsWith ambientCounts`.

In `idealWorldWith world`, the DSFS verifier then has soundness error at most
`ε + (Q + L)² / |U|^C + (min R k * Q) * bias.max + bias.total`. Here
`L = verifierQueryBound U δ H` bounds the verifier's sponge queries. The adversary may make at
most `Q` queries counted by `publicQueryCountsWith ambientCounts`. Both budgets include the same
selected ambient queries. -/
theorem Verifier.duplexSpongeFiatShamir_soundness
    (protocol : ProtocolSpec)
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (codec : Codec protocol U)
    {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srSoundness world
      (fsKeyedCountsWith ambientCounts) inputLanguage outputLanguage
      (max 1 (min (SpongeSize.R U) k) * Q) ε) :
    (Verifier.duplexSpongeFiatShamir V codec δ).soundness
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputLanguage outputLanguage Q
      (ε + ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
          ((min (SpongeSize.R U) k * Q : ℕ) : ℝ≥0∞) * bias.max + bias.total) := by
  classical
  let _ : ∀ n, SampleableType (Vector U n) := fun _ => inferInstance
  have hFS := ((prependSaltVerifier (U := U) V δ).fiatShamir_soundness_iff_sr
    (fsKeyedCountsWith ambientCounts) (max 1 (min (SpongeSize.R U) k) * Q)
    world inputLanguage outputLanguage ε).2 hSR
  unfold NARG.Verifier.soundness AdversaryModel.soundness
  intro Out adv
  have hEvent := prEvent_soundnessProgram_duplexSpongeFiatShamir_le codec hK hBudget bias V
    world adv.val Q (adv.property.of_imp fun _ => publicQueryCounts_of_withAmbient)
    (NARG.soundnessFailure inputLanguage outputLanguage)
  have hCanon : Pr{let z ← NARG.Verifier.soundnessProgram
                      (prependSaltVerifier (U := U) V δ).fiatShamir (world.prod (.cached _))
                      (LazyRun.lazyD2SProver codec adv.val)}[
      NARG.soundnessFailure inputLanguage outputLanguage z] ≤ ε := by
    rw [← NARG.Verifier.soundnessProgram_failureMass]
    exact hFS _ ⟨LazyRun.lazyD2SProver codec adv.val,
      LazyRun.lazyD2SProver_isQueryBound_withAmbient ambientCounts codec hK adv.val adv.property⟩
  have hDSFS := hEvent.trans
    (add_le_add_left (add_le_add_left (add_le_add_left hCanon _) _) _)
  rw [← NARG.Verifier.soundnessProgram_failureMass] at hDSFS
  exact hDSFS

/-- Specialization of `Verifier.duplexSpongeFiatShamir_soundness` when every positive-length
challenge run has length `k ≤ 1`: the query budget reduces to `Q` and the decoder-bias term
reduces to `Q * bias.max + bias.total`. -/
theorem Verifier.duplexSpongeFiatShamir_soundness_of_maxPosRunLen_le_one
    (protocol : ProtocolSpec)
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (codec : Codec protocol U)
    {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k) (hk : k ≤ 1)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srSoundness world
      (fsKeyedCountsWith ambientCounts) inputLanguage outputLanguage Q ε) :
    (Verifier.duplexSpongeFiatShamir V codec δ).soundness
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputLanguage outputLanguage Q
      (ε + ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) := by
  have hK1 : Codec.HasMaxPosRunLen protocol codec 1 := Codec.hasMaxPosRunLen_mono hK hk
  have hmul1 : max 1 (min (SpongeSize.R U) 1) * Q = Q := by
    have hmin : min (SpongeSize.R U) 1 ≤ 1 := Nat.min_le_right _ _
    rw [Nat.max_eq_left hmin, Nat.one_mul]
  have hbias : ((min (SpongeSize.R U) 1 * Q : ℕ) : ℝ≥0∞) * (bias.max : ℝ≥0∞) ≤
      (Q : ℝ≥0∞) * (bias.max : ℝ≥0∞) := by
    have hle : min (SpongeSize.R U) 1 * Q ≤ Q := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right Q (Nat.min_le_right (SpongeSize.R U) 1)
    gcongr
  have hmain := Verifier.duplexSpongeFiatShamir_soundness protocol codec hK1 hBudget bias δ V world
    ambientCounts inputLanguage outputLanguage Q ε (by rwa [hmul1])
  intro Out adv
  exact (hmain Out adv).trans (by gcongr)

/-- Specialization of `Verifier.duplexSpongeFiatShamir_soundness` for rate-aligned codecs,
recovering budget `Q` and decoder bias `Q * bias.max + bias.total`. -/
theorem Verifier.duplexSpongeFiatShamir_soundness_of_challengesAligned
    (protocol : ProtocolSpec)
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srSoundness world
      (fsKeyedCountsWith ambientCounts) inputLanguage outputLanguage Q ε) :
    (Verifier.duplexSpongeFiatShamir V codec δ).soundness
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputLanguage outputLanguage Q
      (ε + ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) :=
  Verifier.duplexSpongeFiatShamir_soundness_of_maxPosRunLen_le_one protocol codec
    (Codec.hasMaxPosRunLen_one_of_challengesAligned codec haligned) le_rfl hBudget bias δ V world
    ambientCounts inputLanguage outputLanguage Q ε hSR

end Interactive.DuplexSponge
