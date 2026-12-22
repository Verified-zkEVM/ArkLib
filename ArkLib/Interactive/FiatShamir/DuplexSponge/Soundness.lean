/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeVerifierCoupling
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.VerifierQueryBound

/-!
# Soundness of duplex-sponge Fiat–Shamir

The DSFS verifier `Verifier.duplexSpongeFiatShamir V codec δ` of a static codec is sound in the
ideal duplex-sponge world whenever the salted verifier `prependSaltVerifier V δ` is
state-restoration sound. The hybrids compose as follows, for the soundness core of an adversary
with at most `Q` sponge queries, followed by the DSFS verifier with at most
`L = sc.verifierQueryCount δ` sponge queries:

1. the ideal sponge is bounded by the collision-free sampled history game, plus the capacity
   collision term `(Q + L)² / |U|^C` (`prEvent_idealProgram_le_historyGame`);
2. completed word histories reproduce the verification view on collision-free paths, so the
   native D2S wrapper and direct word verifier dominate the same event
   (`prEvent_historySoundness_le_nativeWordDirect`);
3. sampling uniform challenges with uniform decoder preimages costs
   `Q * bias.max + bias.total` (`prEvent_nativeWordDirect_word_le_challenge`);
4. the last game is the salted Fiat–Shamir game against `d2sProver` with at most `Q` keyed queries
   (`playNativeWordGame_challenge_eq_fiatShamir`, `d2sProver_isQueryBound`).

## Main results

* `prEvent_soundnessProgram_duplexSpongeFiatShamir_le`: the event bound for one adversary.
* `Verifier.duplexSpongeFiatShamir_soundness`: DSFS soundness from state-restoration soundness of
  the salted verifier.

## Differences from [CO25, Theorem 6.1]

* **Static codec.** `StaticCodec` fixes, at each position of a static schedule, the encoded size
  and the encoder or decoder function, independently of the earlier messages. The output
  statement type and the output language are independent of the transcript.
* **Finite statements.** `StmtIn` is finite and inhabited (`VCVCompatible`), because the ideal
  world samples the whole hash function eagerly.
* **Alignment.** Every challenge starts at a full squeeze cursor (`StaticCodec.ChallengesAligned`).
  This is an extra hypothesis of the formalization. On schedules with inhabited message types it
  follows from `NondegenerateRounds` (`StaticCodec.challengesAligned_of_nondegenerateRounds`):
  alternation, as in the paper's round model, together with positive encoded prover-message
  lengths, a condition that [CO25] does not state.
* **One salt.** The state-restoration games of [CO25, Definitions 3.12–3.14] are already salted:
  the prover chooses a salt string at every round, and Theorem 6.1 evaluates the state-restoration
  error at salt size `δ log |U|`. Here the premise is state-restoration soundness of
  `prependSaltVerifier V δ` at the one salt length `δ`, whose salt is one prover message before
  the first move and so enters the key of every challenge. A premise on `V` without a salt would not
  suffice. Let the statement type be a singleton and let the verifier of a one-challenge protocol
  accept iff a uniform bit is `0`. Then the state-restoration error of `V` is `1/2` at every
  budget, while a DSFS prover that tries `Q` salts succeeds with probability about `1 - 2^(-Q)`.
* **Budget.** As in the source, one budget `Q` counts hash, forward and inverse queries together
  (`publicQueryCounts`, the source's `t = t_h + t_p + t_p⁻¹`), and
  `publicQueryCountsWith ambientCounts` allows callers to count selected queries to the ambient
  oracle `ambient` alongside sponge queries and keyed Fiat–Shamir queries
  (`fsKeyedCountsWith ambientCounts`). Private coins (and uncounted ambient queries) are not
  budgeted. The decoder-bias term `Q * bias.max + bias.total` is the source's.
* **Collision term.** The bound is a one-sided bound on an event, not the statistical-distance main
  lemma of the source, and it has one collision term `(Q + L)² / |U|^C` with
  `L = sc.verifierQueryCount δ = 1 + ⌈δ / R⌉ + L'`, where `L'` is the sum of the message and
  challenge blocks `⌈size / R⌉`. The main lemma of the source has the collision term
  `(7t² + 28(L' + 1)t + 14(L' + 1)² - 3t - 13(L' + 1)) / (2|U|^C)`, and Theorem 6.1 states the
  simpler `25t² / |U|^C`. Without salt blocks (`L = L' + 1`) and with `t = Q ≥ 1`, the term here
  is at most the main-lemma term, and whenever `L ≤ 4Q` (for instance at `t = L = 2`, where
  `(2 + 2)² = 16 ≤ 25 · 2² = 100`) it is at most `25Q² / |U|^C`, whereas `(Q + L)² > 25Q²` when
  `L > 4Q`. The count `L` includes the `⌈δ / R⌉` salt-absorption calls of the verifier, which the
  source's count of verifier queries does not list. This comparison uses the March 27, 2026 revision
  of [CO25] (ePrint 2025/536).
* **Concrete recovery.** `Codec.parse` supplies the prover-message decoder and its
  round-trip law. The reduction runs BackTrack and cursor replay to recover each key. It remains
  noncomputable in Lean because of classical key equality and finite decoder-fiber enumeration;
  no running-time bound is claimed.
* **Instances.** The caller supplies `SampleableType` for the challenge types of the protocol and
  of the salted protocol and `DecidableEq` for the challenge nodes of the salted protocol, which
  appear in the statement. The proof chooses `DecidableEq` for the challenge nodes of the protocol
  classically.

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

variable {schedule : StaticProtocol} {δ : Nat}
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
  [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
  [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]

/-- For an adversary with at most `Q` public sponge queries, the probability of any event of the
DSFS soundness outcome in the ideal world is at most its probability in the salted Fiat–Shamir
game against the concrete D2S prover, plus the collision term `(Q + L)² / |U|^C` and decoder
bias `Q * bias.max + bias.total`, where `L = sc.verifierQueryCount δ`. -/
theorem prEvent_soundnessProgram_duplexSpongeFiatShamir_le
    (sc : StaticCodec U schedule)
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
                  (d2sProver (StaticCodec.toCodec schedule sc) adv)}[event z] +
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
  have hFS := (playNativeWordGame_challenge_eq_fiatShamir V codec world adv).prEvent_eq event
  refine hhistory.trans ((add_le_add (hword.trans hbias) le_rfl).trans (le_of_eq ?_))
  rw [hFS]
  ring

end EventBound

/-- **Soundness of duplex-sponge Fiat–Shamir.**

Let `sc` be a static codec whose challenges are rate-aligned (`sc.ChallengesAligned`), with
decoder bias at most `bias.bound i` at each challenge position `i`. If the salted verifier
`prependSaltVerifier V δ` is state-restoration sound with error `ε` against provers making at
most `Q` queries counted by `fsKeyedCountsWith ambientCounts` (keyed challenge queries together with
selected ambient queries), then the DSFS verifier `Verifier.duplexSpongeFiatShamir V codec δ` is
sound in the ideal duplex-sponge world `idealWorldWith world` against adversaries making at most
`Q` queries counted by `publicQueryCountsWith ambientCounts` (hash, permutation, and selected
ambient queries), with error
`ε + (Q + L)² / |U|^C + Q * bias.max + bias.total`, where `L = sc.verifierQueryCount δ` bounds
the sponge queries of the verifier: one hash query, `⌈δ / R⌉` calls for the salt and
`⌈size / R⌉` calls for each message and challenge.

The differences from the source theorem are listed in the module docstring. -/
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
  have hFS := ((prependSaltVerifier (U := U) V δ).fiatShamir_soundness_iff_sr
    (fsKeyedCountsWith ambientCounts) Q world inputLanguage outputLanguage ε).2 hSR
  unfold NARG.Verifier.soundness AdversaryModel.soundness
  intro Out adv
  have hEvent := prEvent_soundnessProgram_duplexSpongeFiatShamir_le sc haligned bias V world
    adv.val Q (adv.property.of_imp fun _ => publicQueryCounts_of_withAmbient)
    (NARG.soundnessFailure inputLanguage outputLanguage)
  have hCanon : Pr{let z ← NARG.Verifier.soundnessProgram
                      (prependSaltVerifier (U := U) V δ).fiatShamir (world.prod (.cached _))
                      (d2sProver (StaticCodec.toCodec schedule sc) adv.val)}[
      NARG.soundnessFailure inputLanguage outputLanguage z] ≤ ε := by
    rw [← NARG.Verifier.soundnessProgram_failureMass]
    exact hFS _ ⟨d2sProver _ adv.val,
      d2sProver_isQueryBound_withAmbient ambientCounts _ adv.val adv.property⟩
  have hDSFS := hEvent.trans
    (add_le_add_left (add_le_add_left (add_le_add_left hCanon _) _) _)
  rw [← NARG.Verifier.soundnessProgram_failureMass] at hDSFS
  exact hDSFS

end Interactive.DuplexSponge
