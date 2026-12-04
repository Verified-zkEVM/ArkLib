/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DirectVerifierBound
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.DecoderBiasHop
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.TranslatedProver
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.VerifierQueryBound

/-!
# Soundness of duplex-sponge Fiat–Shamir

The DSFS verifier `Verifier.duplexSpongeFiatShamir V codec δ` of a static codec is sound in the
ideal duplex-sponge world whenever the salted verifier `prependSaltVerifier V δ` is
state-restoration sound. The hybrids compose as follows, for the soundness core of an adversary
with at most `Q` sponge queries, followed by the DSFS verifier with at most
`L = sc.verifierQueryCount δ` sponge queries:

1. the ideal world has the output law of the lazy ideal sponge
   (`soundnessProgram_duplexSpongeFiatShamir_eq_lazy`);
2. the lazy sponge is dominated by the simulator with fresh blocks, up to a capacity collision
   (`prEvent_playGame_lazy_le_simulator`);
3. fresh blocks and blocks of cached uniform words give the same output and table
   (`playGame_freshBlock_eq_playWordGame`);
4. without a collision, the DSFS verifier reads its challenges from the word cache
   (`prEvent_wordGame_le_direct_of_aligned`), and a collision has probability at most
   `(Q + L)² / |U|^C` (`prEvent_playWordGame_not_collisionFree_le`);
5. replacing decoded uniform words by uniform challenges costs the decoder bias
   (`prEvent_wordDirect_word_le_challenge`);
6. the last hybrid is the salted Fiat–Shamir game against a translated prover with at most `Q`
   keyed queries (`playWordGame_challenge_eq_fiatShamir`, `translatedProver_isQueryBound`).

## Main statements

* `prEvent_soundnessProgram_duplexSpongeFiatShamir_le`: the event bound for one adversary.
* `Verifier.duplexSpongeFiatShamir_soundness`: DSFS soundness from state-restoration soundness of
  the salted verifier.

## Differences from [CO25, Theorem 6.1]

* **Static codec.** `StaticCodec` fixes, at each position of a static schedule, the encoded size
  and the encoder or decoder function, independently of the earlier messages. The output
  statement type and the output relation are constant (`Oracle.PromiseRelation.const`).
* **Finite statements.** `StmtIn` is finite and inhabited (`VCVCompatible`), because the ideal
  world samples the whole hash function eagerly.
* **Alignment.** Every challenge starts at a full squeeze cursor (`StaticCodec.ChallengesAligned`).
  On schedules with inhabited message types this follows from the round conditions
  `NondegenerateRounds` (`StaticCodec.challengesAligned_of_nondegenerateRounds`), which are part of
  the nondegeneracy conditions of [CO25, Section 5]. Soundness does not need the further condition
  of the source that every challenge has positive length.
* **One salt.** The state-restoration games of [CO25, Definitions 3.12–3.14] are already salted:
  the prover chooses a salt string at every round, and Theorem 6.1 evaluates the state-restoration
  error at salt size `δ log |U|`. Here the premise is state-restoration soundness of
  `prependSaltVerifier V δ` at the one salt length `δ`, whose salt is one prover message before
  the first move and so enters the key of every challenge. A premise on `V` without a salt would not
  suffice. Let the statement type be a singleton and let the verifier of a one-challenge protocol
  accept iff a uniform bit is `0`. Then the state-restoration error of `V` is `1/2` at every
  budget, while a DSFS prover that tries `Q` salts succeeds with probability about `1 - 2^(-Q)`.
* **Budget.** As in the source, one budget `Q` counts hash, forward and inverse queries together
  (`publicQueryCounts`, the source's `t = t_h + t_p + t_p⁻¹`). Ambient queries and private coins
  are not budgeted. The decoder-bias term `Q * bias.max + bias.total` is the source's.
* **Collision term.** The bound is a one-sided bound on an event, not the statistical-distance main
  lemma of the source, and it has one collision term `(Q + L)² / |U|^C` with
  `L = sc.verifierQueryCount δ = 1 + ⌈δ / R⌉ + L'`, where `L'` is the sum of the message and
  challenge blocks `⌈size / R⌉`. The main lemma of the source has the collision term
  `(7t² + 28(L' + 1)t + 14(L' + 1)² - 3t - 13(L' + 1)) / (2|U|^C)`, and Theorem 6.1 states the
  simpler `25t² / |U|^C`. Without salt blocks (`L = L' + 1`) and with `t = Q ≥ 1`, the term here
  is at most the main-lemma term, and whenever `L ≤ 4Q` it is at most `25Q² / |U|^C`. The count
  `L` includes the `⌈δ / R⌉` salt-absorption calls of the verifier, which the source's count of
  verifier queries does not list.
* **No running time.** The translated prover `translatedProver` is noncomputable, so the theorem
  makes no running-time claim about the reduction. The simulator inside it must recover prover
  messages from absorbed units, and `StaticCodec` records only that each encoder is injective
  (`encode_injective`, a `Prop`) without a decidable left inverse, so the recovery is a classical
  unique choice.
* **Instances.** The caller supplies `SampleableType` for the challenge types of the protocol and
  of the salted protocol and `DecidableEq` for the challenge nodes of the salted protocol, which
  appear in the statement. The proof chooses `DecidableEq` for the challenge nodes of the protocol
  classically.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Oracle Interaction PFunctor FreeM Interaction.TwoParty.Lens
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
game against the translated prover, plus the collision term `(Q + L)² / |U|^C` and the decoder
bias `Q * bias.max + bias.total`, where `L = sc.verifierQueryCount δ`. -/
theorem prEvent_soundnessProgram_duplexSpongeFiatShamir_le
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc))
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (world : StatefulOracle unifSpec ambient)
    {ProverOut : Transcript plainRoles (Protocol.narg (Proof U δ schedule.toProtocol)) → Type}
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← NARG.Verifier.soundnessProgram
                (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
                (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle adv}[
        event z] ≤
      Pr{let z ← NARG.Verifier.soundnessProgram (prependSaltVerifier (U := U) V δ).fiatShamir
                  (world.prod (.cached _))
                  (translatedProver (StaticCodec.toCodec schedule sc) adv)}[event z] +
        ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
        Q * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) := by
  let _ : ∀ node : ChallengeNode plainRoles schedule.toProtocol,
      SampleableType (Move plainRoles (node.val.position schedule.toProtocol)) :=
    fun node => (inferInstance : SampleableType (challengeSpec plainRoles schedule.toProtocol node))
  let codec := StaticCodec.toCodec schedule sc
  let core := dsfsSoundnessCore V codec adv
  have hdirect := prEvent_soundnessProgram_le_wordDirect schedule sc haligned world V adv event
  have hcollision := prEvent_playWordGame_not_collisionFree_le codec world (wordSampler codec)
    (liftPublic core) _ (isQueryBoundP_liftPublic_dsfsSoundnessCore schedule sc V adv hQ)
  have hbias := prEvent_wordDirect_word_le_challenge bias world V adv Q hQ event
  have hfiatShamir := (playWordGame_challenge_eq_fiatShamir world V codec adv).prEvent_eq event
  simp only [prEvent_map] at hfiatShamir
  refine hdirect.trans ?_
  refine (add_le_add hcollision hbias).trans (le_of_eq ?_)
  rw [hfiatShamir]
  ring

end EventBound

/-- **Soundness of duplex-sponge Fiat–Shamir.**

Let `sc` be a static codec whose challenges are rate-aligned (`sc.ChallengesAligned`), with
decoder bias at most `bias.bound i` at each challenge position `i`. If the salted verifier
`prependSaltVerifier V δ` is state-restoration sound with error `ε` against provers making at
most `Q` keyed challenge queries, then the DSFS verifier `Verifier.duplexSpongeFiatShamir V codec δ`
is sound in the ideal duplex-sponge world `idealWorldWith world` against adversaries making at
most `Q` hash and permutation queries, with error
`ε + (Q + L)² / |U|^C + Q * bias.max + bias.total`, where `L = sc.verifierQueryCount δ` bounds
the sponge queries of the verifier: one hash query, `⌈δ / R⌉` calls for the salt and
`⌈size / R⌉` calls for each message and challenge.

The differences from the source theorem are listed in the module docstring. -/
theorem Verifier.duplexSpongeFiatShamir_soundness
    (schedule : StaticProtocol)
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc)) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation StmtOut)
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srSoundness world fsKeyedCounts inputRelation
      (PromiseRelation.const outputRelation (Path (saltedProtocol U δ schedule.toProtocol))) Q ε) :
    (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ).soundness
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) inputRelation
      (PromiseRelation.const outputRelation (Proof U δ schedule.toProtocol)) Q
      (ε + ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 / (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U
         + Q * bias.max + bias.total) := by
  classical
  have hFS := ((prependSaltVerifier (U := U) V δ).fiatShamir_soundness_iff_sr fsKeyedCounts Q
    world inputRelation
    (PromiseRelation.const outputRelation (Path (saltedProtocol U δ schedule.toProtocol))) ε).2 hSR
  unfold NARG.Verifier.soundness AdversaryModel.soundness
  intro Out adv
  have hEvent := prEvent_soundnessProgram_duplexSpongeFiatShamir_le sc haligned bias V world
    adv.val Q adv.property (NARG.soundnessFailure inputRelation outputRelation)
  have hCanon : Pr{let z ← NARG.Verifier.soundnessProgram
                      (prependSaltVerifier (U := U) V δ).fiatShamir (world.prod (.cached _))
                      (translatedProver (StaticCodec.toCodec schedule sc) adv.val)}[
      NARG.soundnessFailure inputRelation outputRelation z] ≤ ε := by
    rw [← NARG.Verifier.soundnessProgram_failureMass]
    exact hFS _ ⟨translatedProver _ adv.val, translatedProver_isQueryBound _ adv.val adv.property⟩
  have hDSFS := hEvent.trans
    (add_le_add_left (add_le_add_left (add_le_add_left hCanon _) _) _)
  rw [← NARG.Verifier.soundnessProgram_failureMass] at hDSFS
  exact hDSFS

end Interactive.DuplexSponge
