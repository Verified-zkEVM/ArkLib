/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.NonInteractive.ExtractionMarginal
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeExtractionDirect

/-!
# Knowledge soundness of duplex-sponge Fiat–Shamir

Given a straight-line extractor `E` for the salted Fiat–Shamir verifier
`(prependSaltVerifier V δ).fiatShamir`, the DSFS verifier uses `d2sExtractor codec E`.
The event comparison allows `Q` adversary sponge queries and
`L = sc.verifierQueryCount δ` verifier sponge queries.

1. `prEvent_idealExtraction_le_native` bounds the ideal event probability by the concrete
   game probability plus the capacity collision term `(Q + L)² / |U|^C`.
2. The prover and direct verifier retain their logs in the uniform word game. The canonical
   extractor starts with the same ambient state and cache
   (`prEvent_trackedExtraction_le_nativeWordGame`).
3. `prEvent_nativeWordGameThen_word_le_challenge` switches to uniform verifier messages and
   uniform decoder preimages at cost `Q * bias.max + bias.total`.
4. `nativeWordGameThen_challenge_eq_fiatShamirExtraction` identifies the final game with
   salted Fiat–Shamir extraction against `d2sProver`. The prover makes at most `Q` keyed
   queries (`d2sProver_isQueryBound`).

## Main results

* `prEvent_extractionProgram_duplexSpongeFiatShamir_le`: the event bound for one adversary.
* `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWithExtractor`: DSFS knowledge soundness from
  knowledge soundness of the salted Fiat–Shamir verifier.
* `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWithExtractor_of_sr`: the same from
  state-restoration knowledge soundness of the salted verifier.

## Differences from [CO25, Theorem 6.2]

As in `DuplexSponge/Soundness.lean`, the codec is static and rate-aligned. The statement type
is finite and inhabited. The output statement type and output relation are independent of
the transcript. Both results use a single salt, the same query budget and the same collision
and decoder-bias terms.

* **Positive challenge lengths.** Each challenge occupies at least one unit (`hpos`).
  Under alignment, this gives a squeeze call for every challenge on the proof path.
  The proof uses those calls to match the final word cache of the direct verifier on
  collision-free runs. This hypothesis is specific to the knowledge proof.
  Neither [CO25] nor the soundness theorem requires it.
* **Extractor interface.** The result covers the straight-line case of [CO25, Theorem 6.2].
  Definition 3.6 gives the deterministic extractor only the instance, proof and prover trace.
  Our interface follows Construction 6.3 by passing both the prover and verifier logs.
  The extractor also uses private coins to complete words from the recorded rate units.
* **Cost.** `d2sExtractor` makes no sponge queries. The entire extraction program makes at
  most `Q + sc.verifierQueryCount δ` sponge queries
  (`isQueryBoundP_liftPublic_d2sExtractionProgram`). The keyed implementation forwards only
  ambient queries of `E`. The conclusion uses `NARG.Verifier.knowledgeSoundnessWithExtractor`, which
  leaves running time, ambient queries and private coins unbounded.
* **Concrete recovery and computability.** The headline extractor `d2sExtractor` (together with
  `TraceTransform.d2sTrace` and `parseSqueezeKey`) is computable in Lean: key recovery runs
  BackTrack and `Codec.parse`, whose round-trip law is an explicit interface requirement. The
  translated prover `d2sProver` uses classical equality on challenge values and samples from
  finite decoder fibers. It and the auxiliary sampler `uniformElement` remain `noncomputable`.
* **Instances.** The caller supplies `DecidableEq` for the challenge nodes of the protocol and of
  the salted protocol. Both appear in the statement, since `d2sExtractor` takes them as
  instance arguments; the caller also supplies `SampleableType` for the challenge types.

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
  {ProverOut :
    Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
  {WitIn DecodedWit : Type}

/-- Suppose the adversary makes at most `Q` public sponge queries. Compare any event under
`d2sExtractor codec E` with its transport to salted Fiat–Shamir extraction against the D2S
prover. Its probability increases by at most `(Q + L)² / |U|^C + Q * bias.max + bias.total`
when passing to DSFS, where `L = sc.verifierQueryCount δ`. -/
theorem prEvent_extractionProgram_duplexSpongeFiatShamir_le
    (sc : StaticCodec U schedule)
    (sampler : ChallengeSampler schedule.toProtocol (StaticCodec.toCodec schedule sc))
    (hsampler : SamplesUniformPreimages (StaticCodec.toCodec schedule sc) sampler)
    (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc))
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ schedule.toProtocol))) StmtIn WitIn
      DecodedWit)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn → Prop) :
    Pr{let z ← (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
        (NARG.extractionProgram
          (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
          (fun stmt => (D stmt).witness) (d2sExtractor (StaticCodec.toCodec schedule sc) E)
          adv)}[event z] ≤
      Pr{let z ← (world.prod (.cached _)).experiment
          (NARG.extractionProgram (prependSaltVerifier (U := U) V δ).fiatShamir
            (fun stmt => (saltedDecoder (D stmt)).witness) E
            (d2sProver (StaticCodec.toCodec schedule sc) sampler adv))}[
          event ⟨z.1, proofOutcome z.2.1, z.2.2⟩] +
        ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
        Q * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) := by
  let _ : ∀ node : ChallengeNode plainRoles schedule.toProtocol,
      SampleableType (Move plainRoles (node.val.position schedule.toProtocol)) :=
    fun node => (inferInstance : SampleableType (challengeSpec plainRoles schedule.toProtocol node))
  let codec := StaticCodec.toCodec schedule sc
  have hideal := prEvent_idealExtraction_le_native sc D E haligned world V adv Q hQ event
  have htracked := prEvent_trackedExtraction_le_nativeWordGame sc D E haligned hpos world V
    adv event
  have hbias := prEvent_nativeWordGameThen_word_le_challenge bias world
    (nativeDirectLoggedPrefix V codec adv) (nativeDirectExtractionPost D E world codec)
    (isChargeBound_nativeDirectLoggedPrefix bias V adv Q hQ) event
  have hfiatShamir :=
    (nativeWordGameThen_challenge_eq_fiatShamirExtraction D E world codec sampler hsampler V
      adv).prEvent_eq event
  simp only [prEvent_map] at hfiatShamir
  rw [hfiatShamir] at hbias
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] at hbias
  refine hideal.trans ((add_le_add (htracked.trans hbias) le_rfl).trans_eq ?_)
  ring

end EventBound

/-- **Knowledge soundness of duplex-sponge Fiat–Shamir.**

Assume rate alignment (`sc.ChallengesAligned`), positive challenge lengths (`hpos`) and decoder
bias at most `bias.bound i` at each challenge position `i`. Suppose the salted Fiat–Shamir
verifier has knowledge error `ε` in `world.prod (.cached _)` with extractor `E` and decoder
`saltedDecoder (D stmt)`. Its prover budget is `Q` queries counted by
`fsKeyedCountsWith ambientCounts`.

In `idealWorldWith world`, the DSFS verifier uses decoder `D` and extractor `d2sExtractor codec E`.
Its knowledge error is at most `ε + (Q + L)² / |U|^C + Q * bias.max + bias.total`, where
`L = sc.verifierQueryCount δ` bounds the verifier's sponge queries. The adversary may make at
most `Q` queries counted by `publicQueryCountsWith ambientCounts`. Both budgets include the
same selected ambient queries.

The extractor runs D2STrace on the tagged prover and verifier logs. BackTrack recovers the
verifier-message keys, and LookAhead completes the corresponding words with private coins.
It runs `E` on the translated Fiat–Shamir logs without querying the sponge. See the module
docstring for the differences from the source theorem. -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWithExtractor
    (schedule : StaticProtocol)
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc)) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    {WitIn DecodedWit : Type}
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) →
      Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ schedule.toProtocol))) StmtIn WitIn
      DecodedWit)
    (Q : ℕ) (ε : ℝ≥0∞)
    (hKS : NARG.Verifier.knowledgeSoundnessWithExtractor
      (prependSaltVerifier (U := U) V δ).fiatShamir
      (world.prod (.cached _)) (fsKeyedCountsWith ambientCounts) inputRelation outputRelation Q
      (fun stmt => saltedDecoder (D stmt)) E ε) :
    NARG.Verifier.knowledgeSoundnessWithExtractor
      (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputRelation outputRelation Q D
      (d2sExtractor (StaticCodec.toCodec schedule sc) E)
      (ε + ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) := by
  classical
  let codec := StaticCodec.toCodec schedule sc
  let sampler : ChallengeSampler schedule.toProtocol codec :=
    ⟨fun node challenge => by
      let := UniformPreimage.preimage_nonempty _ (codec.decode_surjective node) challenge
      let : SampleableType {encoded // codec.decode node encoded = challenge} :=
        SampleableType.ofFintype _
      exact uniformSample _⟩
  have hsampler : SamplesUniformPreimages codec sampler := fun _ _ => EvalDistEq.rfl
  intro adv
  refine ⟨NARG.Verifier.experiment_adaptiveExtractionGame_marginal (StmtOut := StmtOut)
    (WitIn := WitIn) _ _ _ _ adv.val, le_rfl, ?_⟩
  obtain ⟨_, _, bound⟩ := hKS ⟨d2sProver (StaticCodec.toCodec schedule sc) sampler
    adv.val, d2sProver_isQueryBound_withAmbient ambientCounts _ sampler adv.val adv.property⟩
  have hbad := (NARG.Verifier.experiment_adaptiveExtractionGame_bad_eq
    (StmtOut := StmtOut) _ _ inputRelation _ _
    (d2sProver (StaticCodec.toCodec schedule sc) sampler adv.val)
    (fun stmt => (saltedDecoder (D stmt)).judgement.valid outputRelation)).symm.trans_le bound
  refine (le_of_eq (NARG.Verifier.experiment_adaptiveExtractionGame_bad_eq
    (StmtOut := StmtOut) _ _ inputRelation _ _ adv.val
    (fun stmt => (D stmt).judgement.valid outputRelation))).trans ?_
  refine (prEvent_extractionProgram_duplexSpongeFiatShamir_le sc sampler hsampler haligned hpos
    bias V world D E adv.val Q (adv.property.of_imp fun _ => publicQueryCounts_of_withAmbient)
    _).trans ?_
  gcongr
  exact hbad

/-- **Knowledge soundness of duplex-sponge Fiat–Shamir from state-restoration knowledge
soundness.** If the salted verifier `prependSaltVerifier V δ`
is state-restoration knowledge sound with respect to `fsKeyedCountsWith ambientCounts`, the
state-restoration extractor `E`, and the Fiat–Shamir translations of the salted decoders, then the
DSFS verifier is knowledge sound with respect to `publicQueryCountsWith ambientCounts`, the
extractor `d2sExtractor codec E.toNARG`, and the error of
`Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWithExtractor`. -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWithExtractor_of_sr
    (schedule : StaticProtocol)
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc)) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    {WitIn DecodedWit : Type}
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    {ProverOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) →
      Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      StmtOut DecodedWit)
    (E : SRExtractor ambient StmtIn (saltedProtocol U δ schedule.toProtocol)
      WitIn DecodedWit)
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srKnowledgeSoundnessWithExtractor world
      (fsKeyedCountsWith ambientCounts) inputRelation outputRelation
      (FiatShamir.srClaim fun stmt => saltedDecoder (D stmt))
      (FiatShamir.srWitness fun stmt => saltedDecoder (D stmt))
      E Q ε) :
    NARG.Verifier.knowledgeSoundnessWithExtractor
      (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputRelation outputRelation Q D
      (d2sExtractor (StaticCodec.toCodec schedule sc) E.toNARG)
      (ε + ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) := by
  refine Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWithExtractor schedule sc haligned hpos
    bias δ V world ambientCounts inputRelation outputRelation D E.toNARG Q ε
    (((prependSaltVerifier (U := U) V δ).fiatShamir_knowledgeSoundnessWithExtractor_iff_sr world
      (fsKeyedCountsWith ambientCounts)
      Q inputRelation (fun stmt => saltedDecoder (D stmt)) E.toNARG ε).mpr ?_)
  rw [SRExtractor.toSR_toNARG]
  exact hSR

end Interactive.DuplexSponge
