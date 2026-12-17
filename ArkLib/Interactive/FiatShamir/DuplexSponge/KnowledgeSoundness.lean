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

The DSFS verifier `Verifier.duplexSpongeFiatShamir V codec δ` of a static codec is knowledge sound
in the ideal duplex-sponge world whenever the salted Fiat–Shamir verifier
`(prependSaltVerifier V δ).fiatShamir` is knowledge sound. The DSFS extractor is
`d2sExtractor codec E`, built from the salted Fiat–Shamir extractor `E`. For an adversary with
at most `Q` sponge queries, followed by the DSFS verifier with at most
`L = sc.verifierQueryCount δ` sponge queries, the hybrids of the extraction program compose as
follows:

1. the ideal game is bounded by the concrete D2S game with the readout of the tagged logs,
   plus the capacity collision term `(Q + L)² / |U|^C` (`prEvent_idealExtraction_le_native`);
2. the concrete D2S prover and direct verifier retain their actual query logs on the uniform
   word source, and the canonical extractor runs from the same ambient state and cache
   (`prEvent_trackedExtraction_le_nativeWordGame`);
3. switching to uniform verifier messages with uniform decoder preimages costs
   `Q * bias.max + bias.total` (`prEvent_nativeWordGameThen_word_le_challenge`);
4. the last game is salted Fiat–Shamir extraction against `d2sProver`, with at most `Q` keyed
   queries (`nativeWordGameThen_challenge_eq_fiatShamirExtraction`, `d2sProver_isQueryBound`).

## Main results

* `prEvent_extractionProgram_duplexSpongeFiatShamir_le`: the event bound for one adversary.
* `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith`: DSFS knowledge soundness from
  knowledge soundness of the salted Fiat–Shamir verifier.
* `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr`: the same from
  state-restoration knowledge soundness of the salted verifier.

## Differences from [CO25, Theorem 6.2]

The differences listed in the module docstring of `DuplexSponge/Soundness.lean` for
[CO25, Theorem 6.1] apply here too: a static codec with output statement type and output
relation independent of the transcript, a finite inhabited statement type, rate alignment, one
salt in the premise, one budget `Q` for hash, forward and inverse queries (optionally including
selected ambient queries via `ambientCounts`), the same decoder-bias term, and one collision term
`(Q + L)² / |U|^C` in a one-sided event bound. In addition:

* **Positive challenge lengths.** Every challenge occupies at least one unit (`hpos`), so that the
  DSFS verifier queries the word of every challenge node and leaves the same word cache as the
  direct verifier. This is an extra hypothesis of the formalization (not one of the nondegeneracy
  conditions of [CO25, Section 5]); the soundness theorem does not need it. It excludes only codecs
  with zero-length challenge encodings.
* **Extractor interface and cost bounds.** Only straight-line (non-rewinding) extractors
  (`Extractor.StraightLine`) are formalized, covering the non-rewinding corollary of
  `[CO25, Theorem 6.2]` rather than its rewinding case. Moreover, `[CO25, Definition 3.6]` defines
  a deterministic extractor receiving only the instance, proof, and prover trace without `tr_V`,
  whereas `[CO25, Construction 6.3]` passes the verifier trace `tr_V` to the extractor as well;
  our interface follows Construction 6.3 (`proveLog` and `verifyLog`, plus private coins used to
  complete words from the rate units in the trace). Regarding extractor cost: `d2sExtractor` makes
  zero sponge queries (`isQueryBoundP_liftPublic_d2sExtractionProgram`, so the full extraction
  program uses at most `Q + sc.verifierQueryCount δ` sponge queries), and `extractorKeyedImpl`
  forwards only the ambient queries of `E`; however, `NARG.Verifier.knowledgeSoundnessWith` is an
  unmeasured notion with no extractor running-time or resource-cost bound (unlike
  `knowledgeSoundnessWithResources`), and no standalone ambient-query or private-coin bound lemma
  is stated for `d2sExtractor`.
* **Concrete recovery and computability.** The headline extractor `d2sExtractor` (together with
  `TraceTransform.d2sTrace` and `parseSqueezeKey`) is computable in Lean: key recovery runs
  BackTrack and `Codec.parse`, whose round-trip law is an explicit interface requirement. The
  internal reduction helpers (`dsfsExtractor`, `d2sProver`, `translatedProver`,
  `translatedProverWithOutput`, and `uniformElement`) remain `noncomputable` due to classical key
  equality and finite decoder-fiber enumeration.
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
  {ProverOut WitOut :
    Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) → Type}
  {WitIn DecodedWit : Type}

/-- For an adversary with at most `Q` public sponge queries, the probability of any event of the
DSFS extraction program with the extractor `d2sExtractor codec E` in the ideal world is at most the
probability of the transported event in salted Fiat–Shamir extraction against the concrete
D2S prover, plus the collision term `(Q + L)² / |U|^C` and the decoder bias
`Q * bias.max + bias.total`, where `L = sc.verifierQueryCount δ`. -/
theorem prEvent_extractionProgram_duplexSpongeFiatShamir_le
    (sc : StaticCodec U schedule)
    (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc))
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ schedule.toProtocol))) StmtIn WitIn
      (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn → Prop) :
    Pr{let z ← (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
        (NARG.extractionProgram
          (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
          (fun stmt => (D stmt).reader) (d2sExtractor (StaticCodec.toCodec schedule sc) E)
          adv)}[event z] ≤
      Pr{let z ← (world.prod (.cached _)).experiment
          (NARG.extractionProgram (prependSaltVerifier (U := U) V δ).fiatShamir
            (fun stmt => (saltedDecoder (D stmt)).reader) E
            (d2sProver (StaticCodec.toCodec schedule sc) adv))}[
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
    (nativeWordGameThen_challenge_eq_fiatShamirExtraction D E world codec V adv).prEvent_eq event
  simp only [prEvent_map] at hfiatShamir
  rw [hfiatShamir] at hbias
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] at hbias
  refine hideal.trans ((add_le_add (htracked.trans hbias) le_rfl).trans_eq ?_)
  ring

end EventBound

/-- **Knowledge soundness of duplex-sponge Fiat–Shamir.**

Let `sc` be a static codec whose challenges are rate-aligned (`sc.ChallengesAligned`) and occupy
at least one unit each (`hpos`), with decoder bias at most `bias.bound i` at each challenge
position `i`. Suppose the salted Fiat–Shamir verifier `(prependSaltVerifier V δ).fiatShamir` is
knowledge sound in the Fiat–Shamir world `world.prod (.cached _)` with extractor `E`, decoder
`saltedDecoder (D stmt)` and error `ε`, against provers making at most `Q` queries counted by
`fsKeyedCountsWith ambientCounts` (keyed challenge queries together with selected ambient queries).
Then the DSFS verifier `Verifier.duplexSpongeFiatShamir V codec δ` is knowledge
sound in the ideal duplex-sponge world `idealWorldWith world` with decoder `D` and extractor
`d2sExtractor codec E`, against adversaries making at most `Q` queries counted by
`publicQueryCountsWith ambientCounts` (hash, permutation, and selected ambient queries),
with error `ε + (Q + L)² / |U|^C + Q * bias.max + bias.total`, where
`L = sc.verifierQueryCount δ` bounds the sponge queries of the verifier.

The extractor runs D2STrace on the tagged prover and verifier logs. BackTrack recovers the
verifier-message keys, and LookAhead completes the corresponding words with private coins.
It runs `E` on the translated Fiat–Shamir logs without querying the sponge. See the module
docstring for the differences from the source theorem. -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith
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
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) →
      Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ schedule.toProtocol))) StmtIn WitIn
      (saltedFamily WitOut))
    (Q : ℕ) (ε : ℝ≥0∞)
    (hKS : NARG.Verifier.knowledgeSoundnessWith (prependSaltVerifier (U := U) V δ).fiatShamir
      (world.prod (.cached _)) (fsKeyedCountsWith ambientCounts) inputRelation outputRelation Q
      (fun stmt => saltedDecoder (D stmt)) E ε) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputRelation outputRelation Q D
      (d2sExtractor (StaticCodec.toCodec schedule sc) E)
      (ε + ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) := by
  intro adv
  refine ⟨NARG.Verifier.experiment_adaptiveExtractionGame_marginal (StmtOut := StmtOut)
    (WitIn := WitIn) _ _ _ _ adv.val, le_rfl, ?_⟩
  obtain ⟨_, _, bound⟩ := hKS ⟨d2sProver (StaticCodec.toCodec schedule sc)
    adv.val, d2sProver_isQueryBound_withAmbient ambientCounts _ adv.val adv.property⟩
  have hbad := (NARG.Verifier.experiment_adaptiveExtractionGame_bad_eq
    (StmtOut := StmtOut) _ _ inputRelation _ _
    (d2sProver (StaticCodec.toCodec schedule sc) adv.val)
    (fun stmt => (saltedDecoder (D stmt)).judgement.valid outputRelation)).symm.trans_le bound
  refine (le_of_eq (NARG.Verifier.experiment_adaptiveExtractionGame_bad_eq
    (StmtOut := StmtOut) _ _ inputRelation _ _ adv.val
    (fun stmt => (D stmt).judgement.valid outputRelation))).trans ?_
  refine (prEvent_extractionProgram_duplexSpongeFiatShamir_le sc haligned hpos bias V world D E
    adv.val Q (adv.property.of_imp fun _ => publicQueryCounts_of_withAmbient) _).trans ?_
  gcongr
  exact hbad

/-- **Knowledge soundness of duplex-sponge Fiat–Shamir from state-restoration knowledge
soundness.** If the salted verifier `prependSaltVerifier V δ`
is state-restoration knowledge sound with respect to `fsKeyedCountsWith ambientCounts`, the
state-restoration extractor `E`, and the Fiat–Shamir translations of the salted decoders, then the
DSFS verifier is knowledge sound with respect to `publicQueryCountsWith ambientCounts`, the
extractor `d2sExtractor codec E.toNARG`, and the error of
`Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith`. -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr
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
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ schedule.toProtocol)) →
      Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : SRExtractor ambient StmtIn (saltedProtocol U δ schedule.toProtocol)
      WitIn (fun _ path => saltedFamily WitOut ⟨path, ()⟩))
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srKnowledgeSoundnessWith world
      (fsKeyedCountsWith ambientCounts) inputRelation outputRelation
      (FiatShamir.srClaim fun stmt => saltedDecoder (D stmt))
      (FiatShamir.srWitness fun stmt => saltedDecoder (D stmt))
      (FiatShamir.srReadOut fun stmt => saltedDecoder (D stmt)) E Q ε) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputRelation outputRelation Q D
      (d2sExtractor (StaticCodec.toCodec schedule sc) E.toNARG)
      (ε + ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) := by
  refine Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith schedule sc haligned hpos bias δ V
    world ambientCounts inputRelation outputRelation D E.toNARG Q ε
    (((prependSaltVerifier (U := U) V δ).fiatShamir_knowledgeSoundness_iff_sr world
      (fsKeyedCountsWith ambientCounts)
      Q inputRelation (fun stmt => saltedDecoder (D stmt)) E.toNARG ε).mpr ?_)
  rw [SRExtractor.toSR_toNARG]
  exact hSR

end Interactive.DuplexSponge
