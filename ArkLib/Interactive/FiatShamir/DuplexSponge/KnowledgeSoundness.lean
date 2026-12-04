/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.NonInteractive.ExtractionMarginal
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.DirectExtractionBound
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionBias
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.ExtractionFiatShamir

/-!
# Knowledge soundness of duplex-sponge Fiat–Shamir

The DSFS verifier `Verifier.duplexSpongeFiatShamir V codec δ` of a static codec is knowledge sound
in the ideal duplex-sponge world whenever the salted Fiat–Shamir verifier
`(prependSaltVerifier V δ).fiatShamir` is knowledge sound. The DSFS extractor is
`dsfsExtractor codec E`, built from the salted Fiat–Shamir extractor `E`. For an adversary with
at most `Q` sponge queries, followed by the DSFS verifier with at most
`L = sc.verifierQueryCount δ` sponge queries, the hybrids of the extraction program compose as
follows:

1. the ideal world has the output law of the lazy ideal sponge
   (`experiment_idealWorldWith_evalDistEq_lazy`), and the extraction program has the law of its
   normal form (`playGame_extractionProgram_evalDistEq_normal`);
2. the lazy sponge is dominated by the simulator with fresh blocks, up to a capacity collision
   (`prEvent_playGame_lazy_le_simulator`);
3. a collision has probability at most `(Q + L)² / |U|^C`
   (`playGame_freshBlock_eq_playWordGame`, `prEvent_playWordGame_not_collisionFree_le`,
   `isQueryBoundP_liftPublic_dsfsExtractionNormal`);
4. fresh blocks with the extractor's filled words are the word game followed by the extraction
   tail (`playGame_freshBlock_extraction_evalDistEq`);
5. without a collision, the DSFS verifier reads its challenges from the word cache
   (`prEvent_wordGameThen_le_direct`);
6. replacing decoded uniform words by uniform challenges costs the decoder bias
   (`prEvent_directExtraction_word_le_challenge`);
7. the last hybrid is the salted Fiat–Shamir extraction game against a translated prover with
   at most `Q` keyed queries (`wordGameThen_challenge_eq_fiatShamirExtraction`,
   `translatedProverWithOutput_isQueryBound`).

## Main statements

* `prEvent_extractionProgram_duplexSpongeFiatShamir_le`: the event bound for one adversary.
* `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith`: DSFS knowledge soundness from
  knowledge soundness of the salted Fiat–Shamir verifier.
* `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr`: the same from
  state-restoration knowledge soundness of the salted verifier.

## Differences from [CO25, Theorem 6.2]

The differences listed in the module docstring of `DuplexSponge/Soundness.lean` for
[CO25, Theorem 6.1] apply here too: a static codec with constant output statement type and output
relation, a finite inhabited statement type, rate alignment, one salt in the premise, one budget
`Q` for hash, forward and inverse queries, the same decoder-bias term, and one collision term
`(Q + L)² / |U|^C` in a one-sided event bound. In addition:

* **Positive challenge lengths.** Every challenge occupies at least one unit (`hpos`), so that the
  DSFS verifier queries the word of every challenge node and leaves the same word cache as the
  direct verifier. This is one of the nondegeneracy conditions of [CO25, Section 5]; the soundness
  theorem does not need it. It excludes only codecs with zero-length challenge encodings.
* **Extractor interface.** The extractor of [CO25, Definition 3.6] is a deterministic algorithm
  that receives the instance, the argument string and the prover's query-answer trace. The
  extractor here (`Extractor.StraightLine`) also reads private coins and the verifier's query log;
  `dsfsExtractor` uses the coins to fill challenge words.
* **No running time.** The translated prover and `dsfsExtractor` are noncomputable, so there is no
  running-time claim. The replay parses squeeze keys and absorbed units by classical unique choice,
  because `StaticCodec` records only that its encoders are injective (`encode_injective`, a `Prop`)
  and has no decidable left inverse.
* **Instances.** The caller supplies `DecidableEq` for the challenge nodes of the protocol and of
  the salted protocol. Both appear in the statement, since `dsfsExtractor` takes them as
  instance arguments; the caller also supplies `SampleableType` for the challenge types.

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
  {ProverOut WitOut :
    Transcript plainRoles (Protocol.narg (Proof U δ schedule.toProtocol)) → Type}
  {WitIn : StmtIn → Type} {outputRelation : PromiseRelation StmtOut}

/-- For an adversary with at most `Q` public sponge queries, the probability of any event of the
DSFS extraction program with the extractor `dsfsExtractor E` in the ideal world is at most the
probability of the transported event in the salted Fiat–Shamir extraction program of the
translated prover with outputs, plus the collision term `(Q + L)² / |U|^C` and the decoder bias
`Q * bias.max + bias.total`, where `L = sc.verifierQueryCount δ`. -/
theorem prEvent_extractionProgram_duplexSpongeFiatShamir_le
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc))
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (world : StatefulOracle unifSpec ambient)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := Protocol.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) (fun path => PromiseRelation.const outputRelation
        (Proof U δ schedule.toProtocol) (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (Protocol.narg (Path (saltedProtocol U δ schedule.toProtocol))) WitIn (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ schedule.toProtocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : ((stmt : StmtIn) ×
        DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option (WitIn stmt)) →
      Prop) :
    Pr{let z ← (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
        (NARG.extractionProgram
          (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
          (fun stmt => (D stmt).reader) (dsfsExtractor (StaticCodec.toCodec schedule sc) E)
          adv)}[event z] ≤
      Pr{let z ← (world.prod (.cached _)).experiment
          (NARG.extractionProgram (prependSaltVerifier (U := U) V δ).fiatShamir
            (fun stmt => (saltedDecoder outputRelation (D stmt)).reader) E
            (translatedProverWithOutput (StaticCodec.toCodec schedule sc) adv))}[
          event ⟨z.1, proofOutcome z.2.1, z.2.2⟩] +
        ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
        Q * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) := by
  let _ : ∀ node : ChallengeNode plainRoles schedule.toProtocol,
      SampleableType (Move plainRoles (node.val.position schedule.toProtocol)) :=
    fun node => (inferInstance : SampleableType (challengeSpec plainRoles schedule.toProtocol node))
  let codec := StaticCodec.toCodec schedule sc
  have hdirect := prEvent_extractionProgram_le_directExtraction sc haligned hpos V world D E adv Q
    hQ event
  have hbias := prEvent_directExtraction_word_le_challenge D E sc bias world V adv Q hQ event
  have hfiatShamir :=
    (wordGameThen_challenge_eq_fiatShamirExtraction D E world sc V adv).prEvent_eq event
  simp only [prEvent_map] at hfiatShamir
  refine hdirect.trans ((add_le_add le_rfl (hbias.trans_eq (by rw [hfiatShamir]))).trans
    (le_of_eq ?_))
  ring

end EventBound

/-- **Knowledge soundness of duplex-sponge Fiat–Shamir.**

Let `sc` be a static codec whose challenges are rate-aligned (`sc.ChallengesAligned`) and occupy
at least one unit each (`hpos`), with decoder bias at most `bias.bound i` at each challenge
position `i`. Suppose the salted Fiat–Shamir verifier `(prependSaltVerifier V δ).fiatShamir` is
knowledge sound in the Fiat–Shamir world `world.prod (.cached _)` with extractor `E`, decoder
`saltedDecoder outputRelation (D stmt)` and error `ε`, against provers making at most `Q` keyed
challenge queries. Then the DSFS verifier `Verifier.duplexSpongeFiatShamir V codec δ` is knowledge
sound in the ideal duplex-sponge world `idealWorldWith world` with decoder `D` and extractor
`dsfsExtractor codec E`, against adversaries making at most `Q` hash and permutation queries,
with error `ε + (Q + L)² / |U|^C + Q * bias.max + bias.total`, where
`L = sc.verifierQueryCount δ` bounds the sponge queries of the verifier.

The extractor makes no sponge queries: it replays the simulator's bookkeeping on the logged
sponge entries, fills the challenge words with private coins and runs `E` on the rebuilt
Fiat–Shamir logs. The differences from the source theorem are listed in the module docstring. -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith
    (schedule : StaticProtocol)
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc)) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation StmtOut)
    {ProverOut WitOut : Transcript plainRoles (Protocol.narg (Proof U δ schedule.toProtocol)) →
      Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := Protocol.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) (fun path => PromiseRelation.const outputRelation
        (Proof U δ schedule.toProtocol) (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ schedule.toProtocol))
      (Protocol.narg (Path (saltedProtocol U δ schedule.toProtocol))) inputRelation.Witness
      (saltedFamily WitOut))
    (Q : ℕ) (ε : ℝ≥0∞)
    (hKS : NARG.Verifier.knowledgeSoundnessWith (prependSaltVerifier (U := U) V δ).fiatShamir
      (world.prod (.cached _)) fsKeyedCounts inputRelation
      (PromiseRelation.const outputRelation (Path (saltedProtocol U δ schedule.toProtocol))) Q
      (fun stmt => saltedDecoder outputRelation (D stmt)) E ε) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) inputRelation
      (PromiseRelation.const outputRelation (Proof U δ schedule.toProtocol)) Q D
      (dsfsExtractor (StaticCodec.toCodec schedule sc) E)
      (ε + ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) := by
  intro adv
  refine ⟨NARG.Verifier.experiment_adaptiveExtractionGame_marginal (StmtOut := fun _ => StmtOut)
    (WitIn := inputRelation.Witness) _ _ _ _ adv.val, le_rfl, ?_⟩
  obtain ⟨_, _, bound⟩ := hKS ⟨translatedProverWithOutput (StaticCodec.toCodec schedule sc)
    adv.val, translatedProverWithOutput_isQueryBound _ adv.val adv.property⟩
  have hbad := (NARG.Verifier.experiment_adaptiveExtractionGame_bad_eq
    (StmtOut := fun _ => StmtOut) _ _ inputRelation _ _
    (translatedProverWithOutput (StaticCodec.toCodec schedule sc) adv.val)
    (fun stmt => (saltedDecoder outputRelation (D stmt)).judgement.valid)).symm.trans_le bound
  refine (le_of_eq (NARG.Verifier.experiment_adaptiveExtractionGame_bad_eq
    (StmtOut := fun _ => StmtOut) _ _ inputRelation _ _ adv.val
    (fun stmt => (D stmt).judgement.valid))).trans ?_
  refine (prEvent_extractionProgram_duplexSpongeFiatShamir_le sc haligned hpos bias V world D E
    adv.val Q adv.property _).trans ?_
  gcongr
  exact hbad

/-- **Knowledge soundness of duplex-sponge Fiat–Shamir from state-restoration knowledge
soundness.** If the salted verifier `prependSaltVerifier V δ`
is state-restoration knowledge sound with the state-restoration extractor `E` and the
Fiat–Shamir translations of the salted decoders, then the DSFS verifier is knowledge sound with
the extractor `dsfsExtractor codec E.toNARG` and the error of
`Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith`. -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr
    (schedule : StaticProtocol)
    [∀ node, SampleableType (challengeSpec plainRoles schedule.toProtocol node)]
    (sc : StaticCodec U schedule) (haligned : sc.ChallengesAligned)
    (hpos : ∀ node, 0 < (StaticCodec.toCodec schedule sc).challengeSize node)
    (bias : Codec.PositionBias schedule (StaticCodec.toCodec schedule sc)) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ schedule.toProtocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ schedule.toProtocol) q)]
    (V : Interactive.Verifier ambient schedule.toProtocol StmtIn (fun _ => StmtOut))
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation StmtOut)
    {ProverOut WitOut : Transcript plainRoles (Protocol.narg (Proof U δ schedule.toProtocol)) →
      Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := Protocol.narg (Proof U δ schedule.toProtocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) (fun path => PromiseRelation.const outputRelation
        (Proof U δ schedule.toProtocol) (Protocol.narg.pathEquiv path)))
    (E : SRExtractor ambient StmtIn (saltedProtocol U δ schedule.toProtocol)
      inputRelation.Witness (fun _ path => saltedFamily WitOut ⟨path, ()⟩))
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srKnowledgeSoundnessWith world fsKeyedCounts
      inputRelation
      (PromiseRelation.const outputRelation (Path (saltedProtocol U δ schedule.toProtocol)))
      (FiatShamir.srClaim fun stmt => saltedDecoder outputRelation (D stmt))
      (FiatShamir.srWitness fun stmt => saltedDecoder outputRelation (D stmt))
      (FiatShamir.srReadOut fun stmt => saltedDecoder outputRelation (D stmt)) E Q ε) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir V (StaticCodec.toCodec schedule sc) δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCounts (ι := ι) (StmtIn := StmtIn) (U := U)) inputRelation
      (PromiseRelation.const outputRelation (Proof U δ schedule.toProtocol)) Q D
      (dsfsExtractor (StaticCodec.toCodec schedule sc) E.toNARG)
      (ε + ((Q + sc.verifierQueryCount δ : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) := by
  refine Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith schedule sc haligned hpos bias δ V
    world inputRelation outputRelation D E.toNARG Q ε
    (((prependSaltVerifier (U := U) V δ).fiatShamir_knowledgeSoundness_iff_sr world fsKeyedCounts
      Q inputRelation _ E.toNARG ε).mpr ?_)
  rw [SRExtractor.toSR_toNARG]
  exact hSR

end Interactive.DuplexSponge
