/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.NonInteractive.ExtractionMarginal
public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.RunExtraction

/-!
# Knowledge soundness of duplex-sponge Fiat–Shamir

Given a straight-line extractor `E` for the salted Fiat–Shamir verifier
`(prependSaltVerifier V δ).fiatShamir`, the DSFS verifier uses `d2sExtractor codec E`.
The codec may describe any protocol tree. It needs no challenge alignment and no positive
challenge lengths. The event comparison allows `Q` adversary sponge queries and
`L = verifierQueryBound U δ H` verifier sponge queries, where
`Codec.HasHonestBudget protocol codec H` holds. `Codec.HasMaxPosRunLen protocol codec k` bounds
the consecutive positive-length challenges on every path.

1. `RunExtraction.prEvent_idealExtraction_le_packTracked` packs each challenge run into one
   node. It bounds the ideal event probability by the tracked game probability plus the
   capacity collision term `(Q + L)² / |U|^C`.
2. `RunExtraction.prEvent_packTracked_le_lazyWordGame` couples the tracked game with the lazy
   word game on the original verifier and codec. The canonical extractor starts with the same
   ambient state and cache.
3. `prEvent_nativeWordGameThen_word_le_challenge` and
   `RunExtraction.isChargeBound_lazyDirectLoggedPrefix` switch to uniform verifier messages and
   uniform decoder preimages at cost `(min R k * Q) * bias.max + bias.total`.
4. `RunExtraction.nativeWordGameThen_challenge_eq_fiatShamirExtraction_lazy` identifies the
   final game with salted Fiat–Shamir extraction against `LazyRun.lazyD2SProver codec adv`.
   The prover makes at most `max 1 (min R k) * Q` keyed queries
   (`LazyRun.lazyD2SProver_isQueryBound_withAmbient`).

If `k ≤ 1`, for example when `codec.ChallengesAligned` holds, the keyed budget is `Q` and the
decoder-bias term is `Q * bias.max + bias.total`.

## Main results

* `prEvent_extractionProgram_duplexSpongeFiatShamir_le`: the event bound for one adversary.
* `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith`: DSFS knowledge soundness for arbitrary
  protocol schedules and codecs from knowledge soundness of the salted Fiat–Shamir verifier.
* `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_maxPosRunLen_le_one`: specialization
  for `k ≤ 1` with budget `Q` and bias `Q * bias.max + bias.total`.
* `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_challengesAligned`: specialization
  for `codec.ChallengesAligned` with budget `Q` and bias `Q * bias.max + bias.total`.
* `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr` (and its
  `_of_maxPosRunLen_le_one` and `_of_challengesAligned` specializations): the same from
  state-restoration knowledge soundness of the salted verifier.

## Differences from [CO25, Theorem 6.2]

As in `DuplexSponge/Soundness.lean`, the codec may describe any protocol tree and needs no
challenge alignment. The statement type is finite and inhabited. The output statement type and
output relation are independent of the transcript. Both results use a single salt, the same
query budget, the same run-length multiplier `min R k` and the same collision and
decoder-bias terms.

* **Zero-length challenges.** The theorem needs no positive challenge lengths. A zero-length
  challenge has the unique encoding `#v[]` and consumes no sponge units. Extraction restores
  its deterministic entry in the verifier log.
* **Extractor interface.** The result covers the straight-line case of [CO25, Theorem 6.2].
  Definition 3.6 gives the deterministic extractor only the instance, proof and prover trace.
  Our interface follows Construction 6.3 by passing both the prover and verifier logs.
  The extractor also uses private coins to complete words from the recorded rate units.
* **Cost.** `d2sExtractor` makes no sponge queries. The entire extraction program makes at
  most `Q + verifierQueryBound U δ H` sponge queries
  (`isQueryBoundP_liftPublic_d2sExtractionProgram`). The keyed implementation forwards only
  ambient queries of `E`. The conclusion uses `NARG.Verifier.knowledgeSoundnessWith`, which
  leaves running time, ambient queries and private coins unbounded.
* **Concrete recovery and computability.** The headline extractor `d2sExtractor` (together with
  `TraceTransform.d2sTrace` and `parseSqueezeKey`) is computable in Lean: key recovery runs
  BackTrack and `Codec.parse`, whose round-trip law is an explicit interface requirement. The
  internal prover `LazyRun.lazyD2SProver` uses classical equality on challenge values and
  samples from finite decoder fibers. It and the auxiliary sampler `uniformElement` remain
  `noncomputable`.
* **Instances.** The caller supplies `DecidableEq` for the challenge nodes of the protocol and of
  the salted protocol (both appear in the statement, since `d2sExtractor` takes them as instance
  arguments) and `SampleableType` for the challenge types.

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
  {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
  {WitIn DecodedWit : Type}

/-- Suppose the adversary makes at most `Q` public sponge queries and the codec satisfies
`Codec.HasMaxPosRunLen protocol codec k`. Compare any event under `d2sExtractor codec E` with its
transport to salted Fiat–Shamir extraction against `LazyRun.lazyD2SProver codec adv`. Its
probability increases by at most `(Q + L)² / |U|^C + (min R k * Q) * bias.max + bias.total`
when passing to DSFS, where `L = verifierQueryBound U δ H`. -/
theorem prEvent_extractionProgram_duplexSpongeFiatShamir_le
    (codec : Codec protocol U)
    (hK : Codec.HasMaxPosRunLen protocol codec k)
    (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec)
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn
      (saltedFamily WitOut))
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (ProtocolSpec.narg (Proof U δ protocol)) ProverOut) (Q : ℕ)
    (hQ : adv.nargProgram.IsQueryBoundP (publicQueryCounts (ι := ι) (StmtIn := StmtIn)
      (U := U)) Q)
    (event : StmtIn × DuplexSpongeOutcome (δ := δ) StmtOut ProverOut × Option WitIn → Prop) :
    Pr{let z ← (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle.experiment
        (NARG.extractionProgram (Verifier.duplexSpongeFiatShamir V codec δ)
          (fun stmt => (D stmt).reader) (d2sExtractor codec E) adv)}[event z] ≤
      Pr{let z ← (world.prod (.cached _)).experiment
          (NARG.extractionProgram (prependSaltVerifier (U := U) V δ).fiatShamir
            (fun stmt => (saltedDecoder (D stmt)).reader) E
            (LazyRun.lazyD2SProver codec adv))}[event ⟨z.1, proofOutcome z.2.1, z.2.2⟩] +
        ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
        ((min (SpongeSize.R U) k * Q : ℕ) : ℝ≥0∞) * (bias.max : ℝ≥0∞) + (bias.total : ℝ≥0∞) := by
  classical
  exact RunExtraction.prEvent_extractionProgram_duplexSpongeFiatShamir_run_le
    codec hBudget hK bias V world D E adv Q hQ event

end EventBound

/-- **Knowledge soundness of duplex-sponge Fiat–Shamir for arbitrary protocol schedules.**

Assume `Codec.HasMaxPosRunLen protocol codec k` and decoder bias at most `bias.bound node` at
each challenge node. The codec may describe any protocol tree. Suppose the salted Fiat–Shamir
verifier has knowledge error `ε` in `world.prod (.cached _)` with extractor `E` and decoder
`saltedDecoder (D stmt)`. Its prover budget is `max 1 (min R k) * Q` queries counted by
`fsKeyedCountsWith ambientCounts`.

In `idealWorldWith world`, the DSFS verifier uses decoder `D` and extractor `d2sExtractor codec E`.
Its knowledge error is at most `ε + (Q + L)² / |U|^C + (min R k * Q) * bias.max + bias.total`,
where `L = verifierQueryBound U δ H` bounds the verifier's sponge queries. The adversary may make
at most `Q` queries counted by `publicQueryCountsWith ambientCounts`. Both budgets include the
same selected ambient queries.

The extractor runs D2STrace on the tagged prover and verifier logs, recovers verifier-message keys
via BackTrack, restores deterministic entries for zero-length challenges, completes words with
private coins via LookAhead, and runs `E` on the translated Fiat–Shamir logs without querying the
sponge. See the module docstring for the differences from the source theorem. -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith
    (protocol : ProtocolSpec)
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (codec : Codec protocol U)
    {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    {WitIn DecodedWit : Type}
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn
      (saltedFamily WitOut))
    (Q : ℕ) (ε : ℝ≥0∞)
    (hKS : NARG.Verifier.knowledgeSoundnessWith (prependSaltVerifier (U := U) V δ).fiatShamir
      (world.prod (.cached _)) (fsKeyedCountsWith ambientCounts) inputRelation outputRelation
      (max 1 (min (SpongeSize.R U) k) * Q)
      (fun stmt => saltedDecoder (D stmt)) E ε) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir V codec δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputRelation outputRelation Q D
      (d2sExtractor codec E)
      (ε + ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
          ((min (SpongeSize.R U) k * Q : ℕ) : ℝ≥0∞) * bias.max + bias.total) := by
  intro adv
  classical
  refine ⟨NARG.Verifier.experiment_adaptiveExtractionGame_marginal (StmtOut := StmtOut)
    (WitIn := WitIn) _ _ _ _ adv.val, le_rfl, ?_⟩
  obtain ⟨_, _, bound⟩ := hKS ⟨LazyRun.lazyD2SProver codec adv.val,
    LazyRun.lazyD2SProver_isQueryBound_withAmbient ambientCounts codec hK adv.val adv.property⟩
  have hbad := (NARG.Verifier.experiment_adaptiveExtractionGame_bad_eq
    (StmtOut := StmtOut) _ _ inputRelation _ _ (LazyRun.lazyD2SProver codec adv.val)
    (fun stmt => (saltedDecoder (D stmt)).judgement.valid outputRelation)).symm.trans_le bound
  refine (le_of_eq (NARG.Verifier.experiment_adaptiveExtractionGame_bad_eq
    (StmtOut := StmtOut) _ _ inputRelation _ _ adv.val
    (fun stmt => (D stmt).judgement.valid outputRelation))).trans ?_
  refine (prEvent_extractionProgram_duplexSpongeFiatShamir_le codec hK hBudget bias V
    world D E adv.val Q (adv.property.of_imp fun _ => publicQueryCounts_of_withAmbient) _).trans ?_
  gcongr
  exact hbad

/-- Specialization of `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith` when every
positive-length challenge run has length `k ≤ 1`: the query budget reduces to `Q` and the
decoder-bias term reduces to `Q * bias.max + bias.total`. -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_maxPosRunLen_le_one
    (protocol : ProtocolSpec)
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (codec : Codec protocol U)
    {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k) (hk : k ≤ 1)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    {WitIn DecodedWit : Type}
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn
      (saltedFamily WitOut))
    (Q : ℕ) (ε : ℝ≥0∞)
    (hKS : NARG.Verifier.knowledgeSoundnessWith (prependSaltVerifier (U := U) V δ).fiatShamir
      (world.prod (.cached _)) (fsKeyedCountsWith ambientCounts) inputRelation outputRelation Q
      (fun stmt => saltedDecoder (D stmt)) E ε) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir V codec δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputRelation outputRelation Q D
      (d2sExtractor codec E)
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
  have hmain := Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith protocol codec hK1 hBudget
    bias δ V world ambientCounts inputRelation outputRelation D E Q ε (by rwa [hmul1])
  intro adv
  obtain ⟨hmarg, hlow, hup⟩ := hmain adv
  exact ⟨hmarg, hlow, hup.trans (by gcongr)⟩

/-- Specialization of `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith` for rate-aligned
codecs, recovering budget `Q` and decoder bias `Q * bias.max + bias.total` (without `hpos`). -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_challengesAligned
    (protocol : ProtocolSpec)
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    {WitIn DecodedWit : Type}
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : Extractor.StraightLine
      (ambient + keyedChallengeSpec StmtIn (saltedProtocol U δ protocol))
      (ProtocolSpec.narg (Path (saltedProtocol U δ protocol))) StmtIn WitIn
      (saltedFamily WitOut))
    (Q : ℕ) (ε : ℝ≥0∞)
    (hKS : NARG.Verifier.knowledgeSoundnessWith (prependSaltVerifier (U := U) V δ).fiatShamir
      (world.prod (.cached _)) (fsKeyedCountsWith ambientCounts) inputRelation outputRelation Q
      (fun stmt => saltedDecoder (D stmt)) E ε) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir V codec δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputRelation outputRelation Q D
      (d2sExtractor codec E)
      (ε + ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) :=
  Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_maxPosRunLen_le_one protocol codec
    (Codec.hasMaxPosRunLen_one_of_challengesAligned codec haligned) le_rfl hBudget bias δ V world
    ambientCounts inputRelation outputRelation D E Q ε hKS

/-- **Knowledge soundness of duplex-sponge Fiat–Shamir from state-restoration knowledge
soundness** for arbitrary protocol schedules and codecs. -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr
    (protocol : ProtocolSpec)
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (codec : Codec protocol U)
    {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    {WitIn DecodedWit : Type}
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : SRExtractor ambient StmtIn (saltedProtocol U δ protocol)
      WitIn (fun _ path => saltedFamily WitOut ⟨path, ()⟩))
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srKnowledgeSoundnessWith world
      (fsKeyedCountsWith ambientCounts) inputRelation outputRelation
      (FiatShamir.srClaim fun stmt => saltedDecoder (D stmt))
      (FiatShamir.srWitness fun stmt => saltedDecoder (D stmt))
      (FiatShamir.srReadOut fun stmt => saltedDecoder (D stmt)) E
      (max 1 (min (SpongeSize.R U) k) * Q) ε) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir V codec δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputRelation outputRelation Q D
      (d2sExtractor codec E.toNARG)
      (ε + ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U +
          ((min (SpongeSize.R U) k * Q : ℕ) : ℝ≥0∞) * bias.max + bias.total) := by
  refine Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith protocol codec hK hBudget
    bias δ V world ambientCounts inputRelation outputRelation D E.toNARG Q ε
    (((prependSaltVerifier (U := U) V δ).fiatShamir_knowledgeSoundness_iff_sr world
      (fsKeyedCountsWith ambientCounts)
      (max 1 (min (SpongeSize.R U) k) * Q) inputRelation
      (fun stmt => saltedDecoder (D stmt)) E.toNARG ε).mpr ?_)
  rw [SRExtractor.toSR_toNARG]
  exact hSR

/-- Specialization of `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr` when every
positive-length challenge run has length `k ≤ 1`. -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr_of_maxPosRunLen_le_one
    (protocol : ProtocolSpec)
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (codec : Codec protocol U)
    {k : Nat} (hK : Codec.HasMaxPosRunLen protocol codec k) (hk : k ≤ 1)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    {WitIn DecodedWit : Type}
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : SRExtractor ambient StmtIn (saltedProtocol U δ protocol)
      WitIn (fun _ path => saltedFamily WitOut ⟨path, ()⟩))
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srKnowledgeSoundnessWith world
      (fsKeyedCountsWith ambientCounts) inputRelation outputRelation
      (FiatShamir.srClaim fun stmt => saltedDecoder (D stmt))
      (FiatShamir.srWitness fun stmt => saltedDecoder (D stmt))
      (FiatShamir.srReadOut fun stmt => saltedDecoder (D stmt)) E Q ε) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir V codec δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputRelation outputRelation Q D
      (d2sExtractor codec E.toNARG)
      (ε + ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) := by
  refine Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_maxPosRunLen_le_one
    protocol codec hK hk hBudget bias δ V world ambientCounts inputRelation outputRelation
    D E.toNARG Q ε
    (((prependSaltVerifier (U := U) V δ).fiatShamir_knowledgeSoundness_iff_sr world
      (fsKeyedCountsWith ambientCounts) Q inputRelation
      (fun stmt => saltedDecoder (D stmt)) E.toNARG ε).mpr ?_)
  rw [SRExtractor.toSR_toNARG]
  exact hSR

/-- Specialization of `Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr` for
rate-aligned codecs, recovering budget `Q` and bias `Q * bias.max + bias.total` (without `hpos`). -/
theorem Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr_of_challengesAligned
    (protocol : ProtocolSpec)
    [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
    (codec : Codec protocol U)
    (haligned : codec.ChallengesAligned)
    {H : Nat} (hBudget : Codec.HasHonestBudget protocol codec H)
    (bias : Codec.PathBias protocol codec) (δ : Nat)
    [DecidableEq (ChallengeNode plainRoles protocol)]
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ protocol))]
    [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol U δ protocol) q)]
    (V : Interactive.Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (ambientCounts : ι → Prop) [DecidablePred ambientCounts]
    {WitIn DecodedWit : Type}
    (inputRelation : Set (StmtIn × WitIn)) (outputRelation : Set (StmtOut × DecodedWit))
    {ProverOut WitOut : Transcript (ProtocolSpec.narg (Proof U δ protocol)) → Type}
    (D : StmtIn → Extractor.OutputDecoder (roles := plainRoles)
      (protocol := ProtocolSpec.narg (Proof U δ protocol)) (ProverOut := ProverOut)
      (WitOut := WitOut) StmtOut DecodedWit)
    (E : SRExtractor ambient StmtIn (saltedProtocol U δ protocol)
      WitIn (fun _ path => saltedFamily WitOut ⟨path, ()⟩))
    (Q : ℕ) (ε : ℝ≥0∞)
    (hSR : (prependSaltVerifier (U := U) V δ).srKnowledgeSoundnessWith world
      (fsKeyedCountsWith ambientCounts) inputRelation outputRelation
      (FiatShamir.srClaim fun stmt => saltedDecoder (D stmt))
      (FiatShamir.srWitness fun stmt => saltedDecoder (D stmt))
      (FiatShamir.srReadOut fun stmt => saltedDecoder (D stmt)) E Q ε) :
    NARG.Verifier.knowledgeSoundnessWith
      (Verifier.duplexSpongeFiatShamir V codec δ)
      (idealWorldWith (StmtIn := StmtIn) (U := U) world).toStatefulOracle
      (publicQueryCountsWith (ι := ι) (StmtIn := StmtIn) (U := U) ambientCounts)
      inputRelation outputRelation Q D
      (d2sExtractor codec E.toNARG)
      (ε + ((Q + verifierQueryBound U δ H : ℕ) : ℝ≥0∞) ^ 2 /
          (Fintype.card U : ℝ≥0∞) ^ SpongeSize.C U + Q * bias.max + bias.total) :=
  Verifier.duplexSpongeFiatShamir_knowledgeSoundnessWith_of_sr_of_maxPosRunLen_le_one
    protocol codec (Codec.hasMaxPosRunLen_one_of_challengesAligned codec haligned) le_rfl
    hBudget bias δ V world ambientCounts inputRelation outputRelation D E Q ε hSR

end Interactive.DuplexSponge
