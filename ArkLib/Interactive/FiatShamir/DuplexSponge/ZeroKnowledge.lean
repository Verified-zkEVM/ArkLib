/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FirstHybridBound
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FullSaltBound
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestBudget
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.SecondHybrid

/-!
# Adaptive zero knowledge of duplex-sponge Fiat–Shamir

The compiler turns honest-verifier zero knowledge into single-proof adaptive zero knowledge
[CO25, Theorem 7.1 and Definition 7.4]. The simulator `zkSimulator` programs the permutation
using the transcript sampled by the honest-verifier simulator.

The proof compares both experiments with a programmed honest game.

* `FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_bound` bounds the distance from the
  real game by the salt-guessing and capacity-collision terms.
* `SecondHybrid.programmedHonestGame_tv_zkSimExp_le` bounds the distance to the simulated
  game by the honest-verifier simulation error and the total decoder bias.

## Main results

* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator`: the first-block salt estimate.
* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_of_chooserBound`: chooser-only form
  without bounding the distinguisher's second stage.
* `Reduction.duplexSpongeFiatShamir_zeroKnowledge`: existential `NARG.zeroKnowledge` corollary
  with one `Q`-independent simulator.
* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_firstMessageBound` and
  `Reduction.duplexSpongeFiatShamir_zeroKnowledge_firstMessageBound`: the empty-salt estimate
  when the honest first prover message has bounded point probabilities.
* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_fullSalt` and
  `Reduction.duplexSpongeFiatShamir_zeroKnowledge_fullSalt`: the smaller of the first-block
  and full-salt estimates, using the same simulator.

## Error and scope

The chooser-only bound charges `Q` public permutation queries in either direction. The
`NARG.zeroKnowledgeWithSimulator` results also bound the two stages together by `Q`.
The theorem parameter `H` bounds the codec walk on every path and excludes the salt blocks.
The total honest budget is `T = rateBlocks U δ + H`. The first hybrid caps the following sum at one.

* Guessing the first salt block costs `Q / |U|^(min δ R)`.
* Capacity collisions cost `T (2Q + T) / |U|^C`, even when the chooser makes no queries.

The full-salt variant also takes the minimum with `Q / |U|^δ + (Q + T)^2 / |U|^C`.
Both variants then add the honest-verifier simulation error and `bias.total`.
This sum of shared decoder allowances bounds the accumulated bias on every path. The
[CO25 notes](https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/kb/papers/CO25.md)
compare these estimates with the printed bounds and explain how `programBlocks` handles
full blocks.

The honest-verifier simulator samples its view in a fresh world. The compiled prover shares
its world with the distinguisher, so stateful ambient queries could distinguish the games.
The theorem assumes a stateless ambient implementation, a uniform salt, uniform decoder
preimages, `NondegenerateRounds` and `Codec.HasHonestBudget`.

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
  Interactive.NARG
open scoped NNReal ENNReal

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U] [VCVCompatible StmtIn] [VCVCompatible U] [DecidableEq U]
  [FinEnum U] [Nonempty U]

/-- The first-block error bound for `Q` chooser queries. Here `T` is the total honest
permutation budget, including salt absorption. The bound caps the sum of the salt-guessing and
capacity-collision terms at one, then adds the honest-verifier simulation error and the total
decoder bias. The real-valued bound is noncomputable. -/
noncomputable def zeroKnowledgeError (U : Type) [SpongeSize U] [Fintype U] (δ Q T : Nat)
    (hvzkError bias : ℝ≥0) : ℝ :=
  min 1 ((Q : ℝ) / (Fintype.card U : ℝ) ^ (min δ (SpongeSize.R U)) +
    ((T * (2 * Q + T) : ℕ) : ℝ) / (Fintype.card U : ℝ) ^ (SpongeSize.C U)) +
    hvzkError + bias

/-- Chooser-only form of `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator`: the
distinguisher's second stage may make arbitrarily many permutation queries after receiving the
proof, and only the chooser's `Q` public permutation queries enter the error bound. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_of_chooserBound
    {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut Output : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWithSimulator (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat) (hBudget : Codec.HasHonestBudget protocol codec H) (Q : Nat)
    (adv : NARG.ZKDistinguisher (ambient + duplexSpongeOracle StmtIn U) inputRelation
      (Proof U δ protocol) Output)
    (hchoose : adv.choose.IsQueryBoundP
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q) :
    discreteTVDist
      (zkRealExp
        (Reduction.duplexSpongeFiatShamir R codec δ (liftM (uniformSalt (U := U) δ)))
        (idealWorldWith (StmtIn := StmtIn) (U := U)
          (StatefulOracle.ofStateless ambImpl)).toStatefulOracle adv)
      (zkSimExp
        (idealWorldWith (StmtIn := StmtIn) (U := U) (StatefulOracle.ofStateless ambImpl))
        (zkSimulator protocol codec sampler (uniformSalt δ)
          (StatefulOracle.ofStateless ambImpl) viewSimulator) adv) ≤
      zeroKnowledgeError U δ Q (rateBlocks U δ + H) hvzkError bias.total := by
  let world := StatefulOracle.ofStateless (spec := ambient) ambImpl
  have hfirst := FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_bound protocol codec
    R adv world Q (rateBlocks U δ + H) hchoose
    fun stmt wit => HonestBudget.runProverFromStartTagged_bound codec H hBudget
      _ stmt (R.prover stmt wit)
  have hsecond := SecondHybrid.programmedHonestGame_tv_zkSimExp_le protocol codec sampler
    R adv ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
  have capped := le_min (discreteTVDist.le_one _ _) hfirst
  simpa only [zeroKnowledgeError, add_assoc] using
    (discreteTVDist.triangle _ _ _).trans (add_le_add capped hsecond)

/-- **Adaptive zero knowledge of duplex-sponge Fiat–Shamir.**

Use `zkSimulator` with a stateless ambient oracle and a uniform salt of length `δ`. Assume
honest-verifier simulation error `hvzkError`, decoder bias `bias` on every path and uniform
sampling of decoder preimages. The protocol has nondegenerate rounds and codec walk budget `H`.

The query budget `Q` applies both to the chooser alone and to the two stages together.
Only the chooser's public permutation queries enter the proof of the error bound
`zeroKnowledgeError U δ Q (rateBlocks U δ + H) hvzkError bias.total`. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator {δ : Nat}
    (protocol : ProtocolSpec) (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWithSimulator (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat) (hBudget : Codec.HasHonestBudget protocol codec H) (Q : Nat) :
    NARG.zeroKnowledgeWithSimulator
      (Reduction.duplexSpongeFiatShamir R codec δ (liftM (uniformSalt (U := U) δ)))
      (idealWorldWith (StmtIn := StmtIn) (U := U) (StatefulOracle.ofStateless ambImpl))
      inputRelation
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q (zkSimulator protocol codec sampler (uniformSalt δ)
        (StatefulOracle.ofStateless ambImpl) viewSimulator)
      (ENNReal.ofReal (zeroKnowledgeError U δ Q
        (rateBlocks U δ + H) hvzkError bias.total)) :=
  fun _ adv hbound =>
    ENNReal.ofReal_le_ofReal
      (Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_of_chooserBound protocol codec
        sampler R inputRelation ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
        H hBudget Q adv hbound.1)

/-- The same simulator `zkSimulator` meets `zeroKnowledgeError` at every query budget `Q`. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledge {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWithSimulator (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat) (hBudget : Codec.HasHonestBudget protocol codec H) :
    NARG.zeroKnowledge
      (Reduction.duplexSpongeFiatShamir R codec δ (liftM (uniformSalt (U := U) δ)))
      (idealWorldWith (StmtIn := StmtIn) (U := U) (StatefulOracle.ofStateless ambImpl))
      inputRelation
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      (fun Q => ENNReal.ofReal (zeroKnowledgeError U δ Q
        (rateBlocks U δ + H) hvzkError bias.total)) :=
  ⟨zkSimulator protocol codec sampler (uniformSalt δ)
      (StatefulOracle.ofStateless ambImpl) viewSimulator,
    fun Q => Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator protocol codec sampler
      R inputRelation ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
      H hBudget Q⟩

section FirstMessage

variable {X : Type} {rest : X → ProtocolSpec}

local notation "protocol" => ProtocolSpec.message X rest

/-- The adaptive zero-knowledge error with no salt and first-message point probabilities
bounded by `μ`. Here `Q` bounds chooser permutation queries and `H` bounds honest ones. -/
noncomputable def firstMessageZeroKnowledgeError (U : Type) [SpongeSize U] [Fintype U]
    (Q H : Nat) (μ hvzkError bias : ℝ≥0) : ℝ :=
  min 1 ((Q : ℝ) * μ + ((Q + H : ℕ) : ℝ) ^ 2 /
    (Fintype.card U : ℝ) ^ (SpongeSize.C U)) + hvzkError + bias

/-- Adaptive zero knowledge with an empty salt. The honest prover's first message takes the
place of the salt in the guessing bound. Its point probabilities are bounded over the
complete message, including when its encoding crosses rate-block boundaries. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_firstMessageBound
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWithSimulator (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat) (hBudget : Codec.HasHonestBudget protocol codec H)
    (Q : Nat) (μ : ℝ≥0)
    (hμ : FirstMessageProbabilityBound R inputRelation ambImpl μ) :
    NARG.zeroKnowledgeWithSimulator
      (Reduction.duplexSpongeFiatShamir R codec 0 (liftM (uniformSalt (U := U) 0)))
      (idealWorldWith (StmtIn := StmtIn) (U := U) (StatefulOracle.ofStateless ambImpl))
      inputRelation
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q (zkSimulator protocol codec sampler (uniformSalt 0)
        (StatefulOracle.ofStateless ambImpl) viewSimulator)
      (ENNReal.ofReal (firstMessageZeroKnowledgeError U Q H
        μ hvzkError bias.total)) := by
  intro Output adv hbound
  apply ENNReal.ofReal_le_ofReal
  have hzero : rateBlocks U 0 = 0 := by
    unfold rateBlocks
    have hrate := SpongeSize.R_pos U
    exact Nat.div_eq_of_lt (by omega)
  have hfirst := FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_entropy
    rest codec R adv ambImpl Q H μ
    hbound.1 (fun stmt wit => by
      simpa only [hzero, zero_add] using
        HonestBudget.runProverFromStartTagged_bound codec H hBudget
          (liftM (uniformSalt (U := U) 0)) stmt (R.prover stmt wit)) hμ
  have hsecond := SecondHybrid.programmedHonestGame_tv_zkSimExp_le protocol codec sampler
    R adv ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
  have h := (discreteTVDist.triangle _ _ _).trans (add_le_add hfirst hsecond)
  simpa only [firstMessageZeroKnowledgeError, add_assoc] using h

/-- Existential empty-salt adaptive zero knowledge (`NARG.zeroKnowledge`): the same
`zkSimulator` meets `firstMessageZeroKnowledgeError` at every query budget `Q`. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledge_firstMessageBound
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWithSimulator (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat) (hBudget : Codec.HasHonestBudget protocol codec H)
    (μ : ℝ≥0) (hμ : FirstMessageProbabilityBound R inputRelation ambImpl μ) :
    NARG.zeroKnowledge
      (Reduction.duplexSpongeFiatShamir R codec 0 (liftM (uniformSalt (U := U) 0)))
      (idealWorldWith (StmtIn := StmtIn) (U := U) (StatefulOracle.ofStateless ambImpl))
      inputRelation
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      (fun Q => ENNReal.ofReal (firstMessageZeroKnowledgeError U Q H
        μ hvzkError bias.total)) :=
  ⟨zkSimulator protocol codec sampler (uniformSalt 0)
      (StatefulOracle.ofStateless ambImpl) viewSimulator,
    fun Q => Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_firstMessageBound codec
      sampler R inputRelation ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
      H hBudget Q μ hμ⟩

end FirstMessage

/-- The smaller of the first-block and full-salt adaptive zero-knowledge bounds.
Here `T` is the total honest permutation budget, including salt absorption. -/
noncomputable def fullSaltZeroKnowledgeError (U : Type) [SpongeSize U] [Fintype U]
    (δ Q T : Nat) (hvzkError bias : ℝ≥0) : ℝ :=
  min (zeroKnowledgeError U δ Q T hvzkError bias)
    (min 1 ((Q : ℝ) / (Fintype.card U : ℝ) ^ δ + ((Q + T : ℕ) : ℝ) ^ 2 /
      (Fintype.card U : ℝ) ^ (SpongeSize.C U)) + hvzkError + bias)

/-- Adaptive zero knowledge with the full-salt bound. On a collision-free chooser trace,
each old permutation input that can be replayed at the first programmed squeeze determines
at most one salt. The resulting bound can improve the first-block estimate when the salt
spans multiple rate blocks. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_fullSalt
    {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWithSimulator (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat) (hBudget : Codec.HasHonestBudget protocol codec H) (Q : Nat) :
    NARG.zeroKnowledgeWithSimulator
      (Reduction.duplexSpongeFiatShamir R codec δ (liftM (uniformSalt (U := U) δ)))
      (idealWorldWith (StmtIn := StmtIn) (U := U) (StatefulOracle.ofStateless ambImpl))
      inputRelation
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q (zkSimulator protocol codec sampler (uniformSalt δ)
        (StatefulOracle.ofStateless ambImpl) viewSimulator)
      (ENNReal.ofReal (fullSaltZeroKnowledgeError U δ Q
        (rateBlocks U δ + H) hvzkError bias.total)) := by
  intro Output adv hbound
  rw [fullSaltZeroKnowledgeError, ENNReal.ofReal_min]
  refine le_min (Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator protocol codec sampler
    R inputRelation ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
    H hBudget Q Output adv hbound) ?_
  apply ENNReal.ofReal_le_ofReal
  have hfirst := FullSaltBound.zkRealExp_tv_programmedHonestGame_le_fullSalt
    codec R adv (StatefulOracle.ofStateless ambImpl)
    Q (rateBlocks U δ + H) hbound.1
    (fun stmt wit => HonestBudget.runProverFromStartTagged_bound codec H hBudget
      (liftM (uniformSalt (U := U) δ)) stmt (R.prover stmt wit))
  have hsecond := SecondHybrid.programmedHonestGame_tv_zkSimExp_le protocol codec sampler
    R adv ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
  have h := (discreteTVDist.triangle _ _ _).trans (add_le_add hfirst hsecond)
  simpa only [add_assoc] using h

/-- Existential full-salt adaptive zero knowledge (`NARG.zeroKnowledge`): the single simulator
`zkSimulator` meets `fullSaltZeroKnowledgeError` at every query budget `Q`. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledge_fullSalt
    {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWithSimulator (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat) (hBudget : Codec.HasHonestBudget protocol codec H) :
    NARG.zeroKnowledge
      (Reduction.duplexSpongeFiatShamir R codec δ (liftM (uniformSalt (U := U) δ)))
      (idealWorldWith (StmtIn := StmtIn) (U := U) (StatefulOracle.ofStateless ambImpl))
      inputRelation
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      (fun Q => ENNReal.ofReal (fullSaltZeroKnowledgeError U δ Q
        (rateBlocks U δ + H) hvzkError bias.total)) :=
  ⟨zkSimulator protocol codec sampler (uniformSalt δ)
      (StatefulOracle.ofStateless ambImpl) viewSimulator,
    fun Q => Reduction.duplexSpongeFiatShamir_zeroKnowledgeWithSimulator_fullSalt protocol codec
      sampler R inputRelation ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
      H hBudget Q⟩

end Interactive.DuplexSponge
