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

`Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith` is adapted from [CO25, Theorem 7.1]. If a
reduction over a protocol is honest-verifier zero knowledge, then its duplex-sponge
Fiat–Shamir compilation with a uniform salt is adaptively zero knowledge, with the simulator
`zkSimulator`. The proof goes through the programmed honest game. The first hybrid,
`FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_bound`, bounds the real game against it by
salt guessing and capacity collisions. The second,
`SecondHybrid.programmedHonestGame_tv_zkSimExp_le`, bounds it against the simulated game by the
honest-verifier simulation error and the decoder bias.

## Main results

* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith`: the first-block salt estimate.
* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_of_chooserBound`: chooser-only form
  without bounding the distinguisher's second stage.
* `Reduction.duplexSpongeFiatShamir_zeroKnowledge`: existential `NARG.zeroKnowledge` corollary
  with one `Q`-independent simulator.
* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_firstMessageBound` and
  `Reduction.duplexSpongeFiatShamir_zeroKnowledge_firstMessageBound`: the empty-salt estimate
  when the honest first prover message has bounded point probabilities.
* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_fullSalt` and
  `Reduction.duplexSpongeFiatShamir_zeroKnowledge_fullSalt`: the smaller of the first-block
  and full-salt estimates, using the same simulator.

## Paper errata resolved

* **Decoder-bias sum (`Σ ε_bias`):** [CO25, Theorem 7.1] prints the maximum round bias
  `max_i ε_i`, whereas [CO25, Claim 7.10] proves the sum over rounds (and the maximum is
  refuted by `k` rounds of `Σ → {0, 1}` with `|Σ| = 3` and bias `1/6`, whose TV distance from
  `k` fair bits tends to `1`). Here `bias.total` sums the allowances along every path.
* **First-hybrid collision term ([CO25, Claim 7.6]):** The paper prints
  `(t_p + t_p⁻¹) · L_V / |Σ|^{r+c}`, which vanishes at `Q = 0` (refuted by an `R = C = 1`
  bit squeeze never outputting `0001` vs probability `1/16` under independent blocks). The
  collision term here is `H (2Q + H) / |U|^C` (with `H = ⌈δ / R⌉ + B` covering the honest
  prover's permutation calls including salt absorption).
* **Multi-block salt guessing ([CO25, Claim 7.7, Case 2]):** The paper claims salt-guessing
  error `Q / |Σ|^{min{δ, c}}` without a capacity-collision term, treating multi-block salt
  chains as if each adversary query could match at most one full salt. Two provable bounds
  are formalized here: the first-block estimate
  `min 1 (Q / |U|^(min δ R) + H (2Q + H) / |U|^C)` (`duplexSpongeFiatShamir_zeroKnowledgeWith`)
  and the full-salt estimate `min 1 (Q / |U|^δ + (Q + H)^2 / |U|^C)` via `CapacityForest`,
  combined as their minimum in `duplexSpongeFiatShamir_zeroKnowledgeWith_fullSalt` (since
  `Q / |U|^δ ≤ Q / |U|^(min δ C)`, CO25's salt exponent holds once the capacity-collision
  term is included).
* **`ProgramBlocks` ([CO25, §7.2]):** When `R` divides `ℓ_V(i)`, step 4 in the paper samples
  an extra padding block and step 7 sets the squeeze cursor to `ℓ_V(i) mod R = 0`,
  contradicting [CO25, Construction 3.3]. Here `Simulator.programBlocks` handles full blocks
  directly and keeps cursor tracking aligned with the sponge.

## Scope restrictions

* **Stateless ambient oracle (`StatefulOracle.ofStateless ambImpl`):** The honest-verifier view
  is sampled in a freshly initialized world, while the compiled prover shares the world with the
  distinguisher, so ambient state written by the distinguisher could separate the two. This
  excludes stateful or programmable ambient random-oracle IOPs (such as BCS, WHIR, or leanVM).
* **Single-proof adaptive zero knowledge:** `NARG.zeroKnowledgeWith` covers a single compiled
  proof rather than multi-proof adaptive games (such as EUF-CMA signatures).
* **Concrete non-asymptotic setting:** Fixed configuration (not asymptotic in a security
  parameter), uniform salt and uniform decoder preimage sampling, `NondegenerateRounds` +
  `Codec.HasHonestBudget`, and only chooser permutation queries (`Q`) charged in the bound.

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

/-- The zero-knowledge error of the compiler: the salt-guessing and capacity-collision terms
for `Q` chooser queries and an honest budget of `H` permutation calls, capped at one, plus the
honest-verifier simulation error and the total decoder bias. Noncomputable because it is a real
number. -/
noncomputable def zeroKnowledgeError (U : Type) [SpongeSize U] [Fintype U] (δ Q H : Nat)
    (hvzkError bias : ℝ≥0) : ℝ :=
  min 1 ((Q : ℝ) / (Fintype.card U : ℝ) ^ (min δ (SpongeSize.R U)) +
    ((H * (2 * Q + H) : ℕ) : ℝ) / (Fintype.card U : ℝ) ^ (SpongeSize.C U)) +
    hvzkError + bias

/-- Chooser-only form of `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith`: the distinguisher's
second stage may make arbitrarily many permutation queries after receiving the proof, and only
the chooser's `Q` public permutation queries enter the error bound. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_of_chooserBound
    {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut Output : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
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
  have htri := (discreteTVDist.triangle _ _ _).trans (add_le_add hfirst hsecond)
  unfold zeroKnowledgeError
  rcases le_total 1 ((Q : ℝ) / (Fintype.card U : ℝ) ^ (min δ (SpongeSize.R U)) +
    (((rateBlocks U δ + H) *
      (2 * Q + (rateBlocks U δ + H)) : ℕ) : ℝ) /
      (Fintype.card U : ℝ) ^ (SpongeSize.C U)) with hle | hle
  · rw [min_eq_left hle]
    have hone := discreteTVDist.le_one
      (zkRealExp (Reduction.duplexSpongeFiatShamir R codec δ
        (liftM (uniformSalt (U := U) δ))) (idealWorldWith world).toStatefulOracle adv)
      (zkSimExp (idealWorldWith world)
        (zkSimulator protocol codec sampler (uniformSalt (U := U) δ) world
          viewSimulator) adv)
    have h0 : (0 : ℝ) ≤ hvzkError + bias.total :=
      add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    linarith
  · rw [min_eq_right hle]
    linarith

/-- **Adaptive zero knowledge of duplex-sponge Fiat–Shamir**, adapted from [CO25, Theorem 7.1].
Assume a stateless ambient world `ambImpl`, an honest-verifier simulator `viewSimulator` with
error `hvzkError`, a decoder-bias bound `bias` covering every path, a challenge sampler drawing
uniform decoder preimages, a nondegenerate protocol, and a codec walk budget `H`. The compiled
reduction with a uniform salt of length `δ` is zero knowledge with
simulator `zkSimulator`, against every distinguisher whose chooser, and whose chooser followed
by its second stage, make at most `Q` public permutation queries, forward or inverse. The error is
`zeroKnowledgeError U δ Q (rateBlocks U δ + H) hvzkError bias.total`. The cost uses only the
chooser's queries. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat) (hBudget : Codec.HasHonestBudget protocol codec H) (Q : Nat) :
    NARG.zeroKnowledgeWith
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
      (Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_of_chooserBound protocol codec sampler
        R inputRelation ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
        H hBudget Q adv hbound.1)

/-- Existential adaptive zero knowledge (`NARG.zeroKnowledge`), matching [CO25, Definition 7.4]:
the single simulator `zkSimulator` meets `zeroKnowledgeError` at every query budget `Q`. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledge {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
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
    fun Q => Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith protocol codec sampler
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
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_firstMessageBound
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat) (hBudget : Codec.HasHonestBudget protocol codec H)
    (Q : Nat) (μ : ℝ≥0)
    (hμ : FirstMessageProbabilityBound R inputRelation ambImpl μ) :
    NARG.zeroKnowledgeWith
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
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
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
    fun Q => Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_firstMessageBound codec sampler
      R inputRelation ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
      H hBudget Q μ hμ⟩

end FirstMessage

/-- The smaller of the first-block and full-salt adaptive zero-knowledge bounds.
Here `H` includes the permutation calls for absorbing the salt. -/
noncomputable def fullSaltZeroKnowledgeError (U : Type) [SpongeSize U] [Fintype U]
    (δ Q H : Nat) (hvzkError bias : ℝ≥0) : ℝ :=
  min (zeroKnowledgeError U δ Q H hvzkError bias)
    (min 1 ((Q : ℝ) / (Fintype.card U : ℝ) ^ δ + ((Q + H : ℕ) : ℝ) ^ 2 /
      (Fintype.card U : ℝ) ^ (SpongeSize.C U)) + hvzkError + bias)

/-- Adaptive zero knowledge with the full-salt bound. On a collision-free chooser trace,
each old permutation input that can be replayed at the first programmed squeeze determines
at most one salt. The resulting bound can improve the first-block estimate when the salt
spans multiple rate blocks. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_fullSalt
    {δ : Nat} (protocol : ProtocolSpec)
    (codec : Codec protocol U) (sampler : ChallengeSampler protocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient protocol StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator ambient StmtIn protocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PathBias protocol codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds protocol codec)
    (H : Nat) (hBudget : Codec.HasHonestBudget protocol codec H) (Q : Nat) :
    NARG.zeroKnowledgeWith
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
  refine le_min (Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith protocol codec sampler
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
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation viewSimulator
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
    fun Q => Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_fullSalt protocol codec sampler
      R inputRelation ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
      H hBudget Q⟩

end Interactive.DuplexSponge
