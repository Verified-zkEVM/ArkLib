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
reduction over a static schedule is honest-verifier zero knowledge, then its duplex-sponge
Fiat–Shamir compilation with a uniform salt is adaptively zero knowledge, with the simulator
`zkSimulator`. The proof goes through the programmed honest game. The first hybrid,
`FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_bound`, bounds the real game against it by
salt guessing and capacity collisions. The second,
`SecondHybrid.programmedHonestGame_tv_zkSimExp_le`, bounds it against the simulated game by the
honest-verifier simulation error and the decoder bias.

## Main results

* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith`: the first-block salt estimate.
* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_firstMessageBound`: the empty-salt
  estimate when the honest first prover message has bounded point probabilities.
* `Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith_fullSalt`: the smaller of the
  first-block and full-salt estimates, using the same simulator.

## Differences from [CO25, Theorem 7.1]

* The ambient world is stateless, `StatefulOracle.ofStateless ambImpl`. The honest-verifier view
  is sampled in a freshly initialized world, while the compiled prover shares the world with the
  distinguisher, so ambient state written by the distinguisher could separate the two.
* The error is `min 1 (Q / |U|^(min δ R) + H (2Q + H) / |U|^C) + ε_HVZK + Σ ε_bias`, where `Q`
  bounds the chooser's forward and inverse permutation queries and
  `H = ⌈δ / R⌉ + Σ ⌈ℓᵢ / R⌉` is the honest prover's permutation budget over the encoded lengths
  `ℓᵢ` of all positions, prover messages and challenges.
* The salt term has exponent `min δ R`: a salt-prefix hit fixes the salt symbols absorbed in the
  first rate block.
* The capacity term is quadratic in the honest budget, which counts the permutation calls for the
  salt and for every move of the schedule.
* The decoder term is the sum of the per-position biases.
* Only the chooser's permutation queries enter the error. Hash queries, ambient queries and
  private coins are not counted.
* The statement fixes one configuration; it is not asymptotic in a security parameter.
* The salt is uniform, and the simulator's challenge sampler draws uniform decoder preimages.
* The schedule satisfies `NondegenerateRounds`, and every encoded length depends only on its
  position (`Codec.HasSizes`).

## References

* [Chiesa, A. and Orrù, M., *A Fiat–Shamir Transformation From Duplex Sponges*][CO25]
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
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

/-- **Adaptive zero knowledge of duplex-sponge Fiat–Shamir**, adapted from [CO25, Theorem 7.1].
Assume a stateless ambient world `ambImpl`, an honest-verifier simulator `viewSimulator` with
error `hvzkError`, per-position decoder biases `bias`, a challenge sampler drawing uniform decoder
preimages, a nondegenerate schedule, and encoded lengths `sizes` that depend only on the
position. Then the compiled reduction with a uniform salt of length `δ` is zero knowledge, with
simulator `zkSimulator`, against every distinguisher whose chooser, and whose chooser followed
by its second stage, make at most `Q` public permutation queries, forward or inverse. The error is
`zeroKnowledgeError U δ Q H hvzkError bias.total` with
`H = rateBlocks U δ + honestBudget U schedule sizes`; only the chooser's queries enter it. -/
theorem Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U) (sampler : ChallengeSampler schedule.toProtocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles schedule.toProtocol c)]
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    (inputRelation : PromiseRelation StmtIn)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator StmtIn schedule.toProtocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation witness viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PositionBias schedule codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds schedule codec)
    (sizes : schedule.Sizes) (hsizes : Codec.HasSizes schedule codec sizes) (Q : Nat) :
    NARG.zeroKnowledgeWith
      (Reduction.duplexSpongeFiatShamir schedule R codec δ (liftM (uniformSalt (U := U) δ)))
      (idealWorldWith (StmtIn := StmtIn) (U := U) (StatefulOracle.ofStateless ambImpl))
      inputRelation witness
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q (zkSimulator schedule.toProtocol codec sampler (uniformSalt δ)
        (StatefulOracle.ofStateless ambImpl) viewSimulator)
      (ENNReal.ofReal (zeroKnowledgeError U δ Q
        (rateBlocks U δ + honestBudget U schedule sizes) hvzkError bias.total)) := by
  intro Output adv hbound
  apply ENNReal.ofReal_le_ofReal
  let world := StatefulOracle.ofStateless (spec := ambient) ambImpl
  have hfirst := FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_bound schedule codec
    R witness adv world Q (rateBlocks U δ + honestBudget U schedule sizes) hbound.1
    fun stmt wit => HonestBudget.runProverFromStartTagged_bound schedule codec sizes hsizes
      _ stmt (R.prover stmt wit)
  have hsecond := SecondHybrid.programmedHonestGame_tv_zkSimExp_le schedule codec sampler
    R witness adv ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
  have htri := (discreteTVDist.triangle _ _ _).trans (add_le_add hfirst hsecond)
  unfold zeroKnowledgeError
  rcases le_total 1 ((Q : ℝ) / (Fintype.card U : ℝ) ^ (min δ (SpongeSize.R U)) +
    (((rateBlocks U δ + honestBudget U schedule sizes) *
      (2 * Q + (rateBlocks U δ + honestBudget U schedule sizes)) : ℕ) : ℝ) /
      (Fintype.card U : ℝ) ^ (SpongeSize.C U)) with hle | hle
  · rw [min_eq_left hle]
    have hone := discreteTVDist.le_one
      (zkRealExp (Reduction.duplexSpongeFiatShamir schedule R codec δ
        (liftM (uniformSalt (U := U) δ))) (idealWorldWith world).toStatefulOracle witness adv)
      (zkSimExp (idealWorldWith world)
        (zkSimulator schedule.toProtocol codec sampler (uniformSalt (U := U) δ) world
          viewSimulator) adv)
    have h0 : (0 : ℝ) ≤ hvzkError + bias.total :=
      add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    linarith
  · rw [min_eq_right hle]
    linarith

section FirstMessage

variable {X : Type} {tail : StaticProtocol}

local notation "schedule" => StaticProtocol.message X tail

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
    (codec : Codec (schedule).toProtocol U) (sampler : ChallengeSampler (schedule).toProtocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles (schedule).toProtocol c)]
    {WitIn : StmtIn → Type} {StmtOut : Path (schedule).toProtocol → Type}
    {ProverOut : Transcript plainRoles (schedule).toProtocol → Type}
    (R : Interactive.Reduction ambient (schedule).toProtocol StmtIn WitIn StmtOut ProverOut)
    (inputRelation : PromiseRelation StmtIn)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator StmtIn (schedule).toProtocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation witness viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PositionBias schedule codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds schedule codec)
    (hPositive : ∀ node, 0 < codec.challengeSize node)
    (sizes : (schedule).Sizes) (hsizes : Codec.HasSizes schedule codec sizes)
    (Q : Nat) (μ : ℝ≥0)
    (hμ : FirstMessageProbabilityBound R inputRelation witness ambImpl μ) :
    NARG.zeroKnowledgeWith
      (Reduction.duplexSpongeFiatShamir schedule R codec 0 (liftM (uniformSalt (U := U) 0)))
      (idealWorldWith (StmtIn := StmtIn) (U := U) (StatefulOracle.ofStateless ambImpl))
      inputRelation witness
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q (zkSimulator (schedule).toProtocol codec sampler (uniformSalt 0)
        (StatefulOracle.ofStateless ambImpl) viewSimulator)
      (ENNReal.ofReal (firstMessageZeroKnowledgeError U Q (honestBudget U schedule sizes)
        μ hvzkError bias.total)) := by
  intro Output adv hbound
  apply ENNReal.ofReal_le_ofReal
  have hzero : rateBlocks U 0 = 0 := by
    unfold rateBlocks
    have hrate := SpongeSize.R_pos U
    exact Nat.div_eq_of_lt (by omega)
  have hfirst := FirstHybridBound.zkRealExp_tv_programmedHonestGame_le_entropy
    tail codec hrounds hPositive R witness adv ambImpl Q (honestBudget U schedule sizes) μ
    hbound.1 (fun stmt wit => by
      simpa only [hzero, zero_add] using
        HonestBudget.runProverFromStartTagged_bound schedule codec sizes hsizes
          (liftM (uniformSalt (U := U) 0)) stmt (R.prover stmt wit)) hμ
  have hsecond := SecondHybrid.programmedHonestGame_tv_zkSimExp_le schedule codec sampler
    R witness adv ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
  have h := (discreteTVDist.triangle _ _ _).trans (add_le_add hfirst hsecond)
  simpa only [firstMessageZeroKnowledgeError, add_assoc] using h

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
    {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U) (sampler : ChallengeSampler schedule.toProtocol codec)
    [∀ c, SampleableType (challengeSpec plainRoles schedule.toProtocol c)]
    {WitIn : StmtIn → Type} {StmtOut : Path schedule.toProtocol → Type}
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (R : Interactive.Reduction ambient schedule.toProtocol StmtIn WitIn StmtOut ProverOut)
    (inputRelation : PromiseRelation StmtIn)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (ambImpl : QueryImpl ambient ProbComp)
    (viewSimulator : HonestVerifierSimulator StmtIn schedule.toProtocol) (hvzkError : ℝ≥0)
    (hvzk : R.hvzkWith (StatefulOracle.ofStateless ambImpl) inputRelation witness viewSimulator
      (fun _ => (hvzkError : ℝ≥0∞)))
    [SampleableType U] (bias : Codec.PositionBias schedule codec)
    (hsampler : ProgrammedHonestSponge.SamplesUniformPreimages codec sampler)
    (hrounds : NondegenerateRounds schedule codec)
    (sizes : schedule.Sizes) (hsizes : Codec.HasSizes schedule codec sizes) (Q : Nat) :
    NARG.zeroKnowledgeWith
      (Reduction.duplexSpongeFiatShamir schedule R codec δ (liftM (uniformSalt (U := U) δ)))
      (idealWorldWith (StmtIn := StmtIn) (U := U) (StatefulOracle.ofStateless ambImpl))
      inputRelation witness
      (fun q => publicPermutationQuery (ambient := ambient) (StmtIn := StmtIn) (U := U) q = true)
      Q (zkSimulator schedule.toProtocol codec sampler (uniformSalt δ)
        (StatefulOracle.ofStateless ambImpl) viewSimulator)
      (ENNReal.ofReal (fullSaltZeroKnowledgeError U δ Q
        (rateBlocks U δ + honestBudget U schedule sizes) hvzkError bias.total)) := by
  intro Output adv hbound
  rw [fullSaltZeroKnowledgeError, ENNReal.ofReal_min]
  refine le_min (Reduction.duplexSpongeFiatShamir_zeroKnowledgeWith schedule codec sampler
    R inputRelation witness ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
    sizes hsizes Q Output adv hbound) ?_
  apply ENNReal.ofReal_le_ofReal
  have hfirst := FullSaltBound.zkRealExp_tv_programmedHonestGame_le_fullSalt
    schedule codec R witness adv (StatefulOracle.ofStateless ambImpl)
    Q (rateBlocks U δ + honestBudget U schedule sizes) hbound.1
    (fun stmt wit => HonestBudget.runProverFromStartTagged_bound schedule codec sizes hsizes
      (liftM (uniformSalt (U := U) δ)) stmt (R.prover stmt wit))
  have hsecond := SecondHybrid.programmedHonestGame_tv_zkSimExp_le schedule codec sampler
    R witness adv ambImpl viewSimulator hvzkError hvzk bias hsampler hrounds
  have h := (discreteTVDist.triangle _ _ _).trans (add_le_add hfirst hsecond)
  simpa only [add_assoc] using h

end Interactive.DuplexSponge
