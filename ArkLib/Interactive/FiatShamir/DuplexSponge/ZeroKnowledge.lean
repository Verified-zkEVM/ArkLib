/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.FirstHybridBound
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

end Interactive.DuplexSponge
