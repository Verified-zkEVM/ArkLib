/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Security.RoundByRound.Tree

/-!
# Round-by-round soundness of generator batching

Several stages of the proof systems on the interaction layer batch many claims into one in the
same way. The verifier draws one seed `σ`, and the output claim is a linear combination of the
input claims with the weights `G σ` of a generator `G` (`CoreDefinitions.Generator`). Examples:

* the generator batching of univariate vanishing claims
  (`VanishingCheck.Univariate.generatorBatch`), with the powers of one field element or any other
  generator (`VanishingCheck.Univariate.isGeneratorBatch_generatorBatch`);
* Spartan's batching of its three row claims (`Spartan.batch`), with the independent generator
  `ρ ↦ ρ` (`CoreDefinitions.independentGenerator`, `Spartan.isGeneratorBatch_batch`);
* the first step of the Sum-check zero-check (`Sumcheck.Summand.drawEqPoint`). It
  batches the claims that a summand vanishes at each point `y` of the Boolean cube, with the eq
  generator `τ ↦ (y ↦ eq(τ, y))` (`CoreDefinitions.eqGenerator`,
  `Sumcheck.Summand.isGeneratorBatch_drawEqPoint`). The same holds for the step of the zero-check
  with Gruen's rounds (`Sumcheck.Summand.isGeneratorBatch_drawEqFactoredPoint`).

This file states the shared property of these stages and proves their round-by-round soundness
once. A stage is a *generator batch* (`Batching.IsGeneratorBatch`) when every false input
claim has a nonzero error vector `v` such that the output claim at a seed `σ` holds only when
`G σ ⬝ᵥ v = 0`. The output claim is then true with at most the probability that the weights of a
uniform seed are orthogonal to `v`. The generator's zero-evasion error bounds this probability,
and it is the round-by-round error of the seed (`Batching.IsGeneratorBatch.rbrSoundness`).

```
-- a generator batch
protocol
  input s, oracles o
  verifier sends challenge σ : S
  output (…), oracles (…)   -- a claim that holds only when G σ ⬝ᵥ v = 0 for a false input
```

## Main definitions

* `Batching.IsGeneratorBatch G stage inputLanguage outputLanguage`: the one-challenge script
  `stage` batches the claims of `inputLanguage` into claims of `outputLanguage` with the weights
  of the generator `G`.

## Main statements

* `Batching.IsGeneratorBatch.rbrSoundness`: a generator batch is round-by-round sound with error
  `ε` at the seed, when the weights of a uniform seed are orthogonal to each fixed nonzero vector
  with probability at most `ε`.
* `Batching.IsGeneratorBatch.rbrSoundness_of_isZeroEvading`: the same with the zero-evasion
  error of a zero-evading generator.

## Implementation notes

* **Any one-challenge script.** The stage is any script on the protocol
  `OracleProtocolSpec.challenge S .done`, with any output statement and oracles and any type of
  prover state. The property reads the stage only through `Choreo.eval` at the seed, the output that
  the verifier computes. A stage with verifier checks is also covered: the property asks that the
  output claim alone forces `G σ ⬝ᵥ v = 0`.
* **The error vector is chosen per claim.** For a vanishing claim on a set `H`, `v` holds the
  values of the polynomials at a point of `H` where one of them is nonzero. For Spartan's row
  claims, `v` is the difference between the claimed and the true row values. For the zero-check,
  `v` holds the values of the summand on the cube.
* **The sampler is uniform.** The theorems use `Choreo.uniformDraw`, which draws the seed with
  `$ᵗ S`. A stage whose statement names its own sampler, such as `Spartan.batchDraw`, rewrites it
  to `uniformDraw` first (`Spartan.uniformDraw_batchProtocolSpec`).
* **Knowledge soundness.** For witness `Unit`, round-by-round knowledge soundness follows by
  `Choreo.rbrKnowledgeSoundness_of_rbrSoundness`.
* **The module's place.** The vanishing checks (`ProofSystem/VanishingCheck`) and Sum-check
  (`ProofSystem/Sumcheck`) can both import this module without importing each other. The framework
  (`ArkLib/Interactive`) does not import the coding-theory library, which defines generators.
  This module therefore lives under `ProofSystem`.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Section 8.3.
* [Setty, S., *Spartan: Efficient and general-purpose zkSNARKs without trusted setup*][spartan],
  full version (ePrint 2019/550): Lemma 4.3 for the eq weights and Lemma 5.1 for the independent
  weights of the row claims.
-/

@[expose] public section

namespace Batching

open scoped ENNReal ProbabilityTheory
open Interactive Interactive.Choreo Interaction OracleComp CoreDefinitions ProbabilityTheory

variable {In Out : OracleBundle} {StmtIn StmtOut P Q S ℓ F : Type} [Fintype ℓ] [Semiring F]

/-- **A generator batch.** The script `stage` has one challenge, a seed `σ : S`. It batches the
claims of `inputLanguage` into claims of `outputLanguage` with the weights of the generator `G`
when every false input claim has an error vector. For a claim `q` outside `inputLanguage`, this
is a nonzero vector `v : ℓ → F` such that the output claim of `stage` at a seed `σ` lies in
`outputLanguage` only when the weights `G σ` are orthogonal to `v`. -/
def IsGeneratorBatch (G : Generator S ℓ F)
    (stage :
      StmtIn → Choreo .oracle (.base In) Out P Q StmtOut (OracleProtocolSpec.challenge S .done))
    (inputLanguage : Set (StmtIn × In.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out)) : Prop :=
  ∀ q ∉ inputLanguage, ∃ v : ℓ → F, v ≠ 0 ∧
    ∀ σ : S, ((stage q.1).eval q.2 ⟨σ, ⟨⟩⟩).2 ∈ outputLanguage → G σ ⬝ᵥ v = 0

namespace IsGeneratorBatch

variable [SampleableType S] {G : Generator S ℓ F}
  {stage :
    StmtIn → Choreo .oracle (.base In) Out P Q StmtOut (OracleProtocolSpec.challenge S .done)}
  {inputLanguage : Set (StmtIn × In.Data)}
  {outputLanguage : Set (OracleVerifier.Output StmtOut Out)}

/-- **Round-by-round soundness of a generator batch**, with error `ε` at the seed. The hypothesis
`hG` bounds by `ε` the probability that the weights `G σ` of a uniform seed are orthogonal to a
fixed nonzero vector. From a false input claim with error vector `v`, the output claim at the seed
`σ` holds only when `G σ ⬝ᵥ v = 0`, which has probability at most `ε`. -/
theorem rbrSoundness (hstage : IsGeneratorBatch G stage inputLanguage outputLanguage)
    {ε : ℝ≥0∞} (hG : ∀ v : ℓ → F, v ≠ 0 → Pr{let σ ← $ᵗ S}[G σ ⬝ᵥ v = 0] ≤ ε) :
    (oracleVerifier stage).rbrSoundness inputLanguage outputLanguage
      ⟨uniformDraw (OracleProtocolSpec.challenge S .done)⟩ (fun _ => ε) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _ fun q hfalse => ?_
  refine .oracleChallenge (fun σ => ((stage q.1).eval q.2 ⟨σ, ⟨⟩⟩).2 ∈ outputLanguage)
    (fun _ => ?_) fun σ => .done fun hbad hacc => hbad ?_
  · obtain ⟨v, hv, horthogonal⟩ := hstage q hfalse
    change Pr{let σ ← $ᵗ S}[((stage q.1).eval q.2 ⟨σ, ⟨⟩⟩).2 ∈ outputLanguage] ≤ ε
    exact (prEvent_mono _ _ _ horthogonal).trans (hG v hv)
  · exact ((oracleVerifier_validAcceptance_iff stage q.1 q.2 _ _).mp hacc).2

/-- **Round-by-round soundness of a generator batch with a zero-evading generator**: the error at
the seed is the zero-evasion error `ε` of `G` (`CoreDefinitions.IsZeroEvadingGenerator.prob_le`).
-/
theorem rbrSoundness_of_isZeroEvading {F : Type} [Field F] {G : Generator S ℓ F}
    {stage :
      StmtIn → Choreo .oracle (.base In) Out P Q StmtOut (OracleProtocolSpec.challenge S .done)}
    (hstage : IsGeneratorBatch G stage inputLanguage outputLanguage) {ε : unitInterval}
    (hG : IsZeroEvadingGenerator G ε) :
    (oracleVerifier stage).rbrSoundness inputLanguage outputLanguage
      ⟨uniformDraw (OracleProtocolSpec.challenge S .done)⟩ (fun _ => ENNReal.ofReal ε) :=
  hstage.rbrSoundness hG.prob_le

end IsGeneratorBatch

end Batching
