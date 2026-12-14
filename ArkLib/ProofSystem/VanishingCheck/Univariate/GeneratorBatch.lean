/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.VanishingCheck.Univariate.Residual
public import ArkLib.ProofSystem.Batching.Generator
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Knowledge

/-!
# Generator batching of vanishing claims

This file batches univariate residual claims: claims that polynomials of degree at most `d` over
a field `F` vanish on a finite set `H`. The zero test takes `H` to be the points `D.points` of a
finite domain `D`. Any finite domain works, and the roots of unity are the main example.

Generator batching reduces `k` claims that polynomials vanish on `H` to one such claim. The
statement `s` and the data `o` of the input oracles determine the polynomials `polys i s o`, for
`i < k`. The verifier draws a seed `σ` and outputs the claim that the batch
`∑ i, G σ i • polys i s o` vanishes on `H`, where `G` is a generator. Written in the `protocol`
notation, the stage reads

```
-- generatorBatch G polys B hB
protocol
  input s, oracles o
  verifier sends challenge σ : S
  output (s, σ), oracles o
```

The stage makes no checks and keeps the input oracles. The output claim is about the residual `B`
over the statement `(s, σ)`. The hypothesis `hB` states that the polynomial of `B` at `(s, σ)` is
the batch. `B` carries the verifier's evaluator for the batch, which the zero test
(`VanishingCheck.Univariate.zeroTest`) runs. `Residual.ofBatch G R` builds `B` from `k`
residuals. A protocol with a cheaper evaluator, such as PLONK, passes its own.

If every polynomial vanishes on `H`, so does every batch (`generatorBatch_perfectlyComplete`).
Suppose instead that some polynomial does not, and let `x` be a point of `H` where the
polynomials are not all zero. The batch vanishes on `H` only for a seed whose weights are
orthogonal to the values of the polynomials at `x`. The stage is therefore a generator batch in the
sense of `Batching.IsGeneratorBatch`, with the values at `x` as the error vector
(`isGeneratorBatch_generatorBatch`). A generator bounds the probability of that event for every
nonzero vector of values, and `Batching.IsGeneratorBatch.rbrSoundness` makes this bound the error
of the seed (`generatorBatch_rbrSoundness`). For the powers `1, α, …, α ^ (k - 1)` of a uniform
field element, the error is `(k - 1) / |F|` (`powerBatch_rbrSoundness`).

## Main definitions

* `VanishingCheck.Univariate.familyLanguage polys H`: the claims where every polynomial `polys i`
  vanishes on `H`.
* `VanishingCheck.Univariate.generatorBatch G polys B hB`: the batching stage, as a `Choreo`
  script.
* `VanishingCheck.Univariate.powerBatch polys B hB`: the batching stage with the powers of a field
  element.

## Main statements

* `VanishingCheck.Univariate.generatorBatch_perfectlyComplete`: from claims in
  `familyLanguage polys H`, the stage outputs a claim in `B.language H`.
* `VanishingCheck.Univariate.isGeneratorBatch_generatorBatch`: the stage is a generator batch
  from `familyLanguage polys H` to `B.language H`.
* `VanishingCheck.Univariate.generatorBatch_rbrSoundness`: round-by-round soundness with error
  `ε` at the seed, for a generator whose weights are orthogonal to each nonzero vector with
  probability at most `ε`.
* `VanishingCheck.Univariate.generatorBatch_rbrSoundness_of_isZeroEvading`: the same for a
  zero-evading generator.
* `VanishingCheck.Univariate.powerBatch_rbrSoundness`: round-by-round soundness of power
  batching, with error `(k - 1) / |F|`.
* `VanishingCheck.Univariate.generatorBatch_rbrKnowledgeSoundness`: round-by-round knowledge
  soundness, with witness `Unit`.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Section 8.3. There the
  verifier combines the gate and permutation identities with the powers of a challenge `α`.
-/

@[expose] public section

namespace VanishingCheck.Univariate

open scoped ENNReal ProbabilityTheory Interactive.Choreo.ProtocolNotation
open CompPoly Interactive Interactive.Choreo Interaction OracleComp

variable {F : Type} [Field F] [DecidableEq F] {Stmt S : Type} {In : OracleBundle} {d k : ℕ}

/-- **The claims of a family of vanishing polynomials.** A claim is a statement `s` with oracle
data `o`. It lies in the language when every polynomial `polys i s o` is zero at every point of
the finite set `H`. -/
def familyLanguage (polys : Fin k → Stmt → In.Data → CPolynomial.DegreeLT F (d + 1))
    (H : Finset F) : Set (Stmt × In.Data) :=
  {q | ∀ i, Polynomial.ZeroOn H (polys i q.1 q.2).1.toPoly}

/-- **Generator batching**, as a `Choreo` script on a statement `s` with input oracles `o`. The
only message is the verifier's seed `σ : S`. The prover sends nothing, and the verifier makes no
checks. The stage outputs the statement `(s, σ)` and forwards the input oracles `o` unchanged. The
output claim is that the residual `B` at statement `(s, σ)` vanishes on the set `H` of the
languages. The hypothesis `hB` states that the polynomial of `B` at `(s, σ)` is the batch
`∑ i, G σ i • polys i s o`. The theorems about the stage read `G`, `polys` and `B` through its
languages (`generatorBatch_rbrSoundness`). -/
def generatorBatch (G : CoreDefinitions.Generator S (Fin k) F)
    (polys : Fin k → Stmt → In.Data → CPolynomial.DegreeLT F (d + 1))
    (B : Residual F (Stmt × S) In d)
    (_hB : ∀ s σ o, (B.poly (s, σ) o).1.toPoly = ∑ i, G σ i • (polys i s o).1.toPoly) :
    Stmt → Choreo .oracle (.base In) In Unit Unit (Stmt × S)
      (OracleProtocolSpec.challenge S .done) :=
  protocol
    input s, oracles o
    verifier sends challenge σ : S
    output (s, σ), oracles o

/-- **Batching with the powers** `1, α, …, α ^ (k - 1)` of one field element `α`, the seed. -/
abbrev powerBatch (polys : Fin k → Stmt → In.Data → CPolynomial.DegreeLT F (d + 1))
    (B : Residual F (Stmt × F) In d)
    (hB : ∀ s α o, (B.poly (s, α) o).1.toPoly =
      ∑ i, CoreDefinitions.powerBatchGenerator F k α i • (polys i s o).1.toPoly) :=
  generatorBatch (CoreDefinitions.powerBatchGenerator F k) polys B hB

section Stage

variable (G : CoreDefinitions.Generator S (Fin k) F)
  (polys : Fin k → Stmt → In.Data → CPolynomial.DegreeLT F (d + 1))
  (B : Residual F (Stmt × S) In d)
  (hB : ∀ s σ o, (B.poly (s, σ) o).1.toPoly = ∑ i, G σ i • (polys i s o).1.toPoly)

/-- On the seed `σ`, generator batching makes no checks and outputs the statement `(s, σ)` with
the input oracle data `o`. -/
@[simp]
theorem eval_generatorBatch (s : Stmt) (o : In.Data) (σ : S) :
    (generatorBatch G polys B hB s).eval o ⟨σ, ⟨⟩⟩ = ([], (s, σ), o) :=
  rfl

/-- **Perfect completeness of generator batching** on a finite set `H`. Take a claim where every
polynomial `polys i` vanishes on `H`. Every honest run accepts, and the output claim lies in
`B.language H` for every seed. The batch of polynomials that vanish on `H` vanishes on `H`
(`Polynomial.zeroOn_generatorBatch`). -/
theorem generatorBatch_perfectlyComplete (H : Finset F) :
    PerfectlyComplete (generatorBatch G polys B hB) {x | x.1 ∈ familyLanguage polys H}
      {x | x.1 ∈ B.language H} := by
  rintro ⟨s, o⟩ w hrel obs hobs
  simp only [Choreo.jointRun, generatorBatch, Choreo.withInputOracles,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, pure_bind, simulateQ_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hobs
  obtain ⟨σ, -, rfl⟩ := hobs
  refine ⟨rfl, ?_⟩
  change Polynomial.ZeroOn H (B.poly (s, σ) o).1.toPoly
  rw [hB]
  exact Polynomial.zeroOn_generatorBatch hrel (G σ)

/-- **Generator batching is a generator batch** (`Batching.IsGeneratorBatch`) from the claims of
`familyLanguage polys H` to those of `B.language H`. Suppose some polynomial `polys i` does not
vanish at a point `x` of `H`. The error vector holds the values of the polynomials at `x`. The
batch with the weights `G σ` vanishes on `H` only if `G σ` is orthogonal to it
(`Polynomial.exists_ne_zero_forall_zeroOn_generatorBatch_dotProduct`). -/
theorem isGeneratorBatch_generatorBatch (H : Finset F) :
    Batching.IsGeneratorBatch G (generatorBatch G polys B hB) (familyLanguage polys H)
      (B.language H) := by
  rintro ⟨s, o⟩ hfalse
  obtain ⟨v, hv, horthogonal⟩ :=
    Polynomial.exists_ne_zero_forall_zeroOn_generatorBatch_dotProduct hfalse
  refine ⟨v, hv, fun σ hσ => horthogonal (G σ) ?_⟩
  change Polynomial.ZeroOn H (B.poly (s, σ) o).1.toPoly at hσ
  rwa [hB] at hσ

/-- **Round-by-round soundness of generator batching** on a finite set `H`, with error `ε` at the
seed. The hypothesis `hG` bounds by `ε` the probability that the weights `G σ` of a uniform seed
are orthogonal to a fixed nonzero vector. Suppose some polynomial `polys i` does not vanish at a
point `x` of `H`. The batch vanishes on `H` only if `G σ` is orthogonal to the nonzero vector of
values at `x` (`isGeneratorBatch_generatorBatch`), which has probability at most `ε`
(`Batching.IsGeneratorBatch.rbrSoundness`). The seed type needs only a uniform sampler. -/
theorem generatorBatch_rbrSoundness [SampleableType S] (H : Finset F) {ε : ℝ≥0∞}
    (hG : ∀ v : Fin k → F, v ≠ 0 → Pr{let σ ← $ᵗ S}[G σ ⬝ᵥ v = 0] ≤ ε) :
    (oracleVerifier (generatorBatch G polys B hB)).rbrSoundness (familyLanguage polys H)
      (B.language H) ⟨uniformDraw (OracleProtocolSpec.challenge S .done)⟩ (fun _ => ε) :=
  (isGeneratorBatch_generatorBatch G polys B hB H).rbrSoundness hG

/-- **Round-by-round soundness of generator batching with a zero-evading generator**: the error
at the seed is the zero-evasion error `ε` of `G`
(`Batching.IsGeneratorBatch.rbrSoundness_of_isZeroEvading`). -/
theorem generatorBatch_rbrSoundness_of_isZeroEvading [SampleableType S] (H : Finset F)
    {ε : unitInterval} (hG : CoreDefinitions.IsZeroEvadingGenerator G ε) :
    (oracleVerifier (generatorBatch G polys B hB)).rbrSoundness (familyLanguage polys H)
      (B.language H) ⟨uniformDraw (OracleProtocolSpec.challenge S .done)⟩
      (fun _ => ENNReal.ofReal ε) :=
  (isGeneratorBatch_generatorBatch G polys B hB H).rbrSoundness_of_isZeroEvading hG

/-- **Round-by-round knowledge soundness of generator batching**, with witness `Unit` and the
error `ε` of `generatorBatch_rbrSoundness` at the seed. The input relation holds at `(q, ())` when
`q ∈ familyLanguage polys H`, and a valid output is a claim in `B.language H`. The extractor
returns `()` (`Choreo.rbrKnowledgeSoundness_of_rbrSoundness`). -/
theorem generatorBatch_rbrKnowledgeSoundness [SampleableType S] (H : Finset F) {ε : ℝ≥0∞}
    (hG : ∀ v : Fin k → F, v ≠ 0 → Pr{let σ ← $ᵗ S}[G σ ⬝ᵥ v = 0] ≤ ε) :
    (oracleVerifier (generatorBatch G polys B hB)).rbrKnowledgeSoundnessOfNodes
      (fun q (_ : Unit) => q ∈ familyLanguage polys H)
      (fun _ _ out (_ : Unit) => out ∈ B.language H)
      ⟨uniformDraw (OracleProtocolSpec.challenge S .done)⟩ (fun _ => ε) :=
  rbrKnowledgeSoundness_of_rbrSoundness (generatorBatch_rbrSoundness G polys B hB H hG)

end Stage

/-- **Round-by-round soundness of power batching** on a finite set `H`, with error
`(k - 1) / |F|` at the seed `α`. A nonzero vector `v` is orthogonal to `1, α, …, α ^ (k - 1)`
exactly when `α` is a root of the polynomial with coefficients `v`. That polynomial is nonzero and
has degree less than `k` (`prob_dotProduct_powerBatchGenerator_eq_zero_le`). -/
theorem powerBatch_rbrSoundness [Fintype F] [SampleableType F]
    (polys : Fin k → Stmt → In.Data → CPolynomial.DegreeLT F (d + 1))
    (B : Residual F (Stmt × F) In d)
    (hB : ∀ s α o, (B.poly (s, α) o).1.toPoly =
      ∑ i, CoreDefinitions.powerBatchGenerator F k α i • (polys i s o).1.toPoly)
    (H : Finset F) :
    (oracleVerifier (powerBatch polys B hB)).rbrSoundness (familyLanguage polys H)
      (B.language H) ⟨uniformDraw (OracleProtocolSpec.challenge F .done)⟩
      (fun _ => ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  generatorBatch_rbrSoundness _ polys B hB H
    CoreDefinitions.prob_dotProduct_powerBatchGenerator_eq_zero_le

end VanishingCheck.Univariate
