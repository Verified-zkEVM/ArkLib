/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.FoldingBlockFactor
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge
public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness

/-!
# Knowledge soundness of Binary Basefold

This file proves that the evaluation IOP of Binary Basefold, `basefold` ([DP24],
Construction 4.12), is knowledge sound, with the error of [DP24] in closed form. Numbered
references are to the May 2026 revision of [DP24] (ePrint 2024/504).

With `ℓ = ϑ(k + 1)` Sum-check rounds in `k + 1` blocks of `ϑ` rounds, rate `R` and `γ` query
repetitions, the error is

  `2ℓ / |L| + ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L| + (1/2 + 1/(2 · 2^R))^γ`.

The first term is the Sum-check error, the bound at the end of the proof of [DP24],
Theorem 4.17. The second is the folding error: [DP24], Proposition 4.21, bounds the folding error
of each block, and the proof of Proposition 4.23 sums these bounds as a geometric series. The
third is the query error of [DP24], Proposition 4.24.

`basefold_rbrKnowledgeSoundness` (in `Knowledge.lean`) proves round-by-round knowledge soundness
with the errors `basefoldKnowledgeError`, and `sum_challengeNodesOn_basefoldKnowledgeError_le`
bounds their sum along a run, block by block. This file bounds that sum by the closed form, and
`OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le` turns round-by-round
knowledge soundness into knowledge soundness with the closed-form error.

## Main definitions

* `closedFormKnowledgeError L ϑ k R γ`: the closed-form error
  `2ℓ / |L| + ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L| + (1/2 + 1/(2 · 2^R))^γ`, with `ℓ = ϑ(k + 1)`.

## Main statements

* `sum_foldingError_le`: the folding errors of the blocks sum to at most
  `ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L|`.
* `sum_challengeNodesOn_basefoldKnowledgeError_le_closedForm`: along every run, the errors
  `basefoldKnowledgeError` sum to at most `closedFormKnowledgeError`.
* `basefold_nonAdaptiveKnowledgeSoundness`: the verifier of `basefold` is knowledge sound from
  `knowledgeRel` with error `closedFormKnowledgeError`, for every output decoder.
* `basefold_nonAdaptiveKnowledgeSoundness_unit`: the same with the unit decoder, which covers
  every accepting run.

## Implementation notes

* **The same formula as the legacy bound.** `closedFormKnowledgeError L ϑ k R γ` is the legacy
  `concreteBinaryBasefoldKnowledgeError L ℓ R ϑ γ` at `ℓ = ϑ(k + 1)`, term by term. It is defined
  in `ℝ≥0`, where `norm_num` evaluates it, and the theorems use its coercion to `ℝ≥0∞`.
* **The extractor.** The knowledge state function of `basefold_rbrKnowledgeSoundness` decodes
  the input word by choice (`decodeCommitment`), so the straight-line extractor that
  `basefold_nonAdaptiveKnowledgeSoundness` asserts to exist is not computable. This file
  therefore states no version with a named extractor.
* **The game.** The theorems prove ArkLib's non-adaptive knowledge soundness game for the
  evaluation IOP, with the error of the security proof of [DP24]. [DP24], Definition 2.9, defines
  security of the commitment scheme with a stronger game, in which an efficient emulator outputs
  the committed polynomial after the commitment and before the verifier samples the evaluation
  point. This file does not prove that game.
* **Citations.** `closedFormKnowledgeError` and `basefold_nonAdaptiveKnowledgeSoundness` follow
  [DP24], Theorem 4.17; `sum_foldingError_le` is the geometric series of [DP24], Proposition 4.23.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Interactive Interactive.Choreo
open PFunctor FreeM
open scoped NNReal ENNReal

variable {L : Type} [Field L] [Fintype L]

/-! ### The closed-form error -/

section ClosedForm

variable (L) in
/-- **The knowledge error of Binary Basefold in closed form.** With
`ℓ = ϑ(k + 1)` Sum-check rounds, rate `R` and `γ` query repetitions, it is

  `2ℓ / |L| + ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L| + (1/2 + 1/(2 · 2^R))^γ`:

the Sum-check error `2 / |L|` of each round, the folding error of all blocks
(`foldingBlockFactor`, `sum_foldingError_le`) and the query error. -/
noncomputable def closedFormKnowledgeError (ϑ k R γ : ℕ) : ℝ≥0 :=
  2 * ((ϑ * (k + 1) : ℕ) : ℝ≥0) / Fintype.card L
    + foldingBlockFactor ϑ * ((2 ^ (ϑ * (k + 1) + R) : ℝ≥0) / Fintype.card L)
    + ((1 / 2 : ℝ≥0) + 1 / (2 * 2 ^ R)) ^ γ

/-- **The folding errors of the blocks in closed form.** With `ϑ ≥ 1` rounds per block and
`ℓ = ϑ(k + 1)`, the folding errors `ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / c` of the blocks `b ≤ k` sum to
at most `ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / c`, by summing the geometric series with ratio `2^ϑ`.
Here `c` stands for `|L|`. -/
theorem sum_foldingError_le (ϑ k R : ℕ) [NeZero ϑ] (c : ℝ≥0) :
    ∑ b : Fin (k + 1), (ϑ : ℝ≥0) * (2 ^ (ϑ * (k + 1) + R - ϑ * (b + 1)) / c) ≤
      foldingBlockFactor ϑ * (2 ^ (ϑ * (k + 1) + R) / c) := by
  have hs : ∑ b : Fin (k + 1), (2 : ℝ≥0) ^ (ϑ * (k + 1) + R - ϑ * (b + 1)) =
      ∑ b ∈ Finset.range (k + 1), (2 : ℝ≥0) ^ ((k + 1) * ϑ + R - (b * ϑ + ϑ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun b => (2 : ℝ≥0) ^ (ϑ * (k + 1) + R - ϑ * (b + 1)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Nat.mul_comm ϑ (k + 1), Nat.mul_add, Nat.mul_one, Nat.mul_comm ϑ b]
  calc ∑ b : Fin (k + 1), (ϑ : ℝ≥0) * (2 ^ (ϑ * (k + 1) + R - ϑ * (b + 1)) / c)
      = ϑ * (∑ b : Fin (k + 1), (2 : ℝ≥0) ^ (ϑ * (k + 1) + R - ϑ * (b + 1))) / c := by
        rw [Finset.mul_sum, Finset.sum_div]
        simp only [mul_div_assoc]
    _ ≤ ϑ * ((2 : ℝ≥0) ^ ((k + 1) * ϑ + R) / (2 ^ ϑ - 1)) / c := by
        rw [hs]
        gcongr
        exact sum_two_pow_sub_le (k + 1) ϑ R
    _ = foldingBlockFactor ϑ * (2 ^ (ϑ * (k + 1) + R) / c) := by
        rw [foldingBlockFactor, Nat.mul_comm (k + 1) ϑ]
        simp only [div_eq_mul_inv]
        ring

/-- **The error of Binary Basefold along a run, in closed form.** With `ϑ ≥ 1` and
`ℓ = ϑ(k + 1)`, the errors `basefoldKnowledgeError` along every path of `basefoldProtocolSpec`
sum to at most `closedFormKnowledgeError L ϑ k R γ`, that is

  `2ℓ / |L| + ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L| + (1/2 + 1/(2 · 2^R))^γ`.

The Sum-check and query terms are those of `sum_challengeNodesOn_basefoldKnowledgeError_le`, and
`sum_foldingError_le` bounds its folding sum. -/
theorem sum_challengeNodesOn_basefoldKnowledgeError_le_closedForm (ϑ k R γ : ℕ) [NeZero ϑ]
    (path : Path (basefoldProtocolSpec L ϑ k R γ)) :
    ∑ c ∈ challengeNodesOn oracleRoles (basefoldProtocolSpec L ϑ k R γ) path,
        basefoldKnowledgeError L ϑ k R γ c ≤ closedFormKnowledgeError L ϑ k R γ := by
  have hL : (Fintype.card L : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2R : (2 * 2 ^ R : ℝ≥0) ≠ 0 := by positivity
  have hfold := ENNReal.coe_le_coe.mpr (sum_foldingError_le ϑ k R (Fintype.card L : ℝ≥0))
  simp only [ENNReal.ofNNReal_finsetSum, ENNReal.coe_mul, ENNReal.coe_div hL, ENNReal.coe_pow,
    ENNReal.coe_natCast, ENNReal.coe_ofNat] at hfold
  refine (sum_challengeNodesOn_basefoldKnowledgeError_le ϑ k R γ path).trans ?_
  simp only [closedFormKnowledgeError, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div hL,
    ENNReal.coe_div (two_ne_zero : (2 : ℝ≥0) ≠ 0), ENNReal.coe_div h2R, ENNReal.coe_pow,
    ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_one]
  refine add_le_add (add_le_add (le_of_eq ?_) hfold) le_rfl
  rw [mul_comm (2 : ℝ≥0∞), mul_div_assoc]

end ClosedForm

/-! ### Knowledge soundness -/

variable [DecidableEq L] [SampleableType L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] {ϑ k R : ℕ} [NeZero ϑ] [NeZero R] (hrate : ϑ * (k + 1) + R < d)
variable (β : ℕ → L)

/-- **Knowledge soundness of Binary Basefold.** Let the basis `β` agree below `d` with a family
`β'` that is linearly independent over a field `𝔽q` with two elements, with `β' 0 = 1`, and let
`ℓ = ϑ(k + 1)` and `ℓ + R < d`. The game draws every challenge fresh and uniformly. For every
output decoder `D`, there is a straight-line extractor that works for every prover and every
input, as follows. Take a prover and an input: a claim `s`, an evaluation point `r` and an input
word `f⁽⁰⁾`. Consider the runs in which the verifier of `basefold β R γ` accepts, `D` returns an
output witness, and the extractor fails to return a multilinear `t` with `s = t(r)` and `f⁽⁰⁾`
close to the commitment of `t` (`knowledgeRel`). These runs have probability at most

  `2ℓ / |L| + ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L| + (1/2 + 1/(2 · 2^R))^γ`

(`closedFormKnowledgeError`). The output relation holds everywhere, and the output witness is
`()`. With the unit decoder the bound covers every accepting run
(`basefold_nonAdaptiveKnowledgeSoundness_unit`).

The proof applies `OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le` to
`basefold_rbrKnowledgeSoundness`, with the bound along every run of
`sum_challengeNodesOn_basefoldKnowledgeError_le_closedForm`. The extractor decodes the input word
by choice and is not computable. -/
theorem basefold_nonAdaptiveKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j) (γ : ℕ)
    {ProverOut : OracleTranscript (basefoldProtocolSpec L ϑ k R γ) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (OracleVerifier.Output Unit OracleBundle.empty) Unit) :
    (oracleVerifier (basefold β (ϑ := ϑ) (k := k) R γ)).nonAdaptiveKnowledgeSoundness
      (knowledgeRel 𝔽q β' hrate β) Set.univ.unitRelation D
      (closedFormKnowledgeError L ϑ k R γ : ℝ≥0∞) :=
  OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le
    (basefold_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis γ) D
    (sum_challengeNodesOn_basefoldKnowledgeError_le_closedForm (L := L) ϑ k R γ)

/-- **Knowledge soundness of Binary Basefold, for every accepting run.** Under the assumptions of
`basefold_nonAdaptiveKnowledgeSoundness`, with fresh uniform challenges, there is a straight-line
extractor such that for every prover and every input `(s, r)` with input word `f⁽⁰⁾`, the
probability that the verifier of `basefold β R γ` accepts but the extractor fails to return a
multilinear `t` with `s = t(r)` and `f⁽⁰⁾` close to the commitment of `t` is at most
`closedFormKnowledgeError L ϑ k R γ`. The unit decoder calls for extraction on every accepting
run, whatever the prover outputs. -/
theorem basefold_nonAdaptiveKnowledgeSoundness_unit (hbasis : ∀ j : Fin d, β j = β' j) (γ : ℕ)
    {ProverOut : OracleTranscript (basefoldProtocolSpec L ϑ k R γ) → Type} :
    (oracleVerifier (basefold β (ϑ := ϑ) (k := k) R γ)).nonAdaptiveKnowledgeSoundness
      (knowledgeRel 𝔽q β' hrate β) Set.univ.unitRelation
      (Extractor.OutputDecoder.unit (ProverOut := ProverOut))
      (closedFormKnowledgeError L ϑ k R γ : ℝ≥0∞) :=
  basefold_nonAdaptiveKnowledgeSoundness 𝔽q β' hrate β hbasis γ _

end Binius.BinaryBasefold
