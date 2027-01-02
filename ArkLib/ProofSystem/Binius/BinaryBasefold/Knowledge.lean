/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Blocks
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Query
public import ArkLib.ProofSystem.Binius.BinaryBasefold.ErrorBound

/-!
# Round-by-round knowledge soundness of Binary Basefold

This file proves round-by-round knowledge soundness of the evaluation IOP of Binary Basefold,
`basefold` ([DP24], Construction 4.12), and bounds its error along a run. Numbered references are
to the May 2026 revision of [DP24] (ePrint 2024/504). The plan is in
`docs/design/interaction-rebuild/D18-binary-basefold.md`, section 7.

The input relation is `knowledgeRel`: the witness `t` has `s = t(r)`, and the input word `f⁽⁰⁾`
is close to the commitment of `t`. The output relation holds everywhere. The verifier draws every
challenge uniformly. With `ℓ = ϑ(k + 1)`, the error is `basefoldKnowledgeError`: the round error
`2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` at each of the `ϑ` challenges of block `b ≤ k`, and
`(1/2 + 1/(2 · 2^R))^γ` at the query points. Every run meets each challenge once, and the errors
along it sum to at most

  `ℓ · 2 / |L| + ∑_{b ≤ k} ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / |L| + (1/2 + 1/(2 · 2^R))^γ`.

The first term is the Sum-check error, the bound at the end of the proof of [DP24], Theorem 4.17.
The second is the folding error. Its term for block `b` is `ϑ` times the size of the domain at the
end of block `b` over `|L|`, the bound of [DP24], Proposition 4.21, and the sum over the blocks is
the first step of the proof of Proposition 4.23. The third is the query error of [DP24],
Proposition 4.24, whose proof bounds each repetition by `1/2 + 1/(2 · 2^R)`.

The proof fixes the evaluation point `r` first. The last block followed by the closing steps is
round-by-round knowledge sound from the relation before block `k`
(`finalBlock_rbrKnowledgeSoundness`, `closingSteps_rbrKnowledgeSoundness`,
`Choreo.rbrKnowledgeSoundnessUsing_bind`), and
`repeatUp_commitBlock_rbrKnowledgeSoundness` puts the `k` commitment blocks in front. The script
`basefold` reads `r` from its input `(s, r)` and runs these pieces for that `r`
(`basefold_eq_repeatUp_closingSteps`). `Choreo.rbrKnowledgeSoundnessUsing_comap` and
`Choreo.rbrKnowledgeSoundnessUsing_param` pass round-by-round knowledge soundness from each fixed
`r` to `basefold`. The relation before block `0` is `knowledgeRel` (`roundKnowledgeRel_zero_iff`).

For `ℓ > 0` and a folding factor `ϑ` dividing `ℓ`, the theorem covers the parameters of [DP24]
except one endpoint. Its basis `β` agrees below `d` with a family `β' : Fin d → L` that is linearly
independent over a field `𝔽q` with two elements (`hbasis`), with `β' 0 = 1`, `R ≥ 1` and
`ℓ + R < d`. [DP24], section 4.1, assumes `β₀ = 1` for
the whole paper and allows `1 ≤ R` and `ℓ + R ≤ d` for a basis of length `d`. The endpoint
`ℓ + R = d` is not covered, since the legacy domains `sDomain` that the relations use require
`ℓ + R < d`.

## Main definitions

* `finalClosingKnowledgeError L ϑ k R γ`: the errors of the last block followed by the closing
  steps.
* `basefoldKnowledgeError L ϑ k R γ`: the errors of `basefold`, at each of its challenges.

## Main statements

* `basefold_rbrKnowledgeSoundness`: `basefold` is round-by-round knowledge sound from
  `knowledgeRel` to the output relation that holds everywhere, with the uniform sampler and the
  errors `basefoldKnowledgeError`.
* `sum_challengeNodesOn_basefoldKnowledgeError_le`: along every run, the errors sum to at most
  `ℓ · 2 / |L| + ∑_{b ≤ k} ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / |L| + (1/2 + 1/(2 · 2^R))^γ`.
* `sum_challengeNodesOn_basefoldKnowledgeError_le_concrete`: along every run, the errors sum to
  at most the closed form `concreteBinaryBasefoldKnowledgeError`,
  `2ℓ / |L| + ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L| + (1/2 + 1/(2 · 2^R))^γ`. This is [DP24], §5.2,
  equation (42), without the batching loss `κ/|L|` of ring switching and with `ℓ′` renamed to `ℓ`.

## Implementation notes

* **The folding term is a sum.** `sum_challengeNodesOn_basefoldKnowledgeError_le` keeps the sum
  over the blocks, which reads term by term against the errors of the blocks.
  `sum_challengeNodesOn_basefoldKnowledgeError_le_concrete` bounds it by the closed form
  `ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L|` of `concreteBinaryBasefoldKnowledgeError`, the geometric
  series in the proof of [DP24], Proposition 4.23.
* **The parameter `r`.** The knowledge state function of `basefold` at the input `(s, r)` is the
  one of the fixed-`r` pieces at `s`. Round-by-round knowledge soundness lets the state function
  depend on the statement, and the sampler and the errors do not depend on `r`.
* **Separate steps.** The proof states each composition step as its own `have`. Lean elaborates
  the steps within the default budget, and a single term that applies them all does not.
* **The extractor.** The extractor of the final value decodes the input word
  (`decodeCommitment`), by choice. It is not computable, and `basefold_rbrKnowledgeSoundness`
  asserts only that a knowledge state function exists.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold

open Interactive Interactive.Choreo
open PFunctor FreeM
open Sumcheck (Input)
open Fri (historySlot)
open scoped ENNReal NNReal

variable {L : Type} [Field L] [Fintype L]

/-! ### The errors -/

section Errors

variable (L) in
/-- **The round-by-round knowledge errors of the last block followed by the closing steps**: the
errors `finalBlockKnowledgeError` of the last block `k` at its `ϑ` challenges, then the error
`closingError R γ`, that is `(1/2 + 1/(2 · 2^R))^γ`, at the query points. `combineDraw` places
them as `Choreo.rbrKnowledgeSoundnessUsing_bind` composes the two scripts. -/
noncomputable def finalClosingKnowledgeError (ϑ k R γ : ℕ) :
    ChallengeNode oracleRoles
      ((finalProtocolSpec L ϑ).append fun _ => queryProtocolSpec (ϑ * (k + 1) + R) γ) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (finalProtocolSpec L ϑ)
    (fun _ => queryProtocolSpec (ϑ * (k + 1) + R) γ)
    (finalBlockKnowledgeError L (ϑ * (k + 1)) R ϑ k)
    fun _ _ => closingError R γ

variable (L) in
/-- **The round-by-round knowledge errors of Binary Basefold**, at the challenge nodes of
`basefoldProtocolSpec`. With `ℓ = ϑ(k + 1)`, the error at each of the `ϑ` challenges of block
`b ≤ k` is the round error `2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` (`blockKnowledgeError`,
`finalBlockKnowledgeError`), and the error at the query points is `(1/2 + 1/(2 · 2^R))^γ`
(`closingError`). `Choreo.repeatNodes` places the errors of the blocks as `basefold` places the
blocks. Every path meets each challenge once, and the error of a whole run is their sum
(`sum_challengeNodesOn_basefoldKnowledgeError_le`). -/
noncomputable def basefoldKnowledgeError (ϑ k R γ : ℕ) :
    ChallengeNode oracleRoles (basefoldProtocolSpec L ϑ k R γ) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) k _ (fun b => blockKnowledgeError L (ϑ * (k + 1)) R ϑ b)
    (finalClosingKnowledgeError L ϑ k R γ)

/-- The sum of a constant error `e` along a path of the query step is at most `e`: the path meets
one challenge, the query points. -/
theorem sum_challengeNodesOn_queryProtocolSpec_le (n γ : ℕ) (e : ℝ≥0∞)
    (path : Path (queryProtocolSpec n γ)) :
    ∑ c ∈ challengeNodesOn oracleRoles (queryProtocolSpec n γ) path, (fun _ => e) c ≤ e := by
  rcases path with ⟨_, ⟨⟩⟩
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- **The errors along a path of the last block and the closing steps.** Every path meets the `ϑ`
challenges of the last block and the query points once each, and the errors along it sum to at
most `ϑ · (2 / |L| + 2 ^ (ℓ + R - ϑ(k + 1)) / |L|) + (1/2 + 1/(2 · 2^R))^γ`, with
`ℓ = ϑ(k + 1)`. -/
theorem sum_challengeNodesOn_finalClosingKnowledgeError_le (ϑ k R γ : ℕ)
    (path : Path ((finalProtocolSpec L ϑ).append fun _ => queryProtocolSpec (ϑ * (k + 1) + R) γ)) :
    ∑ c ∈ challengeNodesOn oracleRoles _ path, finalClosingKnowledgeError L ϑ k R γ c ≤
      ϑ * (2 / Fintype.card L + 2 ^ (ϑ * (k + 1) + R - ϑ * (k + 1)) / Fintype.card L) +
        closingError R γ := by
  rw [finalClosingKnowledgeError, sum_challengeNodesOn_combineDraw]
  exact add_le_add (sum_challengeNodesOn_finalBlockKnowledgeError_le (ϑ * (k + 1)) R ϑ k _)
    (sum_challengeNodesOn_queryProtocolSpec_le _ _ _ _)

/-- **The error of Binary Basefold along a run** (D18, section 7.4). With `ℓ = ϑ(k + 1)`, every
path of `basefoldProtocolSpec` meets the `ϑ` challenges of each block and the query points once
each. The errors `basefoldKnowledgeError` along it sum to at most

  `ℓ · 2 / |L| + ∑_{b ≤ k} ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / |L| + (1/2 + 1/(2 · 2^R))^γ`.

The first term is the Sum-check error `2 / |L|` of each of the `ℓ` rounds. The second is the
folding error, `ϑ` times `|S⁽ϑ⁽ᵇ⁺¹⁾⁾| / |L|` for block `b`. The third is the query error. -/
theorem sum_challengeNodesOn_basefoldKnowledgeError_le (ϑ k R γ : ℕ)
    (path : Path (basefoldProtocolSpec L ϑ k R γ)) :
    ∑ c ∈ challengeNodesOn oracleRoles (basefoldProtocolSpec L ϑ k R γ) path,
        basefoldKnowledgeError L ϑ k R γ c ≤
      ((ϑ * (k + 1) : ℕ) : ℝ≥0∞) * (2 / Fintype.card L) +
        ∑ b : Fin (k + 1),
          (ϑ : ℝ≥0∞) * (2 ^ (ϑ * (k + 1) + R - ϑ * (b + 1)) / Fintype.card L) +
        ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ R)) ^ γ := by
  refine (sum_challengeNodesOn_repeatNodes_le k _ _ _
    (fun b : Fin k =>
      ϑ * (2 / Fintype.card L + 2 ^ (ϑ * (k + 1) + R - ϑ * (b + 1)) / Fintype.card L)) _
    (fun b => sum_challengeNodesOn_blockKnowledgeError_le (ϑ * (k + 1)) R ϑ b)
    (sum_challengeNodesOn_finalClosingKnowledgeError_le ϑ k R γ) path).trans_eq ?_
  rw [Fin.sum_univ_castSucc (fun b : Fin (k + 1) =>
    (ϑ : ℝ≥0∞) * (2 ^ (ϑ * (k + 1) + R - ϑ * (b + 1)) / Fintype.card L))]
  simp only [Fin.val_castSucc, Fin.val_last, mul_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, closingError]
  push_cast
  ring

omit [Field L] in
/-- The folding terms of the blocks sum to at most the closed form: with `ℓ = ϑ(k + 1)`,
`∑_{b ≤ k} ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / |L| ≤ ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L|`. -/
theorem sum_foldingError_le_foldingBlockFactor (ϑ k R : ℕ) [NeZero ϑ] :
    ∑ b : Fin (k + 1), (ϑ : ℝ≥0) * (2 ^ (ϑ * (k + 1) + R - ϑ * (b + 1)) / Fintype.card L) ≤
      CoreInteraction.foldingBlockFactor ϑ * (2 ^ (ϑ * (k + 1) + R) / Fintype.card L) := by
  calc ∑ b : Fin (k + 1), (ϑ : ℝ≥0) * (2 ^ (ϑ * (k + 1) + R - ϑ * (b + 1)) / Fintype.card L)
      = ϑ / Fintype.card L *
          ∑ b ∈ Finset.range (k + 1), (2 : ℝ≥0) ^ ((k + 1) * ϑ + R - (b * ϑ + ϑ)) := by
        rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
          (fun b => (ϑ / Fintype.card L : ℝ≥0) * 2 ^ ((k + 1) * ϑ + R - (b * ϑ + ϑ))) (k + 1)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [show ϑ * (k + 1) + R - ϑ * (b + 1) = (k + 1) * ϑ + R - (b * ϑ + ϑ) by
          congr 1 <;> ring]
        ring
    _ ≤ ϑ / Fintype.card L * (2 ^ ((k + 1) * ϑ + R) / (2 ^ ϑ - 1)) :=
        mul_le_mul_of_nonneg_left (CoreInteraction.sum_two_pow_sub_le (k + 1) ϑ R) zero_le
    _ = CoreInteraction.foldingBlockFactor ϑ * (2 ^ (ϑ * (k + 1) + R) / Fintype.card L) := by
        rw [CoreInteraction.foldingBlockFactor, mul_comm (k + 1) ϑ]
        ring

/-- **The closed-form error of Binary Basefold.** With `ℓ = ϑ(k + 1)`, the errors
`basefoldKnowledgeError` along every run sum to at most
`concreteBinaryBasefoldKnowledgeError L ℓ R ϑ γ`, that is

  `2ℓ / |L| + ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L| + (1/2 + 1/(2 · 2^R))^γ`.

It follows from `sum_challengeNodesOn_basefoldKnowledgeError_le` by the geometric series over the
blocks (`sum_foldingError_le_foldingBlockFactor`). -/
theorem sum_challengeNodesOn_basefoldKnowledgeError_le_concrete (ϑ k R γ : ℕ) [NeZero ϑ]
    (path : Path (basefoldProtocolSpec L ϑ k R γ)) :
    ∑ c ∈ challengeNodesOn oracleRoles (basefoldProtocolSpec L ϑ k R γ) path,
        basefoldKnowledgeError L ϑ k R γ c ≤
      (FullBinaryBasefold.concreteBinaryBasefoldKnowledgeError L (ϑ * (k + 1)) R ϑ γ : ℝ≥0∞) := by
  have hcard : (Fintype.card L : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htwo : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  have hpow : (2 * 2 ^ R : ℝ≥0) ≠ 0 := by positivity
  refine (sum_challengeNodesOn_basefoldKnowledgeError_le ϑ k R γ path).trans ?_
  rw [FullBinaryBasefold.concreteBinaryBasefoldKnowledgeError, ENNReal.coe_add, ENNReal.coe_add]
  refine add_le_add (add_le_add (le_of_eq ?_) ?_) (le_of_eq ?_)
  · rw [ENNReal.coe_div hcard, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_natCast,
      ENNReal.coe_ofNat]
    simp only [div_eq_mul_inv]
    ring
  · refine le_trans (le_of_eq ?_) (ENNReal.coe_le_coe.mpr
      (sum_foldingError_le_foldingBlockFactor (L := L) ϑ k R))
    rw [ENNReal.ofNNReal_finsetSum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ENNReal.coe_mul, ENNReal.coe_div hcard, ENNReal.coe_pow, ENNReal.coe_natCast,
      ENNReal.coe_natCast, ENNReal.coe_ofNat]
  · rw [ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_div htwo, ENNReal.coe_div hpow,
      ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat]

end Errors

/-! ### The whole protocol -/

variable [DecidableEq L] [SampleableType L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] {ϑ k R : ℕ} [NeZero ϑ] [NeZero R] (hrate : ϑ * (k + 1) + R < d)
variable (β : ℕ → L)

/-- **Round-by-round knowledge soundness of Binary Basefold** (D18, section 7). The verifier of
`basefold β R γ`, with the uniform sampler of its protocol, is round-by-round knowledge sound from
`knowledgeRel` to the output relation that holds everywhere. The input relation asks of the
witness `t` that `s = t(r)` and that the input word is close to the commitment of `t`. Its errors
are `basefoldKnowledgeError`: the round error
`2 / |L| + 2 ^ (ℓ + R - ϑ(b + 1)) / |L|` at each challenge of block `b`, and
`(1/2 + 1/(2 · 2^R))^γ` at the query points. Along a run they sum to at most
`ℓ · 2 / |L| + ∑_{b ≤ k} ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / |L| + (1/2 + 1/(2 · 2^R))^γ`
(`sum_challengeNodesOn_basefoldKnowledgeError_le`).

For a fixed evaluation point `r`, the last block and the closing steps compose by
`Choreo.rbrKnowledgeSoundnessUsing_bind`, and `repeatUp_commitBlock_rbrKnowledgeSoundness` puts the
commitment blocks in front. `Choreo.rbrKnowledgeSoundnessUsing_comap` and
`Choreo.rbrKnowledgeSoundnessUsing_param` pass this to `basefold`, which reads `r` from its input.
-/
theorem basefold_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j) (γ : ℕ) :
    (oracleVerifier (basefold β (ϑ := ϑ) (k := k) R γ)).rbrKnowledgeSoundness
      (knowledgeRel 𝔽q β' hrate β) Set.univ.unitRelation
      (basefoldKnowledgeError L ϑ k R γ) := by
  -- for a fixed `r`: the last block, then the closing steps
  have htail (r : Fin (ϑ * (k + 1)) → L) :
      (oracleVerifier fun y => (finalBlock β r y).bind (closingSteps β (k := k) r R γ))
        |>.rbrKnowledgeSoundness (roundKnowledgeRel 𝔽q β' hrate β r k 0)
          Set.univ.unitRelation
          (finalClosingKnowledgeError L ϑ k R γ) := by
    rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
    exact rbrKnowledgeSoundnessUsing_bind (finalBlock β r) (closingSteps β (k := k) r R γ)
      (finalBlock_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis r)
      (closingSteps_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis r γ)
  -- for a fixed `r`: the `k` commitment blocks in front
  have hloop (r : Fin (ϑ * (k + 1)) → L) :=
    repeatUp_commitBlock_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis r _ (htail r)
  -- for a fixed `r`: the loop starts at the claim `s` with no challenges
  have hfix (r : Fin (ϑ * (k + 1)) → L) := Choreo.rbrKnowledgeSoundnessUsing_comap _
    (fun x : L × (Fin (ϑ * (k + 1)) → L) => ((x.1, ![]) : L × (Fin (ϑ * 0) → L))) (hloop r)
  -- `basefold` reads `r` from its input
  have h := Choreo.rbrKnowledgeSoundnessUsing_param _ Prod.snd hfix
  have hin : knowledgeRel 𝔽q β' hrate β = initialRoundKnowledgeRel 𝔽q β' hrate β := by
    apply Set.ext
    rintro ⟨x, t⟩
    exact (roundKnowledgeRel_zero_iff 𝔽q β' hrate β x.1.2 x.1.1 ![] x.2 t).symm
  rw [hin, basefold_eq_repeatUp_closingSteps]
  exact h

end Binius.BinaryBasefold
