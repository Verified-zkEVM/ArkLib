/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Blocks
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Knowledge.Query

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

* `basefoldTable_rbrKnowledgeSoundness`: `basefoldTable` is round-by-round knowledge sound from
  `knowledgeRelTable` to `Set.univ.unitRelation` with the same errors `basefoldKnowledgeError`.
* `basefold_rbrKnowledgeSoundness`: `basefold` is round-by-round knowledge sound from
  `knowledgeRel` to the output relation that holds everywhere, with the uniform sampler and the
  errors `basefoldKnowledgeError`.
* `sum_challengeNodesOn_basefoldKnowledgeError_le`: along every run, the errors sum to at most
  `ℓ · 2 / |L| + ∑_{b ≤ k} ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / |L| + (1/2 + 1/(2 · 2^R))^γ`.

## Implementation notes

* **The folding term is a sum.** The legacy `concreteBinaryBasefoldKnowledgeError` bounds the sum
  over the blocks by the closed form `ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / |L|`, the geometric series in
  the proof of [DP24], Proposition 4.23. The bound here keeps the sum, which reads term by term
  against the errors of the blocks.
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
open scoped ENNReal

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

end Errors

/-! ### The whole protocol -/

variable [DecidableEq L] [SampleableType L]
variable (𝔽q : Type) [Field 𝔽q] [Fintype 𝔽q] [Fact (Fintype.card 𝔽q = 2)] [Algebra 𝔽q L]
variable {d : ℕ} [NeZero d] (β' : Fin d → L) [Fact (LinearIndependent 𝔽q β')]
variable [Fact (β' 0 = 1)] {ϑ k R : ℕ} [NeZero ϑ] [NeZero R] (hrate : ϑ * (k + 1) + R < d)
variable (β : ℕ → L)

/-- **Round-by-round knowledge soundness of `basefoldTable`** for a general multiplier table
`A : ℕ → L`. The verifier of `basefoldTable β R γ`, with the uniform sampler of its protocol, is
round-by-round knowledge sound from `knowledgeRelTable` to `Set.univ.unitRelation` with the same
errors `basefoldKnowledgeError L ϑ k R γ`. -/
theorem basefoldTable_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j) (γ : ℕ) :
    (oracleVerifier (basefoldTable β (ϑ := ϑ) (k := k) R γ)).rbrKnowledgeSoundness
      (knowledgeRelTable 𝔽q β' hrate β) Set.univ.unitRelation
      (basefoldKnowledgeError L ϑ k R γ) := by
  have htail (A : ℕ → L) :
      (oracleVerifier fun y => (finalBlockTable β A y).bind (closingStepsTable β (k := k) A R γ))
        |>.rbrKnowledgeSoundness (roundKnowledgeRelTable 𝔽q β' hrate β A k 0)
          Set.univ.unitRelation
          (finalClosingKnowledgeError L ϑ k R γ) := by
    rw [Choreo.rbrKnowledgeSoundness_iff_uniformDraw, uniformDraw_append]
    exact rbrKnowledgeSoundnessUsing_bind (finalBlockTable β A) (closingStepsTable β (k := k) A R γ)
      (finalBlockTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis A
        (fun r' => foldCoeffs (ϑ * (k + 1)) r' A 0) (fun _ => rfl))
      (closingStepsWith_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis
        (fun r' => foldCoeffs (ϑ * (k + 1)) r' A 0) γ)
  have hloop (A : ℕ → L) :=
    repeatUp_commitBlockTable_rbrKnowledgeSoundness 𝔽q β' hrate β hbasis A _ (htail A)
  have hfix (A : ℕ → L) := Choreo.rbrKnowledgeSoundnessUsing_comap _
    (fun x : L × (ℕ → L) => ((x.1, ![]) : L × (Fin (ϑ * 0) → L))) (hloop A)
  have h := Choreo.rbrKnowledgeSoundnessUsing_param _ Prod.snd hfix
  have hin : knowledgeRelTable 𝔽q β' hrate β = initialRoundKnowledgeRelTable 𝔽q β' hrate β := by
    apply Set.ext
    rintro ⟨⟨⟨s, A⟩, w⟩, t⟩
    exact (roundKnowledgeRelTable_zero_iff 𝔽q β' hrate β A s ![] w t).symm
  rw [hin, basefoldTable_eq_repeatUp_closingSteps]
  exact h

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
