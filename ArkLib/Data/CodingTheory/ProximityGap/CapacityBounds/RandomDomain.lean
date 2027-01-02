/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import ArkLib.Data.CodingTheory.ListDecodability.Bounds.ReedSolomon
public import ArkLib.Data.CodingTheory.Connections.ListDecodingAndCA.GCXK25

/-!
# Mutual correlated agreement on a uniform Reed–Solomon domain

Compose the random-domain list theorem [ABF26, Theorem 3.6] with the deterministic
list-to-MCA conversion [ABF26, Theorem 5.1]. The confidence does not change. The radius
**does** change: the conclusion is at `1 - √(1 - δ + ξ)`, not at the list radius `δ`.
The radius `randomRsListRadius` is marked `noncomputable` because it uses division in `ℝ`.


## References

* [Arnon, G., Boneh, D., and Fenzi, G., *Open Problems in List Decoding and Correlated
    Agreement*][ABF26]
* [GCXK25], Theorem 3.

Parts of this file were produced with ChatGPT (OpenAI).
-/

@[expose] public section

namespace CodingTheory

open CoreDefinitions ProximityGap Probability
open scoped ProbabilityTheory

/-- The radius in the random-domain list bound, with list budget `ℓ` and slack `η`. -/
noncomputable def randomRsListRadius (ℓ k n : ℕ) (η : ℝ) : ℝ :=
  (ℓ : ℝ) / (ℓ + 1) * (1 - (k : ℝ) / n - η)

/-- The list radius is strictly below one, even when `k = 0`. -/
theorem randomRsListRadius_lt_one (ℓ k n : ℕ) {η : ℝ} (hη : 0 < η) :
    randomRsListRadius ℓ k n η < 1 := by
  have hfrac : (ℓ : ℝ) / (ℓ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine lt_of_le_of_lt ?_ hfrac
  exact mul_le_of_le_one_right (by positivity) (by linarith [show 0 ≤ (k : ℝ) / n by positivity])

/-- The cardinality condition needed to sample a domain follows already from `n ≤ |F|`. -/
theorem nonempty_rs_domains {F : Type} [Fintype F] {n : ℕ} (hn : n ≤ Fintype.card F) :
    Nonempty {S : Finset F // S.card = n} := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F))
    (n := n) (by rwa [Finset.card_univ])
  exact ⟨⟨S, hS⟩⟩

open Classical in
/-- With probability at least `1 - 2^(-ℓ n)`, a uniform size-`n` evaluation domain satisfies
all the list-to-MCA bounds simultaneously. There is no union bound over the conversion slack.
At `n = 0` the confidence is zero; the nonempty-coordinate conversion is used only for `n > 0`. -/
theorem rs_random_domain_mcaError_le_all
    {F : Type} [Field F] [Fintype F] [SampleableType F]
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (η : ℝ) (hη : 0 < η) (k n : ℕ)
    (hF : (n : ℝ) + (k : ℝ) * 2 ^ ((10 * ℓ : ℝ) / η) ≤ Fintype.card F)
    [Nonempty {S : Finset F // S.card = n}]
    (hδ : 0 < randomRsListRadius ℓ k n η) :
    let δ := randomRsListRadius ℓ k n η
    ENNReal.ofReal (1 - 2 ^ (-(ℓ * n : ℝ))) ≤
      Pr{let S ← $ᵗ {S : Finset F // S.card = n}}[
        ∀ ξ : ℝ, 0 < ξ → ξ < 1 →
          mcaError (AffineLineGenerator F)
            (ReedSolomon.code (Function.Embedding.subtype (fun x : F => x ∈ (S : Finset F))) k)
            (1 - (1 - δ + ξ) ^ ((1 : ℝ) / 2)) ≤
          ENNReal.ofReal (((ℓ : ℝ) ^ 2 * δ * n + 1 / ξ) / Fintype.card F)] := by
  dsimp only
  by_cases hn : n = 0
  · subst n
    simp
  have hδ1 := randomRsListRadius_lt_one ℓ k n hη
  refine (rs_random_domain_lambda_le (F := F) ℓ hℓ η hη k n hF).trans ?_
  refine prEvent_mono _ _ _ ?_
  intro S hS ξ hξ hξ1
  have hcard : Fintype.card ↥(S : Finset F) = n := (Fintype.card_coe _).trans S.property
  let : Nonempty ↥(S : Finset F) := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
  have h := linear_mcaError_le_of_Lambda_le
    (ReedSolomon.code (Function.Embedding.subtype (fun x : F => x ∈ (S : Finset F))) k)
    ℓ _ ξ hδ hδ1 hξ hξ1 hS
  rwa [hcard] at h

open Classical in
/-- Random-domain affine-line MCA at a positive converted radius. The extra slack `ξ` is
independent of the list slack `η`. The assumption `ξ < δ` excludes a nonpositive radius. -/
theorem rs_random_domain_mcaError_le
    {F : Type} [Field F] [Fintype F] [SampleableType F]
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (η : ℝ) (hη : 0 < η) (k n : ℕ)
    (hF : (n : ℝ) + (k : ℝ) * 2 ^ ((10 * ℓ : ℝ) / η) ≤ Fintype.card F)
    [Nonempty {S : Finset F // S.card = n}]
    (ξ : ℝ) (hξ : 0 < ξ) (hξδ : ξ < randomRsListRadius ℓ k n η) :
    let δ := randomRsListRadius ℓ k n η
    ENNReal.ofReal (1 - 2 ^ (-(ℓ * n : ℝ))) ≤
      Pr{let S ← $ᵗ {S : Finset F // S.card = n}}[
        mcaError (AffineLineGenerator F)
          (ReedSolomon.code (Function.Embedding.subtype (fun x : F => x ∈ (S : Finset F))) k)
          (1 - (1 - δ + ξ) ^ ((1 : ℝ) / 2)) ≤
        ENNReal.ofReal (((ℓ : ℝ) ^ 2 * δ * n + 1 / ξ) / Fintype.card F)] := by
  have hξ1 := hξδ.trans (randomRsListRadius_lt_one ℓ k n hη)
  refine (rs_random_domain_mcaError_le_all (F := F) ℓ hℓ η hη k n hF (hξ.trans hξδ)).trans ?_
  exact prEvent_mono _ _ _ fun _ h => h ξ hξ hξ1

end CodingTheory
