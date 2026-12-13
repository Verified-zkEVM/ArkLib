/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.RelativeFold

/-!
# Relative fold count acceptance cases

This file tests the results of
`ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.RelativeFold`,
ported from leanVM.

* `ReedSolomon.ClaimHolds` reduces at `α = 0` and `α = 1` to the claims on the two halves.
* `ReedSolomon.NearPair` accepts a pair that agrees with `(f, g)` except at one column of
  `ZMod 5`, and rejects a pair that differs at two columns.
* `ReedSolomon.foldBadR` has the expected membership, and it grows with the predicate `Bp`.
* Both fold bounds apply at an arbitrary predicate `Bp`, at the trivial predicates `True` and
  `False`, and at the worked example `(n, d, A, m, D, B) = (2²⁰, 2¹⁸, 576717, 3, 49, 560000)`
  of Remark 5.3 of [CWYZ26].

The theorems of this file depend on `sorryAx` until the proofs of the tested statements are
complete.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

open ReedSolomon Polynomial
open scoped Finset

namespace RelativeFoldTest

section Claim

variable {F : Type*} [Field F] {t : ℕ}

/-- At `α = 0`, the folded claim is `Λ₀ P = u₀ + β c₀`. -/
example (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (β c u₀ v c₀ c₁ : F) (P : Fin t → F[X]) :
    ClaimHolds Λ₀ Λ₁ 0 β c u₀ v c₀ c₁ P ↔ Λ₀ P = u₀ + β * c₀ := by
  simp [ClaimHolds]

/-- At `α = 1`, the folded claim is `Λ₁ P = c + v + β c₁`. -/
example (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (β c u₀ v c₀ c₁ : F) (P : Fin t → F[X]) :
    ClaimHolds Λ₀ Λ₁ 1 β c u₀ v c₀ c₁ P ↔ Λ₁ P = c + v + β * c₁ := by
  unfold ClaimHolds
  constructor <;> intro h <;> linear_combination h

end Claim

section Near

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The embedding of `Fin 3` into `ZMod 5` by the residue. -/
def dom : Fin 3 ↪ ZMod 5 := ⟨fun i ↦ (i : ℕ), by decide⟩

/-- The all-zero tuple of one row. -/
noncomputable def zero1 : Fin 1 → (ZMod 5)[X] := 0

/-- A received word of one row that is zero except at the column `0`, where it is one. -/
def oneAt0 : Fin 1 → Fin 3 → ZMod 5 := fun _ x ↦ if x = 0 then 1 else 0

/-- A received word of one row that is one at the columns `0` and `1`. -/
def oneAt01 : Fin 1 → Fin 3 → ZMod 5 := fun _ x ↦ if x = 2 then 0 else 1

/-- The zero pair differs from `(oneAt0, 0)` at one column, so it is a near pair. -/
example : NearPair dom oneAt0 (fun _ _ ↦ 0) 0 Finset.univ (zero1, zero1) := by
  refine ⟨fun r ↦ by simp [zero1], fun r ↦ by simp [zero1], ?_⟩
  simp only [dom, Function.Embedding.coeFn_mk, zero1, Pi.zero_apply, eval_zero, oneAt0,
    Fin.isValue, ne_eq, right_eq_ite_iff, zero_ne_one, imp_false, Decidable.not_not,
    not_true_eq_false, or_false, exists_const]
  decide

/-- The zero pair differs from `(oneAt01, 0)` at two columns, so it is not a near pair. -/
example : ¬ NearPair dom oneAt01 (fun _ _ ↦ 0) 0 Finset.univ (zero1, zero1) := by
  rintro ⟨-, -, h⟩
  simp only [dom, Function.Embedding.coeFn_mk, zero1, Pi.zero_apply, eval_zero, oneAt01,
    Fin.isValue, ne_eq, left_eq_ite_iff, zero_ne_one, imp_false, Decidable.not_not,
    not_true_eq_false, or_false, exists_const, Finset.card_univ_filter_eq, Finset.card_univ,
    Fintype.card_fin, Nat.add_one_sub_one, Nat.not_ofNat_le_one] at h

/-- Restricting to the column `2`, on which `oneAt01` agrees with the zero pair, makes the zero
pair a near pair of `(oneAt01, 0)` again. -/
example : NearPair dom oneAt01 (fun _ _ ↦ 0) 0 {2} (zero1, zero1) := by
  refine ⟨fun r ↦ by simp [zero1], fun r ↦ by simp [zero1], ?_⟩
  simp only [dom, Function.Embedding.coeFn_mk, zero1, Pi.zero_apply, eval_zero, oneAt01,
    Fin.isValue, ne_eq, left_eq_ite_iff, zero_ne_one, imp_false, Decidable.not_not,
    not_true_eq_false, or_false, exists_const]
  decide

end Near

section Fold

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι : Type*} [Fintype ι] {t : ℕ}

/-- A challenge escapes exactly when some tuple of degree at most `d` agrees with the fold
`g + (α + β x) f` on `A` columns, and satisfies the two conditions of the escape. -/
example (domain : ι ↪ F) (f g : Fin t → ι → F) (A d : ℕ) (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F)
    (c u₀ v c₀ c₁ : F) (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop) (s : F × F) :
    s ∈ foldBadR domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ↔
      ∃ P : Fin t → F[X], (∀ r, (P r).degree ≤ d) ∧
        A ≤ #(interleavedAgreementSet domain g f s.1 s.2 P) ∧
          (∀ p, NearPair domain f g d (interleavedAgreementSet domain g f s.1 s.2 P) p → Bp p) ∧
            ClaimHolds Λ₀ Λ₁ s.1 s.2 c u₀ v c₀ c₁ P := by
  simp [foldBadR]

/-- Weakening the predicate `Bp` only adds escapes. -/
example (domain : ι ↪ F) (f g : Fin t → ι → F) (A d : ℕ) (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F)
    (c u₀ v c₀ c₁ : F) (Bp Bp' : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (h : ∀ p, Bp p → Bp' p) :
    foldBadR domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ⊆
      foldBadR domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp' := by
  intro s hs
  simp only [foldBadR, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  obtain ⟨P, h₁, h₂, h₃, h₄⟩ := hs
  exact ⟨P, h₁, h₂, fun p hp ↦ h p (h₃ p hp), h₄⟩

open Classical in
/-- **The relative count at an arbitrary predicate `Bp`.** -/
example (domain : ι ↪ F) (f g : Fin t → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1)) (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    #(foldBadR domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) ≤
      #{s : F × F | ∃ P, IsInterleavedAffineExceptional domain g f d A 1 s.1 s.2 P} +
        2 * Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) * Fintype.card F := by
  convert card_foldBadR_le domain f g hgap Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁

open Classical in
/-- **The relative count at the trivial predicate.** With `Bp = True`, every pair of the list
violates the claim. -/
example (domain : ι ↪ F) (f g : Fin t → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1)) (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (hviol : ∀ p ∈ pairList domain f g (A - 1) d, Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    #(foldBadR domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ fun _ ↦ True) ≤
      #{s : F × F | ∃ P, IsInterleavedAffineExceptional domain g f d A 1 s.1 s.2 P} +
        2 * Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) * Fintype.card F := by
  convert card_foldBadR_le domain f g hgap Λ₀ Λ₁ c (fun _ ↦ True) (fun p hp _ ↦ hviol p hp)
    u₀ v c₀ c₁

open Classical in
/-- **The relative count at the empty predicate.** With `Bp = False`, the violation hypothesis
holds vacuously, and no near pair satisfies `Bp`. -/
example (domain : ι ↪ F) (f g : Fin t → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1)) (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (u₀ v c₀ c₁ : F) :
    #(foldBadR domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ fun _ ↦ False) ≤
      #{s : F × F | ∃ P, IsInterleavedAffineExceptional domain g f d A 1 s.1 s.2 P} +
        2 * Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) * Fintype.card F := by
  convert card_foldBadR_le domain f g hgap Λ₀ Λ₁ c (fun _ ↦ False)
    (fun p _ h ↦ h.elim) u₀ v c₀ c₁

/-- **The relative count at the worked example.** For any number of rows and any predicate `Bp`,
at most `integerAffineCount q (2²⁰) (2¹⁸) 576717 3 49 560000 + 2 ⋅ 5 q` challenges escape. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) (f g : Fin t → ι → F)
    (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F) (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (576717 - 1) (2 ^ 18), Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    (#(foldBadR domain f g 576717 (2 ^ 18) Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) : ℚ) ≤
      integerAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 3 49 560000 +
        2 * (5 : ℚ) * (Fintype.card F : ℚ) := by
  have hJ : Code.pairwiseJohnsonListBound (2 ^ 20) (2 ^ 18) (576717 - 1) = 5 := by decide
  have h := card_foldBadR_le_nAff' (m := 3) (D := 49) (B := 560000) domain f g
    (by rw [hn]; norm_num) (by rw [hn]; decide) Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁
  rw [hn, hJ] at h
  exact_mod_cast h

end Fold

/-! ## Axioms -/

/-- info: 'ReedSolomon.card_foldBadR_le' depends on axioms: [propext, sorryAx, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_foldBadR_le

/-- info: 'ReedSolomon.card_foldBadR_le_nAff'' depends on axioms: [propext, sorryAx,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_foldBadR_le_nAff'

end RelativeFoldTest
