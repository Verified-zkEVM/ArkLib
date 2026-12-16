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

* `ReedSolomon.AffineFoldClaimHolds` reduces at `α = 0` and `α = 1` to the claims on the two
  halves.
* `ReedSolomon.IsInterleavedNearPair` accepts a pair that agrees with `(f, g)` except at one
  column of `ZMod 5`, and rejects a pair that differs at two columns.
* `ReedSolomon.badRelativeAffineFoldChallenges` has the expected membership, and it grows with
  the predicate `Bp`.
* At degree zero over `ZMod 5`, allowing a constant multiplier witness gives a bound of 10.
* Over `ZMod 13`, the fold of the constant words `(1, 0)` admits an escape at `(0, 1)` for
  `Bp = True`. It rejects that challenge for `Bp = False` and rejects `(1, 0)` for either.
* The integer count applies at the parameters `(n, d, A, m, D) = (2²⁰, 2¹⁸, 576717, 3, 49)`
  from Remark 5.3 of [CWYZ26], with `B` changed from `567980` to `560000`.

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
    AffineFoldClaimHolds Λ₀ Λ₁ 0 β c u₀ v c₀ c₁ P ↔ Λ₀ P = u₀ + β * c₀ := by
  simp [AffineFoldClaimHolds]

/-- At `α = 1`, the folded claim is `Λ₁ P = c + v + β c₁`. -/
example (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (β c u₀ v c₀ c₁ : F) (P : Fin t → F[X]) :
    AffineFoldClaimHolds Λ₀ Λ₁ 1 β c u₀ v c₀ c₁ P ↔ Λ₁ P = c + v + β * c₁ := by
  unfold AffineFoldClaimHolds
  constructor <;> intro h <;> linear_combination h

end Claim

/-- Five is prime, giving the examples their field structure on `ZMod 5`. -/
local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

section Near

/-- The embedding of `Fin 3` into `ZMod 5` by the residue. -/
def dom : Fin 3 ↪ ZMod 5 := ⟨fun i ↦ (i : ℕ), by decide⟩

/-- The all-zero tuple of one row. -/
noncomputable def zero1 : Fin 1 → (ZMod 5)[X] := 0

/-- A received word of one row that is zero except at the column `0`, where it is one. -/
def oneAt0 : Fin 1 → Fin 3 → ZMod 5 := fun _ x ↦ if x = 0 then 1 else 0

/-- A received word of one row that is one at the columns `0` and `1`. -/
def oneAt01 : Fin 1 → Fin 3 → ZMod 5 := fun _ x ↦ if x = 2 then 0 else 1

/-- The zero pair differs from `(oneAt0, 0)` at one column, so it is a near pair. -/
example : IsInterleavedNearPair dom oneAt0 (fun _ _ ↦ 0) 0 Finset.univ (zero1, zero1) := by
  refine ⟨fun r ↦ by simp [zero1], fun r ↦ by simp [zero1], ?_⟩
  simp only [dom, Function.Embedding.coeFn_mk, zero1, Pi.zero_apply, eval_zero, oneAt0,
    Fin.isValue, ne_eq, right_eq_ite_iff, zero_ne_one, imp_false, Decidable.not_not,
    not_true_eq_false, or_false, exists_const]
  decide

/-- The zero pair differs from `(oneAt01, 0)` at two columns, so it is not a near pair. -/
example : ¬ IsInterleavedNearPair dom oneAt01 (fun _ _ ↦ 0) 0 Finset.univ (zero1, zero1) := by
  rintro ⟨-, -, h⟩
  simp only [dom, Function.Embedding.coeFn_mk, zero1, Pi.zero_apply, eval_zero, oneAt01,
    Fin.isValue, ne_eq, left_eq_ite_iff, zero_ne_one, imp_false, Decidable.not_not,
    not_true_eq_false, or_false, exists_const, Finset.card_univ_filter_eq, Finset.card_univ,
    Fintype.card_fin, Nat.add_one_sub_one, Nat.not_ofNat_le_one] at h

/-- Restricting to the column `2`, on which `oneAt01` agrees with the zero pair, makes the zero
pair a near pair of `(oneAt01, 0)` again. -/
example : IsInterleavedNearPair dom oneAt01 (fun _ _ ↦ 0) 0 {2} (zero1, zero1) := by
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
    s ∈ badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ↔
      ∃ P : Fin t → F[X], (∀ r, (P r).degree ≤ d) ∧
        A ≤ #(interleavedAgreementSet domain g f s.1 s.2 P) ∧
          (∀ p, IsInterleavedNearPair domain f g d
            (interleavedAgreementSet domain g f s.1 s.2 P) p → Bp p) ∧
            AffineFoldClaimHolds Λ₀ Λ₁ s.1 s.2 c u₀ v c₀ c₁ P := by
  simp [badRelativeAffineFoldChallenges]

/-- Weakening the predicate `Bp` only adds escapes. -/
example (domain : ι ↪ F) (f g : Fin t → ι → F) (A d : ℕ) (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F)
    (c u₀ v c₀ c₁ : F) (Bp Bp' : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (h : ∀ p, Bp p → Bp' p) :
    badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ⊆
      badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp' := by
  intro s hs
  simp only [badRelativeAffineFoldChallenges, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  obtain ⟨P, h₁, h₂, h₃, h₄⟩ := hs
  exact ⟨P, h₁, h₂, fun p hp ↦ h p (h₃ p hp), h₄⟩

open Classical in
/-- **The relative count at an arbitrary predicate `Bp`.** -/
example (domain : ι ↪ F) (f g : Fin t → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1)) (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    #(badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) ≤
      #{s : F × F | ∃ P, IsInterleavedAffineExceptional domain g f d A 1 s.1 s.2 P} +
        2 * Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) * Fintype.card F := by
  convert card_badRelativeAffineFoldChallenges_le domain f g hgap Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁

open Classical in
/-- **The relative count at the trivial predicate.** For `Bp = True`, assume every listed pair
violates the original claim. -/
example (domain : ι ↪ F) (f g : Fin t → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1)) (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (hviol : ∀ p ∈ pairList domain f g (A - 1) d, Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    #(badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ fun _ ↦ True) ≤
      #{s : F × F | ∃ P, IsInterleavedAffineExceptional domain g f d A 1 s.1 s.2 P} +
        2 * Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) * Fintype.card F := by
  convert card_badRelativeAffineFoldChallenges_le domain f g hgap Λ₀ Λ₁ c (fun _ ↦ True)
    (fun p hp _ ↦ hviol p hp) u₀ v c₀ c₁

open Classical in
/-- **The relative count at the empty predicate.** With `Bp = False`, the violation hypothesis
holds vacuously, and no near pair satisfies `Bp`. -/
example (domain : ι ↪ F) (f g : Fin t → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1)) (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (u₀ v c₀ c₁ : F) :
    #(badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ fun _ ↦ False) ≤
      #{s : F × F | ∃ P, IsInterleavedAffineExceptional domain g f d A 1 s.1 s.2 P} +
        2 * Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) * Fintype.card F := by
  convert card_badRelativeAffineFoldChallenges_le domain f g hgap Λ₀ Λ₁ c (fun _ ↦ False)
    (fun p _ h ↦ h.elim) u₀ v c₀ c₁

/-- **The relative count at the worked example.** For any row count and predicate `Bp`, suppose
every pair on the `A - 1` list satisfying `Bp` violates the original claim. Then at most
`integerAffineCount q (2²⁰) (2¹⁸) 576717 3 49 560000 + 2 ⋅ 5 q` challenges escape. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) (f g : Fin t → ι → F)
    (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F) (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (576717 - 1) (2 ^ 18), Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    (#(badRelativeAffineFoldChallenges domain f g 576717 (2 ^ 18) Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) : ℚ) ≤
      integerAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 3 49 560000 +
        2 * (5 : ℚ) * (Fintype.card F : ℚ) := by
  have hJ : Code.pairwiseJohnsonListBound (2 ^ 20) (2 ^ 18) (576717 - 1) = 5 := by decide
  have h := card_badRelativeAffineFoldChallenges_le_integerAffineCount (m := 3) (D := 49)
    (B := 560000) domain f g
    (by rw [hn]; norm_num) (by rw [hn]; decide) Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁
  rw [hn, hJ] at h
  exact_mod_cast h

end Fold

/-! ## Folding the constant words `(1, 0)` -/

/-- On at least two points, a linear candidate that agrees everywhere with the fold of
`(1, 0)` is the affine multiplier itself. The witnesses `(0, 1)` lose no columns. -/
private theorem constant_words_witness {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (domain : Fin n ↪ F) (hn : 1 < n) {α β : F} {P : Fin 1 → F[X]}
    (hP : ∀ r, (P r).degree ≤ 1)
    (hA : n ≤ #(interleavedAgreementSet domain 0 1 α β P)) :
    IsInterleavedLossWitness domain 0 1 1 α β P 0 1 := by
  have hall : interleavedAgreementSet domain 0 1 α β P = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hA))
  refine ⟨fun r ↦ ?_, by simp [interleavedAgreementLoss]⟩
  simp only [Pi.zero_apply, Pi.one_apply, mul_one, zero_add]
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ domain.injective (fun i ↦ ?_) ?_
  · have hi : i ∈ interleavedAgreementSet domain 0 1 α β P := hall ▸ Finset.mem_univ i
    simpa using (mem_interleavedAgreementSet _ _ _ _ _ _ _).mp hi r
  · rw [Fintype.card_fin]
    exact lt_of_le_of_lt (max_le (natDegree_le_of_degree_le (hP r))
      (natDegree_affineMultiplier_le α β)) hn

/-- At degree zero, the constant witness `1` makes the exceptional set empty. The bound
with natural subtraction therefore gives at most `2 ⋅ 1 ⋅ 5 = 10` escapes. -/
example : #(badRelativeAffineFoldChallenges dom (1 : Fin 1 → Fin 3 → ZMod 5) 0 3 0 0 0 1 0 0 0 0
    (fun _ ↦ True)) ≤ 10 := by
  have hnone (α β : ZMod 5) (P : Fin 1 → (ZMod 5)[X]) :
      ¬ IsInterleavedAffineExceptionalDegreeLE dom 0 1 0 3 1 α β P := by
    rintro ⟨hP, hA, hno⟩
    exact hno 0 1 (by simp) (by simp)
      (constant_words_witness dom (by decide) (fun r ↦ (hP r).trans (by norm_num)) hA)
  have h := card_badRelativeAffineFoldChallenges_le_of_degree_le (A := 3) (d := 0) dom
    (1 : Fin 1 → Fin 3 → ZMod 5) 0 (by decide) 0 0 1 (fun _ ↦ True) (by simp) 0 0 0 0
  simpa [hnone, Code.pairwiseJohnsonListBound, ZMod.card] using h

section DegreeOne

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The evaluation points `0` through `4` in `ZMod 13`. -/
private def dom13 : Fin 5 ↪ ZMod 13 := ⟨fun i ↦ (i : ℕ), by decide⟩

/-- Escapes for the constant predicate `b`, zero functionals and original claim `c = 1`. -/
private noncomputable def escapes (b : Prop) : Finset (ZMod 13 × ZMod 13) :=
  badRelativeAffineFoldChallenges dom13 (1 : Fin 1 → Fin 5 → ZMod 13) 0 5 1 0 0 1 0 0 0 0
    (fun _ ↦ b)

/-- The tuple `P = X` agrees at all five points and satisfies the folded claim at `(0, 1)`. -/
example : (0, 1) ∈ escapes True := by
  simp only [escapes, badRelativeAffineFoldChallenges, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun _ ↦ X, by simp, ?_,
    fun _ _ ↦ trivial, by simp [AffineFoldClaimHolds]⟩
  have hall : interleavedAgreementSet dom13 0 1 0 1 (fun _ : Fin 1 ↦ X) = Finset.univ := by
    ext i
    simp
  rw [hall, Finset.card_univ, Fintype.card_fin]

/-- At `(1, 0)`, the folded claim would require `0 = 1` for every candidate. -/
example (b : Prop) : (1, 0) ∉ escapes b := by
  simp only [escapes, badRelativeAffineFoldChallenges, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨P, -, -, -, hclaim⟩
  simp [AffineFoldClaimHolds] at hclaim

/-- The pair `(1, 0)` agrees on every column, so the empty predicate excludes `(0, 1)`. -/
example : (0, 1) ∉ escapes False := by
  simp only [escapes, badRelativeAffineFoldChallenges, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨P, -, -, hpull, -⟩
  exact hpull (1, 0) (by simp [IsInterleavedNearPair])

/-- The exceptional set is empty. The two counts give bounds of 26 and 140 among 169
challenges, since the zero functionals violate the claim on every pair. -/
private theorem escape_counts (b : Prop) : #(escapes b) ≤ 26 ∧ (#(escapes b) : ℚ) ≤ 140 := by
  let f : Fin 1 → Fin 5 → ZMod 13 := 1
  let Λ : (Fin 1 → (ZMod 13)[X]) →ₗ[ZMod 13] ZMod 13 := 0
  have hviol : ∀ p ∈ pairList dom13 f 0 (5 - 1) 1, b → Λ p.1 + Λ p.2 ≠ 1 := by simp [Λ]
  have hgap : Fintype.card (Fin 5) * 1 < (5 - 1) * (5 - 1) := by decide
  constructor
  · have hnone (α β : ZMod 13) (P : Fin 1 → (ZMod 13)[X]) :
        ¬ IsInterleavedAffineExceptional dom13 0 f 1 5 1 α β P := by
      rintro ⟨hP, hA, hno⟩
      exact hno 0 1 (by simp) (by simp) (constant_words_witness dom13 (by decide) hP hA)
    have h := card_badRelativeAffineFoldChallenges_le dom13 f 0 hgap Λ Λ 1 (fun _ ↦ b) hviol 0 0 0 0
    simpa [escapes, hnone, Code.pairwiseJohnsonListBound, ZMod.card] using h
  · have hadm : IntegerAffineParams (Fintype.card (Fin 5)) 1 5 1 1 4 := by decide +kernel
    have h := card_badRelativeAffineFoldChallenges_le_integerAffineCount dom13 f 0 hgap hadm Λ Λ 1
      (fun _ ↦ b) hviol 0 0 0 0
    rw [Fintype.card_fin, ZMod.card] at h
    exact h.trans (by decide +kernel)

/-- Both bounds apply when all near pairs are allowed. -/
example : #(escapes True) ≤ 26 ∧ (#(escapes True) : ℚ) ≤ 140 := escape_counts True

/-- Both bounds apply when no near pairs are allowed. -/
example : #(escapes False) ≤ 26 ∧ (#(escapes False) : ℚ) ≤ 140 := escape_counts False

end DegreeOne

/-! ## Axioms -/

/-- info: 'ReedSolomon.card_badRelativeAffineFoldChallenges_le_of_degree_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_badRelativeAffineFoldChallenges_le_of_degree_le

/-- info: 'ReedSolomon.card_badRelativeAffineFoldChallenges_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_badRelativeAffineFoldChallenges_le

/-- info: 'ReedSolomon.card_badRelativeAffineFoldChallenges_le_integerAffineCount' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_badRelativeAffineFoldChallenges_le_integerAffineCount

end RelativeFoldTest
