/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.FreeThreshold

/-!
# Free persistence threshold acceptance cases

This file tests the results of
`ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.FreeThreshold`.

The examples use the worked example `(n, d, A, m, D) = (2²⁰, 2¹⁸, 576717, 3, 49)` of Remark 5.3
of [CWYZ26], with `Z`-degree budget `M = 6`, over a field of `2⁶⁴` elements. The persistence
threshold `B` is free. The thresholds `B = 540000`, `560000` and `567980` are admissible, and the
count shrinks as `B` decreases through them, because the factor `(n / (A - B))²` of the
nonpersistent terms falls faster than the Johnson factor `J` grows. At `B = 540000` the error
bound is below `2⁻⁵⁷`, while at `B = 567980` it is not below `2⁻⁵⁵`. The threshold
`B = 2¹⁹ + 1` is also admissible, but its Johnson factor is `2³⁸` and its count is far larger, so
admissibility alone does not make a threshold useful. Two admissible thresholds give the smaller
of the two counts. A small tuple shows that the budget `M` is free: the interpolation has
surplus at `M = 1` but not at `M = 0`.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

open ReedSolomon Polynomial
open scoped Finset

namespace FreeThresholdTest

/-! ## Parameters -/

/-- The worked example at the integer root budget `M = 6` and the thresholds below are
free-threshold parameters. -/
theorem workedExample {ι : Type*} [Fintype ι] (hn : Fintype.card ι = 2 ^ 20) {B : ℕ}
    (hB : IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 B) :
    FreeThresholdParams (Fintype.card ι) (2 ^ 18) 576717 B 3 49 6 := by
  rw [hn]
  have h := hB.toFreeThresholdParams
  rwa [show integerRootBudget (2 ^ 18) 576717 3 49 = 6 by decide] at h

/-- At `η = 1/20`, the worked example has agreement threshold `576717` and persistence
threshold `550502`. -/
example : affineThreshold (2 ^ 18) (2 ^ 20) (1 / 20) = 576717 ∧
    affinePersistenceThreshold (2 ^ 18) (2 ^ 20) 1 (1 / 20) = 550502 := by
  have hsqrt : Real.sqrt (((2 ^ 18 : ℕ) : ℝ) / ((2 ^ 20 : ℕ) : ℝ)) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  rw [affineThreshold, affinePersistenceThreshold, hsqrt]
  constructor
  · rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  · change _ = 550503 - 1
    congr 1
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num

/-- The worked example is admissible at the threshold derived from `η = 1/20`. -/
example : IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 550502 := by decide

/-- The worked example is admissible at `B = 540000`. -/
example : IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 540000 := by decide

/-- The worked example is admissible at `B = 560000`. -/
example : IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 560000 := by decide

/-- The worked example is admissible at `B = 567980`. -/
example : IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 567980 := by decide

/-- The worked example is admissible at `B = 2¹⁹ + 1`, where `B² = n (d + 1) + 1`. -/
example : IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 (2 ^ 19 + 1) := by decide

/-- The worked example is not admissible at `B = 2¹⁹`, where `B² < n (d + 1)`. -/
example : ¬ IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 (2 ^ 19) := by decide

/-- At `(n, d, A, B, m, D, M) = (8, 1, 7, 5, 1, 1, 1)` the interpolation has more monomials than
constraints. -/
example : FreeThresholdParams 8 1 7 5 1 1 1 := by decide

/-- With the budget `M = 0` at the same tuple the interpolation has `12` monomials and `16`
constraints, so the parameters are rejected. -/
example : ¬ FreeThresholdParams 8 1 7 5 1 1 0 := by decide

/-- With `B = 4` at the same tuple the Johnson condition fails, since `n (d + 1) = B² = 16`. -/
example : ¬ FreeThresholdParams 8 1 7 4 1 1 1 := by decide

/-- With `B = A` at the same tuple the persistence threshold is not below the agreement
threshold. -/
example : ¬ FreeThresholdParams 8 1 7 7 1 1 1 := by decide

/-- At `A = 8` and `D = 2`, a budget of `M = 1` suffices even though the integer budget is 2. -/
example : FreeThresholdParams 8 1 8 5 1 2 1 ∧ integerRootBudget 1 8 1 2 = 2 := by decide

/-! ## The count -/

-- Reducing the root budget from 2 to 1 strictly improves the count.
/-- info: true -/
#guard_msgs in
#eval decide (freeAffineCount 101 8 1 8 2 1 5 < integerAffineCount 101 8 1 8 1 2 5)

/-- The integer count is the free count at the integer root budget `M = 6`. -/
example : integerAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 3 49 560000 =
    freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 560000 := by
  rw [integerAffineCount_eq_freeAffineCount]
  rfl

/-- info: true -/
#guard_msgs in
#eval decide (integerAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 3 49 560000 =
  freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 560000)

/-- The Johnson factor at `B = 540000` is `17`, against `8` at `B = 560000`. -/
example : Code.pairwiseJohnsonListBound (2 ^ 20) (2 ^ 18 + 1) 540000 = 17 := by decide

/-- The Johnson factor at `B = 2¹⁹ + 1` is `2³⁸`, because `B² - n (d + 1) = 1`. -/
example : Code.pairwiseJohnsonListBound (2 ^ 20) (2 ^ 18 + 1) (2 ^ 19 + 1) = 2 ^ 38 := by decide

-- At fixed budgets, B = 540000 improves on the threshold derived from η = 1/20.
/-- info: true -/
#guard_msgs in
#eval decide (freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 540000 <
  freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 550502)

-- The count at `B = 540000` is smaller than at `B = 560000`.
/-- info: true -/
#guard_msgs in
#eval decide (freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 540000 <
  freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 560000)

-- The count at `B = 560000` is smaller than at `B = 567980`.
/-- info: true -/
#guard_msgs in
#eval decide (freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 560000 <
  freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 567980)

-- The persistent term grows as `B` falls, from `6 · 2⁶⁴` at `B = 567980` to `8 · 2⁶⁴` at
-- `B = 560000`, so the count does not follow the Johnson factor alone.
/-- info: true -/
#guard_msgs in
#eval decide (integerPersistentCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 567980 <
  integerPersistentCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 560000)

-- The admissible threshold `B = 2¹⁹ + 1` has a count above that of `B = 567980`.
/-- info: true -/
#guard_msgs in
#eval decide (freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 567980 <
  freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 (2 ^ 19 + 1))

-- At `B = 540000` the count over `q²` is below `2⁻⁵⁷`.
/-- info: true -/
#guard_msgs in
#eval decide (freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 540000 * 2 ^ 57 < 2 ^ 128)

-- At `B = 567980` the count over `q²` is not below `2⁻⁵⁵`.
/-- info: false -/
#guard_msgs in
#eval decide (freeAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 49 6 567980 * 2 ^ 55 < 2 ^ 128)

/-! ## The bounds -/

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι : Type*} [Fintype ι]

/-- **The error is small at the free threshold.** Over a field of `2⁶⁴` elements, the interleaved
affine MCA error of the worked example at `B = 540000` is below `2⁻⁵⁷` for any number of rows. -/
example (hn : Fintype.card ι = 2 ^ 20) (hq : Fintype.card F = 2 ^ 64) (domain : ι ↪ F) (t : ℕ) :
    interleavedAffineMcaError domain t (2 ^ 18) 576717 1 < 2⁻¹ ^ 57 := by
  refine lt_of_le_of_lt (interleavedAffineMcaError_le_freeAffineCount domain t
    (workedExample hn (B := 540000) (by decide))) ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  unfold freeAffineCount integerPersistentCount
  rw [Nat.choose_two_right, hn, hq]
  norm_num [Code.pairwiseJohnsonListBound, freeNonpersistentCount]

open Classical in
/-- **The interleaved count at the free threshold.** For any number of rows, at most
`freeAffineCount q (2²⁰) (2¹⁸) 576717 49 6 540000` shared challenges have an exceptional tuple at
loss one. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) {t : ℕ} (f g : Fin t → ι → F) :
    (#{c : F × F | ∃ P, IsInterleavedAffineExceptional domain f g (2 ^ 18) 576717 1 c.1 c.2 P} :
        ℚ) ≤
      freeAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 49 6 540000 := by
  rw [← hn]
  exact card_interleavedAffineExceptional_le_freeAffineCount domain f g
    (workedExample hn (B := 540000) (by decide))

/-- **Two thresholds, the smaller count.** One set of challenges serves both `B = 540000` and
`B = 560000`, and its size is at most the smaller of the two counts. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) {t : ℕ} (f g : Fin t → ι → F) :
    ∃ S : Finset (F × F),
      (#S : ℚ) ≤ min
        (freeAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 49 6 540000)
        (freeAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 49 6 560000) ∧
      ∀ c ∉ S, ∀ P, ¬ IsInterleavedAffineExceptional domain f g (2 ^ 18) 576717 1 c.1 c.2 P := by
  rw [← hn]
  exact exists_interleavedAffineExceptional_finset_card_le_min domain f g
    (workedExample hn (B := 540000) (by decide)) (workedExample hn (B := 560000) (by decide))

/-- **One word, challenges from a subfield.** The count for one word at the free threshold, with
challenges from `F` mapped into itself by the identity embedding. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) (f g : ι → F) :
    ∃ Ex : Finset (F × F),
      (#Ex : ℚ) ≤ freeAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 49 6 540000 ∧
        ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g (2 ^ 18) 576717 1 c.1 c.2 P := by
  rw [← hn]
  exact exists_affineExceptional_finset_card_map_le_of_freeThresholdParams domain f g (.refl F)
    (workedExample hn (B := 540000) (by decide))

/-- **The relative fold count at the free threshold.** The Johnson hypothesis of
`ReedSolomon.card_badRelativeAffineFoldChallenges_le` is not an extra assumption. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) {t : ℕ} (f g : Fin t → ι → F)
    (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (576717 - 1) (2 ^ 18), Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    (#(badRelativeAffineFoldChallenges domain f g 576717 (2 ^ 18) Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) : ℚ) ≤
      freeAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 49 6 540000 +
        2 * (Code.pairwiseJohnsonListBound (2 ^ 20) (2 ^ 18) (576717 - 1) : ℚ) *
          (Fintype.card F : ℚ) := by
  rw [← hn]
  exact card_badRelativeAffineFoldChallenges_le_freeAffineCount domain f g
    (workedExample hn (B := 540000) (by decide)) Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁

/-- **The equal-degree error at the free threshold.** -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) :
    equalDegreeMcaError domain (2 ^ 18) 576717 1 ≤
      ENNReal.ofReal ((freeAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 49 6 540000 : ℝ) /
        (Fintype.card F : ℝ) ^ 2 +
        ((⌊((2 ^ 20 : ℕ) : ℝ) * ((576717 : ℝ) - 1 - ((2 ^ 18 : ℕ) : ℝ)) /
          ((((576717 : ℕ) : ℝ) - 1) ^ 2 - ((2 ^ 20 : ℕ) : ℝ) * ((2 ^ 18 : ℕ) : ℝ))⌋₊ : ℕ) : ℝ) /
            Fintype.card F) := by
  rw [← hn]
  exact equalDegreeMcaError_le_of_freeThresholdParams domain
    (workedExample hn (B := 540000) (by decide))

/-- At `B = 540000`, the linear-claim bound is below `74 / 2⁶⁴`. Doubling the Johnson term
would put the bound above this cutoff. -/
example (hn : Fintype.card ι = 2 ^ 20) (hq : Fintype.card F = 2 ^ 64) (domain : ι ↪ F) :
    linearClaimMcaError domain (2 ^ 18) 576717 1 < ENNReal.ofReal (74 / 2 ^ 64) := by
  refine lt_of_le_of_lt (linearClaimMcaError_le_of_freeThresholdParams domain
    (workedExample hn (B := 540000) (by decide))) ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  unfold freeAffineCount integerPersistentCount
  rw [Nat.choose_two_right, hn, hq]
  norm_num [Code.pairwiseJohnsonListBound, freeNonpersistentCount]

/-! ## Axioms -/

/-- info: 'ReedSolomon.IntegerAffineParams.toFreeThresholdParams' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.IntegerAffineParams.toFreeThresholdParams

/-- info: 'ReedSolomon.AffineParams.toFreeThresholdParams' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.AffineParams.toFreeThresholdParams

/-- info: 'ReedSolomon.exists_finset_card_le_forall_isAffinePersistent_of_freeThresholdParams'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_finset_card_le_forall_isAffinePersistent_of_freeThresholdParams

/-- info: 'ReedSolomon.exists_affineExceptional_finset_card_map_le_of_freeThresholdParams'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_affineExceptional_finset_card_map_le_of_freeThresholdParams

/-- info: 'ReedSolomon.exists_affineExceptional_finset_card_map_le_min' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_affineExceptional_finset_card_map_le_min

/-- info: 'ReedSolomon.exists_affineExceptional_finset_card_le_of_freeThresholdParams'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_affineExceptional_finset_card_le_of_freeThresholdParams

/-- info: 'ReedSolomon.affineMcaError_le_of_freeThresholdParams' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.affineMcaError_le_of_freeThresholdParams

/-- info: 'ReedSolomon.exists_interleavedAffineExceptional_finset_card_le_of_freeThresholdParams'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_interleavedAffineExceptional_finset_card_le_of_freeThresholdParams

/-- info: 'ReedSolomon.card_interleavedAffineExceptional_le_freeAffineCount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.card_interleavedAffineExceptional_le_freeAffineCount

/-- info: 'ReedSolomon.interleavedAffineMcaError_le_freeAffineCount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.interleavedAffineMcaError_le_freeAffineCount

/-- info: 'ReedSolomon.exists_interleavedAffineExceptional_finset_card_le_min' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_interleavedAffineExceptional_finset_card_le_min

/-- info: 'ReedSolomon.card_badRelativeAffineFoldChallenges_le_freeAffineCount'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.card_badRelativeAffineFoldChallenges_le_freeAffineCount

/-- info: 'ReedSolomon.interleavedEqualDegreeMcaError_le_of_freeThresholdParams' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.interleavedEqualDegreeMcaError_le_of_freeThresholdParams

/-- info: 'ReedSolomon.equalDegreeMcaError_le_of_freeThresholdParams' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.equalDegreeMcaError_le_of_freeThresholdParams

/-- info: 'ReedSolomon.linearClaimMcaError_le_of_freeThresholdParams' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.linearClaimMcaError_le_of_freeThresholdParams

end FreeThresholdTest
