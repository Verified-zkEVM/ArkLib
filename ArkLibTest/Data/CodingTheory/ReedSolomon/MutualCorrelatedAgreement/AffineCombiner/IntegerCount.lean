/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerCount

/-!
# Integer affine count acceptance cases

This file tests the results of
`ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerCount`,
ported from leanVM.

The examples instantiate the counts at the worked example
`(n, d, A, m, D) = (2²⁰, 2¹⁸, 576717, 3, 49)` of Remark 5.3 of [CWYZ26] on any domain of `2²⁰`
points, with the persistence threshold `B = 560000` and admissibility discharged by `decide`.
Over a field of `2⁶⁴` elements the resulting error bound is below `2⁻⁵⁵`. The bound holds for
every number of rows, and with zero rows no challenge is exceptional. The last example applies
the count to one word, with free thresholds and the full constraint condition, at the same
tuple.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

open ReedSolomon Polynomial.SymbolicInterpolation
open scoped Finset

namespace IntegerCountTest

/-- The worked example is admissible on any domain of `2²⁰` points. -/
theorem workedExample {ι : Type*} [Fintype ι] (hn : Fintype.card ι = 2 ^ 20) :
    IntegerAffineParams (Fintype.card ι) (2 ^ 18) 576717 3 49 560000 :=
  by rw [hn]; decide

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι : Type*} [Fintype ι]

open Classical in
/-- **The interleaved count at the worked example.** For any number of rows, at most
`integerAffineCount q (2²⁰) (2¹⁸) 576717 3 49 560000` shared challenges have an exceptional
tuple at loss one. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) {t : ℕ} (f g : Fin t → ι → F) :
    (#{c : F × F | ∃ P, IsInterleavedAffineExceptional domain f g (2 ^ 18) 576717 1 c.1 c.2 P} :
        ℚ) ≤
      integerAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 3 49 560000 := by
  rw [← hn]
  exact card_interleavedAffineExceptional_le_integerAffineCount domain f g (workedExample hn)

/-- **The error is small.** Over a field of `2⁶⁴` elements, the interleaved affine MCA error of
the worked example is below `2⁻⁵⁵` for any number of rows. The numerical comparison is the
`#eval` check in the test of `IntegerParams`. -/
example (hn : Fintype.card ι = 2 ^ 20) (hq : Fintype.card F = 2 ^ 64) (domain : ι ↪ F) (t : ℕ) :
    interleavedAffineMcaError domain t (2 ^ 18) 576717 1 < 2⁻¹ ^ 55 := by
  refine lt_of_le_of_lt
    (interleavedAffineMcaError_le_integerAffineCount domain t (workedExample hn)) ?_
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  unfold integerAffineCount integerPersistentCount
  -- Expand the binomial coefficient before substituting the domain size.
  rw [Nat.choose_two_right, hn, hq]
  norm_num [Code.pairwiseJohnsonListBound, integerNonpersistentCount, integerRootBudget]

open Classical in
/-- With no rows, no challenge has an exceptional tuple: the empty witness tuples lose no
agreement points. -/
example (domain : ι ↪ F) (f g : Fin 0 → ι → F) (d A : ℕ) :
    #{c : F × F | ∃ P, IsInterleavedAffineExceptional domain f g d A 1 c.1 c.2 P} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro c - ⟨P, hP⟩
  exact hP.2.2 P P (fun r ↦ r.elim0) (fun r ↦ r.elim0)
    ⟨fun r ↦ r.elim0, by simp [interleavedAgreementLoss]⟩

/-- With no rows, the count at the worked example applies. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) (f g : Fin 0 → ι → F) :
    ∃ S : Finset (F × F),
      (#S : ℚ) ≤ integerAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 3 49 560000 ∧
        ∀ c ∉ S, ∀ P, ¬ IsInterleavedAffineExceptional domain f g (2 ^ 18) 576717 1 c.1 c.2 P := by
  rw [← hn]
  exact exists_interleavedAffineExceptional_finset_card_le_of_integerAffineParams domain f g
    (workedExample hn)

/-- **One word.** Outside at most `integerNonpersistentCount` challenges, every exceptional
candidate of the worked example is persistent at `B = 560000`. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) (f g : ι → F) :
    ∃ Ex : Finset (F × F),
      (#Ex : ℚ) ≤ integerNonpersistentCount (2 ^ 20) (2 ^ 18) 576717 3 49 560000 ∧
        ∀ c ∉ Ex, ∀ P, IsAffineExceptional domain f g (2 ^ 18) 576717 1 c.1 c.2 P →
          IsAffinePersistent domain f g (2 ^ 18) 560000 c.1 c.2 P := by
  rw [← hn]
  exact exists_finset_card_le_forall_isAffinePersistent_of_integerAffineParams domain f g
    (workedExample hn)

/-- The prime modulus makes ZMod 29 a field for the mapped count. -/
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- The domain of eight points `0, …, 7` of `ZMod 29`. -/
def smallDomain : Fin 8 ↪ ZMod 29 := Fin.castLEEmb (by norm_num : 8 ≤ 29)

/-- The `13` challenges embed into `ZMod 29` as its first `13` elements. -/
def smallChallenges : Fin 13 ↪ ZMod 29 := Fin.castLEEmb (by norm_num : 13 ≤ 29)

/-- The small tuple `(n, d, A, m, D, B) = (8, 1, 7, 1, 1, 5)` is admissible. -/
theorem smallExample : IntegerAffineParams (Fintype.card (Fin 8)) 1 7 1 1 5 := by decide

/-- **One word, challenges from a proper subset.** The count at admissible parameters, with `13`
challenges embedded into `ZMod 29`. The challenge count `q = 13` enters the bound `121`. Using the
field size `29` would give `123`. -/
example (f g : Fin 8 → ZMod 29) :
    ∃ Ex : Finset (Fin 13 × Fin 13),
      (#Ex : ℚ) ≤ 121 ∧
        ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional smallDomain f g 1 7 1
          (smallChallenges c.1) (smallChallenges c.2) P := by
  obtain ⟨Ex, hEx, hgood⟩ := exists_affineExceptional_finset_card_map_le_of_integerAffineParams
    smallDomain f g smallChallenges smallExample
  refine ⟨Ex, hEx.trans ?_, hgood⟩
  norm_num [integerAffineCount, integerPersistentCount, integerNonpersistentCount,
    Code.pairwiseJohnsonListBound, integerRootBudget, Nat.choose_two_right]

/-- **One word, challenges from a subset.** The count at admissible parameters, with challenges
from `F` itself through the identity embedding. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) (f g : ι → F) :
    ∃ Ex : Finset (F × F),
      (#Ex : ℚ) ≤ integerAffineCount (Fintype.card F) (2 ^ 20) (2 ^ 18) 576717 3 49 560000 ∧
        ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g (2 ^ 18) 576717 1 c.1 c.2 P := by
  rw [← hn]
  exact exists_affineExceptional_finset_card_map_le_of_integerAffineParams domain f g
    (.refl F) (workedExample hn)

/-- **Free thresholds.** The worked example satisfies the hypotheses of the free-threshold count
with the full constraint condition at `M = 6`. -/
example (hn : Fintype.card ι = 2 ^ 20) (domain : ι ↪ F) (f g : ι → F) :
    ∃ Ex : Finset (F × F), (#Ex : ℝ) ≤
        (integerPersistentCount (Fintype.card F) (Fintype.card ι) (2 ^ 18) 560000 : ℝ) +
          (49 ^ 2 + 4 * (2 ^ 18) ^ 2 * 6 ^ 2 * 49 ^ 3 *
            ((Fintype.card ι : ℝ) / (576717 - 560000 : ℕ)) ^ 2) ∧
      ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g (2 ^ 18) 576717 1 c.1 c.2 P := by
  have h := (workedExample hn).surplus
  rw [show integerRootBudget (2 ^ 18) 576717 3 49 = 6 by decide] at h
  exact_mod_cast exists_affineExceptional_finset_card_map_le_of_surplus domain f g (.refl F)
    (M := 6) (by decide) (by decide) (by rw [hn]; decide) h (by rw [hn]; decide)

end IntegerCountTest

/-- info: 'ReedSolomon.card_monomialSupport_succ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.card_monomialSupport_succ
