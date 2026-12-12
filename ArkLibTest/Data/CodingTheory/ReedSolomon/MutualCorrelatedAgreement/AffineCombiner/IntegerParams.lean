/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerParams

/-!
# Integer affine parameters acceptance cases

This file tests the module
`ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerParams`,
ported from leanVM.

The worked example of Remark 5.3 of [CWYZ26] is
`(n, d, A, m, D, B) = (2²⁰, 2¹⁸, 576717, 3, 49, 567980)`. It has `M = 6`, Johnson factor `6` at
the persistence threshold `B` with distance `d + 1`, and Johnson factor `5` at `A - 1` with
distance `d`, and the tuple is admissible. Changing one parameter breaks one condition: `m = 1`
breaks only the interpolation inequality, and `B = 2¹⁹` breaks only the Johnson condition
`n (d + 1) < B²`. A small case checks that the Johnson quotient is floored before the
multiplication by `max(q, C(n, 2))`.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

open ReedSolomon

namespace IntegerParamsTest

/-! ## The worked example -/

/-- The `Z`-degree budget of the worked example is `M = 6`. -/
example : integerRootBudget (2 ^ 18) 576717 3 49 = 6 := by decide

/-- The Johnson factor at the persistence threshold `B = 567980` with distance `d + 1` is `6`. -/
example : Code.pairwiseJohnsonListBound (2 ^ 20) (2 ^ 18 + 1) 567980 = 6 := by decide

/-- The Johnson factor at `A - 1 = 576716` with distance `d` is `5`. -/
example : Code.pairwiseJohnsonListBound (2 ^ 20) (2 ^ 18) (576717 - 1) = 5 := by decide

/-- The interpolation of the worked example has `310378496` equations and `317807462`
unknowns. -/
example : interpolationEquations (2 ^ 20) (2 ^ 18) 576717 3 49 = 310378496 ∧
    interpolationUnknowns (2 ^ 18) 576717 3 49 = 317807462 := by decide

/-- The worked example is admissible. -/
example : IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 567980 := by decide

/-! ## Rejected tuples -/

/-- With `m = 1`, `M = 2` and the interpolation has `52428800` equations but only `46759316`
unknowns. -/
example : integerRootBudget (2 ^ 18) 576717 1 49 = 2 ∧
    interpolationEquations (2 ^ 20) (2 ^ 18) 576717 1 49 = 52428800 ∧
    interpolationUnknowns (2 ^ 18) 576717 1 49 = 46759316 := by decide

/-- With `m = 1` the tuple is not admissible. -/
example : ¬ IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 1 49 567980 := by decide

/-- With `B = 2¹⁹`, `B² = 2³⁸ < n (d + 1) = 2³⁸ + 2²⁰`, and the tuple is not admissible. -/
example : ¬ IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 (2 ^ 19) := by decide

/-- With `B = d + 1`, the tuple is not admissible. -/
example : ¬ IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 (2 ^ 18 + 1) := by decide

/-! ## The counts -/

/-- The floor comes before the multiplication. At `n = 8`, `d = 1`, `B = 5` the real Johnson
factor is `8 · 3 / 9 = 8/3`, floored to `2`. With `q = 29 > C(8, 2) = 28` the persistent term is
`2 · 29 = 58`, below `⌊(8/3) · 29⌋ = 77`. -/
example : Code.pairwiseJohnsonListBound 8 2 5 = 2 ∧ integerPersistentCount 29 8 1 5 = 58 := by
  decide

/-! Over a field of `2⁶⁴` elements the persistent term of the worked example is `6 · 2⁶⁴`, since
`2⁶⁴ > C(2²⁰, 2)`. `decide` exceeds the recursion depth on `Nat.choose (2²⁰) 2`, so these
checks use `#eval`. -/

/-- info: true -/
#guard_msgs in
#eval integerPersistentCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 567980 = 6 * 2 ^ 64

/-- info: 1280060223766573570158342842785 / 76335169 -/
#guard_msgs in
#eval integerNonpersistentCount (2 ^ 20) (2 ^ 18) 576717 3 49 567980

/-- info: 1288509035724771772635472341409 / 76335169 -/
#guard_msgs in
#eval integerAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 3 49 567980

/-! Over a field of `2⁶⁴` elements the worked example gives an affine MCA error below `2⁻⁵⁴`,
but not below `2⁻⁵⁵`. -/

/-- info: true -/
#guard_msgs in
#eval decide
  (integerAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 3 49 567980 * 2 ^ 54 < (2 ^ 64) ^ 2)

/-- info: false -/
#guard_msgs in
#eval decide
  (integerAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 3 49 567980 * 2 ^ 55 < (2 ^ 64) ^ 2)

end IntegerParamsTest
