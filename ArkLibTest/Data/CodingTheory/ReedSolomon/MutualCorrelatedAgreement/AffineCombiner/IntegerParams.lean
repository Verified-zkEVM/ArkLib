/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerParams

/-!
# Integer affine parameters acceptance cases

This file tests the results of
`ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerParams`,
ported from leanVM.

The worked example takes `(n, d, A, m, D) = (2²⁰, 2¹⁸, 576717, 3, 49)` from Remark 5.3 of
[CWYZ26]. It has `M = 6` and Johnson factor `5` at `A - 1` for codes with pairwise agreement at
most `d`. At the persistence threshold `B = 567980` of the source, the Johnson factor at `B` for
codes with pairwise agreement at most `d + 1` is `6`, and the tuple is admissible. At
`B = 560000` that factor is `8`, the tuple is again admissible, and the error bound over a field
of `2⁶⁴` elements drops below `2⁻⁵⁵`. Changing one parameter breaks one condition: `m = 1` breaks
only the interpolation inequality, and `B = 2¹⁹` breaks only the Johnson condition
`n (d + 1) < B²`. A small case with `n (d + 1) = B²` checks that the Johnson condition is strict.
Another small case checks that the equation count stops at `min(m - 1, M)`, and a third that the
Johnson quotient is floored before the multiplication by `max(q, C(n, 2))`.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

open ReedSolomon

namespace IntegerParamsTest

/-! ## The worked example -/

/-- The `Z`-degree budget of the worked example is `M = 6`. -/
example : integerRootBudget (2 ^ 18) 576717 3 49 = 6 := by decide

/-- The Johnson factor at the persistence threshold `B = 567980` for codes with pairwise agreement
at most `d + 1` is `6`. -/
example : Code.pairwiseJohnsonListBound (2 ^ 20) (2 ^ 18 + 1) 567980 = 6 := by decide

/-- The Johnson factor at the persistence threshold `B = 560000` for codes with pairwise agreement
at most `d + 1` is `8`. -/
example : Code.pairwiseJohnsonListBound (2 ^ 20) (2 ^ 18 + 1) 560000 = 8 := by decide

/-- The Johnson factor at `A - 1 = 576716` for codes with pairwise agreement at most `d` is `5`. -/
example : Code.pairwiseJohnsonListBound (2 ^ 20) (2 ^ 18) (576717 - 1) = 5 := by decide

/-- The interpolation of the worked example has `310378496` equations and `317807462`
unknowns. -/
example : interpolationEquations (2 ^ 20) (2 ^ 18) 576717 3 49 = 310378496 ∧
    interpolationUnknowns (2 ^ 18) 576717 3 49 = 317807462 := by decide

/-- The worked example is admissible at `B = 567980`. -/
example : IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 567980 := by decide

/-- The worked example is admissible at `B = 560000`. -/
example : IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 560000 := by decide

/-! ## Rejected tuples -/

/-- With `m = 1`, `M = 2` and the interpolation has `52428800` equations but only `46759316`
unknowns. -/
example : integerRootBudget (2 ^ 18) 576717 1 49 = 2 ∧
    interpolationEquations (2 ^ 20) (2 ^ 18) 576717 1 49 = 52428800 ∧
    interpolationUnknowns (2 ^ 18) 576717 1 49 = 46759316 := by decide

/-- With `m = 1` the tuple is not admissible. -/
example : ¬ IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 1 49 560000 := by decide

/-- With `B = 2¹⁹`, `B² = 2³⁸ < n (d + 1) = 2³⁸ + 2²⁰`, and the tuple is not admissible. -/
example : ¬ IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 (2 ^ 19) := by decide

/-- With `B = d + 1`, the tuple is not admissible. -/
example : ¬ IntegerAffineParams (2 ^ 20) (2 ^ 18) 576717 3 49 (2 ^ 18 + 1) := by decide

/-- At `(n, d, A, m, D) = (8, 1, 7, 1, 1)` the budget is `M = 1`, and the interpolation has `16`
equations and `17` unknowns. -/
example : integerRootBudget 1 7 1 1 = 1 ∧ interpolationEquations 8 1 7 1 1 = 16 ∧
    interpolationUnknowns 1 7 1 1 = 17 := by decide

/-- At `(n, d, A, m, D, B) = (8, 1, 7, 1, 1, 4)` every condition holds except the Johnson
condition, where `n (d + 1) = B² = 16`, so the tuple is not admissible. -/
example : ¬ IntegerAffineParams 8 1 7 1 1 4 := by decide

/-! ## The counts -/

/-- The equation count stops at `min(m - 1, M)`. At `n = 5`, `d = 1`, `A = 5`, `m = 3`, `D = 13`
the budget is `M = 1 < m - 1`, so the equations are `5 (3 · 14 + 2 · 13) = 340`. Including order
two would give `400`. -/
example : integerRootBudget 1 5 3 13 = 1 ∧ interpolationEquations 5 1 5 3 13 = 340 := by decide

/-- The floor comes before the multiplication. At `n = 8`, `d = 1`, `B = 5` the real Johnson
factor is `8 · 3 / 9 = 8/3`, floored to `2`. With `q = 29 > C(8, 2) = 28` the persistent term is
`2 · 29 = 58`, below `⌊(8/3) · 29⌋ = 77`. -/
example : Code.pairwiseJohnsonListBound 8 2 5 = 2 ∧ integerPersistentCount 29 8 1 5 = 58 := by
  decide

/-- The persistent term takes the maximum with `C(n, 2)`. At `q = 13`, `n = 8`, `d = 1`, `B = 5` the
Johnson factor is `2` and the larger factor is `C(8, 2) = 28`, so the term is `56`. Using only `q`
would give `26`. -/
example : integerPersistentCount 13 8 1 5 = 56 := by decide

/-! Over a field of `2⁶⁴` elements the persistent term of the worked example is `8 · 2⁶⁴`, since
`2⁶⁴ > C(2²⁰, 2)`. `decide` exceeds the recursion depth on `Nat.choose (2²⁰) 2`, so these
checks use `#eval`. -/

/-- info: true -/
#guard_msgs in
#eval integerPersistentCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 560000 = 8 * 2 ^ 64

/-- info: true -/
#guard_msgs in
#eval decide (integerNonpersistentCount (2 ^ 20) (2 ^ 18) 576717 3 49 560000 =
  1280060223766573570646040973705 / 279458089)

/-- info: true -/
#guard_msgs in
#eval decide (integerAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 3 49 560000 =
  1321300958543461142131274748297 / 279458089)

/-! Over a field of `2⁶⁴` elements the worked example gives an affine MCA error below `2⁻⁵⁵`. -/

/-- info: true -/
#guard_msgs in
#eval decide
  (integerAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 3 49 560000 * 2 ^ 55 < (2 ^ 64) ^ 2)

/-! At `B = 567980`, the computed upper bound lies in `[2⁻⁵⁵, 2⁻⁵⁴)`. -/

/-- info: true -/
#guard_msgs in
#eval decide
  (integerAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 3 49 567980 * 2 ^ 54 < (2 ^ 64) ^ 2)

/-- info: false -/
#guard_msgs in
#eval decide
  (integerAffineCount (2 ^ 64) (2 ^ 20) (2 ^ 18) 576717 3 49 567980 * 2 ^ 55 < (2 ^ 64) ^ 2)

end IntegerParamsTest
