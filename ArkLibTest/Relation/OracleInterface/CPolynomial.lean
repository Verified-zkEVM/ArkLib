/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Relation.OracleInterface.CPolynomial
import Mathlib.Algebra.Field.ZMod

/-!
# Evaluation queries to computable polynomials of bounded degree

The polynomial `p = 3 + 2X + X² = (X + 1)² + 2` over `𝔽₇` has degree less than `3`. Worked out by
hand, its values at `z = 0, 1, …, 6` are `3, 6, 4, 4, 6, 3, 2`. The checks below run the oracle
instance on `p` with `#eval` and compare its answers with these values. Widening the cutoff with
`castLE` keeps every answer, and the zero polynomial answers `0`.
-/

open CompPoly

namespace ArkLibTest.CPolynomialOracle

private abbrev F := ZMod 7

/-- The polynomial `3 + 2X + X²`, from its coefficients in increasing degree. -/
private def p : CPolynomial.DegreeLT F 3 := CPolynomial.ofFnEquiv 3 ![3, 2, 1]

/-- The oracle answer of `q` to the query `z`. -/
private def ask {n : ℕ} (q : CPolynomial.DegreeLT F n) (z : F) : F := OracleInterface.answer q z

/-- info: [3, 6, 4, 4, 6, 3, 2] -/
#guard_msgs in
#eval [0, 1, 2, 3, 4, 5, 6].map (ask p)

/-- info: [3, 6, 4, 4, 6, 3, 2] -/
#guard_msgs in
#eval [0, 1, 2, 3, 4, 5, 6].map (ask (p.castLE (by decide : 3 ≤ 5)))

/-- info: [0, 0, 0, 0, 0, 0, 0] -/
#guard_msgs in
#eval [0, 1, 2, 3, 4, 5, 6].map (ask (0 : CPolynomial.DegreeLT F 3))

-- The answer is the value of the Mathlib view.
example (z : F) : ask p z = (p.toPoly : Polynomial F).eval z :=
  CPolynomial.DegreeLT.answer_eq_eval p z

/-- info: 'CompPoly.CPolynomial.DegreeLT.answer_eq_eval' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompPoly.CPolynomial.DegreeLT.answer_eq_eval

end ArkLibTest.CPolynomialOracle
