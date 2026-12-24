/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Relation.OracleInterface
public import CompPoly.Univariate.DegreeLT

/-!
# Computable polynomials of bounded degree as oracles

A computable polynomial of degree less than `d`, an element of `CompPoly.CPolynomial.DegreeLT F d`,
is an oracle that answers an evaluation query at a point `z` with its value at `z`. The instance
computes the value by Horner's rule, and its answers run under `#eval`. Whether a verifier that
queries the oracle runs depends on the verifier's other operations.

The legacy components in `ArkLib/ProofSystem/Component/` use these oracles. Generator batching
(`GeneratorBatch.lean`) takes oracles of `DegreeLT F d`, and the quotient zero test
(`QuotientZeroTest.lean`) takes oracles of `DegreeLT F (d + 1)`. On the interaction layer, the
zero test `VanishingCheck.Univariate.zeroTest` sends its quotient as an oracle of `DegreeLT F n`,
and the residual `VanishingCheck.Univariate.Residual.ofOracle` reads its polynomial from one.

The Mathlib counterpart is `OracleInterface.instPolynomialDegreeLT` on `F⦃< d⦄[X]`, which answers
with `Polynomial.eval`. The theorem `CompPoly.CPolynomial.DegreeLT.answer_eq_eval` states that the
two agree through the Mathlib view `CompPoly.CPolynomial.DegreeLT.toPoly`.

## Main definitions

* `CompPoly.CPolynomial.DegreeLT.instOracleInterface`: a polynomial of degree less than `d` answers
  a query `z : F` with its value at `z`, computed by `CompPoly.CPolynomial.evalHorner`.

## Main statements

* `CompPoly.CPolynomial.DegreeLT.answer_eq_eval`: the answer at `z` is the value at `z` of the
  Mathlib view.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19]: its polynomial oracles are
  queried by evaluation at a point, as here.
-/

@[expose] public section

open OracleSpec
open scoped Polynomial

namespace CompPoly.CPolynomial.DegreeLT

variable {F : Type} [Semiring F] {d : ℕ}

/-- A polynomial of degree less than `d` answers an evaluation query at `z` with its value,
computed by Horner's rule. -/
@[reducible, inline]
instance instOracleInterface : OracleInterface (DegreeLT F d) where
  Query := F
  spec := F →ₒ F
  answer p z := evalHorner z p.val

/-- The answer of a polynomial of degree less than `d` to the query `z` is the value at `z` of its
Mathlib view. -/
theorem answer_eq_eval [BEq F] [LawfulBEq F] (p : DegreeLT F d) (z : F) :
    OracleInterface.answer p z = (p.toPoly : F[X]).eval z := by
  change evalHorner z p.val = _
  rw [eval_horner_eq_eval, eval_eq_eval_toPoly]

end CompPoly.CPolynomial.DegreeLT
