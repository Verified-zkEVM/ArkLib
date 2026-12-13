/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ToCompPoly.Multilinear.Basic

/-!
# Restricting a multilinear table

A table `t : CMlPolynomialEval R n` lists the values of a multilinear extension on the Boolean
cube, with the little-endian indexing of CompPoly: the bit `a` of the index is the coordinate `a`
of the point. A Sum-check over a table binds one variable per round. After the round, the prover
holds the table of the extension with that variable set to the challenge, which has half as many
entries. This file defines that one-variable *restriction* for the two orders in which Sum-check
binds variables, and its iteration over a vector of challenges.

* `bindTop t r` sets the highest coordinate to `r`. Entry `i` of the result is
  `(1 - r) * t[i] + r * t[i + 2 ^ n]`.
* `bindBot t r` sets the lowest coordinate to `r`. Entry `i` of the result is
  `(1 - r) * t[2 * i] + r * t[2 * i + 1]`.
* `restrictTop j t c` sets the `j` highest coordinates, the first challenge `c[0]` to the highest.
* `restrictBot j t c` sets the `j` lowest coordinates, the first challenge `c[0]` to the lowest.

Evaluating a restricted table at a point is evaluating the table at the point completed by the
challenges (`evalMle_bindTop`, `evalMle_bindBot`, `evalMle_restrictTop`, `evalMle_restrictBot`).

## Main definitions

* `CompPoly.CMlPolynomialEval.bindTop`, `CompPoly.CMlPolynomialEval.bindBot`: the restriction of one
  coordinate, the highest or the lowest.
* `CompPoly.CMlPolynomialEval.restrictTop`, `CompPoly.CMlPolynomialEval.restrictBot`: the
  restriction of `j` coordinates, from the highest or from the lowest.
* `CompPoly.CMlPolynomialEval.consPoint`: the point with one coordinate put in front.
* `CompPoly.CMlPolynomialEval.cast`: a table read with another, equal number of variables.

## Main statements

* `CompPoly.CMlPolynomialEval.evalMle_bindTop`, `CompPoly.CMlPolynomialEval.evalMle_bindBot`: the
  value of a restricted table is the value of the table at the completed point.
* `CompPoly.CMlPolynomialEval.evalMle_restrictTop`,
  `CompPoly.CMlPolynomialEval.evalMle_restrictBot`: the same for `j` coordinates.

## References

* [Thaler, J., *Proofs, Arguments, and Zero-Knowledge*][Thaler2023], Section 4.2, the table
  folding of the linear-time Sum-check prover.
-/

@[expose] public section

namespace CompPoly.CMlPolynomialEval

variable {R : Type*} [CommRing R]

/-- **A table read with another number of variables**, for equal numbers `n = n'`. -/
def cast {n n' : ℕ} (h : n = n') (t : CMlPolynomialEval R n) : CMlPolynomialEval R n' :=
  Vector.cast (congrArg (2 ^ ·) h) t

/-- **Set the highest coordinate of a table to `r`.** Entry `i` of the result is
`(1 - r) * t[i] + r * t[i + 2 ^ n]`: the entries with the highest bit `0` and `1`, combined by the
line through them. -/
def bindTop {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) : CMlPolynomialEval R n :=
  Vector.ofFn fun i : Fin (2 ^ n) =>
    (1 - r) * t[i.val]'(by have := i.isLt; rw [pow_succ]; omega) +
      r * t[i.val + 2 ^ n]'(by have := i.isLt; rw [pow_succ]; omega)

/-- **Set the lowest coordinate of a table to `r`.** Entry `i` of the result is
`(1 - r) * t[2 * i] + r * t[2 * i + 1]`: the entries with the lowest bit `0` and `1`, combined by
the line through them. -/
def bindBot {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) : CMlPolynomialEval R n :=
  Vector.ofFn fun i : Fin (2 ^ n) =>
    (1 - r) * t[2 * i.val]'(by have := i.isLt; rw [pow_succ]; omega) +
      r * t[2 * i.val + 1]'(by have := i.isLt; rw [pow_succ]; omega)

/-- **The point with the coordinate `r` put in front**: `r` is coordinate `0`, and the
coordinates of `z` follow. -/
def consPoint {n : ℕ} (r : R) (z : Vector R n) : Vector R (n + 1) :=
  Vector.ofFn (Fin.cons r fun j : Fin n => z[j])

/-- **Set the `j` highest coordinates of a table to the challenges `c`.** The first challenge
`c[0]` is set to the highest coordinate, `c[1]` to the next, and so on. -/
def restrictTop : {k : ℕ} → (j : ℕ) → CMlPolynomialEval R (k + j) → Vector R j →
    CMlPolynomialEval R k
  | _, 0, t, _ => t
  | _, j + 1, t, c => restrictTop j (bindTop t c[0]) (Vector.ofFn fun i : Fin j => c[i.val + 1])

/-- **Set the `j` lowest coordinates of a table to the challenges `c`.** The first challenge
`c[0]` is set to the lowest coordinate, `c[1]` to the next, and so on. -/
def restrictBot : {k : ℕ} → (j : ℕ) → CMlPolynomialEval R (k + j) → Vector R j →
    CMlPolynomialEval R k
  | _, 0, t, _ => t
  | _, j + 1, t, c => restrictBot j (bindBot t c[0]) (Vector.ofFn fun i : Fin j => c[i.val + 1])

/-- The entries of a table with its highest coordinate set to `r`. -/
theorem getElem_bindTop {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (i : ℕ)
    (hi : i < 2 ^ n) :
    (bindTop t r)[i] =
      (1 - r) * t[i]'(by rw [pow_succ]; omega) +
        r * t[i + 2 ^ n]'(by rw [pow_succ]; omega) := by
  sorry

/-- The entries of a table with its lowest coordinate set to `r`. -/
theorem getElem_bindBot {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (i : ℕ)
    (hi : i < 2 ^ n) :
    (bindBot t r)[i] =
      (1 - r) * t[2 * i]'(by rw [pow_succ]; omega) +
        r * t[2 * i + 1]'(by rw [pow_succ]; omega) := by
  sorry

/-- **The value of a table with its highest coordinate set to `r`** at `z` is the value of the
table at `z` followed by `r`. -/
theorem evalMle_bindTop {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (z : Vector R n) :
    evalMle (bindTop t r) z = evalMle t (z.push r) := by
  sorry

/-- **The value of a table with its lowest coordinate set to `r`** at `z` is the value of the table
at `z` preceded by `r`. -/
theorem evalMle_bindBot {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (z : Vector R n) :
    evalMle (bindBot t r) z = evalMle t (consPoint r z) := by
  sorry

/-- **The value of a table with its `j` highest coordinates set to `c`** at `z` is the value of the
table at `z` followed by the challenges, the last challenge first: the first challenge is the
highest coordinate. -/
theorem evalMle_restrictTop {k : ℕ} (j : ℕ) (t : CMlPolynomialEval R (k + j)) (c : Vector R j)
    (z : Vector R k) :
    evalMle (restrictTop j t c) z = evalMle t (z ++ c.reverse) := by
  sorry

/-- **The value of a table with its `j` lowest coordinates set to `c`** at `z` is the value of the
table at the challenges followed by `z`: the first challenge is the lowest coordinate. -/
theorem evalMle_restrictBot {k : ℕ} (j : ℕ) (t : CMlPolynomialEval R (k + j)) (c : Vector R j)
    (z : Vector R k) :
    evalMle (restrictBot j t c) z = evalMle t (Vector.cast (Nat.add_comm j k) (c ++ z)) := by
  sorry

end CompPoly.CMlPolynomialEval
