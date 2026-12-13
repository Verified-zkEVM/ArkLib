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
* `bindBot t r` sets the lowest coordinate to `r`. It is `CMlPolynomialEval.evalMleLayer`, the
  interpolation layer of CompPoly's evaluation. Entry `i` of the result is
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

/-- **Set the lowest coordinate of a table to `r`.** It is the interpolation layer
`CMlPolynomialEval.evalMleLayer`. Entry `i` of the result is
`(1 - r) * t[2 * i] + r * t[2 * i + 1]`: the entries with the lowest bit `0` and `1`, combined by
the line through them. -/
abbrev bindBot {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) : CMlPolynomialEval R n :=
  evalMleLayer t r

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
  simp [bindTop]

/-- The entries of a table with its lowest coordinate set to `r`. -/
theorem getElem_bindBot {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (i : ℕ)
    (hi : i < 2 ^ n) :
    (bindBot t r)[i] =
      (1 - r) * t[2 * i]'(by rw [pow_succ]; omega) +
        r * t[2 * i + 1]'(by rw [pow_succ]; omega) := by
  simp [bindBot, evalMleLayer, evalMleStep, Vector.get_eq_getElem]

/-- Interpolating opposite ends of the table commutes. -/
private theorem bindBot_bindTop {n : ℕ} (t : CMlPolynomialEval R (n + 1 + 1)) (r s : R) :
    bindBot (bindTop t r) s = bindTop (bindBot t s) r := by
  ext i hi
  simp only [getElem_bindBot, getElem_bindTop]
  have he : 2 * (i + 2 ^ n) = 2 * i + 2 ^ (n + 1) := by rw [pow_succ]; omega
  simp only [he, Nat.add_right_comm (2 * i) (2 ^ (n + 1)) 1]
  ring

/-- **The value of a table with its highest coordinate set to `r`** at `z` is the value of the
table at `z` followed by `r`. -/
theorem evalMle_bindTop {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (z : Vector R n) :
    evalMle (bindTop t r) z = evalMle t (z.push r) := by
  induction n with
  | zero =>
    rw [evalMle_zero, evalMle_succ, evalMle_zero]
    have h : (z.push r).head = r := Vector.getElem_push_eq
    rw [h]
    rfl
  | succ n ih =>
    have hh : (z.push r).head = z.head := Vector.getElem_push_lt (by omega)
    have ht : (z.push r).tail = z.tail.push r := by
      ext i hi
      simp only [Vector.tail_eq_cast_extract, Vector.getElem_cast, Vector.getElem_extract,
        Vector.getElem_push]
      split_ifs <;> first | rfl | omega
    change evalMle (bindBot (bindTop t r) z.head) z.tail = _
    rw [bindBot_bindTop, ih, evalMle_succ t, hh, ht]

/-- **The value of a table with its lowest coordinate set to `r`** at `z` is the value of the table
at `z` preceded by `r`. -/
theorem evalMle_bindBot {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (z : Vector R n) :
    evalMle (bindBot t r) z = evalMle t (Vector.cons r z) := by
  rw [evalMle_succ t, Vector.head_cons, Vector.tail_cons]

/-- **The value of a table with its `j` highest coordinates set to `c`** at `z` is the value of the
table at `z` followed by the challenges, the last challenge first: the first challenge is the
highest coordinate. -/
theorem evalMle_restrictTop {k : ℕ} (j : ℕ) (t : CMlPolynomialEval R (k + j)) (c : Vector R j)
    (z : Vector R k) :
    evalMle (restrictTop j t c) z = evalMle t (z ++ c.reverse) := by
  induction j with
  | zero =>
    rw [restrictTop]
    congr 1
    exact Vector.ext fun i hi => (Vector.getElem_append_left hi).symm
  | succ j ih =>
    rw [restrictTop, ih, evalMle_bindTop]
    congr 1
    ext i hi
    simp only [Vector.getElem_push, Vector.getElem_append, Vector.getElem_reverse,
      Vector.getElem_ofFn]
    split_ifs <;> first | rfl | omega | congr 1; omega

/-- **The value of a table with its `j` lowest coordinates set to `c`** at `z` is the value of the
table at the challenges followed by `z`: the first challenge is the lowest coordinate. -/
theorem evalMle_restrictBot {k : ℕ} (j : ℕ) (t : CMlPolynomialEval R (k + j)) (c : Vector R j)
    (z : Vector R k) :
    evalMle (restrictBot j t c) z = evalMle t (Vector.cast (Nat.add_comm j k) (c ++ z)) := by
  induction j with
  | zero =>
    rw [restrictBot]
    congr 1
    ext i hi
    simp
  | succ j ih =>
    rw [restrictBot, ih, evalMle_bindBot]
    congr 1
    ext i hi
    cases i with
    | zero =>
      have h0 : (Vector.cons c[0] (Vector.cast (Nat.add_comm j k)
          ((Vector.ofFn fun i : Fin j => c[i.val + 1]) ++ z)))[0] = c[0] := by
        simpa [Vector.head] using Vector.head_cons c[0] (Vector.cast (Nat.add_comm j k)
          ((Vector.ofFn fun i : Fin j => c[i.val + 1]) ++ z))
      simp only [h0, Vector.getElem_cast, Vector.getElem_append]
      simp
    | succ i =>
      have hs (r : R) (v : Vector R (k + j)) :
          (Vector.cons r v)[i + 1] = v[i] := by
        have h := congrArg (fun u : Vector R (k + j) => u[i]) (Vector.tail_cons r v)
        simp only [Vector.tail_eq_cast_extract, Vector.getElem_cast,
          Vector.getElem_extract] at h
        simpa [Nat.add_comm 1 i] using h
      simp only [hs, Vector.getElem_cast, Vector.getElem_append, Vector.getElem_ofFn,
        Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]

end CompPoly.CMlPolynomialEval
