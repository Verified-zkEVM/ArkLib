/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas
-/
module

public import ArkLib.Data.MvPolynomial.Multilinear
public import CompPoly.Multilinear.Basic

/-!
# Evaluating a computable table as a multilinear extension

CompPoly indexes Boolean evaluation tables by `Fin (2 ^ n)`, while ArkLib's `MvPolynomial.MLE`
indexes its input by `Fin n → Fin 2`. The equivalence `finFunctionFinEquiv` identifies the two
little-endian indexings. Evaluating a `CMlPolynomialEval` at any point therefore agrees with
evaluating ArkLib's multilinear extension of the same table there.

Hachi's zero-check uses this identity to apply a nested-tree zero test to its computable tables.
For tables indexed by `Fin (2 ^ n)`, `eval_ofFn_eq_MvPolynomial_MLE'` states it with ArkLib's
`MvPolynomial.MLE'`.

At a point of the cube, the extension takes the table's entry
(`CompPoly.CMlPolynomialEval.eval_ofFn_boolean`). The value of the extension is affine in each
coordinate of the point (`CompPoly.CMlPolynomialEval.eval_ofFn_update`). A Sum-check over such a
table can use this to fix the variables of the point one at a time.

## Main statements

* `CompPoly.CMlPolynomialEval.eval_eq_MvPolynomial_MLE`,
  `CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE'`: evaluating a table agrees with
  evaluating ArkLib's multilinear extension of the table.
* `CompPoly.CMlPolynomialEval.eval_ofFn_boolean`: at a point of the cube, the extension takes the
  table's entry.
* `CompPoly.CMlPolynomialEval.eval_ofFn_cast`: evaluation does not depend on how the number of
  variables is written.
* `CompPoly.CMlPolynomialEval.eval_ofFn_update`: the value of the extension is affine in each
  coordinate of the point.
-/

@[expose] public section

namespace CompPoly.CMlPolynomialEval

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Direct evaluation of a Boolean-value vector agrees with evaluating Mathlib's multilinear
extension of the same table. This is the boundary used when a computational relation is stated
with `CMlPolynomialEval.eval` but an algebraic proof consumes `MvPolynomial.MLE`. -/
theorem eval_eq_MvPolynomial_MLE (evals : (Fin n → Fin 2) → R) (x : Fin n → R) :
    eval
        (Vector.ofFn fun i => evals (finFunctionFinEquiv.symm i))
        (Vector.ofFn x) =
      MvPolynomial.eval x (MvPolynomial.MLE evals) := by
  rw [MvPolynomial.MLE, map_sum]
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, eval,
    Vector.dotProduct_eq_root_dotProduct, _root_.dotProduct]
  apply Fintype.sum_equiv finFunctionFinEquiv.symm
  intro i
  simp only [Vector.get_ofFn]
  rw [mul_comm]
  congr 1
  unfold lagrangeBasis
  simp only [Vector.get_ofFn]
  simp only [MvPolynomial.eqPolynomial, map_prod, map_add, map_mul, map_sub, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  apply Finset.prod_congr rfl
  intro j _
  have hbit :
      (BitVec.ofFin i).getLsb j = ((finFunctionFinEquiv.symm i) j == 1) := by
    simp only [BitVec.getLsb_eq_getElem, Fin.getElem_fin, BitVec.getElem_ofFin]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [finFunctionFinEquiv]
    have hr : i.val / 2 ^ j.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases hq : i.val / 2 ^ j.val % 2 <;> simp [hq]
  rw [hbit]
  have hv := ((finFunctionFinEquiv.symm i) j).isLt
  interval_cases hval : ((finFunctionFinEquiv.symm i) j).val <;>
    simp [Fin.ext_iff, hval]

/-- `eval_eq_MvPolynomial_MLE` for a table indexed by `Fin (2 ^ n)`: evaluating the vector of the
table's values at `x` gives the value at `x` of ArkLib's `MvPolynomial.MLE' v`. -/
theorem eval_ofFn_eq_MvPolynomial_MLE' (v : Fin (2 ^ n) → R) (x : Fin n → R) :
    eval (Vector.ofFn v) (Vector.ofFn x) = MvPolynomial.eval x (MvPolynomial.MLE' v) := by
  have h := eval_eq_MvPolynomial_MLE (v ∘ finFunctionFinEquiv) x
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  exact h

/-- At a point `b` of the cube, the multilinear extension of a table takes the table's entry at
the little-endian index `finFunctionFinEquiv b` of `b`. -/
theorem eval_ofFn_boolean (v : Fin (2 ^ n) → R) (b : Fin n → Fin 2) :
    eval (Vector.ofFn v) (Vector.ofFn fun i => ((b i : ℕ) : R)) = v (finFunctionFinEquiv b) := by
  rw [eval_ofFn_eq_MvPolynomial_MLE', MvPolynomial.MLE']
  exact MvPolynomial.MLE_eval_zeroOne b _

/-- Evaluation does not depend on how the number of variables is written: reindexing the table
and the point along `h : m = n` gives the same value. -/
theorem eval_ofFn_cast {m : ℕ} (h : m = n) (v : Fin (2 ^ n) → R) (p : Fin n → R) :
    eval (Vector.ofFn fun j : Fin (2 ^ m) => v (Fin.cast (by rw [h]) j))
        (Vector.ofFn fun i : Fin m => p (Fin.cast h i)) =
      eval (Vector.ofFn v) (Vector.ofFn p) := by
  subst h
  rfl

/-- **Evaluating a table's multilinear extension is affine in each coordinate.** Setting the
coordinate `i` of the point `p` to `a` gives `1 - a` times the value with the coordinate set to `0`
plus `a` times the value with the coordinate set to `1`. Each weight `eq(b, p)` of the table entry
at `b` has the one factor `b_i a + (1 - b_i)(1 - a)` that reads the coordinate `i`, and this factor
is affine in `a`. -/
theorem eval_ofFn_update (v : Fin (2 ^ n) → R) (p : Fin n → R) (i : Fin n) (a : R) :
    eval (Vector.ofFn v) (Vector.ofFn (Function.update p i a)) =
      (1 - a) * eval (Vector.ofFn v) (Vector.ofFn (Function.update p i 0)) +
        a * eval (Vector.ofFn v) (Vector.ofFn (Function.update p i 1)) := by
  have key (b : Fin n → R) (c : R) :
      ∏ l, (b l * Function.update p i c l + (1 - b l) * (1 - Function.update p i c l)) =
        (b i * c + (1 - b i) * (1 - c)) *
          ∏ l ∈ Finset.univ.erase i, (b l * p l + (1 - b l) * (1 - p l)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  simp only [eval_ofFn_eq_MvPolynomial_MLE', MvPolynomial.MLE'_eval, MvPolynomial.eqTilde_eq_prod,
    key, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end CompPoly.CMlPolynomialEval
