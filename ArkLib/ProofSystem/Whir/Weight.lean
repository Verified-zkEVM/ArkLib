/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.MvPolynomial.Multilinear
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Executable multilinear weights

A table `T : Fin (2 ^ n) → F` is read as the values of a multilinear polynomial in `n` variables
on the Boolean cube, where bit `i` of an index (weight `2 ^ i`) is the value of variable `i`.
`tableEval T r` evaluates the multilinear extension of `T` at `r : Fin n → F` by the
equality-kernel sum. This file also defines evaluable weights: a table together with an
executable evaluator of its multilinear extension, proved equal to `tableEval`. WHIR's verifier
reads its linear claims through such weights. This file makes no claim about the cost of an
evaluator. Each constructor states its evaluator, and its cost depends on the inputs.

## Main definitions

* `Whir.eqKernel x y`: the equality kernel `∏ i, (x i * y i + (1 - x i) * (1 - y i))`.
* `Whir.bitsOf j`: the bits of `j : Fin (2 ^ n)` as field elements, lowest bit first.
* `Whir.tableEval T r`: the multilinear extension of `T` at `r`.
* `Whir.partialEvalLow a T`: the table obtained by fixing the lowest variable of `T` to `a`.
* `Whir.EvaluableWeight F n`: a table of length `2 ^ n` with an evaluator `eval` of its
  multilinear extension.
* `Whir.EvaluableWeight.inner W m`: the inner product `∑ j, W.table j * m j`.
* `Whir.EvaluableWeight.evalInner` computes the inner product using the evaluator.
* Constructors of evaluable weights: `0`, `+`, `•`, `EvaluableWeight.sum`, `dense`, `eq`,
  `powEq` and `EvaluableWeight.partialEvalLow`.

## Main statements

* `Whir.EvaluableWeight.evalInner_eq` identifies this computation with the table sum.
* `Whir.tableEval_bitsOf`: on a point of the cube, `tableEval` reads the table.
* `Whir.tableEval_partialEvalLow`: fixing the lowest variable to `a` and evaluating at `r` is
  evaluating at `Fin.cons a r`.
* `Whir.tableEval_eq_eval_MLE'`: `tableEval T r` is the evaluation of `MvPolynomial.MLE' T`.
* `Whir.EvaluableWeight.inner_eq`: the equality weight at `z` reads the multilinear value at `z`.
* `Whir.EvaluableWeight.inner_add`, `inner_smul`, `inner_sum`, `inner_add_right`,
  `inner_smul_right`: `inner` is bilinear.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open scoped BigOperators

variable {F : Type*} [CommRing F] {n : ℕ}

/-! ## Tables and their multilinear extensions -/

/-- The equality kernel `∏ i, (x i * y i + (1 - x i) * (1 - y i))`. On two points of the cube it
is `1` if they are equal and `0` otherwise. -/
def eqKernel (x y : Fin n → F) : F :=
  ∏ i, (x i * y i + (1 - x i) * (1 - y i))

/-- The bits of `j`, as field elements. Bit `i` has weight `2 ^ i` in `j`. -/
def bitsOf (j : Fin (2 ^ n)) : Fin n → F :=
  fun i => ((finFunctionFinEquiv.symm j i : ℕ) : F)

/-- The multilinear extension of the table `T` at `r`: `∑ j, eqKernel (bitsOf j) r * T j`. -/
def tableEval (T : Fin (2 ^ n) → F) (r : Fin n → F) : F :=
  ∑ j, eqKernel (bitsOf j) r * T j

/-- Fix the lowest variable of the table `T` to `a`: entry `j` of the result is
`(1 - a) * T (2 * j) + a * T (2 * j + 1)`. -/
def partialEvalLow (a : F) (T : Fin (2 ^ (n + 1)) → F) : Fin (2 ^ n) → F :=
  fun j => (1 - a) * T ⟨2 * j.val, by rw [pow_succ]; omega⟩ +
    a * T ⟨2 * j.val + 1, by rw [pow_succ]; omega⟩

/-- The equality kernel is symmetric. -/
theorem eqKernel_comm (x y : Fin n → F) : eqKernel x y = eqKernel y x := by
  simp [eqKernel, mul_comm]

/-- Indexing the table by Boolean vectors gives the usual multilinear extension. -/
private theorem tableEval_eq_eval_MLE (T : Fin (2 ^ n) → F) (r : Fin n → F) :
    tableEval T r = MvPolynomial.eval r (MvPolynomial.MLE (T ∘ finFunctionFinEquiv)) := by
  rw [MvPolynomial.MLE_eval, tableEval, ← finFunctionFinEquiv.sum_comp]
  simp only [bitsOf, Equiv.symm_apply_apply, Function.comp_apply, eqKernel,
    MvPolynomial.eqTilde_eq_prod]

/-- On a point of the cube, the multilinear extension reads the table. -/
@[simp]
theorem tableEval_bitsOf (T : Fin (2 ^ n) → F) (j : Fin (2 ^ n)) :
    tableEval T (bitsOf j) = T j := by
  rw [tableEval_eq_eval_MLE]
  change MvPolynomial.eval (finFunctionFinEquiv.symm j : Fin n → F) _ = _
  rw [MvPolynomial.MLE_eval_zeroOne, Function.comp_apply, Equiv.apply_symm_apply]

/-- Prepending a bit doubles the index and adds the new bit. -/
private theorem index_cons (b : Fin 2) (x : Fin n → Fin 2) :
    finFunctionFinEquiv (Fin.cons b x : Fin (n + 1) → Fin 2) =
      ⟨2 * (finFunctionFinEquiv x).val + b.val, by
        have := (finFunctionFinEquiv x).isLt
        rw [pow_succ]
        omega⟩ := by
  apply Fin.ext
  simp only [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul]
  rw [add_comm, mul_comm]

/-- Fixing the lowest variable to `a` and evaluating at `r` is evaluating at `Fin.cons a r`. -/
theorem tableEval_partialEvalLow (a : F) (T : Fin (2 ^ (n + 1)) → F) (r : Fin n → F) :
    tableEval (partialEvalLow a T) r = tableEval T (Fin.cons a r) := by
  rw [tableEval_eq_eval_MLE, tableEval_eq_eval_MLE, MvPolynomial.MLE_eval,
    MvPolynomial.MLE_eval, ← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv_apply, Function.comp_apply, index_cons, partialEvalLow,
    MvPolynomial.eqTilde_eq_prod, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp
  ring

/-- `tableEval T` is the evaluation of the multilinear extension `MvPolynomial.MLE' T`. Both
read bit `i` of an index as variable `i`, so no reindexing is needed. -/
theorem tableEval_eq_eval_MLE' (T : Fin (2 ^ n) → F) (r : Fin n → F) :
    tableEval T r = MvPolynomial.eval r (MvPolynomial.MLE' T) := by
  exact tableEval_eq_eval_MLE T r

/-- The multilinear extension of the zero table is zero. -/
@[simp]
theorem tableEval_zero (r : Fin n → F) : tableEval (0 : Fin (2 ^ n) → F) r = 0 := by
  simp [tableEval]

/-- `tableEval` is additive in the table. -/
theorem tableEval_add (T T' : Fin (2 ^ n) → F) (r : Fin n → F) :
    tableEval (T + T') r = tableEval T r + tableEval T' r := by
  simp [tableEval, mul_add, Finset.sum_add_distrib]

/-- `tableEval` commutes with scaling the table. -/
theorem tableEval_smul (a : F) (T : Fin (2 ^ n) → F) (r : Fin n → F) :
    tableEval (a • T) r = a * tableEval T r := by
  simp only [tableEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm a]

/-- `tableEval` commutes with finite sums of tables. -/
theorem tableEval_sum {ι : Type*} [Fintype ι] (T : ι → Fin (2 ^ n) → F) (r : Fin n → F) :
    tableEval (∑ i, T i) r = ∑ i, tableEval (T i) r := by
  simp only [tableEval, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-! ## Evaluable weights -/

/-- An evaluable weight: a table of length `2 ^ n` together with an evaluator `eval` of its
multilinear extension. The verifier evaluates weights through `eval`. Its cost depends on the
weight, and no bound on it is part of the structure. -/
@[ext]
structure EvaluableWeight (F : Type*) [CommRing F] (n : ℕ) where
  /-- The values of the weight on the cube. -/
  table : Fin (2 ^ n) → F
  /-- An evaluator of the multilinear extension of `table`. -/
  eval : (Fin n → F) → F
  /-- `eval` computes the multilinear extension of `table`. -/
  eval_eq : ∀ r, eval r = tableEval table r

namespace EvaluableWeight

/-- The inner product `∑ j, W.table j * m j` of the weight `W` with the message `m`. -/
def inner (W : EvaluableWeight F n) (m : Fin (2 ^ n) → F) : F :=
  ∑ j, W.table j * m j

/-- Compute the inner product by evaluating the weight at each Boolean point. -/
def evalInner (W : EvaluableWeight F n) (m : Fin (2 ^ n) → F) : F :=
  ∑ j, W.eval (bitsOf j) * m j

/-- Evaluating on the cube gives the same inner product as reading the table. -/
theorem evalInner_eq (W : EvaluableWeight F n) (m : Fin (2 ^ n) → F) :
    W.evalInner m = W.inner m := by
  simp only [evalInner, W.eval_eq, tableEval_bitsOf, inner]

/-- The zero weight. -/
instance : Zero (EvaluableWeight F n) where
  zero := { table := 0, eval := fun _ => 0, eval_eq := fun r => (tableEval_zero r).symm }

/-- The sum of two weights: tables and evaluators add. -/
instance : Add (EvaluableWeight F n) where
  add W W' :=
    { table := W.table + W'.table
      eval := fun r => W.eval r + W'.eval r
      eval_eq := fun r => by rw [tableEval_add, W.eval_eq, W'.eval_eq] }

/-- A scalar multiple of a weight: the table and the evaluator are scaled. -/
instance : SMul F (EvaluableWeight F n) where
  smul a W :=
    { table := a • W.table
      eval := fun r => a * W.eval r
      eval_eq := fun r => by rw [tableEval_smul, W.eval_eq] }

/-- The table of the zero weight. -/
@[simp] theorem table_zero : (0 : EvaluableWeight F n).table = 0 := rfl

/-- The evaluator of the zero weight. -/
@[simp] theorem eval_zero (r : Fin n → F) : (0 : EvaluableWeight F n).eval r = 0 := rfl

/-- The table of a sum of weights. -/
@[simp] theorem table_add (W W' : EvaluableWeight F n) :
    (W + W').table = W.table + W'.table := rfl

/-- The evaluator of a sum of weights. -/
@[simp] theorem eval_add (W W' : EvaluableWeight F n) (r : Fin n → F) :
    (W + W').eval r = W.eval r + W'.eval r := rfl

/-- The table of a scaled weight. -/
@[simp] theorem table_smul (a : F) (W : EvaluableWeight F n) :
    (a • W).table = a • W.table := rfl

/-- The evaluator of a scaled weight. -/
@[simp] theorem eval_smul (a : F) (W : EvaluableWeight F n) (r : Fin n → F) :
    (a • W).eval r = a * W.eval r := rfl

/-- The sum of a finite family of weights: tables and evaluators add. -/
def sum {ι : Type*} [Fintype ι] (W : ι → EvaluableWeight F n) : EvaluableWeight F n where
  table := fun j => ∑ i, (W i).table j
  eval := fun r => ∑ i, (W i).eval r
  eval_eq := by
    intro r
    have h : (fun j => ∑ i, (W i).table j) = ∑ i, (W i).table := by
      funext j
      rw [Finset.sum_apply]
    rw [h, tableEval_sum]
    simp only [eval_eq]

/-- The weight with an arbitrary table, evaluated by the full sum `tableEval`. -/
def dense (T : Fin (2 ^ n) → F) : EvaluableWeight F n where
  table := T
  eval := tableEval T
  eval_eq := fun _ => rfl

/-- The equality weight at `z`: the table `j ↦ eqKernel (bitsOf j) z`, evaluated in `O(n)` by
`eqKernel z`. Its inner product with `m` is the multilinear value of `m` at `z`. -/
def eq (z : Fin n → F) : EvaluableWeight F n where
  table := fun j => eqKernel (bitsOf j) z
  eval := eqKernel z
  eval_eq := by
    intro r
    rw [tableEval_eq_eval_MLE]
    rw [eqKernel, ← MvPolynomial.eqTilde_eq_prod, MvPolynomial.eqTilde]
    apply congrArg (MvPolynomial.eval r)
    refine MvPolynomial.eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq _ _
      (MvPolynomial.eqPolynomial_degreeOf z) fun x => ?_
    rw [MvPolynomial.eqPolynomial_symm]
    simp only [Function.comp_apply, bitsOf, Equiv.symm_apply_apply, eqKernel,
      ← MvPolynomial.eqTilde_eq_prod]
    rfl

/-- The equality weight at the power point `(ζ, ζ ^ 2, ζ ^ 4, …, ζ ^ 2 ^ (n - 1))`. -/
def powEq (ζ : F) : EvaluableWeight F n :=
  eq fun i => ζ ^ 2 ^ (i : ℕ)

/-- Fix the lowest variable of a weight to `a`. The evaluator is `r ↦ W.eval (Fin.cons a r)`. -/
def partialEvalLow (a : F) (W : EvaluableWeight F (n + 1)) : EvaluableWeight F n where
  table := Whir.partialEvalLow a W.table
  eval := fun r => W.eval (Fin.cons a r)
  eval_eq := fun r => by rw [W.eval_eq, tableEval_partialEvalLow]

/-! ### The inner product -/

/-- The zero weight has inner product zero with every message. -/
@[simp]
theorem inner_zero (m : Fin (2 ^ n) → F) : (0 : EvaluableWeight F n).inner m = 0 := by
  simp [inner]

/-- The equality weight at `z` reads the multilinear value of the message at `z`. -/
theorem inner_eq (z : Fin n → F) (m : Fin (2 ^ n) → F) :
    (eq z).inner m = tableEval m z := by
  rfl

/-- The power equality weight at `ζ` reads the multilinear value of the message at the power
point of `ζ`. -/
theorem inner_powEq (ζ : F) (m : Fin (2 ^ n) → F) :
    (powEq ζ).inner m = tableEval m (fun i => ζ ^ 2 ^ (i : ℕ)) :=
  inner_eq _ m

/-- The inner product of a dense weight is the plain sum over its table. -/
theorem inner_dense (T m : Fin (2 ^ n) → F) : (dense T).inner m = ∑ j, T j * m j := rfl

/-- `inner` is additive in the weight. -/
theorem inner_add (W W' : EvaluableWeight F n) (m : Fin (2 ^ n) → F) :
    (W + W').inner m = W.inner m + W'.inner m := by
  simp [inner, add_mul, Finset.sum_add_distrib]

/-- `inner` commutes with scaling the weight. -/
theorem inner_smul (a : F) (W : EvaluableWeight F n) (m : Fin (2 ^ n) → F) :
    (a • W).inner m = a * W.inner m := by
  simp [inner, Finset.mul_sum, mul_assoc]

/-- `inner` commutes with finite sums of weights. -/
theorem inner_sum {ι : Type*} [Fintype ι] (W : ι → EvaluableWeight F n)
    (m : Fin (2 ^ n) → F) : (sum W).inner m = ∑ i, (W i).inner m := by
  simp only [inner, sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- `inner` is additive in the message. -/
theorem inner_add_right (W : EvaluableWeight F n) (m m' : Fin (2 ^ n) → F) :
    W.inner (m + m') = W.inner m + W.inner m' := by
  simp [inner, mul_add, Finset.sum_add_distrib]

/-- `inner` commutes with scaling the message. -/
theorem inner_smul_right (a : F) (W : EvaluableWeight F n) (m : Fin (2 ^ n) → F) :
    W.inner (a • m) = a * W.inner m := by
  simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm a]

end EvaluableWeight

end Whir
