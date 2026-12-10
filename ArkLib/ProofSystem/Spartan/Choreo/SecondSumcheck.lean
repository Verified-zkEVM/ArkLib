/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Spartan.Choreo.FirstSumcheck
public import ArkLib.ProofSystem.Spartan.Algebra.Identities

/-!
# Spartan's second Sum-check

After the first stage (`Spartan.firstSumcheck`), the verifier holds a row point `r_x`, and the
matrix tables restricted to `r_x` answer a column query `y` with `M̃_i(r_x, y)`, the value of the
multilinear extension of matrix `i` at the row point `r_x` and the column point `y`. The prover then
sends the three row values `v_A`, `v_B`, `v_C` and the verifier draws batching coefficients `ρ`
(both intended, not built here). The second stage proves the batched claim
`∑_y (∑ᵢ ρᵢ M̃_i(r_x, y)) · Z̃(y) = ∑ᵢ ρᵢ vᵢ` over the `ℓ_n` column variables, where `Z̃` is the
multilinear extension of the assignment `z = R1CS.𝕫 x w`. This file presents the summand
`(∑ᵢ ρᵢ M̃_i(r_x, ·)) · Z̃` as a summand of relative Sum-check (`Spartan.batchedSummand`) and runs
the `ℓ_n`-round chain over it (`Spartan.secondSumcheck`).

The summand follows design record D14 (section 6, item 4):

* **The oracles** are the final oracles of the first stage, at every round: the matrix tables with
  no row variables left (`matrixOracle R pp 0`) and the witness table (`witnessOracle R pp`).
  `(batchedSummand R pp).Oracle k` is `(residualSummand R pp).eqWeighted.Oracle 0` for every `k`
  (`batchedSummand_oracle`), and the second stage reads the output of the first with no oracle
  map in between.
* **The statement** with `k` column variables left holds the public input `x`, the coefficients
  `ρ` and the list `pre` of the column challenges drawn so far, in draw order, with
  `pre.length + k = ℓ_n`. Fixing a column variable to `r` appends `r` to the list. The chain
  starts from the empty list, there is no statement with more than `ℓ_n` variables left, and the
  final statement lists exactly `ℓ_n` challenges.
* **The summand.** With the list `pre` and `k` column variables left, the summand is the product
  of two polynomials in the `k` variables: the batched column table of the matrices and the
  assignment, each extended multilinearly over the column cube with its first coordinates set to
  `pre` (`Spartan.restrictTable`, `Spartan.batchedPoly`). Both are computable.
* **Fixing a column variable** keeps the oracles (`OracleMap.id`).

An earlier version of D14 let `fixOracle r` answer a matrix query at the remaining column point `y`
with the query `Fin.cons r y`. Here, as in the current D14, the column challenges are public, and
the summand reads them from the statement. The oracles therefore never change. This has three
consequences:

* the oracle bundle of the second stage is that of the first stage's final claim, and the handoff
  needs no oracle map;
* the matrix factor and the assignment factor are handled by the same construction and the same
  `poly_fix` lemma (`partialEvalFirst_restrictTable`);
* the final claim is checked by direct queries to the oracles that the first stage outputs, at the
  column point `r_y` that the statement lists, with no query routed through the rounds.

## The final claim

After the `ℓ_n` rounds, the statement lists the column point `r_y`
(`columnPoint pre Fin.elim0` for the list `pre` of challenges). The final summand is the constant
`(∑ᵢ ρᵢ M̃_i(r_x, r_y)) · Z̃(r_y)`. The verifier can compute it from one query to the matrix tables
for each matrix, at the empty row point and the column point `r_y`, one query to the witness table
at the first `ℓ_w` coordinates of `r_y` (`Spartan.witnessPoint`), the coefficients `ρ` and the
public input (`Spartan.terminalValue`, `Spartan.mem_language_zero_batchedSummand_iff`). For the
tables of an index `M` restricted to `r_x`, the constant is
`(∑ᵢ ρᵢ M̃_i(r_x, r_y)) · Z̃(r_y)` in Mathlib terms
(`Spartan.mem_language_zero_batchedSummand_encodeMatrices_iff`). The terminal check that compares
it with the target is intended, not built here.

## Main definitions

* `Spartan.columnPoint`: the column point with its first coordinates set to a list.
* `Spartan.foldTable`: a table on the cube folded at its first coordinates, one
  `CompPoly.CMlPolynomialEval.evalMleLayer` per coordinate.
* `Spartan.restrictTable`: the multilinear extension of a table on the column cube, with its first
  coordinates set to a list, as a polynomial in the remaining variables.
* `Spartan.batchedValue`, `Spartan.batchedColumns`: the combination `∑ᵢ ρᵢ vᵢ` of three values,
  and the batched column table of row-restricted matrix tables.
* `Spartan.batchedPoly`, `Spartan.batchedSummand`: the summand `(∑ᵢ ρᵢ M̃_i(r_x, ·)) · Z̃` with its
  first column variables fixed, and the summand of relative Sum-check with degree bound `2`.
* `Spartan.witnessPoint`, `Spartan.assignmentValue`, `Spartan.terminalValue`: the arithmetic of the
  terminal check on the four oracle answers.
* `Spartan.secondSumcheck`, `Spartan.secondSumcheckProvers`: the `ℓ_n`-round chain over the
  summand and its honest provers.

## Main results

* `Spartan.restrictTable_eq_MLE`: a restricted table is the multilinear extension over the
  remaining cube of the values of the table's extension at the column points.
* `Spartan.partialEvalFirst_restrictTable`: fixing the first remaining variable of a restricted
  table to `r` appends `r` to the list of fixed coordinates.
* `Spartan.mem_language_batchedSummand_iff`,
  `Spartan.mem_language_batchedSummand_encodeMatrices_iff`: the bridge. The claim at the start
  holds exactly when `∑_y (∑ᵢ ρᵢ M̃_i(r_x, y)) · Z̃(y)` is the target.
* `Spartan.mem_language_batchedSummand_rowValues`: for the true row values `vᵢ = (M_i z)~(r_x)`, the
  claim with target `∑ᵢ ρᵢ vᵢ` holds.
* `Spartan.mem_language_zero_batchedSummand_iff`,
  `Spartan.mem_language_zero_batchedSummand_encodeMatrices_iff`: the final claim, as the terminal
  check will read it.
* `Spartan.secondSumcheck_completeness`, `Spartan.secondSumcheck_rbrSoundness`,
  `Spartan.secondSumcheck_soundness`: perfect completeness, round-by-round soundness, and soundness
  with error `ℓ_n · 2 / |R|` over a finite integral domain with uniform challenges.

## Implementation notes

* **Restricted tables.** For a table `t` on the column cube and a list `pre` with
  `pre.length + k = n`, `restrictTable t pre k` folds `t` once at the coordinates `pre`
  (`foldTable`, `2 ^ n - 2 ^ k` entry updates in all) and interpolates the folded table of
  `2 ^ k` values with `CMvPolynomial.MLE`. With the empty list, it interpolates `t` itself. The
  result is the multilinear extension over the `k`-cube of `b ↦ t̃(pre, b)`, where `t̃` is
  evaluated by `CompPoly.CMlPolynomialEval.eval`, the evaluation that the oracles use
  (`restrictTable_eq_MLE`).
  `poly_fix` follows from two general lemmas: fixing the first variable of `CMvPolynomial.MLE v`
  gives the extension of the folded table (`CPoly.CMvPolynomial.partialEvalFirst_MLE`), and `t̃`
  is affine in each coordinate (`CompPoly.CMlPolynomialEval.eval_ofFn_update`).
* **Total helpers.** `columnPoint` is defined for lists of any length: it reads coordinate `i` of
  `pre ++ y` and uses `0` past its end. The statement type of the summand admits only lists with
  `pre.length + k = ℓ_n`, for which the point is `pre` followed by `y`.
* **The prover state.** The witness is an oracle of the summand, and the honest prover reads it
  from the oracle data. The provers use the invariant `⊤`.

## References

* [Setty, S., *Spartan: Efficient and general-purpose zkSNARKs without trusted setup*][spartan]
-/

@[expose] public section

namespace Spartan

open scoped ENNReal NNReal Matrix
open CPoly Interactive Interaction OracleComp Sumcheck.Relative Sumcheck.Relative.Summand

/-! ### Column points and restricted tables -/

section Restrict

variable {R : Type} [CommRing R]

/-- **The column point with its first coordinates set to `pre`.** Coordinate `i` is entry `i` of
the list `pre ++ y`, and `0` past its end. When `pre.length + k = n`, the point is `pre` followed by
`y`. -/
def columnPoint {n k : ℕ} (pre : List R) (y : Fin k → R) : Fin n → R :=
  fun i => (pre ++ List.ofFn y).getD i 0

/-- With no coordinates fixed and all `n` coordinates left, the column point is `y`. -/
@[simp]
theorem columnPoint_nil {n : ℕ} (y : Fin n → R) : (columnPoint [] y : Fin n → R) = y := by
  funext i
  simp [columnPoint]

/-- Appending `r` to the fixed coordinates moves `r` from the front of the remaining point to the
end of the list. -/
theorem columnPoint_append_singleton {n k : ℕ} (pre : List R) (r : R) (y : Fin k → R) :
    (columnPoint (pre ++ [r]) y : Fin n → R) = columnPoint pre (Fin.cons r y) := by
  funext i
  simp [columnPoint, List.ofFn_succ]

/-- When the list `pre` is shorter than the point, the first remaining coordinate sits at index
`pre.length`: setting it to `a` updates that coordinate. -/
theorem columnPoint_cons_of_lt {n k : ℕ} (pre : List R) (a : R) (y : Fin k → R)
    (h : pre.length < n) :
    (columnPoint pre (Fin.cons a y) : Fin n → R) =
      Function.update (columnPoint pre (Fin.cons 0 y)) ⟨pre.length, h⟩ a := by
  funext i
  simp only [columnPoint, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Function.update_apply,
    Fin.ext_iff]
  rcases lt_trichotomy (i : ℕ) pre.length with hi | hi | hi
  · simp only [hi.ne, ↓reduceIte]
    rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi]
  · simp only [hi, ↓reduceIte]
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  · simp only [hi.ne', ↓reduceIte]
    rw [List.getD_append_right _ _ _ _ hi.le, List.getD_append_right _ _ _ _ hi.le]
    obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) - pre.length = d + 1 := ⟨(i : ℕ) - pre.length - 1, by omega⟩
    rw [hd]
    rfl

/-- When the list `pre` has at least `n` entries, the point reads only `pre`. -/
theorem columnPoint_cons_of_le {n k : ℕ} (pre : List R) (a : R) (y : Fin k → R)
    (h : n ≤ pre.length) :
    (columnPoint pre (Fin.cons a y) : Fin n → R) = columnPoint pre (Fin.cons 0 y) := by
  funext i
  simp only [columnPoint]
  rw [List.getD_append _ _ _ _ (i.isLt.trans_le h), List.getD_append _ _ _ _ (i.isLt.trans_le h)]

/-- The value of the multilinear extension of `t` at the column point with first coordinates
`pre` is affine in the first remaining coordinate. -/
theorem eval_columnPoint_cons {n k : ℕ} (t : Fin (2 ^ n) → R) (pre : List R) (a : R)
    (y : Fin k → R) :
    CompPoly.CMlPolynomialEval.eval (Vector.ofFn t)
        (Vector.ofFn (columnPoint pre (Fin.cons a y))) =
      (1 - a) * CompPoly.CMlPolynomialEval.eval (Vector.ofFn t)
          (Vector.ofFn (columnPoint pre (Fin.cons 0 y))) +
        a * CompPoly.CMlPolynomialEval.eval (Vector.ofFn t)
          (Vector.ofFn (columnPoint pre (Fin.cons 1 y))) := by
  by_cases h : pre.length < n
  · rw [columnPoint_cons_of_lt pre a y h, columnPoint_cons_of_lt pre 1 y h,
      CompPoly.CMlPolynomialEval.eval_ofFn_update, ← columnPoint_cons_of_lt pre 0 y h]
  · rw [columnPoint_cons_of_le pre a y (not_lt.mp h), columnPoint_cons_of_le pre 1 y (not_lt.mp h)]
    ring

/-- The column point `columnPoint (r :: pre) y` starts with `r`. -/
private theorem columnPoint_cons_zero {k : ℕ} (r : R) (pre : List R) (y : Fin k → R) :
    (columnPoint (r :: pre) y : Fin (k + pre.length + 1) → R) 0 = r :=
  rfl

/-- After its first coordinate, the column point `columnPoint (r :: pre) y` is `columnPoint pre y`.
-/
private theorem columnPoint_cons_succ {k : ℕ} (r : R) (pre : List R) (y : Fin k → R)
    (i : Fin (k + pre.length)) :
    (columnPoint (r :: pre) y : Fin (k + pre.length + 1) → R) i.succ = columnPoint pre y i :=
  rfl

/-- **Fold a table at its first coordinates.** `foldTable pre v` sets the first coordinates of the
table `v` on the `(k + pre.length)`-cube to the entries of `pre`, one
`CompPoly.CMlPolynomialEval.evalMleLayer` per entry, and gives a table on the `k`-cube. Each layer
halves the table, which makes `2 ^ (k + pre.length) - 2 ^ k` entry updates in all, and none
for the empty list. -/
def foldTable {k : ℕ} : (pre : List R) → CompPoly.CMlPolynomialEval R (k + pre.length) →
    CompPoly.CMlPolynomialEval R k
  | [], v => v
  | r :: pre, v =>
    foldTable pre (CompPoly.CMlPolynomialEval.evalMleLayer (n := k + pre.length) v r)

/-- Evaluating a folded table at `y` evaluates the table at `pre` followed by `y`. -/
theorem eval_foldTable {k : ℕ} (pre : List R) (v : CompPoly.CMlPolynomialEval R (k + pre.length))
    (y : Fin k → R) :
    CompPoly.CMlPolynomialEval.eval (foldTable pre v) (Vector.ofFn y) =
      CompPoly.CMlPolynomialEval.eval v (Vector.ofFn (columnPoint pre y)) := by
  induction pre with
  | nil =>
    change _ = CompPoly.CMlPolynomialEval.eval v (Vector.ofFn (columnPoint [] y : Fin k → R))
    rw [columnPoint_nil]
    rfl
  | cons r pre ih =>
    have hhead :
        (Vector.ofFn (columnPoint (r :: pre) y : Fin (k + pre.length + 1) → R)).head = r := by
      simp only [Vector.head, Vector.getElem_ofFn]
      exact columnPoint_cons_zero r pre y
    have htail :
        (Vector.ofFn (columnPoint (r :: pre) y : Fin (k + pre.length + 1) → R)).tail =
          Vector.ofFn (columnPoint pre y) := by
      ext i hi
      simp only [Vector.getElem_tail, Vector.getElem_ofFn]
      exact columnPoint_cons_succ r pre y ⟨i, hi⟩
    refine (ih _).trans ?_
    rw [← CompPoly.CMlPolynomialEval.eval_mle_eq_eval,
      ← CompPoly.CMlPolynomialEval.eval_mle_eq_eval,
      CompPoly.CMlPolynomialEval.evalMle_succ (n := k + pre.length) v, hhead, htail]

/-- One more fixed coordinate keeps `pre.length + k = n`. -/
theorem length_append_singleton_add {α : Type*} {n k : ℕ} (pre : List α) (r : α)
    (h : pre.length + (k + 1) = n) : (pre ++ [r]).length + k = n := by
  rw [List.length_append, List.length_singleton]
  omega

variable [DecidableEq R]

/-- **The multilinear extension of a table with its first coordinates set to `pre`**, as a
polynomial in the `k` remaining variables, when `pre.length + k = n`. It folds the table `t` on the
`n`-cube once at the coordinates `pre` (`foldTable`) and interpolates the folded table of `2 ^ k`
values with the computable multilinear extension `CMvPolynomial.MLE`. With the empty list it
interpolates `t` itself. The result is the multilinear extension over the `k`-cube of
`b ↦ t̃(columnPoint pre b)`, where `t̃` is the multilinear extension of `t`, evaluated by
`CompPoly.CMlPolynomialEval.eval` (`restrictTable_eq_MLE`). -/
def restrictTable {n : ℕ} (t : Fin (2 ^ n) → R) (pre : List R) (k : ℕ)
    (h : pre.length + k = n) : CMvPolynomial k R :=
  let folded := foldTable pre (Vector.ofFn fun j : Fin (2 ^ (k + pre.length)) =>
    t (Fin.cast (by rw [← h, Nat.add_comm]) j))
  CMvPolynomial.MLE fun b => folded.get (finFunctionFinEquiv b)

/-- **A restricted table, by its values.** `restrictTable t pre k h` is the multilinear extension
over the `k`-cube of the values of the multilinear extension of `t` at the column points
`columnPoint pre b`. -/
theorem restrictTable_eq_MLE {n : ℕ} (t : Fin (2 ^ n) → R) (pre : List R) (k : ℕ)
    (h : pre.length + k = n) :
    restrictTable t pre k h = CMvPolynomial.MLE fun b =>
      CompPoly.CMlPolynomialEval.eval (Vector.ofFn t)
        (Vector.ofFn (columnPoint pre fun i => ((b i : ℕ) : R))) := by
  refine congrArg CMvPolynomial.MLE (funext fun b => ?_)
  have hb := CompPoly.CMlPolynomialEval.eval_ofFn_boolean
    (foldTable pre (Vector.ofFn fun j : Fin (2 ^ (k + pre.length)) =>
      t (Fin.cast (by rw [← h, Nat.add_comm]) j))).get b
  rw [Vector.ofFn_get] at hb
  rw [← hb, eval_foldTable]
  exact CompPoly.CMlPolynomialEval.eval_ofFn_cast (m := k + pre.length) (by omega) t
    (columnPoint pre fun i => ((b i : ℕ) : R))

/-- A restricted table has degree at most `1` in each variable. -/
theorem degreeOf_restrictTable_le {n : ℕ} (t : Fin (2 ^ n) → R) (pre : List R) (k : ℕ)
    (h : pre.length + k = n) (i : Fin k) : (restrictTable t pre k h).degreeOf i ≤ 1 :=
  CMvPolynomial.degreeOf_MLE_le _ i

/-- At a point `b` of the cube, a restricted table takes the value of the multilinear extension of
the table at the column point `columnPoint pre b`. -/
theorem eval_restrictTable_boolean {n k : ℕ} (t : Fin (2 ^ n) → R) (pre : List R)
    (h : pre.length + k = n) (b : Fin k → Fin 2) :
    (restrictTable t pre k h).eval (fun i => ((b i : ℕ) : R)) =
      CompPoly.CMlPolynomialEval.eval (Vector.ofFn t)
        (Vector.ofFn (columnPoint pre fun i => ((b i : ℕ) : R))) := by
  rw [restrictTable_eq_MLE]
  exact CMvPolynomial.eval_MLE_boolean _ b

/-- With no variables left, a restricted table is the constant value of the multilinear extension
of the table at the column point `columnPoint pre Fin.elim0`. -/
theorem eval_restrictTable_zero {n : ℕ} (t : Fin (2 ^ n) → R) (pre : List R)
    (h : pre.length + 0 = n) (e : Fin 0 → R) :
    (restrictTable t pre 0 h).eval e =
      CompPoly.CMlPolynomialEval.eval (Vector.ofFn t)
        (Vector.ofFn (columnPoint pre (Fin.elim0 : Fin 0 → R))) := by
  have h₁ : e = fun i => (((Fin.elim0 i : Fin 2) : ℕ) : R) := Subsingleton.elim _ _
  have h₂ : (Fin.elim0 : Fin 0 → R) = fun i => (((Fin.elim0 i : Fin 2) : ℕ) : R) :=
    Subsingleton.elim _ _
  rw [h₁, h₂]
  exact eval_restrictTable_boolean t pre h Fin.elim0

/-- **Fixing a variable of a restricted table.** Setting the first remaining variable of
`restrictTable t pre (k + 1)` to `r` gives `restrictTable t (pre ++ [r]) k`. The fix folds the
table of values on the cube (`CMvPolynomial.partialEvalFirst_MLE`), and the fold at `r` of the
values at `0` and `1` is the value at `r`, because the multilinear extension of `t` is affine in
each coordinate (`eval_columnPoint_cons`). -/
theorem partialEvalFirst_restrictTable {n k : ℕ} (t : Fin (2 ^ n) → R) (pre : List R) (r : R)
    (h : pre.length + (k + 1) = n) :
    CMvPolynomial.partialEvalFirst r (restrictTable t pre (k + 1) h) =
      restrictTable t (pre ++ [r]) k (length_append_singleton_add pre r h) := by
  rw [restrictTable_eq_MLE, CMvPolynomial.partialEvalFirst_MLE, restrictTable_eq_MLE]
  congr 1
  funext b
  have hcons (a : Fin 2) :
      (fun i => (((Fin.cons a b : Fin (k + 1) → Fin 2) i : ℕ) : R)) =
        Fin.cons ((a : ℕ) : R) fun i => ((b i : ℕ) : R) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hcons, hcons, columnPoint_append_singleton, eval_columnPoint_cons t pre r]
  simp

end Restrict

/-! ### The summand -/

variable {R : Type} [CommRing R] [DecidableEq R] {pp : PublicParams}

/-- **Batch three values** with the coefficients `ρ`: `ρ_A v_A + ρ_B v_B + ρ_C v_C`. The target of
the second Sum-check is `batchedValue ρ v` for the row values `v`. -/
def batchedValue (ρ v : R1CS.MatrixIdx → R) : R :=
  ρ .A * v .A + ρ .B * v .B + ρ .C * v .C

/-- **The batched column table** of matrix tables `P` with no row variables left: its entry at the
column `j` batches the constant column slices `j` of the three matrices with the coefficients
`ρ`. For the tables of `M` restricted to the row point `r_x`, entry `j` is
`∑ᵢ ρᵢ M̃_i(r_x, j)`. -/
def batchedColumns (P : MatrixTables R pp 0) (ρ : R1CS.MatrixIdx → R) : Fin (2 ^ pp.ℓ_n) → R :=
  fun j => batchedValue ρ fun i => (P i j).val.eval Fin.elim0

omit [DecidableEq R] in
/-- The multilinear extension of the batched column table at a column point `y` batches the
answers of the matrix tables at `y`. -/
theorem eval_batchedColumns (P : MatrixTables R pp 0) (ρ : R1CS.MatrixIdx → R)
    (y : Fin pp.ℓ_n → R) :
    CompPoly.CMlPolynomialEval.eval (Vector.ofFn (batchedColumns P ρ)) (Vector.ofFn y) =
      batchedValue ρ fun i => (matrixOracle R pp 0).answer P (i, Fin.elim0, y) := by
  change _ = batchedValue ρ fun i => CompPoly.CMlPolynomialEval.eval
    (Vector.ofFn fun j => (P i j).val.eval Fin.elim0) (Vector.ofFn y)
  simp only [CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE', MvPolynomial.MLE'_eval,
    batchedColumns, batchedValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The second summand with its first column variables fixed to `pre`**, a polynomial in the `k`
remaining column variables: the product of the restricted batched column table of `P` and the
restricted assignment table `z`, for a list `pre` with `pre.length + k = ℓ_n`. For the tables of
`M` restricted to `r_x`, the assignment `z = R1CS.𝕫 x w` and the empty list, it is
`(∑ᵢ ρᵢ M̃_i(r_x, ·)) · Z̃`. -/
def batchedPoly (ρ : R1CS.MatrixIdx → R) (pre : List R) (P : MatrixTables R pp 0)
    (z : Fin (2 ^ pp.ℓ_n) → R) (k : ℕ) (h : pre.length + k = pp.ℓ_n) : CMvPolynomial k R :=
  restrictTable (batchedColumns P ρ) pre k h * restrictTable z pre k h

/-- The second summand has degree at most `2` in each variable, as a product of two polynomials
with degree at most `1` in each variable. -/
theorem degreeOf_batchedPoly_le (ρ : R1CS.MatrixIdx → R) (pre : List R) (P : MatrixTables R pp 0)
    (z : Fin (2 ^ pp.ℓ_n) → R) (k : ℕ) (h : pre.length + k = pp.ℓ_n) (i : Fin k) :
    (batchedPoly ρ pre P z k h).degreeOf i ≤ 2 :=
  (degreeOf_mul_le i _ _).trans
    (Nat.add_le_add (degreeOf_restrictTable_le _ _ _ h i) (degreeOf_restrictTable_le _ _ _ h i))

/-- Fixing the first remaining column variable of the second summand to `r` appends `r` to the
list of fixed column coordinates. -/
theorem partialEvalFirst_batchedPoly (ρ : R1CS.MatrixIdx → R) (pre : List R)
    (P : MatrixTables R pp 0) (z : Fin (2 ^ pp.ℓ_n) → R) (k : ℕ) (r : R)
    (h : pre.length + (k + 1) = pp.ℓ_n) :
    CMvPolynomial.partialEvalFirst r (batchedPoly ρ pre P z (k + 1) h) =
      batchedPoly ρ (pre ++ [r]) P z k (length_append_singleton_add pre r h) := by
  rw [batchedPoly, CMvPolynomial.partialEvalFirst_mul, partialEvalFirst_restrictTable,
    partialEvalFirst_restrictTable, batchedPoly]

/-- At a point `b` of the cube, the second summand is `(∑ᵢ ρᵢ P_i(p)) · z̃(p)` at the column point
`p = columnPoint pre b`, where `P_i(p)` is the answer of the matrix tables for matrix `i` at `p`
and `z̃` is the multilinear extension of `z`. -/
theorem eval_batchedPoly_boolean {k : ℕ} (ρ : R1CS.MatrixIdx → R) (pre : List R)
    (P : MatrixTables R pp 0) (z : Fin (2 ^ pp.ℓ_n) → R) (h : pre.length + k = pp.ℓ_n)
    (b : Fin k → Fin 2) :
    (batchedPoly ρ pre P z k h).eval (fun i => ((b i : ℕ) : R)) =
      (batchedValue ρ fun i => (matrixOracle R pp 0).answer P
        (i, Fin.elim0, columnPoint pre fun i => ((b i : ℕ) : R))) *
        MvPolynomial.eval (columnPoint pre fun i => ((b i : ℕ) : R)) (MvPolynomial.MLE' z) := by
  rw [batchedPoly, CMvPolynomial.eval_mul, eval_restrictTable_boolean, eval_restrictTable_boolean,
    eval_batchedColumns, CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE']

/-- With no variables left, the second summand is the constant
`(∑ᵢ ρᵢ P_i(r_y)) · z̃(r_y)` at the column point `r_y = columnPoint pre Fin.elim0`, where `P_i(r_y)`
is the answer of the matrix tables for matrix `i` at `r_y` and `z̃` is the multilinear extension
of `z`. -/
theorem eval_batchedPoly_zero (ρ : R1CS.MatrixIdx → R) (pre : List R) (P : MatrixTables R pp 0)
    (z : Fin (2 ^ pp.ℓ_n) → R) (h : pre.length + 0 = pp.ℓ_n) (e : Fin 0 → R) :
    (batchedPoly ρ pre P z 0 h).eval e =
      (batchedValue ρ fun i =>
        (matrixOracle R pp 0).answer P (i, Fin.elim0, columnPoint pre Fin.elim0)) *
        MvPolynomial.eval (columnPoint pre Fin.elim0) (MvPolynomial.MLE' z) := by
  rw [batchedPoly, CMvPolynomial.eval_mul, eval_restrictTable_zero, eval_restrictTable_zero,
    eval_batchedColumns, CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE']

variable (R pp)

/-- **Spartan's second summand `(∑ᵢ ρᵢ M̃_i(r_x, ·)) · Z̃` as a summand of relative Sum-check**,
with degree bound `2` over the `ℓ_n` column variables (design record D14, section 6, item 4).

* The statement with `k` column variables left is the public input `x`, the coefficients `ρ` and
  the list `pre` of the column challenges drawn so far, with `pre.length + k = ℓ_n`. Fixing a
  column variable to `r` appends `r` to the list. No statement has more than `ℓ_n` variables
  left.
* The oracles at every arity are the final oracles of the first stage: the matrix tables with no
  row variables left and the witness table (`batchedSummand_oracle`).
* The summand is `batchedPoly ρ pre P (R1CS.𝕫 x w)`.
* Fixing a column variable keeps the oracles (`OracleMap.id`).

`poly_fix` is `partialEvalFirst_batchedPoly`, and the degree bound is `degreeOf_batchedPoly_le`. -/
def batchedSummand : Summand R 2 where
  Stmt k := R1CS.Statement R pp.toSizeR1CS × (R1CS.MatrixIdx → R) ×
    {pre : List R // pre.length + k = pp.ℓ_n}
  Oracle _ := (matrixOracle R pp 0).sum (witnessOracle R pp)
  poly s o := ⟨batchedPoly s.2.1 s.2.2.1 o.1 (R1CS.𝕫 s.1 o.2) _ s.2.2.2,
    degreeOf_batchedPoly_le _ _ _ _ _ _⟩
  fixStmt r s := (s.1, s.2.1, ⟨s.2.2.1 ++ [r], length_append_singleton_add _ r s.2.2.2⟩)
  fixOracle _ := OracleMap.id _
  poly_fix r s o :=
    (partialEvalFirst_batchedPoly s.2.1 s.2.2.1 o.1 (R1CS.𝕫 s.1 o.2) _ r s.2.2.2).symm

/-- **The handoff of the oracles.** At every arity, the oracles of the second summand are the final
oracles of Spartan's first stage: the matrix tables restricted to the row point and the witness
table. -/
theorem batchedSummand_oracle (k : ℕ) :
    (batchedSummand R pp).Oracle k = (residualSummand R pp).eqWeighted.Oracle 0 :=
  rfl

variable {R pp}

/-- Fixing a column variable to `r` appends `r` to the list of column challenges and keeps the
public input and the coefficients. -/
@[simp]
theorem batchedSummand_fixStmt {k : ℕ} (r : R) (x : R1CS.Statement R pp.toSizeR1CS)
    (ρ : R1CS.MatrixIdx → R) (pre : {pre : List R // pre.length + (k + 1) = pp.ℓ_n}) :
    (batchedSummand R pp).fixStmt r (x, ρ, pre) =
      (x, ρ, ⟨pre.1 ++ [r], length_append_singleton_add _ r pre.2⟩) :=
  rfl

omit [DecidableEq R] in
/-- The grid `![0, 1]` sends a point of the cube to the point with the cast coordinates. -/
private theorem boolean_comp {n : ℕ} (y : Fin n → Fin 2) :
    (![0, 1] : Fin 2 → R) ∘ y = fun i => ((y i : ℕ) : R) := by
  funext i
  simp only [Function.comp_apply]
  generalize y i = b
  fin_cases b <;> simp

/-! ### The bridge -/

/-- **The claim at the start.** With all `ℓ_n` column variables left and the empty list of column
challenges, the claim `((t, (x, ρ, ⟨[], _⟩)), (P, w))` holds exactly when the sum over the column
cube of the batched answers of the matrix tables times the multilinear extension of the assignment
is `t`. -/
theorem mem_language_batchedSummand_iff (t : R) (x : R1CS.Statement R pp.toSizeR1CS)
    (ρ : R1CS.MatrixIdx → R) (P : MatrixTables R pp 0) (w : R1CS.Witness R pp.toSizeR1CS) :
    ((t, (x, ρ, ⟨[], Nat.zero_add _⟩)), (P, w)) ∈
        (batchedSummand R pp).language ![0, 1] pp.ℓ_n ↔
      ∑ y : Fin pp.ℓ_n → Fin 2,
        (batchedValue ρ fun i => (matrixOracle R pp 0).answer P (i, Fin.elim0, y)) *
          MvPolynomial.eval (y : Fin pp.ℓ_n → R) (MvPolynomial.MLE' (R1CS.𝕫 x w)) = t := by
  refine ((batchedSummand R pp).mem_language ![0, 1] t (x, ρ, ⟨[], Nat.zero_add _⟩)
    (P, w)).trans (Eq.congr_left (Finset.sum_congr rfl fun y _ => ?_))
  change (batchedPoly ρ [] P (R1CS.𝕫 x w) pp.ℓ_n (Nat.zero_add _)).eval
    ((![0, 1] : Fin 2 → R) ∘ y) = _
  rw [boolean_comp]
  refine (eval_batchedPoly_boolean ρ [] P (R1CS.𝕫 x w) (Nat.zero_add _) y).trans ?_
  rw [columnPoint_nil]

/-- **The bridge for the tables of an index.** Let the matrix tables be those of `M` restricted to
the row point `r_x`, the output of the first stage on `encodeMatrices M`. With all `ℓ_n` column
variables left, the claim `((t, (x, ρ, ⟨[], _⟩)), o)` holds exactly when
`∑_y (∑ᵢ ρᵢ M̃_i(r_x, y)) · Z̃(y) = t`, where `y` runs over the column cube and `Z̃` is the
multilinear extension of the assignment `R1CS.𝕫 x w`. -/
theorem mem_language_batchedSummand_encodeMatrices_iff (t : R)
    (x : R1CS.Statement R pp.toSizeR1CS) (ρ : R1CS.MatrixIdx → R)
    (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i) (w : R1CS.Witness R pp.toSizeR1CS)
    (r_x : Fin pp.ℓ_m → R) :
    ((t, (x, ρ, ⟨[], Nat.zero_add _⟩)), (restrictOracle R pp r_x).f (encodeMatrices M, w)) ∈
        (batchedSummand R pp).language ![0, 1] pp.ℓ_n ↔
      ∑ y : Fin pp.ℓ_n → Fin 2,
        (batchedValue ρ fun i => MvPolynomial.eval (y : Fin pp.ℓ_n → R)
          (MvPolynomial.eval (MvPolynomial.C ∘ r_x) (M i).toMLE)) *
          MvPolynomial.eval (y : Fin pp.ℓ_n → R) (MvPolynomial.MLE' (R1CS.𝕫 x w)) = t := by
  have ho : (restrictOracle R pp r_x).f (encodeMatrices M, w) =
      (((restrictOracle R pp r_x).f (encodeMatrices M, w)).1, w) :=
    Prod.ext rfl (restrictOracle_snd _ _)
  rw [ho]
  refine (mem_language_batchedSummand_iff t x ρ _ w).trans
    (Eq.congr_left (Finset.sum_congr rfl fun y _ => ?_))
  exact congrArg (· * _) (congrArg (batchedValue ρ) (funext fun i =>
    matrixOracle_answer_restrictOracle_encodeMatrices M w r_x i _ _))

/-- **The true row values make a true claim.** Let `vᵢ = (M_i z)~(r_x)` be the value at the row
point `r_x` of the multilinear extension of the row product `M_i *ᵥ z`, for the assignment
`z = R1CS.𝕫 x w`. Then the claim with target `∑ᵢ ρᵢ vᵢ` about the tables of `M` restricted to
`r_x` holds. The proof is `Spartan.Algebra.secondVirtual_cubeSum_eq`: summing the second virtual
polynomial over the column cube contracts each matrix slice with the assignment. -/
theorem mem_language_batchedSummand_rowValues (x : R1CS.Statement R pp.toSizeR1CS)
    (ρ : R1CS.MatrixIdx → R) (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i)
    (w : R1CS.Witness R pp.toSizeR1CS) (r_x : Fin pp.ℓ_m → R) :
    ((batchedValue ρ fun i => MvPolynomial.eval r_x (Algebra.rowProduct (M i) (R1CS.𝕫 x w)),
        (x, ρ, ⟨[], Nat.zero_add _⟩)), (restrictOracle R pp r_x).f (encodeMatrices M, w)) ∈
      (batchedSummand R pp).language ![0, 1] pp.ℓ_n := by
  have h := Algebra.secondVirtual_cubeSum_eq (m := pp.ℓ_m) (n := pp.ℓ_n) M (R1CS.𝕫 x w) r_x ρ
  refine (mem_language_batchedSummand_encodeMatrices_iff _ x ρ M w r_x).mpr (Eq.trans ?_ h)
  refine Finset.sum_congr rfl fun y _ => ?_
  exact (Algebra.secondVirtual_eval (m := pp.ℓ_m) (n := pp.ℓ_n) M (R1CS.𝕫 x w) r_x ρ _).symm

/-! ### The final claim -/

variable (pp) in
/-- **The witness coordinates of a column point**: its first `ℓ_w` coordinates. The witness
occupies the last `2 ^ ℓ_w` entries of the assignment, whose high column coordinates are all `1`,
and the multilinear extension of the assignment reads the witness table at these coordinates. -/
def witnessPoint (r_y : Fin pp.ℓ_n → R) : Fin pp.ℓ_w → R :=
  fun i => r_y (Fin.castLE pp.ℓ_w_le_ℓ_n i)

variable (pp) in
/-- **The value of the assignment's multilinear extension at `r_y`**, from the public input `x` and
the value `wValue` of the witness's multilinear extension at `witnessPoint pp r_y`. The public
entries contribute their weights `eq(b_j, r_y)`, and the witness contributes `wValue` times the
product of the high coordinates of `r_y` (`Spartan.assignment_mle_split`). -/
def assignmentValue (x : R1CS.Statement R pp.toSizeR1CS) (r_y : Fin pp.ℓ_n → R) (wValue : R) :
    R :=
  (∑ j : Fin (2 ^ pp.ℓ_n - 2 ^ pp.ℓ_w),
    (∏ i, ((finFunctionFinEquiv.symm (Fin.castLE (Nat.sub_le _ _) j) : Fin pp.ℓ_n → R) i * r_y i +
      (1 - (finFunctionFinEquiv.symm (Fin.castLE (Nat.sub_le _ _) j) : Fin pp.ℓ_n → R) i) *
        (1 - r_y i))) * x j) +
    (∏ i : Fin (pp.ℓ_n - pp.ℓ_w), r_y ⟨pp.ℓ_w + i.val, by omega⟩) * wValue

omit [DecidableEq R] in
/-- With the answer of the witness table at `witnessPoint pp r_y`, `assignmentValue` is the value
at `r_y` of the multilinear extension of the assignment. -/
theorem assignmentValue_witnessOracle_answer (x : R1CS.Statement R pp.toSizeR1CS)
    (w : R1CS.Witness R pp.toSizeR1CS) (r_y : Fin pp.ℓ_n → R) :
    assignmentValue pp x r_y ((witnessOracle R pp).answer w (witnessPoint pp r_y)) =
      MvPolynomial.eval r_y (MvPolynomial.MLE' (R1CS.𝕫 x w)) := by
  rw [witnessOracle_answer]
  change _ = MvPolynomial.eval r_y (assignmentMLE pp x w)
  rw [assignment_mle_split pp x w r_y]
  simp only [assignmentValue, MvPolynomial.eqTilde_eq_prod]
  rfl

variable (pp) in
/-- **The terminal value** `(∑ᵢ ρᵢ values_i) · Z̃(r_y)` of the second summand at the column point
`r_y`, from the three matrix answers `values`, the witness answer `wValue`, the coefficients `ρ`
and the public input `x`. -/
def terminalValue (x : R1CS.Statement R pp.toSizeR1CS) (ρ : R1CS.MatrixIdx → R)
    (r_y : Fin pp.ℓ_n → R) (values : R1CS.MatrixIdx → R) (wValue : R) : R :=
  batchedValue ρ values * assignmentValue pp x r_y wValue

/-- **The final claim, as the terminal check reads it.** With no column variables left, the list
`pre` holds the `ℓ_n` column challenges, and `r_y = columnPoint pre.1 Fin.elim0` is the column
point they form. The claim `((t, (x, ρ, pre)), (P, w))` holds exactly when `terminalValue` of the
answers of the matrix tables for the three matrices at the empty row point and the column point
`r_y`, and of the answer of the witness table at `witnessPoint pp r_y`, is `t`. These are four
queries, one to each matrix table and one to the witness table. -/
theorem mem_language_zero_batchedSummand_iff (t : R) (x : R1CS.Statement R pp.toSizeR1CS)
    (ρ : R1CS.MatrixIdx → R) (pre : {pre : List R // pre.length + 0 = pp.ℓ_n})
    (P : MatrixTables R pp 0) (w : R1CS.Witness R pp.toSizeR1CS) :
    ((t, (x, ρ, pre)), (P, w)) ∈ (batchedSummand R pp).language ![0, 1] 0 ↔
      terminalValue pp x ρ (columnPoint pre.1 Fin.elim0)
        (fun i => (matrixOracle R pp 0).answer P (i, Fin.elim0, columnPoint pre.1 Fin.elim0))
        ((witnessOracle R pp).answer w (witnessPoint pp (columnPoint pre.1 Fin.elim0))) = t := by
  refine ((batchedSummand R pp).mem_language_zero ![0, 1] t (x, ρ, pre) (P, w)).trans ?_
  rw [terminalValue, assignmentValue_witnessOracle_answer]
  exact Eq.congr_left (eval_batchedPoly_zero ρ pre.1 P (R1CS.𝕫 x w) pre.2 _)

/-- **The final claim for the tables of an index.** Let the matrix tables be those of `M`
restricted to the row point `r_x`, and let `r_y = columnPoint pre.1 Fin.elim0`. With no column
variables left, the claim `((t, (x, ρ, pre)), o)` holds exactly when
`(∑ᵢ ρᵢ M̃_i(r_x, r_y)) · Z̃(r_y) = t`, the value at `r_y` of the second virtual polynomial
`Spartan.Algebra.secondVirtual`. -/
theorem mem_language_zero_batchedSummand_encodeMatrices_iff (t : R)
    (x : R1CS.Statement R pp.toSizeR1CS) (ρ : R1CS.MatrixIdx → R)
    (pre : {pre : List R // pre.length + 0 = pp.ℓ_n})
    (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i) (w : R1CS.Witness R pp.toSizeR1CS)
    (r_x : Fin pp.ℓ_m → R) :
    ((t, (x, ρ, pre)), (restrictOracle R pp r_x).f (encodeMatrices M, w)) ∈
        (batchedSummand R pp).language ![0, 1] 0 ↔
      (batchedValue ρ fun i => MvPolynomial.eval (columnPoint pre.1 Fin.elim0)
        (MvPolynomial.eval (MvPolynomial.C ∘ r_x) (M i).toMLE)) *
        MvPolynomial.eval (columnPoint pre.1 Fin.elim0) (MvPolynomial.MLE' (R1CS.𝕫 x w)) = t := by
  have ho : (restrictOracle R pp r_x).f (encodeMatrices M, w) =
      (((restrictOracle R pp r_x).f (encodeMatrices M, w)).1, w) :=
    Prod.ext rfl (restrictOracle_snd _ _)
  rw [ho]
  refine ((batchedSummand R pp).mem_language_zero ![0, 1] t (x, ρ, pre) (_, w)).trans
    (Eq.congr_left ((eval_batchedPoly_zero ρ pre.1 _ (R1CS.𝕫 x w) pre.2 _).trans ?_))
  exact congrArg (· * _) (congrArg (batchedValue ρ) (funext fun i =>
    matrixOracle_answer_restrictOracle_encodeMatrices M w r_x i _ _))

/-! ### The second stage -/

section Chain

variable (R pp)
variable [Nontrivial R] [SampleableType R]

/-- **Spartan's second stage**: Sum-check over the second summand `batchedSummand R pp`, from the
claim with all `ℓ_n` column variables left to the claim with none, over the grid `![0, 1]`. It runs
`ℓ_n` rounds with degree bound `2` and does not check its final claim. Its input statement has the
empty list of column challenges, and its output statement lists the `ℓ_n` challenges in draw
order. -/
abbrev secondSumcheck :
    StageChain.Composed (R × (batchedSummand R pp).Stmt pp.ℓ_n)
      ((batchedSummand R pp).Oracle pp.ℓ_n) (R × (batchedSummand R pp).Stmt 0)
      ((batchedSummand R pp).Oracle 0) :=
  (batchedSummand R pp).chain ![0, 1] pp.ℓ_n

/-- **The honest provers of `secondSumcheck`**, with no private prover state: the witness is an
oracle of the summand, and the provers read it from the oracle data. They are the provers of the
chain with the invariant `⊤`. -/
abbrev secondSumcheckProvers :=
  (batchedSummand R pp).provers ![0, 1] (⊤ : (k : ℕ) → (batchedSummand R pp).Stmt k →
    ((batchedSummand R pp).Oracle k).Data → Unit → Prop) pp.ℓ_n

/-- **Perfect completeness of Spartan's second stage**, for every stateless challenge
implementation. From a true claim with all `ℓ_n` column variables left, the honest provers make
the verifier of `secondSumcheck` accept with probability one, and the final claim is true. For the
tables of `M` restricted to `r_x` and the true row values, the claim is true by
`mem_language_batchedSummand_rowValues`. -/
theorem secondSumcheck_completeness
    (challenges :
      QueryImpl (challengeSpec oracleRoles (secondSumcheck R pp).chain.protocol) ProbComp) :
    ((secondSumcheckProvers R pp).reduction (secondSumcheck R pp).compatibility).completeness
      (.ofStateless challenges) {q | q.1 ∈ (batchedSummand R pp).language ![0, 1] pp.ℓ_n}
      ((batchedSummand R pp).relation ![0, 1] ⊤ 0) 0 := by
  have h := (batchedSummand R pp).chain_completeness ![0, 1] (IsFixInvariant.top (W := Unit))
    pp.ℓ_n challenges
  convert h using 1
  exact Set.ext fun q => (and_iff_left trivial).symm

end Chain

section Soundness

variable (R pp)
variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of Spartan's second stage**, when `R` is a finite integral domain and
every challenge is drawn uniformly. The error is that of the certificate `rbrStages`, at most
`2 / |R|` at each of the `ℓ_n` challenges (`rbrStages_error_le`). -/
theorem secondSumcheck_rbrSoundness :
    (secondSumcheck R pp).verifier.rbrSoundness ((batchedSummand R pp).language ![0, 1] pp.ℓ_n)
      ((batchedSummand R pp).language ![0, 1] 0) ⟨(secondSumcheck R pp).chain.draw⟩
      ((batchedSummand R pp).rbrStages ![0, 1] pp.ℓ_n).error :=
  (batchedSummand R pp).chain_rbrSoundness ![0, 1] pp.ℓ_n

/-- **Soundness of Spartan's second stage**, when `R` is a finite integral domain and every
challenge is drawn uniformly. Let the claim with all `ℓ_n` column variables left be false. Then
every prover makes the verifier of `secondSumcheck` output a true final claim with probability at
most `ℓ_n · 2 / |R|`. For the tables of `M` restricted to `r_x`, a claim is false exactly when
`∑_y (∑ᵢ ρᵢ M̃_i(r_x, y)) · Z̃(y)` differs from its target
(`mem_language_batchedSummand_encodeMatrices_iff`). A false final claim is for the terminal check
to reject (`mem_language_zero_batchedSummand_iff`). -/
theorem secondSumcheck_soundness :
    (secondSumcheck R pp).verifier.soundness (.ofStateless ⟨(secondSumcheck R pp).chain.draw⟩)
      ((batchedSummand R pp).language ![0, 1] pp.ℓ_n) ((batchedSummand R pp).language ![0, 1] 0)
      ((pp.ℓ_n : ℝ≥0∞) * (((2 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  have h := (batchedSummand R pp).chain_soundness ![0, 1] pp.ℓ_n
  rwa [Nat.cast_ofNat] at h

end Soundness

end Spartan
