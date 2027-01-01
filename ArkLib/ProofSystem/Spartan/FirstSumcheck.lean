/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Spartan.Algebra.Layout
public import ArkLib.ProofSystem.Sumcheck.ZeroCheck
public import ArkLib.ToCompPoly.Multilinear.Basic

/-!
# The residual summand of Spartan's first Sum-check

The first stage of Spartan proves that an R1CS instance is satisfied. With `z` the assignment
built from the public input `x` and the witness `w`, the instance is satisfied when
`(A z) ∘ (B z) = C z`, that is, when the residual `G = Az · Bz - Cz` vanishes on the row cube
`{0, 1}^ℓ_m`. Here `Az` is the polynomial in the `ℓ_m` row variables whose value at a row `a` of
the cube is `(A *ᵥ z) a`, with degree at most `1` in each variable, and `G` has degree at most `2`
in each variable. This file presents `G` as a summand of Sum-check (`Spartan.residualSummand`),
together with the oracles it reads and the bridge between its zero-check and R1CS. Spartan's script
(`Spartan.spartan`) runs the zero-check round (`Sumcheck.Summand.drawEqPoint`) on `G` and then the
Sum-check loop over `eq(τ, ·) · G`, which reduces the claim `∑ y, eq(τ, y) G(y) = 0` to a claim
about one point `r_x` of the row space.

The summand follows design record D14 (section 6, item 2):

* **The statement** is the public input `x`, which no round changes.
* **The oracles** are the three matrix tables and the witness table, not `Az`, `Bz` and `Cz`. With
  `k` row variables left, a query `(i, r_x, y)` to the matrix tables evaluates the column slices
  of matrix `i` at `r_x` and interpolates the values at the column point `y`
  (`Spartan.matrixOracle`). For the tables `Spartan.encodeMatrices M` of matrices `M` with the
  first `ℓ_m - k` row variables fixed to the challenges `r₁, …` drawn so far, the answer is the
  value of the multilinear extension of matrix `i` at the row point `(r₁, …, r_{ℓ_m - k}, r_x)` and
  `y`. A query `p` to the witness table returns the value of the multilinear extension of `w` at
  `p` (`Spartan.witnessOracle`).
* **Fixing a row variable** to `r` answers a query `(i, r_x, y)` with the one query
  `(i, Fin.cons r r_x, y)` before the fix, and passes witness queries through
  (`Spartan.fixMatrixOracle`).
* **The summand** contracts the matrix tables with the assignment: `G.poly x o` is
  `mulVecPoly A z * mulVecPoly B z - mulVecPoly C z`, where `mulVecPoly M z = ∑ j, z j · M(·, j)`
  and `z = R1CS.𝕫 x w` (`Spartan.residualPoly`).

The zero-check's input language at `k = ℓ_m` is the R1CS relation for the matrices that the
oracle data presents (`Spartan.zeroCheckLanguage_residualSummand`), and for the data
`Spartan.encodeMatrices M` of matrices `M` it is the R1CS relation for `M`
(`Spartan.mem_zeroCheckLanguage_encodeMatrices`). The language holds exactly when the relation
holds, with no condition on padding: the language reads the oracle data only at the points of the
row cube, and the relation reads the matrices only at their entries.

## Main definitions

* `Spartan.MatrixTables`, `Spartan.matrixInterface`, `Spartan.matrixOracle`: the data and the
  query interface of the three matrix tables with `k` row variables left, and their bundle.
* `Spartan.witnessInterface`, `Spartan.witnessOracle`: the query interface of the witness table
  and its bundle. Spartan's prover sends the witness with this interface
  (`Interactive.Choreo.attachWitness`).
* `Spartan.fixMatrixOracle`: the matrix tables after one row variable is fixed.
* `Spartan.restrictOracle`: the oracles after the first `k` row variables are fixed, in draw
  order, as the rounds of Sum-check fix them.
* `Spartan.encodeMatrices`, `Spartan.decodeMatrices`: the matrix tables of three matrices, and the
  matrices that matrix tables present.
* `Spartan.mulVecPoly`, `Spartan.residualPoly`: the row polynomials `Mz` and `Az · Bz - Cz`.
* `Spartan.residualSummand`: the residual `G = Az · Bz - Cz` as a `Sumcheck.Summand` with
  degree bound `2`.
* `Spartan.r1csRelation`: the pairs `((x, P), w)` where `w` satisfies the R1CS instance with
  public input `x` and matrices `decodeMatrices P`.
* `Spartan.r1csLanguage`: the same pairs regrouped as claims `(x, (P, w))` after the prover
  sends `w` as an oracle. `Security.lean` uses this language for steps 2 to 7.

## Main statements

* `Spartan.decodeMatrices_encodeMatrices`: decoding the tables of `M` gives back `M`.
* `Spartan.matrixOracle_answer_encodeMatrices`, `Spartan.witnessOracle_answer`: with all row
  variables left, the tables of `M` and the witness table answer queries with the values of the
  multilinear extensions of the matrices and the witness.
* `Spartan.matrixOracle_answer_fixMatrixOracle`, `Spartan.matrixOracle_answer_restrictOracle`:
  fixing row variables moves them to the front of the row point of a query.
* `Spartan.matrixOracle_answer_restrictOracle_encodeMatrices`,
  `Spartan.witnessOracle_answer_restrictOracle`: the handoff. After the row variables of the
  tables of `M` are fixed to `r_x`, a query at the column point `y` returns `M̃_i(r_x, y)`, and the
  witness table answers as before.
* `Spartan.fixStmts_eqWeighted_residualSummand`: after the Sum-check rounds over
  `eq(τ, ·) · G` fix the row variables to `r_x`, the statement holds the public input and the
  scalar `c · eq(τ, r_x)`.
* `Spartan.zeroCheckLanguage_residualSummand`,
  `Spartan.mem_zeroCheckLanguage_encodeMatrices`: the bridge between the zero-check and R1CS.

## Implementation notes

* **The matrix tables as column slices.** With `k` row variables left, the data of matrix `i` is a
  family indexed by the columns `j : Fin (2 ^ ℓ_n)` of CompPoly polynomials in the `k` row
  variables, each with degree at most `1` in each variable (`Sumcheck.Input R 1 k`).
  The type admits any such family at any `k`. The honest data arise from `encodeMatrices M`, whose
  column `j` is the multilinear extension of column `j` of `M i`, by fixing the first `ℓ_m - k` row
  variables to the challenges drawn so far. This choice has three consequences.
  - Fixing a row variable is `CMvPolynomial.partialEvalFirst` on each slice. `fixMatrixOracle`
    needs no table folding, and `poly_fix` follows from CompPoly's `partialEvalFirst_sub`,
    `partialEvalFirst_mul` and `partialEvalFirst_C`, with `map_sum` for
    `CMvPolynomial.partialEvalFirstHom`.
  - The summand is a polynomial expression in the slices and the constants `z j`, and it is
    computable: the honest prover runs under `#eval`.
  - The degree bound `1` is part of the data type. The bound `2` of the summand therefore holds for
    every oracle datum, as `Summand.poly` requires (`degreeOf_residualPoly_le`).

  A query `(i, r_x, y)` evaluates every slice of matrix `i` at `r_x` and interpolates the values at
  the column point `y` (`CompPoly.CMlPolynomialEval.eval`).
* **The named interfaces.** `witnessOracle` is `OracleBundle.of` the witness type with the
  interface `witnessInterface`. The output oracles of `Interactive.Choreo.attachWitness` with this
  interface are then, by definition, the oracles `(residualSummand R pp).Oracle pp.ℓ_m` of the
  summand, and Spartan's script runs the zero-check on them with no conversion.
* **The statement.** The verifier reads the public input `x` in the clear, and the summand needs it
  to build `z`. By the first rule of design record D14 (section 2), `x` belongs in the statement.
  The rounds keep it.
* **The prover state.** The witness is an oracle of the summand, and the honest prover reads it
  from the oracle data. The completeness theorems therefore need no invariant on a private prover
  state: they use the invariant `⊤` and `IsFixInvariant.top`.
* **The malicious prover's matrices.** The matrix tables are the index oracle of the instance.
  Spartan's soundness theorems bound the probability that the verifier accepts a claim
  `(x, P)` for which no witness table satisfies the R1CS instance for `decodeMatrices P`. A caller
  that lets the prover choose the matrix tables gets no soundness: the tables of zero matrices
  satisfy the language for every public input and witness.

## References

* [Setty, S., *Spartan: Efficient and general-purpose zkSNARKs without trusted setup*][spartan]
-/

@[expose] public section

namespace Spartan

open scoped ENNReal NNReal Matrix
open CPoly Interactive Interaction OracleComp Sumcheck Sumcheck.Summand

variable (R : Type) [CommRing R] [DecidableEq R] (pp : PublicParams)

/-! ### The oracles -/

/-- **The data of the matrix tables with `k` row variables left.** For each matrix `i` and each
column `j`, a polynomial in `k` row variables with degree at most `1` in each. The type admits any
such family at any `k`. The honest data arise from `encodeMatrices M` by fixing row variables
(`fixMatrixOracle`, `restrictOracle`): column slice `j` of matrix `i` is then the multilinear
extension of column `j` of `M i`, with the first `ℓ_m - k` row variables fixed to the challenges
drawn so far. -/
abbrev MatrixTables (k : ℕ) : Type :=
  R1CS.MatrixIdx → Fin (2 ^ pp.ℓ_n) → Input R 1 k

/-- **The query interface of the matrix tables with `k` row variables left.** A query
`(i, r_x, y)` names a matrix `i`, a point `r_x` of the remaining row variables and a column point
`y`. The answer evaluates each column slice of matrix `i` at `r_x` and interpolates the values at
`y`. -/
@[reducible]
def matrixInterface (k : ℕ) : OracleInterface (MatrixTables R pp k) where
  Query := R1CS.MatrixIdx × (Fin k → R) × (Fin pp.ℓ_n → R)
  spec := (R1CS.MatrixIdx × (Fin k → R) × (Fin pp.ℓ_n → R)) →ₒ R
  answer P q := CompPoly.CMlPolynomialEval.eval
    (Vector.ofFn fun j => (P q.1 j).val.eval q.2.1) (Vector.ofFn q.2.2)

/-- **The matrix tables with `k` row variables left, as an oracle**: the data `MatrixTables R pp k`
with the interface `matrixInterface R pp k`. For the tables `encodeMatrices M` with all row
variables left, a query `(i, r_x, y)` returns the value of the multilinear extension of `M i` at
`(r_x, y)` (`matrixOracle_answer_encodeMatrices`). Fixing a row variable moves it to the front of
`r_x` (`matrixOracle_answer_fixMatrixOracle`). Together they give the answers of the tables of `M`
after the challenges are fixed (`matrixOracle_answer_restrictOracle_encodeMatrices`). -/
@[reducible]
def matrixOracle (k : ℕ) : OracleBundle :=
  OracleBundle.of (MatrixTables R pp k) (matrixInterface R pp k)

/-- **The query interface of the witness table.** The data is the witness `w`, a table of
`2 ^ ℓ_w` values, and a query `p : Fin ℓ_w → R` returns the value of its multilinear extension at
`p`. Spartan's prover sends its witness with this interface. -/
@[reducible]
def witnessInterface : OracleInterface (R1CS.Witness R pp.toSizeR1CS) where
  Query := Fin pp.ℓ_w → R
  spec := (Fin pp.ℓ_w → R) →ₒ R
  answer w p := CompPoly.CMlPolynomialEval.eval
    (Vector.ofFn (w : Fin (2 ^ pp.ℓ_w) → R)) (Vector.ofFn p)

/-- **The witness table as an oracle**: the witness with the interface `witnessInterface R pp`. A
query `p : Fin ℓ_w → R` returns the value of the multilinear extension of the witness at `p`
(`witnessOracle_answer`). -/
@[reducible]
def witnessOracle : OracleBundle :=
  OracleBundle.of (R1CS.Witness R pp.toSizeR1CS) (witnessInterface R pp)

variable {R pp}

/-- **Fix the first remaining row variable of the matrix tables to `r`.** The data of each column
slice becomes `CMvPolynomial.partialEvalFirst r` of the slice, which keeps the degree bound, and a
query `(i, r_x, y)` runs as the one query `(i, Fin.cons r r_x, y)` to the tables before the fix. -/
def fixMatrixOracle {k : ℕ} (r : R) : OracleMap (matrixOracle R pp (k + 1)) (matrixOracle R pp k)
    where
  f P i j := ⟨CMvPolynomial.partialEvalFirst r (P i j).val, fun l =>
    (CMvPolynomial.degreeOf_partialEvalFirst_le r l (P i j).val).trans ((P i j).property l.succ)⟩
  impl.toFun q := liftM ((matrixOracle R pp (k + 1)).spec.query (q.1, Fin.cons r q.2.1, q.2.2))
  law P q := by
    change CompPoly.CMlPolynomialEval.eval
        (Vector.ofFn fun j => (P q.1 j).val.eval (Fin.cons r q.2.1)) (Vector.ofFn q.2.2) =
      CompPoly.CMlPolynomialEval.eval
        (Vector.ofFn fun j => (CMvPolynomial.partialEvalFirst r (P q.1 j).val).eval q.2.1)
        (Vector.ofFn q.2.2)
    simp only [CMvPolynomial.partialEvalFirst_eval]

/-! ### Encoding and decoding the matrices -/

/-- **The matrix tables of three matrices**, with all `ℓ_m` row variables left: column `j` of matrix
`i` is the multilinear extension `CMvPolynomial.MLE` of the column, indexed little-endian by
`finFunctionFinEquiv`. -/
def encodeMatrices (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i) :
    MatrixTables R pp pp.ℓ_m :=
  fun i j => ⟨CMvPolynomial.MLE fun y => M i (finFunctionFinEquiv y) j,
    CMvPolynomial.degreeOf_MLE_le _⟩

/-- **The matrices that matrix tables present**: the entry `(a, j)` of matrix `i` is the value of
column slice `j` of matrix `i` at the point of the row cube with index `a`. -/
def decodeMatrices (P : MatrixTables R pp pp.ℓ_m) : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i :=
  fun i a j => (P i j).val.eval
    ((![0, 1] : Fin 2 → R) ∘ (finFunctionFinEquiv (m := 2) (n := pp.ℓ_m)).symm a)

omit [DecidableEq R] in
/-- The grid `![0, 1]` sends a point of the cube to the point with the cast coordinates. -/
private theorem boolean_comp {n : ℕ} (y : Fin n → Fin 2) :
    (![0, 1] : Fin 2 → R) ∘ y = fun i => ((y i : ℕ) : R) := by
  funext i
  simp only [Function.comp_apply]
  generalize y i = b
  fin_cases b <;> simp

/-- **Decoding the tables of `M` gives back `M`.** The multilinear extension of a column takes the
column's values on the row cube. -/
@[simp]
theorem decodeMatrices_encodeMatrices (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i) :
    decodeMatrices (encodeMatrices M) = M := by
  funext i a j
  simp only [decodeMatrices, encodeMatrices, boolean_comp, CMvPolynomial.eval_MLE_boolean]
  exact congrArg (M i · j) (finFunctionFinEquiv.apply_symm_apply a)

omit [DecidableEq R] in
/-- The witness table answers a query `p` with the value of the multilinear extension of `w` at
`p`. -/
theorem witnessOracle_answer (w : R1CS.Witness R pp.toSizeR1CS) (p : Fin pp.ℓ_w → R) :
    (witnessOracle R pp).answer w p = MvPolynomial.eval p (MvPolynomial.MLE' w) :=
  CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE' (w : Fin (2 ^ pp.ℓ_w) → R) p

/-- **The tables of `M` are the multilinear extensions of `M`.** A query `(i, r_x, y)` to
`encodeMatrices M` returns the value of the multilinear extension of matrix `i` at the row point
`r_x` and the column point `y`, the answer of Spartan's matrix oracle. -/
theorem matrixOracle_answer_encodeMatrices (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i)
    (i : R1CS.MatrixIdx) (r_x : Fin pp.ℓ_m → R) (y : Fin pp.ℓ_n → R) :
    (matrixOracle R pp pp.ℓ_m).answer (encodeMatrices M) (i, r_x, y) =
      MvPolynomial.eval y (MvPolynomial.eval (MvPolynomial.C ∘ r_x) (M i).toMLE) := by
  change CompPoly.CMlPolynomialEval.eval
    (Vector.ofFn fun j => (CMvPolynomial.MLE fun a => M i (finFunctionFinEquiv a) j).eval r_x)
    (Vector.ofFn y) = _
  rw [Matrix.toMLE_rowSlice (m := pp.ℓ_m) (n := pp.ℓ_n) (M i) r_x,
    CompPoly.CMlPolynomialEval.eval_ofFn_eq_MvPolynomial_MLE']
  congr 2
  funext j
  rw [CPoly.eval_equiv, CMvPolynomial.fromCMvPolynomial_MLE]
  rfl

/-! ### The residual summand -/

/-- **The row polynomial of a matrix-vector product**: `∑ j, z j · P j`, for column slices `P j`
in `k` row variables. For the column slices of a matrix `M`, its value at a row `a` of the cube
is `(M *ᵥ z) a`. -/
def mulVecPoly {k n : ℕ} (P : Fin n → Input R 1 k) (z : Fin n → R) : CMvPolynomial k R :=
  ∑ j, CMvPolynomial.C (z j) * (P j).val

/-- The row polynomial of a matrix-vector product has degree at most `1` in each variable. -/
theorem degreeOf_mulVecPoly_le {k n : ℕ} (P : Fin n → Input R 1 k) (z : Fin n → R) (i : Fin k) :
    (mulVecPoly P z).degreeOf i ≤ 1 :=
  Finset.sum_induction _ (fun p : CMvPolynomial k R => p.degreeOf i ≤ 1)
    (fun p q hp hq => (degreeOf_add_le i p q).trans (max_le hp hq))
    ((degreeOf_zero (R := R) i).trans_le zero_le_one) fun j _ =>
      (degreeOf_mul_le i _ _).trans (by rw [degreeOf_C, zero_add]; exact (P j).property i)

/-- The value of the row polynomial of a matrix-vector product at a point `p` is
`∑ j, z j · (P j)(p)`. -/
theorem eval_mulVecPoly {k n : ℕ} (P : Fin n → Input R 1 k) (z : Fin n → R) (p : Fin k → R) :
    (mulVecPoly P z).eval p = ∑ j, z j * (P j).val.eval p := by
  simp only [mulVecPoly, CMvPolynomial.eval_sum, CMvPolynomial.eval_mul, CMvPolynomial.eval_C]

/-- Fixing the first row variable of the row polynomial of a matrix-vector product fixes it in
each column slice. -/
theorem partialEvalFirst_mulVecPoly {k n : ℕ} (r : R) (P : Fin n → Input R 1 (k + 1))
    (z : Fin n → R) :
    CMvPolynomial.partialEvalFirst r (mulVecPoly P z) =
      ∑ j, CMvPolynomial.C (z j) * CMvPolynomial.partialEvalFirst r (P j).val := by
  simp only [mulVecPoly, ← CMvPolynomial.partialEvalFirstHom_apply, map_sum, _root_.map_mul]
  simp only [CMvPolynomial.partialEvalFirstHom_apply, CMvPolynomial.partialEvalFirst_C]

/-- **The residual polynomial `Az · Bz - Cz`** of matrix tables `P` with `k` row variables left
and an assignment `z`. On the row cube, its value at row `a` is
`(A *ᵥ z) a * (B *ᵥ z) a - (C *ᵥ z) a` for the matrices that `P` presents. -/
def residualPoly {k : ℕ} (P : MatrixTables R pp k) (z : Fin (2 ^ pp.ℓ_n) → R) :
    CMvPolynomial k R :=
  mulVecPoly (P .A) z * mulVecPoly (P .B) z - mulVecPoly (P .C) z

/-- **The degree bound of the residual.** The residual has degree at most `2` in each row
variable: each row polynomial has degree at most `1`, their product at most `2`, and subtracting a
third keeps the bound. -/
theorem degreeOf_residualPoly_le {k : ℕ} (P : MatrixTables R pp k) (z : Fin (2 ^ pp.ℓ_n) → R)
    (i : Fin k) : (residualPoly P z).degreeOf i ≤ 2 := by
  have hA := degreeOf_mulVecPoly_le (P .A) z i
  have hB := degreeOf_mulVecPoly_le (P .B) z i
  have hC := degreeOf_mulVecPoly_le (P .C) z i
  have hneg : (-mulVecPoly (P .C) z).degreeOf i ≤ 1 := by
    rw [congrFun (degreeOf_equiv (S := R) (p := -mulVecPoly (P .C) z)) i, CPoly.map_neg,
      MvPolynomial.degreeOf_neg, ← congrFun (degreeOf_equiv (S := R)) i]
    exact hC
  rw [residualPoly, sub_eq_add_neg]
  exact (degreeOf_add_le i _ _).trans
    (max_le ((degreeOf_mul_le i _ _).trans (Nat.add_le_add hA hB)) (hneg.trans one_le_two))

/-- **Fixing a row variable of the residual.** The residual of the fixed tables is the residual
with its first row variable fixed to `r`. -/
theorem residualPoly_fixMatrixOracle {k : ℕ} (r : R) (P : MatrixTables R pp (k + 1))
    (z : Fin (2 ^ pp.ℓ_n) → R) :
    residualPoly ((fixMatrixOracle r).f P) z =
      CMvPolynomial.partialEvalFirst r (residualPoly P z) := by
  rw [residualPoly, residualPoly, CMvPolynomial.partialEvalFirst_sub,
    CMvPolynomial.partialEvalFirst_mul, partialEvalFirst_mulVecPoly, partialEvalFirst_mulVecPoly,
    partialEvalFirst_mulVecPoly]
  rfl

variable (R pp)

/-- **Spartan's residual `G = Az · Bz - Cz` as a summand of Sum-check**, with degree bound `2` over
the `ℓ_m` row variables (design record D14, section 6, item 2).

* The statement is the public input `x`, and fixing a row variable keeps it.
* The oracles with `k` row variables left are the matrix tables `matrixOracle R pp k` and the
  witness table `witnessOracle R pp`.
* The summand is `residualPoly P z` of the matrix tables `P` and the assignment
  `z = R1CS.𝕫 x w` of the public input and the witness table `w`.
* Fixing a row variable to `r` fixes it in the matrix tables (`fixMatrixOracle r`) and passes the
  witness table through (`OracleMap.id`).

`poly_fix` is `residualPoly_fixMatrixOracle`, and the degree bound is
`degreeOf_residualPoly_le`. -/
def residualSummand : Summand R 2 where
  Stmt _ := R1CS.Statement R pp.toSizeR1CS
  Oracle k := (matrixOracle R pp k).sum (witnessOracle R pp)
  poly x o := ⟨residualPoly o.1 (R1CS.𝕫 x o.2), degreeOf_residualPoly_le o.1 _⟩
  fixStmt _ x := x
  fixOracle r := (fixMatrixOracle r).par (OracleMap.id (witnessOracle R pp))
  poly_fix r _ o := residualPoly_fixMatrixOracle r o.1 _

/-! ### The oracles at a row point -/

variable {R pp}

/-- **Fixing a row variable moves it to the front of the row point.** After the first remaining
row variable of the tables `P` is fixed to `r`, the query `(i, r_x, y)` has the answer of the query
`(i, Fin.cons r r_x, y)` to `P`. This is the law of `fixMatrixOracle r` on the data. -/
theorem matrixOracle_answer_fixMatrixOracle {k : ℕ} (r : R) (P : MatrixTables R pp (k + 1))
    (i : R1CS.MatrixIdx) (r_x : Fin k → R) (y : Fin pp.ℓ_n → R) :
    (matrixOracle R pp k).answer ((fixMatrixOracle r).f P) (i, r_x, y) =
      (matrixOracle R pp (k + 1)).answer P (i, Fin.cons r r_x, y) := by
  change CompPoly.CMlPolynomialEval.eval
      (Vector.ofFn fun j => (CMvPolynomial.partialEvalFirst r (P i j).val).eval r_x)
      (Vector.ofFn y) =
    CompPoly.CMlPolynomialEval.eval
      (Vector.ofFn fun j => (P i j).val.eval (Fin.cons r r_x)) (Vector.ofFn y)
  simp only [CMvPolynomial.partialEvalFirst_eval]

variable (R pp)

/-- **The oracles of `residualSummand` after the first `k` row variables are fixed**, to
`r 0`, …, `r (k - 1)` in this order: `Summand.fixOracles` of the residual, the composition of the
maps `(residualSummand R pp).fixOracle (r 0)`, …, `(residualSummand R pp).fixOracle (r (k - 1))`.
These are the maps that the `k` rounds of Sum-check over the residual apply, with the challenges in
draw order. On the data it
fixes the row variables of the matrix tables and keeps the witness table (`restrictOracle_snd`). A
query `(i, e, y)` to the matrix tables of the result, where `e` is the empty row point, is answered
by the query `(i, r, y)` to the tables before the fixes (`matrixOracle_answer_restrictOracle`). -/
def restrictOracle {k : ℕ} (r : Fin k → R) :
    OracleMap ((residualSummand R pp).Oracle k) ((residualSummand R pp).Oracle 0) :=
  (residualSummand R pp).fixOracles r

variable {R pp}

/-- `restrictOracle` keeps the witness table. -/
@[simp]
theorem restrictOracle_snd {k : ℕ} (r : Fin k → R) (o : ((residualSummand R pp).Oracle k).Data) :
    ((restrictOracle R pp r).f o).2 = o.2 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (Fin.tail r) _

/-- **The matrix tables at a row point.** After the row variables of the tables `o.1` are fixed to
`r` in draw order (`restrictOracle`), a query `(i, e, y)` at the column point `y` has the answer of
the query `(i, r, y)` to `o.1`. The proof iterates `matrixOracle_answer_fixMatrixOracle`. -/
theorem matrixOracle_answer_restrictOracle {k : ℕ} (r : Fin k → R)
    (o : ((residualSummand R pp).Oracle k).Data) (i : R1CS.MatrixIdx) (e : Fin 0 → R)
    (y : Fin pp.ℓ_n → R) :
    (matrixOracle R pp 0).answer ((restrictOracle R pp r).f o).1 (i, e, y) =
      (matrixOracle R pp k).answer o.1 (i, r, y) := by
  induction k with
  | zero => rw [Subsingleton.elim e r]; rfl
  | succ k ih =>
    refine (ih (Fin.tail r) ((residualSummand R pp).fixOracle (r 0) |>.f o)).trans ?_
    refine (matrixOracle_answer_fixMatrixOracle (r 0) o.1 i (Fin.tail r) y).trans ?_
    rw [Fin.cons_self_tail]

/-- **The handoff of Spartan's first stage.** Let the matrix tables be `encodeMatrices M`, and fix
the row variables to `r_x` in draw order (`restrictOracle`). Then a query `(i, e, y)` at the
column point `y` returns `M̃_i(r_x, y)`, the value of the multilinear extension of matrix `i` at the
row point `r_x` and the column point `y`. The stages after the first Sum-check read the matrices
through these answers. The proof combines `matrixOracle_answer_restrictOracle` with the
correspondence `matrixOracle_answer_encodeMatrices` at all `ℓ_m` row variables. -/
theorem matrixOracle_answer_restrictOracle_encodeMatrices
    (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i) (w : R1CS.Witness R pp.toSizeR1CS)
    (r_x : Fin pp.ℓ_m → R) (i : R1CS.MatrixIdx) (e : Fin 0 → R) (y : Fin pp.ℓ_n → R) :
    (matrixOracle R pp 0).answer ((restrictOracle R pp r_x).f (encodeMatrices M, w)).1
        (i, e, y) =
      MvPolynomial.eval y (MvPolynomial.eval (MvPolynomial.C ∘ r_x) (M i).toMLE) :=
  (matrixOracle_answer_restrictOracle r_x _ i e y).trans
    (matrixOracle_answer_encodeMatrices M i r_x y)

/-- **The witness table at the handoff.** After the row variables are fixed, the witness table
still answers a query `p` with the value of the multilinear extension of the witness `o.2` at
`p`. -/
theorem witnessOracle_answer_restrictOracle {k : ℕ} (r : Fin k → R)
    (o : ((residualSummand R pp).Oracle k).Data) (p : Fin pp.ℓ_w → R) :
    (witnessOracle R pp).answer ((restrictOracle R pp r).f o).2 p =
      MvPolynomial.eval p (MvPolynomial.MLE' o.2) := by
  rw [restrictOracle_snd]
  exact witnessOracle_answer o.2 p

/-- Fixing row variables keeps the public input: the statement of `residualSummand` after every
row variable is fixed is the statement before. -/
@[simp]
theorem fixStmts_residualSummand {k : ℕ} (r : Fin k → R) (x : R1CS.Statement R pp.toSizeR1CS) :
    (residualSummand R pp).fixStmts (k := k) r x = x := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (Fin.tail r)

variable (R pp)

/-! ### The bridge to R1CS -/

/-- **The input relation of Spartan** is the set of pairs `((x, M), w)` where `w` satisfies the
R1CS instance with public input `x` and matrices `decodeMatrices M`. -/
def r1csRelation :
    Set ((R1CS.Statement R pp.toSizeR1CS × (matrixOracle R pp pp.ℓ_m).Data) ×
      R1CS.Witness R pp.toSizeR1CS) :=
  {q | R1CS.relation R pp.toSizeR1CS q.1.1 (decodeMatrices q.1.2) q.2}

variable {R pp}

omit [DecidableEq R] in
/-- A witness belongs to the input relation exactly when it satisfies the decoded instance. -/
@[simp] theorem mem_r1csRelation_iff (x : R1CS.Statement R pp.toSizeR1CS)
    (M : (matrixOracle R pp pp.ℓ_m).Data) (w : R1CS.Witness R pp.toSizeR1CS) :
    ((x, M), w) ∈ r1csRelation R pp ↔ R1CS.relation R pp.toSizeR1CS x (decodeMatrices M) w :=
  Iff.rfl

variable (R pp)

/-- **The claims after step 1.** The claim `(x, (P, w))` keeps the public input `x`, the matrix
tables `P` and the witness table `w` sent by the prover. It belongs to this language exactly
when `((x, P), w)` belongs to `r1csRelation`. -/
def r1csLanguage :
    Set (R1CS.Statement R pp.toSizeR1CS × ((residualSummand R pp).Oracle pp.ℓ_m).Data) :=
  (fun q => ((q.1, q.2.1), q.2.2)) ⁻¹' r1csRelation R pp

variable {R pp}

/-- On the row cube, the row polynomial of the tables of matrix `i` takes the values of
`decodeMatrices P i *ᵥ z`: at the row with index `a`, it is the value of `mulVecPoly (P i) z` at
the point of the cube with index `a`. -/
theorem mulVec_decodeMatrices (P : MatrixTables R pp pp.ℓ_m) (i : R1CS.MatrixIdx)
    (z : Fin pp.toSizeR1CS.n → R) (a : Fin pp.toSizeR1CS.m) :
    (decodeMatrices P i *ᵥ z) a =
      (mulVecPoly (P i) z).eval
        ((![0, 1] : Fin 2 → R) ∘ (finFunctionFinEquiv (m := 2) (n := pp.ℓ_m)).symm a) := by
  change ∑ j, decodeMatrices P i a j * z j = (∑ j, CMvPolynomial.C (z j) * (P i j).val).eval _
  rw [CMvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CMvPolynomial.eval_mul, CMvPolynomial.eval_C, mul_comm]
  rfl

variable (R pp)

/-- **The zero-check over the residual is the R1CS relation, claim by claim.** With all `ℓ_m`
row variables left, the residual of the tables `P` and the assignment of `x` and `w` vanishes on
the row cube exactly when `w` satisfies the R1CS instance with public input `x` and the matrices
`decodeMatrices P`. The residual at the point of the row cube with index `a` is
`(A *ᵥ z) a * (B *ᵥ z) a - (C *ᵥ z) a` for these matrices (`mulVec_decodeMatrices`). -/
theorem mem_zeroCheckLanguage_residualSummand_iff (x : R1CS.Statement R pp.toSizeR1CS)
    (P : MatrixTables R pp pp.ℓ_m) (w : R1CS.Witness R pp.toSizeR1CS) :
    (x, (P, w)) ∈ (residualSummand R pp).zeroCheckLanguage pp.ℓ_m ↔
      R1CS.relation R pp.toSizeR1CS x (decodeMatrices P) w := by
  change (∀ y : Fin pp.ℓ_m → Fin 2,
      (residualPoly P (R1CS.𝕫 x w)).eval ((![0, 1] : Fin 2 → R) ∘ y) = 0) ↔
    (decodeMatrices P .A *ᵥ R1CS.𝕫 x w) * (decodeMatrices P .B *ᵥ R1CS.𝕫 x w) =
      decodeMatrices P .C *ᵥ R1CS.𝕫 x w
  simp only [residualPoly, CMvPolynomial.eval_sub, CMvPolynomial.eval_mul, sub_eq_zero,
    funext_iff, Pi.mul_apply]
  refine ⟨fun h a => ?_, fun h y => ?_⟩
  · have e := fun i => mulVec_decodeMatrices P i (R1CS.𝕫 x w) a
    exact (congrArg₂ (· * ·) (e .A) (e .B)).trans ((h _).trans (e .C).symm)
  · have e := fun i => mulVec_decodeMatrices P i (R1CS.𝕫 x w) (finFunctionFinEquiv y)
    simp only [Equiv.symm_apply_apply] at e
    exact (congrArg₂ (· * ·) (e .A) (e .B)).symm.trans ((h _).trans (e .C))

/-- **The zero-check over the residual is the R1CS relation.** With all `ℓ_m` row variables left,
the input language of the zero-check over `residualSummand R pp` is `r1csLanguage R pp`: a claim
`(x, (P, w))` is in it exactly when `w` satisfies the R1CS instance with public input `x` and the
matrices `decodeMatrices P`. No padding condition enters: the language reads the oracle data only
on the row cube, and the relation reads only the entries of the decoded matrices. -/
theorem zeroCheckLanguage_residualSummand :
    (residualSummand R pp).zeroCheckLanguage pp.ℓ_m = r1csLanguage R pp :=
  Set.ext fun q => mem_zeroCheckLanguage_residualSummand_iff R pp q.1 q.2.1 q.2.2

/-- **The bridge for the tables of given matrices.** The claim `(x, (encodeMatrices M, w))` is in
the input language of the zero-check over `residualSummand R pp` exactly when `w` satisfies the
R1CS instance with public input `x` and matrices `M`. -/
theorem mem_zeroCheckLanguage_encodeMatrices (x : R1CS.Statement R pp.toSizeR1CS)
    (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i) (w : R1CS.Witness R pp.toSizeR1CS) :
    (x, (encodeMatrices M, w)) ∈ (residualSummand R pp).zeroCheckLanguage pp.ℓ_m ↔
      R1CS.relation R pp.toSizeR1CS x M w := by
  rw [mem_zeroCheckLanguage_residualSummand_iff, decodeMatrices_encodeMatrices]

/-! ### The statement after the first Sum-check -/

variable {R pp}

/-- **The scalar after the rounds of the first Sum-check.** Fixing the row variables of the
statement `(x, c, τ)` of `eq(τ, ·) · G` to `r` in draw order keeps the public input `x` and
multiplies the scalar by `eq(τ, r)`. After the `ℓ_m` rounds of Spartan's first Sum-check, which
start from the scalar `1`, the scalar is `eq(τ, r_x)`. -/
@[simp]
theorem fixStmts_eqWeighted_residualSummand {k : ℕ} (r : Fin k → R)
    (x : R1CS.Statement R pp.toSizeR1CS) (c : R) (τ : Fin k → R) :
    (residualSummand R pp).eqWeighted.fixStmts r (x, c, τ) =
      (x, c * (CMvPolynomial.eqPolynomial τ).eval r, Fin.elim0) :=
  (eqWeighted_fixStmts_eq_eval (G := residualSummand R pp) r x c τ).trans
    (congrArg (·, _) (fixStmts_residualSummand r x))

end Spartan
