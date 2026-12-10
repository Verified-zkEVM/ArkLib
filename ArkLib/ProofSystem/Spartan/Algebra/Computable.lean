/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Spartan.Algebra.Identities
public import ArkLib.ToCompPoly.Multivariate.Eq
public import CompPoly.Multivariate.VarsDegrees

/-!
# Executable Spartan virtual polynomials

The virtual polynomials are constructed by finite enumeration of the retained matrix and
assignment tables. Their polynomial interpretations agree with the algebraic definitions.

The row products, the assignment and the column interpolation of a matrix slice are
`CPoly.CMvPolynomial.MLE` of their tables on the Boolean cube, indexed little-endian by
`finFunctionFinEquiv`. Their interpretations follow from `CMvPolynomial.fromCMvPolynomial_MLE`.
-/

@[expose] public section

namespace Spartan.Computable

open CPoly CPoly.CMvPolynomial MvPolynomial Matrix
open scoped BigOperators

variable {R : Type} [CommRing R] [BEq R] [LawfulBEq R] {m n : ℕ}

/-- Construct the row-product polynomial directly from the matrix-vector product table. -/
def rowProduct (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) R) (z : Fin (2 ^ n) → R) :
    CMvPolynomial m R :=
  CMvPolynomial.MLE fun b => (M *ᵥ z) (finFunctionFinEquiv b)

/-- The constructed row polynomial is the multilinear extension of the row-product table. -/
theorem rowProduct_toPolynomial (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) R)
    (z : Fin (2 ^ n) → R) :
    CPoly.fromCMvPolynomial (rowProduct M z) = Algebra.rowProduct M z :=
  CMvPolynomial.fromCMvPolynomial_MLE _

/-- Construct the assignment polynomial from its public and witness tables. -/
def assignment (pp : PublicParams) (x : R1CS.Statement R pp.toSizeR1CS)
    (w : R1CS.Witness R pp.toSizeR1CS) : CMvPolynomial pp.ℓ_n R :=
  CMvPolynomial.MLE fun b => R1CS.𝕫 x w (finFunctionFinEquiv b)

/-- The assignment construction has exactly the concatenated assignment's interpretation. -/
theorem assignment_toPolynomial (pp : PublicParams) (x : R1CS.Statement R pp.toSizeR1CS)
    (w : R1CS.Witness R pp.toSizeR1CS) :
    CPoly.fromCMvPolynomial (assignment pp x w) = MLE' (R1CS.𝕫 x w) :=
  CMvPolynomial.fromCMvPolynomial_MLE _

/-- Construct a matrix slice by evaluating the row equality weights in its column tables. -/
def matrixSlice (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) R) (r_x : Fin m → R) :
    CMvPolynomial n R :=
  CMvPolynomial.MLE fun b => ∑ a : Fin m → Fin 2,
    (∏ i : Fin m, ((a i : R) * r_x i + (1 - (a i : R)) * (1 - r_x i))) *
      M (finFunctionFinEquiv a) (finFunctionFinEquiv b)

/-- The constructed slice fixes the row coordinates of the matrix multilinear extension. -/
theorem matrixSlice_toPolynomial (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) R)
    (r_x : Fin m → R) :
    CPoly.fromCMvPolynomial (matrixSlice M r_x) =
      MvPolynomial.eval (MvPolynomial.C ∘ r_x) M.toMLE := by
  rw [Matrix.toMLE_rowSlice]
  have h (b : Fin (2 ^ n)) :
      eval r_x (MLE' (fun a => M a b)) =
        ∑ a : Fin m → Fin 2,
          (∏ i : Fin m, ((a i : R) * r_x i + (1 - (a i : R)) * (1 - r_x i))) *
            M (finFunctionFinEquiv a) b := by
    simp only [MLE', MLE_eval, eqTilde_eq_prod, Function.comp_apply]
  simp_rw [h]
  exact CMvPolynomial.fromCMvPolynomial_MLE _

/-- Construct the first virtual polynomial `eq(τ, ·) · (L_A L_B - L_C)` from the computable
equality polynomial `CPoly.CMvPolynomial.eqPolynomial τ` and the row products. -/
def firstVirtual (matrix : R1CS.MatrixIdx → Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) R)
    (z : Fin (2 ^ n) → R) (τ : Fin m → R) : CMvPolynomial m R :=
  CMvPolynomial.eqPolynomial τ *
    (rowProduct (matrix .A) z * rowProduct (matrix .B) z - rowProduct (matrix .C) z)

/-- The first computational virtual polynomial agrees with the semantic polynomial: the weight
moves to `MvPolynomial.eqPolynomial τ` by `CMvPolynomial.fromCMvPolynomial_eqPolynomial`. -/
theorem firstVirtual_toPolynomial
    (matrix : R1CS.MatrixIdx → Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) R)
    (z : Fin (2 ^ n) → R) (τ : Fin m → R) :
    CPoly.fromCMvPolynomial (firstVirtual matrix z τ) = Algebra.firstVirtual matrix z τ := by
  simp only [firstVirtual, CPoly.map_mul, CMvPolynomial.fromCMvPolynomial_eqPolynomial,
    sub_eq_add_neg, CPoly.map_add, CPoly.map_neg, rowProduct_toPolynomial, Algebra.firstVirtual,
    Algebra.residual]

/-- The first computational virtual polynomial has individual degree at most three: the weight
has degree at most `1` (`CMvPolynomial.degreeOf_eqPolynomial_le`) and the residual at most `2`. -/
theorem firstVirtual_degreeOf_le
    (matrix : R1CS.MatrixIdx → Matrix (Fin (2 ^ m)) (Fin (2 ^ n)) R)
    (z : Fin (2 ^ n) → R) (τ : Fin m → R) (i : Fin m) :
    (firstVirtual matrix z τ).degreeOf i ≤ 3 := by
  have hres : (rowProduct (matrix .A) z * rowProduct (matrix .B) z -
      rowProduct (matrix .C) z).degreeOf i ≤ 2 := by
    rw [congrFun (CPoly.degreeOf_equiv (S := R)
      (p := rowProduct (matrix .A) z * rowProduct (matrix .B) z - rowProduct (matrix .C) z)) i]
    simp only [sub_eq_add_neg, CPoly.map_add, CPoly.map_mul, CPoly.map_neg,
      rowProduct_toPolynomial]
    rw [← sub_eq_add_neg]
    exact Algebra.residual_degree_le_two matrix z i
  have heq := CMvPolynomial.degreeOf_eqPolynomial_le τ i
  exact (CPoly.degreeOf_mul_le i _ _).trans (by omega)

/-- Construct the second virtual polynomial from the three matrix slices and assignment. -/
def secondVirtual (pp : PublicParams) (x : R1CS.Statement R pp.toSizeR1CS)
    (matrix : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i)
    (w : R1CS.Witness R pp.toSizeR1CS) (r_x : Fin pp.ℓ_m → R)
    (ρ : R1CS.MatrixIdx → R) : CMvPolynomial pp.ℓ_n R :=
  (CMvPolynomial.C (ρ .A) * matrixSlice (matrix .A) r_x +
    CMvPolynomial.C (ρ .B) * matrixSlice (matrix .B) r_x +
    CMvPolynomial.C (ρ .C) * matrixSlice (matrix .C) r_x) * assignment pp x w

/-- The second computational virtual polynomial agrees with the semantic polynomial. -/
theorem secondVirtual_toPolynomial (pp : PublicParams) (x : R1CS.Statement R pp.toSizeR1CS)
    (matrix : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i)
    (w : R1CS.Witness R pp.toSizeR1CS) (r_x : Fin pp.ℓ_m → R)
    (ρ : R1CS.MatrixIdx → R) :
    CPoly.fromCMvPolynomial (secondVirtual pp x matrix w r_x ρ) =
      Algebra.secondVirtual matrix (R1CS.𝕫 x w) r_x ρ := by
  simp only [secondVirtual, CPoly.map_mul, CPoly.map_add, fromCMvPolynomial_C,
    assignment_toPolynomial, Algebra.secondVirtual]
  rw [matrixSlice_toPolynomial (matrix .A), matrixSlice_toPolynomial (matrix .B),
    matrixSlice_toPolynomial (matrix .C)]

/-- The second computational virtual polynomial has individual degree at most two. -/
theorem secondVirtual_degreeOf_le (pp : PublicParams) (x : R1CS.Statement R pp.toSizeR1CS)
    (matrix : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i)
    (w : R1CS.Witness R pp.toSizeR1CS) (r_x : Fin pp.ℓ_m → R)
    (ρ : R1CS.MatrixIdx → R) (i : Fin pp.ℓ_n) :
    (secondVirtual pp x matrix w r_x ρ).degreeOf i ≤ 2 := by
  rw [congrFun (CPoly.degreeOf_equiv
    (S := R) (p := secondVirtual pp x matrix w r_x ρ)) i, secondVirtual_toPolynomial]
  exact Algebra.secondVirtual_degree_le_two matrix (R1CS.𝕫 x w) r_x ρ i

end Spartan.Computable
