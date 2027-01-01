/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.MultiplicationNorm
import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.MicciancioYoung
import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Basis

/-!
# The multiplication norm over $\mathbb{Z}_{17}$

The negacyclic matrix of $a = 1 + 2X - X^3$ in $\mathbb{Z}_{17}[X]/(X^4+1)$ is evaluated, with the
sign of the wrap past $X^4 = -1$ visible above the diagonal. Applied to the centered coefficients
of $b = 8 + 8X$ it gives an integer vector that reduces modulo $17$ to the coefficients of $a b$.
In $\mathbb{Z}_{17}[X]/(X^2+1)$, the stacked matrix of the vector $(1 + X, 3 - X)$ is evaluated.
The multiplication norm of $u = 1 + X$ is $\sqrt 2$ while $\|u\|_1 = 2$, so the bound by the
multiplication norm, $\|u b\|_2^2 \le 2 \|b\|_2^2$, is strictly better than the bound by the
$\ell_1$ norm, $\|u b\|_2^2 \le 4 \|b\|_2^2$. At $b = u$ it holds with equality. Multiplication by
$u$ on three blocks also has norm $\sqrt 2$.
The multiplication norm of the vector $v = (u, w)$ with $w = 3 - X$ is $\sqrt{12}$. At $v$, the
bound by it, $\|u v\|_2^2 \le \|u\|_2^2 \, \|v\|_{mul,2}^2$, holds with equality:
$24 = 2 \cdot 12$.

Parts of this file were produced with Claude (Anthropic).
-/

namespace MultiplicationNormTest

open ArkLib.Lattices (scalarVecMul)
open ArkLib.Lattices.CyclotomicModulus

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The element of $\mathbb{Z}_{17}[X]/(X^{2^\alpha}+1)$ with coefficient vector `c`. -/
private def elt {α : ℕ} (c : Fin (2 ^ α) → ZMod 17) : Rq (powTwoCyclotomic (R := ZMod 17) α) :=
  (Rq.powTwoCoeffEquiv α).symm c

/-- The coefficients of an element of $\mathbb{Z}_{17}[X]/(X^{2^\alpha}+1)$, as natural numbers
below $17$. -/
private def coeffs {α : ℕ} (x : Rq (powTwoCyclotomic (R := ZMod 17) α)) : List ℕ :=
  List.ofFn fun j : Fin (2 ^ α) => (x.val.coeff j).val

/-- The rows of an integer matrix. -/
private def rows {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn fun j => M i j

/-! ### The negacyclic matrix of $1 + 2X - X^3$ in $\mathbb{Z}_{17}[X]/(X^4+1)$ -/

/-- $a = 1 + 2X - X^3$, with the coefficient $16$ centered to $-1$. -/
private def a : Rq (powTwoCyclotomic (R := ZMod 17) 2) := elt ![1, 2, 0, 16]

/-- $b = 8 + 8X$. -/
private def b : Rq (powTwoCyclotomic (R := ZMod 17) 2) := elt ![8, 8, 0, 0]

-- Column `j` holds the coefficients of `a * X ^ j` over `ℤ`. Above the diagonal the entries are
-- negated: for example entry `(0, 3)` is `-2`, minus the coefficient `2` of `X` in `a`.
/-- info: [[1, 1, 0, -2], [2, 1, 1, 0], [0, 2, 1, 1], [-1, 0, 2, 1]] -/
#guard_msgs in
#eval rows (Rq.negacyclicMatrix a)

/-- info: [8, 8, 0, 0] -/
#guard_msgs in
#eval List.ofFn (Rq.centeredCoeffs b)

-- The matrix applied to the centered coefficients of `b`, before reduction modulo `17`.
/-- info: [16, 24, 16, -8] -/
#guard_msgs in
#eval List.ofFn ((Rq.negacyclicMatrix a).mulVec (Rq.centeredCoeffs b))

-- Reduced modulo `17`, that vector is the coefficient vector of `a * b`.
/-- info: [16, 7, 16, 9] -/
#guard_msgs in
#eval List.ofFn fun k =>
  (((Rq.negacyclicMatrix a).mulVec (Rq.centeredCoeffs b) k : ℤ) : ZMod 17).val

/-- info: [16, 7, 16, 9] -/
#guard_msgs in
#eval coeffs (a * b)

example (k : Fin 4) :
    (((Rq.negacyclicMatrix a).mulVec (Rq.centeredCoeffs b) k : ℤ) : ZMod 17)
      = (a * b).val.coeff k :=
  Rq.intCast_negacyclicMatrix_mulVec a b k

/-! ### The stacked matrix of $(1 + X, 3 - X)$ in $\mathbb{Z}_{17}[X]/(X^2+1)$ -/

/-- $u = 1 + X$. -/
private def u : Rq (powTwoCyclotomic (R := ZMod 17) 1) := elt ![1, 1]

/-- $w = 3 - X$, with the coefficient $16$ centered to $-1$. -/
private def w : Rq (powTwoCyclotomic (R := ZMod 17) 1) := elt ![3, 16]

-- Rows `(0, 0)` and `(0, 1)` are the matrix of `u`, rows `(1, 0)` and `(1, 1)` that of `w`.
/-- info: [[1, -1], [1, 1], [3, 1], [-1, 3]] -/
#guard_msgs in
#eval (List.finRange 2).flatMap fun i => (List.finRange 2).map fun k =>
  List.ofFn fun j => vecNegacyclicMatrix ![u, w] (i, k) j

example : (vecL2NormSq _ (scalarVecMul u ![u, w]) : ℝ)
    ≤ Rq.mulOpNorm u ^ 2 * vecL2NormSq _ ![u, w] :=
  vecL2NormSq_scalarVecMul_le_mulOpNorm u ![u, w]

example : (vecL2NormSq _ (scalarVecMul u ![u, w]) : ℝ)
    ≤ Rq.l2NormSq _ u * vecMulOpNorm ![u, w] ^ 2 :=
  vecL2NormSq_scalarVecMul_le_vecMulOpNorm u ![u, w]

example : vecMulOpNorm ![u] = Rq.mulOpNorm u := vecMulOpNorm_eq_mulOpNorm ![u]

/-! ### The multiplication norm of $1 + X$ is $\sqrt 2$, below its $\ell_1$ norm $2$ -/

/-- In $\mathbb{Z}_{17}[X]/(X^2+1)$ the negacyclic matrix of $x$ is formed from the centered
coefficients $x_0$ and $x_1$: its rows are $(x_0, -x_1)$ and $(x_1, x_0)$. -/
private theorem negacyclicMatrix_eq (x : Rq (powTwoCyclotomic (R := ZMod 17) 1)) :
    Rq.negacyclicMatrix x = !![(x.val.coeff 0).valMinAbs, -(x.val.coeff 1).valMinAbs;
      (x.val.coeff 1).valMinAbs, (x.val.coeff 0).valMinAbs] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The negacyclic matrix of $u = 1 + X$. -/
private theorem negacyclicMatrix_u : Rq.negacyclicMatrix u = !![1, -1; 1, 1] := by
  have h0 : u.val.coeff 0 = 1 := congrFun ((Rq.powTwoCoeffEquiv 1).apply_symm_apply ![1, 1]) 0
  have h1 : u.val.coeff 1 = 1 := congrFun ((Rq.powTwoCoeffEquiv 1).apply_symm_apply ![1, 1]) 1
  have hv : (1 : ZMod 17).valMinAbs = 1 := by decide
  rw [negacyclicMatrix_eq, h0, h1, hv]

open scoped Matrix.Norms.L2Operator in
/-- The multiplication norm of $u = 1 + X$ is $\sqrt 2$: the matrix $M$ of $u$ has
$M^{\mathsf T} M = 2 \cdot 1$. -/
private theorem mulOpNorm_u_sq : Rq.mulOpNorm u ^ 2 = 2 := by
  have hM : (Rq.negacyclicMatrix u).map (Int.cast : ℤ → ℝ) = !![1, -1; 1, 1] := by
    rw [negacyclicMatrix_u]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hMM : (!![1, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).conjTranspose * !![1, -1; 1, 1]
      = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [Rq.mulOpNorm, hM, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hMM, norm_smul, norm_one,
    mul_one, Real.norm_two]

open scoped Matrix.Norms.L2Operator in
-- Multiplication by `u` on three blocks, the block-diagonal matrix with three copies of the matrix
-- of `u`, also has norm `√2`.
example :
    ‖Matrix.blockDiagonal fun _ : Fin 3 => (Rq.negacyclicMatrix u).map (Int.cast : ℤ → ℝ)‖ ^ 2
      = 2 := by
  rw [Rq.l2_opNorm_blockDiagonal_negacyclicMatrix, mulOpNorm_u_sq]

/-- info: [2, 2] -/
#guard_msgs in
#eval [Rq.l1Norm _ u, Rq.l2NormSq _ u]

-- The bound by the multiplication norm: `‖u * x‖₂² ≤ 2 * ‖x‖₂²`.
example (x : Rq (powTwoCyclotomic (R := ZMod 17) 1)) :
    (Rq.l2NormSq _ (u * x) : ℝ) ≤ 2 * Rq.l2NormSq _ x := by
  simpa only [mulOpNorm_u_sq] using Rq.l2NormSq_mul_le_mulOpNorm u x

-- The bound by the `ℓ₁` norm, `Rq.l2NormSq_mul_le`, gives only `‖u * x‖₂² ≤ 4 * ‖x‖₂²`.
example (x : Rq (powTwoCyclotomic (R := ZMod 17) 1)) :
    Rq.l2NormSq _ (u * x) ≤ Rq.l1Norm _ u ^ 2 * Rq.l2NormSq _ x :=
  Rq.l2NormSq_mul_le 1 u x

-- At `x = u`: `u * u = 2X`, so `‖u * u‖₂² = 4 = 2 * ‖u‖₂²`, and the first bound holds with
-- equality.
/-- info: [0, 2] -/
#guard_msgs in
#eval coeffs (u * u)

/-- info: [4, 2] -/
#guard_msgs in
#eval [Rq.l2NormSq _ (u * u), Rq.l2NormSq _ u]

/-! ### The multiplication norm of $(1 + X, 3 - X)$ is $\sqrt{12}$ -/

/-- The negacyclic matrix of $w = 3 - X$. -/
private theorem negacyclicMatrix_w : Rq.negacyclicMatrix w = !![3, 1; -1, 3] := by
  have h0 : w.val.coeff 0 = 3 := congrFun ((Rq.powTwoCoeffEquiv 1).apply_symm_apply ![3, 16]) 0
  have h1 : w.val.coeff 1 = 16 := congrFun ((Rq.powTwoCoeffEquiv 1).apply_symm_apply ![3, 16]) 1
  have h3 : (3 : ZMod 17).valMinAbs = 3 := by decide
  have h16 : (16 : ZMod 17).valMinAbs = -1 := by decide
  rw [negacyclicMatrix_eq, h0, h1, h3, h16, neg_neg]

open scoped Matrix.Norms.L2Operator in
/-- The multiplication norm of the vector $(u, w)$ is $\sqrt{12}$: the stacked matrix $M$ of
$(u, w)$ has $M^{\mathsf T} M = 12 \cdot 1$, the sum of $2 \cdot 1$ for $u$ and $10 \cdot 1$ for
$w$. -/
private theorem vecMulOpNorm_uw_sq : vecMulOpNorm ![u, w] ^ 2 = 12 := by
  have hMM : ((vecNegacyclicMatrix ![u, w]).map (Int.cast : ℤ → ℝ)).conjTranspose
      * (vecNegacyclicMatrix ![u, w]).map (Int.cast : ℤ → ℝ)
      = (12 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, vecNegacyclicMatrix,
        negacyclicMatrix_u, negacyclicMatrix_w] <;> norm_num
  rw [vecMulOpNorm, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hMM, norm_smul, norm_one,
    mul_one, Real.norm_ofNat]

-- The bound by the multiplication norm of the vector at `a = u`, `v = (u, w)`:
-- `‖u v‖₂² ≤ ‖u‖₂² * 12`.
example : (vecL2NormSq _ (scalarVecMul u ![u, w]) : ℝ) ≤ Rq.l2NormSq _ u * 12 := by
  simpa only [vecMulOpNorm_uw_sq] using vecL2NormSq_scalarVecMul_le_vecMulOpNorm u ![u, w]

-- The bound by the `ℓ₁` norm of `u`, `vecL2NormSq_scalarVecMul_le`, at the same pair.
example : vecL2NormSq _ (scalarVecMul u ![u, w]) ≤ Rq.l1Norm _ u ^ 2 * vecL2NormSq _ ![u, w] :=
  vecL2NormSq_scalarVecMul_le 1 u ![u, w]

-- `u * u = 2X` and `u * w = 4 + 2X`.
/-- info: [0, 2, 4, 2] -/
#guard_msgs in
#eval coeffs (u * u) ++ coeffs (u * w)

-- By evaluation, `‖u v‖₂² = ‖u * u‖₂² + ‖u * w‖₂² = 4 + 20 = 24`, `‖u‖₂² = 2` and
-- `‖v‖₂² = 2 + 10 = 12`. So the bound by the multiplication norm of `v` holds with equality,
-- `24 = 2 * 12`, and the bound by the `ℓ₁` norm reads `24 ≤ 2 ^ 2 * 12 = 48`.
/-- info: [24, 2, 12] -/
#guard_msgs in
#eval [vecL2NormSq _ (scalarVecMul u ![u, w]), Rq.l2NormSq _ u, vecL2NormSq _ ![u, w]]

/-! ### Axioms -/

/--
info: 'ArkLib.Lattices.CyclotomicModulus.Rq.intCast_negacyclicMatrix_mulVec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rq.intCast_negacyclicMatrix_mulVec

/--
info: 'ArkLib.Lattices.CyclotomicModulus.vecMulOpNorm_eq_mulOpNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vecMulOpNorm_eq_mulOpNorm

/--
info: 'ArkLib.Lattices.CyclotomicModulus.Rq.l2_opNorm_blockDiagonal_negacyclicMatrix'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rq.l2_opNorm_blockDiagonal_negacyclicMatrix

/--
info: 'ArkLib.Lattices.CyclotomicModulus.Rq.l2NormSq_mul_le_mulOpNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rq.l2NormSq_mul_le_mulOpNorm

/--
info: 'ArkLib.Lattices.CyclotomicModulus.vecL2NormSq_scalarVecMul_le_mulOpNorm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vecL2NormSq_scalarVecMul_le_mulOpNorm

/--
info: 'ArkLib.Lattices.CyclotomicModulus.vecL2NormSq_scalarVecMul_le_vecMulOpNorm'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vecL2NormSq_scalarVecMul_le_vecMulOpNorm

/--
info: 'ArkLib.Lattices.CyclotomicModulus.vecL2NormSq_scalarVecMul_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vecL2NormSq_scalarVecMul_le

end MultiplicationNormTest
