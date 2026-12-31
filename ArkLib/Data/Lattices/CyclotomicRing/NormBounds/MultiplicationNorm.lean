/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Basis

/-!
# The Multiplication Norm on the Power-of-Two Cyclotomic Ring

Over $R_q = \mathbb{Z}_q[X]/(X^{2^\alpha}+1)$, multiplication by a ring element $a$ acts on
coefficient vectors as negacyclic convolution. `Rq.negacyclicMatrix a` is the integer matrix of
this convolution, built from the centered coefficients of $a$. Its column $j$ holds the
coefficients of $a X^j$ before reduction modulo $q$, so applied to the centered coefficient vector
of $b$ it gives integer representatives of the coefficients of $a b$
(`Rq.intCast_negacyclicMatrix_mulVec`).

The multiplication norm `Rq.mulOpNorm a` is the Euclidean operator norm of this matrix, read in
`ℝ`. For a vector $v \in R_q^n$, `vecNegacyclicMatrix v` stacks the matrices of its entries
vertically, and `vecMulOpNorm v` is the Euclidean operator norm of the stack. Both norms use
Mathlib's $\ell_2$ operator norm on matrices, the scoped instance
`Matrix.instL2OpNormedAddCommGroup`. Below, $\|a\|_{mul,2}$ is `Rq.mulOpNorm a` and
$\|v\|_{mul,2}$ is `vecMulOpNorm v`.

These are norms of real matrices. They act on all real coefficient vectors, with the multiplier
replaced by its centered lift, and involve no reduction modulo $q$. Reduction modulo $q$ can
shorten a product, so the largest ratio of centered norms after reduction can be smaller than
$\|a\|_{mul,2}$. For $q = 3$ and $a = 1 + X$ in degree $4$, the matrix multiplies the squared
norm of $(1, 1, 0, 0)$ by $3$, while after reduction the ratio of squared centered norms is at most
$2$. The bounds below need only the inequality in one direction.

Centered reduction modulo $q$ does not increase the absolute value of a coefficient
(`valMinAbs_natAbs_le`). With the operator norm inequality this gives two bounds on the centered
squared $\ell_2$ norm of an entrywise product $a v$:
$\|a v\|_2^2 \le \|a\|_{mul,2}^2 \, \|v\|_2^2$ and $\|a v\|_2^2 \le \|a\|_2^2 \, \|v\|_{mul,2}^2$.
They complement `Rq.l2NormSq_mul_le`, the bound by $\|a\|_1^2$.

`Rq.negacyclicMatrix` and `vecNegacyclicMatrix` are computable. `Rq.mulOpNorm` and `vecMulOpNorm`
are `noncomputable`: they are real operator norms, suprema over `ℝ`.

The multiplication norm is the norm $\|\cdot\|_{mul,2}$ of [DBKVBGLZT26], Section 3.1, and the two
bounds are the second and third Euclidean bounds of Lemma 3.1 (19) there. See
[the paper page](../../../../../docs/kb/papers/DBKVBGLZT26.md) for the correspondence.

## Main definitions

* `Rq.centeredCoeffs a`: the centered coefficients of `a`, as a vector in `Fin (2 ^ α) → ℤ`.
* `Rq.negacyclicMatrix a`: the negacyclic convolution matrix of the centered coefficients of `a`.
* `vecNegacyclicMatrix v`: the matrices of the entries of `v`, stacked vertically.
* `Rq.mulOpNorm a` and `vecMulOpNorm v`: the Euclidean operator norms of these matrices.

## Main statements

* `Rq.intCast_negacyclicMatrix_mulVec`: the matrix of `a` applied to the centered coefficients of
  `b` reduces modulo `q` to the coefficients of `a * b`.
* `Rq.l2NormSq_mul_le_mulOpNorm` and `vecL2NormSq_scalarVecMul_le_mulOpNorm`:
  $\|a b\|_2^2 \le \|a\|_{mul,2}^2 \, \|b\|_2^2$, for a ring element and entrywise for a vector.
* `vecL2NormSq_scalarVecMul_le_vecMulOpNorm`: $\|a v\|_2^2 \le \|a\|_2^2 \, \|v\|_{mul,2}^2$.
* `vecMulOpNorm_eq_mulOpNorm`: for a vector with one entry the two norms agree.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace ArkLib.Lattices.CyclotomicModulus

variable {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)] {α : ℕ}

/-- The power-of-two cyclotomic modulus `X^{2^α}+1` over `ZMod q`. -/
local notation "Φ" => (powTwoCyclotomic (R := ZMod q) α)

/-! ### The negacyclic matrix -/

/-- The centered coefficient vector of `a`: its `2 ^ α` coefficients as the integers
`ZMod.valMinAbs`, which lie in $(-q/2, q/2]$. -/
def Rq.centeredCoeffs (a : Rq Φ) : Fin (2 ^ α) → ℤ := fun j => (a.val.coeff j).valMinAbs

/-- The negacyclic convolution matrix of `a`, with integer entries: entry $(i, j)$ is the centered
coefficient $a_{i-j}$ when $j \le i$, and $-a_{i+2^\alpha-j}$ when $i < j$. Column $j$ holds the
coefficients of $a X^j$ computed over `ℤ` from the centered coefficients of `a`. -/
def Rq.negacyclicMatrix (a : Rq Φ) : Matrix (Fin (2 ^ α)) (Fin (2 ^ α)) ℤ :=
  Matrix.of fun i j =>
    if (j : ℕ) ≤ i then (a.val.coeff (i - j)).valMinAbs
    else -(a.val.coeff (i + 2 ^ α - j)).valMinAbs

/-- The negacyclic matrices of the entries of `v`, stacked vertically: row $(i, k)$ is row $k$ of
`Rq.negacyclicMatrix (v i)`. -/
def vecNegacyclicMatrix {n : ℕ} (v : PolyVec (Rq Φ) n) :
    Matrix (Fin n × Fin (2 ^ α)) (Fin (2 ^ α)) ℤ :=
  Matrix.of fun p j => Rq.negacyclicMatrix (v p.fst) p.snd j

/-- **Negacyclic convolution.** The negacyclic matrix of `a` applied to the centered coefficient
vector of `b` is an integer vector whose entries reduce modulo `q` to the coefficients of
`a * b`. -/
theorem Rq.intCast_negacyclicMatrix_mulVec (a b : Rq Φ) (k : Fin (2 ^ α)) :
    (((Rq.negacyclicMatrix a).mulVec (Rq.centeredCoeffs b) k : ℤ) : ZMod q)
      = (a * b).val.coeff k := by
  have hb : b = ∑ j ∈ Finset.range (2 ^ α), Rq.constRq Φ (b.val.coeff j) * Xpow Φ j := by
    conv_lhs => rw [← galoisAut_one_eq α b, galoisAut_eq_sum, powTwoCyclotomic_natDegree]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.mul_one, mk_monomial_eq]
    rfl
  have h1 : 1 ≤ (Φ).φ.natDegree := by
    rw [powTwoCyclotomic_natDegree]
    exact Nat.one_le_two_pow
  calc (((Rq.negacyclicMatrix a).mulVec (Rq.centeredCoeffs b) k : ℤ) : ZMod q)
      = ∑ j : Fin (2 ^ α), b.val.coeff j * (a * Xpow Φ j).val.coeff k := by
        simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Rq.centeredCoeffs,
          ZMod.coe_valMinAbs]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Xpow_mul_coeff α j j.isLt a k.isLt, Rq.negacyclicMatrix, Matrix.of_apply]
        split_ifs <;> push_cast [ZMod.coe_valMinAbs] <;> ring
    _ = ∑ j ∈ Finset.range (2 ^ α), b.val.coeff j * (a * Xpow Φ j).val.coeff k :=
        Fin.sum_univ_eq_sum_range (fun j => b.val.coeff j * (a * Xpow Φ j).val.coeff k) _
    _ = (a * b).val.coeff k := by
        conv_rhs => rw [hb, Finset.mul_sum, ← Rq.coeffHom_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Rq.coeffHom_apply, mul_left_comm, Rq.constRq_mul_coeff Φ h1]

/-! ### The multiplication norms -/

/-- The **multiplication norm** of `a`: the Euclidean operator (spectral) norm of the real matrix
`Rq.negacyclicMatrix a`. It measures negacyclic multiplication by the centered lift of `a` on real
coefficient vectors, before any reduction modulo `q`. -/
noncomputable def Rq.mulOpNorm (a : Rq Φ) : ℝ :=
  ‖(Rq.negacyclicMatrix a).map (Int.cast : ℤ → ℝ)‖

/-- The **multiplication norm** of a vector `v`: the Euclidean operator (spectral) norm of the
real matrix `vecNegacyclicMatrix v`. It measures the map that sends a real coefficient vector `x` to
the stacked negacyclic products of `x` with the centered lifts of the entries of `v`, before any
reduction modulo `q`. -/
noncomputable def vecMulOpNorm {n : ℕ} (v : PolyVec (Rq Φ) n) : ℝ :=
  ‖(vecNegacyclicMatrix v).map (Int.cast : ℤ → ℝ)‖

/-- The operator norm inequality for a real matrix, squared and written with sums of squares. -/
private theorem sum_sq_mulVec_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) :
    ∑ i, A.mulVec x i ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, x j ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A x) 2
  rwa [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h

/-- A bound on the operator norm of a real matrix from a bound on sums of squares. -/
private theorem l2_opNorm_le_of_sum_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : κ → ℝ, ∑ i, A.mulVec x i ^ 2 ≤ C ^ 2 * ∑ j, x j ^ 2) : ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa [Matrix.toEuclideanLin] using h x.ofLp

/-- For a vector with one entry, the multiplication norm of the vector is that of its entry. -/
theorem vecMulOpNorm_eq_mulOpNorm (v : PolyVec (Rq Φ) 1) :
    vecMulOpNorm v = Rq.mulOpNorm (v 0) := by
  have hsum : ∀ x : Fin (2 ^ α) → ℝ,
      ∑ p, ((vecNegacyclicMatrix v).map (Int.cast : ℤ → ℝ)).mulVec x p ^ 2
        = ∑ k, ((Rq.negacyclicMatrix (v 0)).map (Int.cast : ℤ → ℝ)).mulVec x k ^ 2 := by
    intro x
    rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    rfl
  refine le_antisymm (l2_opNorm_le_of_sum_sq_le _ (norm_nonneg _) fun x => ?_)
    (l2_opNorm_le_of_sum_sq_le _ (norm_nonneg _) fun x => ?_)
  · rw [hsum]
    exact sum_sq_mulVec_le _ x
  · rw [← hsum]
    exact sum_sq_mulVec_le _ x

/-! ### The Euclidean product bounds -/

/-- The centered squared `ℓ₂` norm as the real sum of squares of the centered coefficients. -/
private theorem l2NormSq_eq_sum_sq (a : Rq Φ) :
    (Rq.l2NormSq Φ a : ℝ) = ∑ j, (Rq.centeredCoeffs a j : ℝ) ^ 2 := by
  rw [Rq.l2NormSq, powTwoCyclotomic_natDegree,
    ← Fin.sum_univ_eq_sum_range (fun k => (a.val.coeff k).valMinAbs.natAbs ^ 2)]
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Rq.centeredCoeffs]

omit [BEq (ZMod q)] [LawfulBEq (ZMod q)] in
/-- The squared centered representative of `x` is at most the square of any integer
representative of `x`. -/
private theorem valMinAbs_sq_le_of_intCast_eq {x : ZMod q} {m : ℤ} (h : (m : ZMod q) = x) :
    (x.valMinAbs : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
  have h' : (x.valMinAbs.natAbs : ℝ) ≤ m.natAbs := by exact_mod_cast valMinAbs_natAbs_le m h
  rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs] at h'
  exact sq_le_sq.mpr h'

/-- The squared `ℓ₂` norm of `a * b` is at most that of the integer vector obtained by applying the
negacyclic matrix of `a` to the centered coefficients of `b`. -/
private theorem l2NormSq_mul_le_sum_sq (a b : Rq Φ) :
    (Rq.l2NormSq Φ (a * b) : ℝ)
      ≤ ∑ k, ((Rq.negacyclicMatrix a).map (Int.cast : ℤ → ℝ)).mulVec
          (fun j => (Rq.centeredCoeffs b j : ℝ)) k ^ 2 := by
  rw [l2NormSq_eq_sum_sq]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : ((Rq.negacyclicMatrix a).map (Int.cast : ℤ → ℝ)).mulVec
      (fun j => (Rq.centeredCoeffs b j : ℝ)) k
        = (((Rq.negacyclicMatrix a).mulVec (Rq.centeredCoeffs b) k : ℤ) : ℝ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hk]
  exact valMinAbs_sq_le_of_intCast_eq (Rq.intCast_negacyclicMatrix_mulVec a b k)

/-- **Euclidean product bound by the multiplication norm.** For `a b : Rq Φ`,
$\|a b\|_2^2 \le \|a\|_{mul,2}^2 \, \|b\|_2^2$, where $\|a\|_{mul,2}$ is `Rq.mulOpNorm a` and
the centered squared `ℓ₂` norms are read in `ℝ`. -/
theorem Rq.l2NormSq_mul_le_mulOpNorm (a b : Rq Φ) :
    (Rq.l2NormSq Φ (a * b) : ℝ) ≤ Rq.mulOpNorm a ^ 2 * Rq.l2NormSq Φ b := by
  rw [l2NormSq_eq_sum_sq b]
  exact (l2NormSq_mul_le_sum_sq a b).trans (sum_sq_mulVec_le _ _)

/-- **Euclidean product bound by the multiplication norm, for a vector.** For `a : Rq Φ` and a
vector `v`, $\|a v\|_2^2 \le \|a\|_{mul,2}^2 \, \|v\|_2^2$, where $\|a\|_{mul,2}$ is
`Rq.mulOpNorm a`, $a v$ is the entrywise product `scalarVecMul a v`, and the centered squared `ℓ₂`
norms are read in `ℝ`. -/
theorem vecL2NormSq_scalarVecMul_le_mulOpNorm {n : ℕ} (a : Rq Φ) (v : PolyVec (Rq Φ) n) :
    (vecL2NormSq Φ (scalarVecMul a v) : ℝ) ≤ Rq.mulOpNorm a ^ 2 * vecL2NormSq Φ v := by
  simp only [vecL2NormSq, Nat.cast_sum]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Rq.l2NormSq_mul_le_mulOpNorm a (v i)

/-- **Euclidean product bound by the multiplication norm of the vector.** For `a : Rq Φ` and a
vector `v`, $\|a v\|_2^2 \le \|a\|_2^2 \, \|v\|_{mul,2}^2$, where $\|v\|_{mul,2}$ is
`vecMulOpNorm v`, $a v$ is the entrywise product `scalarVecMul a v`, and the centered squared `ℓ₂`
norms are read in `ℝ`. -/
theorem vecL2NormSq_scalarVecMul_le_vecMulOpNorm {n : ℕ} (a : Rq Φ) (v : PolyVec (Rq Φ) n) :
    (vecL2NormSq Φ (scalarVecMul a v) : ℝ) ≤ Rq.l2NormSq Φ a * vecMulOpNorm v ^ 2 := by
  rw [mul_comm, l2NormSq_eq_sum_sq a]
  simp only [vecL2NormSq, Nat.cast_sum]
  calc ∑ i, (Rq.l2NormSq Φ (scalarVecMul a v i) : ℝ)
      ≤ ∑ i, ∑ k, ((Rq.negacyclicMatrix (v i)).map (Int.cast : ℤ → ℝ)).mulVec
          (fun j => (Rq.centeredCoeffs a j : ℝ)) k ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [scalarVecMul_apply, mul_comm]
          exact l2NormSq_mul_le_sum_sq (v i) a
    _ = ∑ p, ((vecNegacyclicMatrix v).map (Int.cast : ℤ → ℝ)).mulVec
          (fun j => (Rq.centeredCoeffs a j : ℝ)) p ^ 2 := by
        rw [Fintype.sum_prod_type]
        rfl
    _ ≤ vecMulOpNorm v ^ 2 * ∑ j, (Rq.centeredCoeffs a j : ℝ) ^ 2 := sum_sq_mulVec_le _ _

end ArkLib.Lattices.CyclotomicModulus
