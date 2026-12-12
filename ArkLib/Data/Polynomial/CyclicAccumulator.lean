/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Polynomial.EvaluationDomain
public import ArkLib.Data.Finset.CyclicProduct
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Cyclic accumulators over the roots of unity

A grand-product argument shows that two polynomials `N` and `Q` have the same product over the
`n`-th roots of unity `1, ω, …, ω ^ (n - 1)`. The prover sends an accumulator polynomial `Z`, and
the verifier checks the normalization `Z(1) = 1` and the recurrence
`Z(ω x) · Q(x) = Z(x) · N(x)` at every root of unity `x`. This file proves that the checks imply
equal products, and it states them as the vanishing of two residual polynomials.

The recurrence holds in multiplication form, without division. A normalized accumulator therefore
forces equal products even when some factor `Q(ω ^ i)` is zero
(`CyclicAccumulator.accumulator_products_eq`). The checks do not characterize equal products:
over `ZMod 5` with `ω = -1`, the polynomials `N = X + 1` and `Q = X - 1` have equal products over
`{1, -1}`, yet no accumulator satisfies both checks. The converse holds for the honest
construction under two extra conditions. If `0 < n`, every `Q(ω ^ i)` is nonzero and the
products agree, then the honest accumulator satisfies both checks. Its value at `ω ^ i` is the
prefix product of the ratios `N / Q` (`CyclicAccumulator.honestAccumulator_relation`).

The recurrence residual is `Z(ωX) · Q - Z · N`. GWZC19 writes the permutation residual with the
opposite sign. A client that needs the paper's sign negates this residual.

The executable forms in `CyclicAccumulator.Computable` compute the honest accumulator and the
two residuals with CompPoly's coefficient arrays. Their `_toPoly` lemmas equate them with the
mathematical polynomials.

## Main definitions

* `CyclicAccumulator.AccumulatorRelation D ω N Q Z`: the normalization `Z(1) = 1` and the
  recurrence at every node of `D`.
* `CyclicAccumulator.honestAccumulator ω hω N Q`: the interpolant of the ratio prefix products.
* `CyclicAccumulator.boundaryResidual`: the residual `L₀ · (Z - 1)` of the normalization.
* `CyclicAccumulator.recurrenceResidual ω N Q Z`: the residual `Z(ωX) · Q - Z · N` of the
  recurrence.
* `CyclicAccumulator.Computable.honestAccumulator`, `CyclicAccumulator.Computable.boundaryResidual`
  and `CyclicAccumulator.Computable.recurrenceResidual`: their executable forms.

## Main statements

* `CyclicAccumulator.accumulator_products_eq`: a normalized accumulator forces the products of
  `N` and `Q` over the roots of unity to agree.
* `CyclicAccumulator.honestAccumulator_relation`: with nonzero denominators and equal products,
  the honest accumulator is normalized and satisfies the recurrence.
* `CyclicAccumulator.accumulatorRelation_iff_vanishes`: the accumulator relation holds exactly
  when both residuals vanish on the roots of unity.
* `CyclicAccumulator.prod_eval_eq_of_zeroOn` and `CyclicAccumulator.honestAccumulator_zeroOn`:
  the two directions above, stated with products over the finite set `rootsOfUnityPoints ω hω`
  and with `Polynomial.ZeroOn` on that set.
* `CyclicAccumulator.degree_boundaryResidual_le` and
  `CyclicAccumulator.natDegree_recurrenceResidual_le`: the degree budgets `2 (n - 1)` and
  `(n - 1) + max dN dQ` of the two residuals.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Sections 5 and 8.3.
-/

@[expose] public section

namespace CyclicAccumulator

open Polynomial
open scoped BigOperators

variable {F : Type*} [Field F] {n : ℕ}

/-! ### The accumulator relation -/

/-- The accumulator `Z` is normalized, `Z(1) = 1`, and satisfies the recurrence
`Z(ω x) · Q(x) = Z(x) · N(x)` at every node `x` of `D`. -/
def AccumulatorRelation (D : EvaluationDomain F n) (ω : F) (N Q Z : F[X]) : Prop :=
  Z.eval 1 = 1 ∧ ∀ i, Z.eval (ω * D.node i) * Q.eval (D.node i) =
    Z.eval (D.node i) * N.eval (D.node i)

/-- On the roots-of-unity domain, a normalized accumulator forces the products of `N` and `Q`
over the rows to agree. The recurrence is in multiplication form, and the statement holds even
when some factor of `Q` is zero. -/
theorem accumulator_products_eq (ω : F) (hω : IsPrimitiveRoot ω n) (N Q Z : F[X])
    (hZ : AccumulatorRelation (EvaluationDomain.primitiveRoot ω hω) ω N Q Z) :
    (∏ i : Fin n, N.eval (ω ^ (i : ℕ))) = ∏ i : Fin n, Q.eval (ω ^ (i : ℕ)) := by
  suffices h : (∏ i ∈ Finset.range n, N.eval (ω ^ i)) =
      ∏ i ∈ Finset.range n, Q.eval (ω ^ i) by
    simpa only [Finset.prod_range] using h
  apply CyclicProduct.products_eq _ _ (fun i => Z.eval (ω ^ i)) n
  · simpa using hZ.1
  · intro i hi
    simpa [EvaluationDomain.primitiveRoot_node, pow_succ', mul_comm] using hZ.2 ⟨i, hi⟩
  · simpa [hω.pow_eq_one] using hZ.1

/-- The honest accumulator: the polynomial of degree less than `n` whose value at `ω ^ i` is the
prefix product `∏ j < i, N(ω ^ j) / Q(ω ^ j)`. It uses Mathlib's noncomputable interpolation.
`CyclicAccumulator.Computable.honestAccumulator` computes the same polynomial. -/
noncomputable def honestAccumulator (ω : F) (hω : IsPrimitiveRoot ω n) (N Q : F[X]) :
    degreeLT F n :=
  (EvaluationDomain.primitiveRoot ω hω).interpolate
    (fun i => CyclicProduct.ratioPrefix (fun j => N.eval (ω ^ j))
      (fun j => Q.eval (ω ^ j)) i.val)

/-- The honest accumulator takes the ratio prefix product of row `i` at `ω ^ i`. -/
@[simp]
theorem eval_honestAccumulator (ω : F) (hω : IsPrimitiveRoot ω n) (N Q : F[X])
    (i : Fin n) :
    (honestAccumulator ω hω N Q).val.eval (ω ^ i.val) =
      CyclicProduct.ratioPrefix (fun j => N.eval (ω ^ j)) (fun j => Q.eval (ω ^ j)) i.val :=
  EvaluationDomain.eval_interpolate (EvaluationDomain.primitiveRoot ω hω) _ i

/-- If `0 < n`, every `Q(ω ^ i)` is nonzero and the products of `N` and `Q` over the rows agree,
then the honest accumulator is normalized and satisfies the recurrence. -/
theorem honestAccumulator_relation (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n)
    (N Q : F[X]) (hQ : ∀ i : Fin n, Q.eval (ω ^ i.val) ≠ 0)
    (heq : (∏ i : Fin n, N.eval (ω ^ i.val)) = ∏ i : Fin n, Q.eval (ω ^ i.val)) :
    AccumulatorRelation (EvaluationDomain.primitiveRoot ω hω) ω N Q
      (honestAccumulator ω hω N Q).val := by
  have hzero : (honestAccumulator ω hω N Q).val.eval 1 = 1 := by
    simpa using eval_honestAccumulator ω hω N Q ⟨0, hn⟩
  refine ⟨hzero, ?_⟩
  intro i
  have hnext : (honestAccumulator ω hω N Q).val.eval (ω ^ (i.val + 1)) =
      CyclicProduct.ratioPrefix (fun j => N.eval (ω ^ j))
        (fun j => Q.eval (ω ^ j)) (i.val + 1) := by
    by_cases hi : i.val + 1 < n
    · exact eval_honestAccumulator ω hω N Q ⟨i.val + 1, hi⟩
    · have hi : i.val + 1 = n := by omega
      rw [hi, hω.pow_eq_one, hzero]
      symm
      apply CyclicProduct.ratioPrefix_end
      · intro j hj
        exact hQ ⟨j, hj⟩
      · simpa only [Finset.prod_range] using heq
  change (honestAccumulator ω hω N Q).val.eval (ω * ω ^ i.val) * _ = _
  simp only [EvaluationDomain.primitiveRoot_node]
  rw [← pow_succ', hnext, eval_honestAccumulator]
  exact CyclicProduct.ratioPrefix_recurrence _ _ i.val (hQ i)

/-! ### Residual polynomials -/

/-- The residual `L₀ · (Z - 1)` of the normalization, where `L₀` is the Lagrange polynomial of
the first row. It uses Mathlib's noncomputable interpolation and polynomial arithmetic. -/
noncomputable def boundaryResidual (D : EvaluationDomain F n) (hn : 0 < n) (Z : F[X]) : F[X] :=
  (D.lagrange ⟨0, hn⟩).val * (Z - 1)

/-- The residual `Z(ωX) · Q - Z · N` of the recurrence. It uses Mathlib's noncomputable
polynomial arithmetic. -/
noncomputable def recurrenceResidual (ω : F) (N Q Z : F[X]) : F[X] :=
  Z.comp (C ω * X) * Q - Z * N

/-- The boundary residual vanishes on the domain exactly when `Z` is `1` at the node of the
first row. -/
theorem vanishes_boundaryResidual_iff (D : EvaluationDomain F n) (hn : 0 < n) (Z : F[X]) :
    D.Vanishes (boundaryResidual D hn Z) ↔ Z.eval (D.node ⟨0, hn⟩) = 1 := by
  constructor
  · intro h
    have hzero := h ⟨0, hn⟩
    simpa [boundaryResidual, sub_eq_zero] using hzero
  · intro h i
    by_cases hi : i = ⟨0, hn⟩
    · subst i
      simp [boundaryResidual, h]
    · simp [boundaryResidual, hi]

/-- The recurrence residual takes the value `Z(ω x) · Q(x) - Z(x) · N(x)` at `x`. -/
@[simp]
theorem eval_recurrenceResidual (ω x : F) (N Q Z : F[X]) :
    (recurrenceResidual ω N Q Z).eval x = Z.eval (ω * x) * Q.eval x - Z.eval x * N.eval x := by
  simp [recurrenceResidual, eval_comp]

/-- The recurrence residual vanishes on the domain exactly when the recurrence holds at every
node. -/
theorem vanishes_recurrenceResidual_iff (D : EvaluationDomain F n) (ω : F) (N Q Z : F[X]) :
    D.Vanishes (recurrenceResidual ω N Q Z) ↔
      ∀ i, Z.eval (ω * D.node i) * Q.eval (D.node i) =
        Z.eval (D.node i) * N.eval (D.node i) := by
  simp [EvaluationDomain.Vanishes, sub_eq_zero]

/-- On the roots-of-unity domain, the accumulator relation holds exactly when the boundary and
recurrence residuals both vanish. -/
theorem accumulatorRelation_iff_vanishes (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n)
    (N Q Z : F[X]) :
    AccumulatorRelation (EvaluationDomain.primitiveRoot ω hω) ω N Q Z ↔
      (EvaluationDomain.primitiveRoot ω hω).Vanishes
        (boundaryResidual (EvaluationDomain.primitiveRoot ω hω) hn Z) ∧
      (EvaluationDomain.primitiveRoot ω hω).Vanishes (recurrenceResidual ω N Q Z) := by
  rw [vanishes_boundaryResidual_iff, vanishes_recurrenceResidual_iff]
  simp [AccumulatorRelation]

/-! ### The relation on the roots of unity as a finite set -/

/-- On the roots-of-unity domain, the accumulator relation holds exactly when `Z(1) = 1` and the
recurrence residual vanishes on the finite set `rootsOfUnityPoints ω hω`. -/
theorem accumulatorRelation_iff_zeroOn (ω : F) (hω : IsPrimitiveRoot ω n) (N Q Z : F[X]) :
    AccumulatorRelation (EvaluationDomain.primitiveRoot ω hω) ω N Q Z ↔
      Z.eval 1 = 1 ∧ ZeroOn (rootsOfUnityPoints ω hω) (recurrenceResidual ω N Q Z) := by
  rw [← EvaluationDomain.vanishes_iff_zeroOn, vanishes_recurrenceResidual_iff]
  rfl

/-- **Equal products from a normalized accumulator**, over the finite set of the `n`-th roots of
unity. Suppose that `Z(1) = 1` and that the recurrence residual `Z(ωX) · Q - Z · N` vanishes on
`rootsOfUnityPoints ω hω`. Then the products of `N` and `Q` over that set agree. This is
`accumulator_products_eq`, with the products reindexed from the rows to the points
(`EvaluationDomain.prod_points`). -/
theorem prod_eval_eq_of_zeroOn (ω : F) (hω : IsPrimitiveRoot ω n) {N Q Z : F[X]}
    (hZ : Z.eval 1 = 1) (hrec : ZeroOn (rootsOfUnityPoints ω hω) (recurrenceResidual ω N Q Z)) :
    ∏ x ∈ rootsOfUnityPoints ω hω, N.eval x = ∏ x ∈ rootsOfUnityPoints ω hω, Q.eval x := by
  rw [EvaluationDomain.prod_points, EvaluationDomain.prod_points]
  exact accumulator_products_eq ω hω N Q Z ((accumulatorRelation_iff_zeroOn ω hω N Q Z).mpr
    ⟨hZ, hrec⟩)

/-- **The honest accumulator on the roots of unity as a finite set.** Suppose that `0 < n`, that
`Q` is nonzero at every point of `rootsOfUnityPoints ω hω`, and that the products of `N` and `Q`
over that set agree. Then the honest accumulator `Z` satisfies `Z(1) = 1`, and the recurrence
residual `Z(ωX) · Q - Z · N` vanishes on that set. This is `honestAccumulator_relation`, with the
products reindexed from the rows to the points (`EvaluationDomain.prod_points`). -/
theorem honestAccumulator_zeroOn (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n) (N Q : F[X])
    (hQ : ∀ x ∈ rootsOfUnityPoints ω hω, Q.eval x ≠ 0)
    (heq : ∏ x ∈ rootsOfUnityPoints ω hω, N.eval x = ∏ x ∈ rootsOfUnityPoints ω hω, Q.eval x) :
    (honestAccumulator ω hω N Q).val.eval 1 = 1 ∧ ZeroOn (rootsOfUnityPoints ω hω)
      (recurrenceResidual ω N Q (honestAccumulator ω hω N Q).val) := by
  rw [EvaluationDomain.prod_points, EvaluationDomain.prod_points] at heq
  refine (accumulatorRelation_iff_zeroOn ω hω N Q _).mp
    (honestAccumulator_relation ω hω hn N Q (fun i => hQ _ ?_) heq)
  exact EvaluationDomain.mem_points.mpr ⟨i, rfl⟩

private theorem natDegree_degreeLT_le (p : degreeLT F n) : p.val.natDegree ≤ n - 1 := by
  by_cases hp : p.val = 0
  · simp [hp]
  · have hlt := (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)
    omega

/-- For an accumulator of degree less than `n`, the boundary residual has degree at most
`2 (n - 1)`. -/
theorem degree_boundaryResidual_le (D : EvaluationDomain F n) (hn : 0 < n)
    (Z : degreeLT F n) :
    (boundaryResidual D hn Z.val).degree ≤ (2 * (n - 1) : ℕ) := by
  apply degree_le_of_natDegree_le
  unfold boundaryResidual
  apply natDegree_mul_le.trans
  have hL := natDegree_degreeLT_le (D.lagrange ⟨0, hn⟩)
  have hZ := natDegree_degreeLT_le Z
  have hsub : (Z.val - 1).natDegree = Z.val.natDegree := by
    simpa using (natDegree_sub_C (p := Z.val) (a := (1 : F)))
  rw [hsub]
  omega

/-- For an accumulator of degree less than `n`, a numerator of natural degree at most `dN` and a
denominator of natural degree at most `dQ`, the recurrence residual has natural degree at most
`(n - 1) + max dN dQ`. -/
theorem natDegree_recurrenceResidual_le (ω : F) {N Q Z : F[X]} {dN dQ : ℕ}
    (hN : N.natDegree ≤ dN) (hQ : Q.natDegree ≤ dQ) (hZ : Z ∈ degreeLT F n) :
    (recurrenceResidual ω N Q Z).natDegree ≤ (n - 1) + max dN dQ := by
  have hZ' := natDegree_degreeLT_le ⟨Z, hZ⟩
  have hcomp : (Z.comp (C ω * X)).natDegree ≤ Z.natDegree := by
    apply natDegree_comp_le.trans
    have hlin : (C ω * X).natDegree ≤ 1 := (natDegree_C_mul_le _ X).trans (by simp)
    exact (Nat.mul_le_mul_left _ hlin).trans_eq (Nat.mul_one _)
  unfold recurrenceResidual
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by simp only at hZ'; omega)
  · exact natDegree_mul_le.trans (by simp only at hZ'; omega)

end CyclicAccumulator

namespace CyclicAccumulator.Computable

open CompPoly
open scoped BigOperators

variable {F : Type*} [Field F] [BEq F] [LawfulBEq F] {n : ℕ}

/-- The honest accumulator, computed by executable interpolation of the ratio prefix products. -/
def honestAccumulator (ω : F) (hω : IsPrimitiveRoot ω n) (N Q : CPolynomial F) :
    CPolynomial F :=
  EvaluationDomain.Computable.interpolate (EvaluationDomain.primitiveRoot ω hω)
    (fun i => CyclicProduct.ratioPrefix (fun j => N.eval (ω ^ j))
      (fun j => Q.eval (ω ^ j)) i.val)

/-- The executable honest accumulator computes the mathematical honest accumulator. -/
@[simp]
theorem honestAccumulator_toPoly (ω : F) (hω : IsPrimitiveRoot ω n)
    (N Q : CPolynomial F) :
    (honestAccumulator ω hω N Q).toPoly =
      (CyclicAccumulator.honestAccumulator ω hω N.toPoly Q.toPoly).val := by
  simp only [honestAccumulator, CyclicAccumulator.honestAccumulator,
    EvaluationDomain.Computable.interpolate_toPoly, CPolynomial.eval_toPoly]

/-- The executable honest accumulator has degree less than `n`. -/
theorem honestAccumulator_mem_degreeLT (ω : F) (hω : IsPrimitiveRoot ω n)
    (N Q : CPolynomial F) :
    honestAccumulator ω hω N Q ∈ CPolynomial.degreeLT (R := F) n :=
  EvaluationDomain.Computable.interpolate_mem_degreeLT _ _

/-- The boundary residual `L₀ · (Z - 1)`, with `L₀` computed by executable interpolation. -/
def boundaryResidual (D : EvaluationDomain F n) (hn : 0 < n) (Z : CPolynomial F) :
    CPolynomial F :=
  EvaluationDomain.Computable.interpolate D (fun i => if i = ⟨0, hn⟩ then 1 else 0) * (Z - 1)

/-- The executable boundary residual computes the mathematical boundary residual. -/
@[simp]
theorem boundaryResidual_toPoly (D : EvaluationDomain F n) (hn : 0 < n)
    (Z : CPolynomial F) :
    (boundaryResidual D hn Z).toPoly = CyclicAccumulator.boundaryResidual D hn Z.toPoly := by
  simp [boundaryResidual, CyclicAccumulator.boundaryResidual, EvaluationDomain.lagrange]

/-- The recurrence residual `Z(ωX) · Q - Z · N`, which computes `Z(ωX)` by substituting `ωX`
into each monomial of `Z`. -/
def recurrenceResidual (ω : F) (N Q Z : CPolynomial F) : CPolynomial F :=
  (Z.support.sum (fun j => CPolynomial.C (Z.coeff j) *
    (CPolynomial.C ω * CPolynomial.X) ^ j)) * Q - Z * N

/-- The executable recurrence residual computes the mathematical recurrence residual. -/
@[simp]
theorem recurrenceResidual_toPoly (ω : F) (N Q Z : CPolynomial F) :
    (recurrenceResidual ω N Q Z).toPoly =
      CyclicAccumulator.recurrenceResidual ω N.toPoly Q.toPoly Z.toPoly := by
  unfold recurrenceResidual CyclicAccumulator.recurrenceResidual
  rw [CPolynomial.toPoly_sub, CPolynomial.toPoly_mul, CPolynomial.toPoly_mul]
  congr 2
  rw [CPolynomial.toPoly_sum, Polynomial.comp, Polynomial.eval₂_eq_sum,
    Polynomial.sum, ← CPolynomial.support_toPoly]
  apply Finset.sum_congr rfl
  intro j _
  rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, CPolynomial.toPoly_mul,
    CPolynomial.C_toPoly, CPolynomial.X_toPoly, CPolynomial.C_toPoly,
    CPolynomial.coeff_toPoly]

end CyclicAccumulator.Computable
