/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: ArkLib names, a structure for admissibility, the ArkLib Johnson quotient
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerParams.lean
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerLemma43.lean
-/
module

public import ArkLib.Data.CodingTheory.JohnsonBound.Pairwise
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.InterpolationParams

/-!
# Integer parameters of the affine MCA count

This file fixes the parameters of the affine MCA count as free natural numbers: the domain size
`n`, the degree bound `d`, the agreement threshold `A`, the multiplicity `m`, the `(Y, Z)`-degree
budget `D` and the persistence threshold `B`. Unlike `ReedSolomon.AffineParams`, nothing is
derived from a slack parameter `η`, and every condition is decidable. A concrete parameter tuple
is checked by `decide`, and its count is computed in `ℚ`.

The `Z`-degree budget is `M = min D ⌊(m A - D - 1) / d⌋`, with subtraction and division in `ℕ`.
The interpolation has
`∑_{j ≤ M} (m A - D - d j)(D - j + 1)` unknowns and
`n ∑_{s ≤ min(m - 1, M)} (m - s)(D - s + 1)` equations, again with subtraction in `ℕ`.
A tuple is admissible when `1 ≤ d`, `A ≤ n`, `1 ≤ m`, `1 ≤ M`, there are fewer equations than
unknowns, `d + 1 < B < A` and `n (d + 1) < B²`.

Let `q` be the field size. At an admissible tuple and agreement loss one, the number of
challenges with an exceptional candidate is at most
`J max(q, C(n, 2)) + D² + 4 d² M² D³ (n / (A - B))²`, where
`J = ⌊n (B - d - 1) / (B² - n (d + 1))⌋` is the pairwise Johnson quotient
`Code.pairwiseJohnsonListBound n (d + 1) B` in `ℕ`. Only `J` is floored, and the floor comes
before the multiplication by `max(q, C(n, 2))`. Dividing this bound by `q²` gives an upper bound
on the affine MCA error at agreement loss one.
`ReedSolomon.card_interleavedAffineExceptional_le_integerAffineCount` proves the bound on the
number of challenges.

## Main definitions

* `ReedSolomon.integerRootBudget`: the `Z`-degree budget `M`.
* `ReedSolomon.interpolationUnknowns` and `ReedSolomon.interpolationEquations`: the two sides of
  the interpolation inequality.
* `ReedSolomon.IntegerAffineParams`: admissible parameters, with a `Decidable` instance.
* `ReedSolomon.integerPersistentCount`, `ReedSolomon.integerNonpersistentCount` and
  `ReedSolomon.integerAffineCount`: the persistent term, the other two terms and their sum.

## Main statements

* `ReedSolomon.card_monomialSupport_integerRootBudget`: the unknowns are the monomials of the
  interpolant.
* `ReedSolomon.IntegerAffineParams.surplus`: admissible parameters have more interpolation
  monomials than constraints, in the form `ReedSolomon.exists_isAffineInterpolant` takes.

## References

The parameters are those of Theorem 4.10 of [CWYZ26]: `M` is (4.1), the interpolation
inequality is (4.5), and the floored Johnson factor is (4.13). The worked example in the tests
is Remark 5.3 of [CWYZ26].

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace ReedSolomon

open Finset Polynomial.SymbolicInterpolation

/-- The `Z`-degree budget `M = min D ⌊(m A - D - 1) / d⌋` of the interpolant, with subtraction and
division in `ℕ`. -/
def integerRootBudget (d A m D : ℕ) : ℕ := min D ((m * A - D - 1) / d)

/-- The number of unknowns of the interpolation, `∑_{j ≤ M} (m A - D - d j)(D - j + 1)` with
`M = integerRootBudget d A m D` and subtraction in `ℕ`. -/
def interpolationUnknowns (d A m D : ℕ) : ℕ :=
  ∑ j ∈ range (integerRootBudget d A m D + 1), (m * A - D - d * j) * (D - j + 1)

/-- The number of equations of the interpolation on `n` points,
`n ∑_{s ≤ min(m - 1, M)} (m - s)(D - s + 1)` with `M = integerRootBudget d A m D` and subtraction
in `ℕ`. The sum stops at `min(m - 1, M)`. -/
def interpolationEquations (n d A m D : ℕ) : ℕ :=
  n * ∑ s ∈ range (min (m - 1) (integerRootBudget d A m D) + 1), (m - s) * (D - s + 1)

/-- Admissible integer parameters of the affine MCA count on a domain of `n` points: degree
bound `d`, agreement threshold `A`, multiplicity `m`, `(Y, Z)`-degree budget `D` and persistence
threshold `B`. -/
structure IntegerAffineParams (n d A m D B : ℕ) : Prop where
  /-- The degree bound is positive. -/
  one_le_degree : 1 ≤ d
  /-- The agreement threshold is at most the domain size. -/
  threshold_le : A ≤ n
  /-- The multiplicity is positive. -/
  one_le_multiplicity : 1 ≤ m
  /-- The `Z`-degree budget is positive. -/
  one_le_rootBudget : 1 ≤ integerRootBudget d A m D
  /-- The interpolation has fewer equations than unknowns. -/
  equations_lt_unknowns : interpolationEquations n d A m D < interpolationUnknowns d A m D
  /-- The persistence threshold exceeds `d + 1`. -/
  add_one_lt_persistenceThreshold : d + 1 < B
  /-- The persistence threshold is below the agreement threshold. -/
  persistenceThreshold_lt : B < A
  /-- The persistence threshold satisfies the strict Johnson condition `n (d + 1) < B²`. -/
  mul_lt_persistenceThreshold_sq : n * (d + 1) < B * B

/-- `IntegerAffineParams` is the conjunction of its fields. -/
theorem integerAffineParams_iff (n d A m D B : ℕ) :
    IntegerAffineParams n d A m D B ↔
      1 ≤ d ∧ A ≤ n ∧ 1 ≤ m ∧ 1 ≤ integerRootBudget d A m D ∧
        interpolationEquations n d A m D < interpolationUnknowns d A m D ∧
        d + 1 < B ∧ B < A ∧ n * (d + 1) < B * B :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩⟩

/-- Admissibility is decidable, so a concrete tuple is checked by `decide`. -/
instance (n d A m D B : ℕ) : Decidable (IntegerAffineParams n d A m D B) :=
  decidable_of_iff _ (integerAffineParams_iff n d A m D B).symm

/-- The persistent term `J max(q, C(n, 2))` of the count, where
`J = ⌊n (B - d - 1) / (B² - n (d + 1))⌋` is computed in `ℕ`. The floor is taken before the
multiplication. -/
def integerPersistentCount (q n d B : ℕ) : ℕ :=
  Code.pairwiseJohnsonListBound n (d + 1) B * max q (n.choose 2)

/-- The nonpersistent terms `D² + 4 d² M² D³ (n / (A - B))²` of the count in `ℚ`, where
`M = integerRootBudget d A m D` and `A - B` is computed in `ℕ`. -/
def integerNonpersistentCount (n d A m D B : ℕ) : ℚ :=
  (D : ℚ) ^ 2 + 4 * (d : ℚ) ^ 2 * (integerRootBudget d A m D : ℚ) ^ 2 * (D : ℚ) ^ 3 *
    ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2

/-- The affine MCA count `J max(q, C(n, 2)) + D² + 4 d² M² D³ (n / (A - B))²` at one parameter
tuple, where `q` is the field size. Divided by `q²`, it bounds the affine MCA error at agreement
loss one and admissible parameters. -/
def integerAffineCount (q n d A m D B : ℕ) : ℚ :=
  integerPersistentCount q n d B + integerNonpersistentCount n d A m D B

/-- The interpolation monomials `Z^j X^i Y^t` with `j ≤ M`, `i < m A - D - d j` and
`t ≤ D - j` number `interpolationUnknowns d A m D`, where `M = integerRootBudget d A m D`. -/
theorem card_monomialSupport_integerRootBudget (d A m D : ℕ) :
    #(monomialSupport d (m * A - D) (integerRootBudget d A m D + 1) (D + 1)) =
      interpolationUnknowns d A m D := by
  rw [card_monomialSupport, interpolationUnknowns]
  refine sum_congr rfl fun j hj ↦ ?_
  have hMD : integerRootBudget d A m D ≤ D := min_le_left _ _
  rw [mem_range] at hj
  rw [show D + 1 - j = D - j + 1 by omega]

/-- At admissible parameters, the interpolation monomials outnumber the constraints of every
order below `m` on `n` points. This is the condition of
`ReedSolomon.exists_isAffineInterpolant` at `M = integerRootBudget d A m D`. -/
theorem IntegerAffineParams.surplus {n d A m D B : ℕ} (h : IntegerAffineParams n d A m D B) :
    n * #(constraintSupport m (D + 1)) <
      #(monomialSupport d (m * A - D) (integerRootBudget d A m D + 1) (D + 1)) := by
  have hdn : d ≤ n := calc
    d ≤ d + 1 := Nat.le_succ d
    _ ≤ B := h.add_one_lt_persistenceThreshold.le
    _ ≤ A := h.persistenceThreshold_lt.le
    _ ≤ n := h.threshold_le
  have hM : integerRootBudget d A m D = min D ((m * A - D - 1) / d) := rfl
  exact (mul_card_constraintSupport_lt_card_monomialSupport_iff h.one_le_degree hdn hM).mpr
    h.equations_lt_unknowns

end ReedSolomon
