/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.Polynomial.FiniteDomainQuotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.NormNum

/-!
# Finite-domain quotient acceptance tests

Small-field examples cover empty domains, zero dividends, exact quotient degrees, a false claim
with a nontrivial probability bound, and executable evaluation on a multiplicative subgroup.
With a degree budget of zero, dividing the constant one by the vanishing polynomial of `{0}`
returns a zero quotient at cutoff `1`.
-/

open scoped ENNReal ProbabilityTheory

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section

open Polynomial

namespace Polynomial

/-- The empty domain leaves the dividend itself as the unique quotient. -/
example (f : (ZMod 5)[X]) :
    ∃! q, f = q * Lagrange.nodal ∅ id ∧ q.natDegree = f.natDegree := by
  simpa using (show ZeroOn ∅ f by simp [ZeroOn]).existsUnique_quotient

/-- The zero dividend remains valid when the domain is larger than the degree budget. -/
example : ∃! q : (ZMod 5)[X], 0 = q * Lagrange.nodal {0, 1} id ∧ q.natDegree ≤ 0 := by
  simpa using (zeroOn_iff_existsUnique_quotient_natDegree_le
    (S := ({0, 1} : Finset (ZMod 5))) (f := 0) (d := 0) (by simp)).mp
    (by simp [ZeroOn])

/-- A quadratic vanishing at two distinct points has a constant quotient. -/
example : ∃! q : (ZMod 5)[X], X * (X - 1) = q * Lagrange.nodal {0, 1} id ∧
    q.natDegree = 0 := by
  have hz : ZeroOn ({0, 1} : Finset (ZMod 5)) (X * (X - 1)) := by
    simp [ZeroOn]
  have hd : (X * (X - 1) : (ZMod 5)[X]).natDegree = 2 := by
    change (X * (X - C (1 : ZMod 5))).natDegree = 2
    rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero (1 : ZMod 5)),
      natDegree_X, natDegree_X_sub_C]
  simpa [hd] using hz.existsUnique_quotient

/-- With a false claim at `1` and the zero quotient, the acceptance bound is `1/5`. -/
example :
    Pr{let x ← $ᵗ (ZMod 5)}[(X : (ZMod 5)[X]).eval x =
      (0 : (ZMod 5)[X]).eval x * (Lagrange.nodal {1} id).eval x] ≤
        (1 / 5 : ℝ≥0∞) := by
  simpa using prob_eval_eq_mul_nodal_le
    (S := ({1} : Finset (ZMod 5))) (f := X) (q := 0) (d := 1)
    (by simp) (by simp [ZeroOn]) (by simp) (by simp)

/-- The same check accepts exactly one of the five possible challenges. -/
example : Pr{let x ← $ᵗ (ZMod 5)}[(X : (ZMod 5)[X]).eval x = 0] =
    (1 / 5 : ℝ≥0∞) := by
  simp only [eval_X]
  rw [SampleableType.prEvent_uniformSample]
  have hc : (Finset.univ.filter (fun x : ZMod 5 => x = 0)).card = 1 := by decide
  rw [hc]
  norm_num

/-- Without the cardinality condition, a constant quotient can leave a residual of degree two. -/
example :
    (1 : (ZMod 5)[X]).natDegree ≤ 0 - ({0, 1} : Finset (ZMod 5)).card ∧
      ¬ (0 - 1 * Lagrange.nodal ({0, 1} : Finset (ZMod 5)) id).natDegree ≤ 0 := by
  simp [Lagrange.natDegree_nodal]

end Polynomial

open scoped Classical in
/-- All nonzero elements of `ZMod 5` form a subgroup with vanishing polynomial `X⁴ - 1`. -/
example :
    Lagrange.nodal ((⊤ : Subgroup (ZMod 5)ˣ) : Set (ZMod 5)ˣ).toFinset
      ((↑) : (ZMod 5)ˣ → ZMod 5) = (X : (ZMod 5)[X]) ^ 4 - 1 := by
  rw [Lagrange.nodal_subgroup_eq_X_pow_card_sub_one]
  congr 2
  rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_eq_fintype_card]
  decide

/-- The indexed subgroup nodal polynomial is the same one used by the finite-set zero test. -/
example (H : Subgroup (ZMod 5)ˣ) [Fintype H] :
    Lagrange.nodal ((H : Set (ZMod 5)ˣ).toFinset.image ((↑) : (ZMod 5)ˣ → ZMod 5)) id =
      (X : (ZMod 5)[X]) ^ Fintype.card H - 1 := by
  classical
  simpa only [Lagrange.nodal, Finset.prod_image Units.val_injective.injOn, id_eq] using
    Lagrange.nodal_subgroup_eq_X_pow_card_sub_one H

/-- A computable evaluation expression for the subgroup of all nonzero elements. -/
private def subgroupEval (x : ZMod 5) : ZMod 5 := x ^ 4 - 1

open scoped Classical in
example (x : ZMod 5) :
    (Lagrange.nodal ((⊤ : Subgroup (ZMod 5)ˣ) : Set (ZMod 5)ˣ).toFinset
      ((↑) : (ZMod 5)ˣ → ZMod 5)).eval x = subgroupEval x := by
  rw [Lagrange.eval_nodal_subgroup]
  rw [← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_eq_fintype_card]
  have hc : Fintype.card (ZMod 5)ˣ = 4 := by decide
  exact congrArg (fun n => x ^ n - 1) hc

/-- info: [4, 0, 0, 0, 0] -/
#guard_msgs in
#eval ([0, 1, 2, 3, 4] : List (ZMod 5)).map subgroupEval

end

namespace ArkLibTest.FiniteDomainQuotientTest

open CompPoly FiniteDomainQuotient OracleComp OracleSpec

private abbrev F := ZMod 5

private instance : DecidablePred (· ∈ (⊤ : Subgroup Fˣ)) := fun _ => isTrue trivial

private def points : Finset F := {0, 1}

private def domain : FiniteDomainQuotient.Domain F :=
  FiniteDomainQuotient.finiteDomain points

private def honestPolynomial : Poly F 2 :=
  ⟨nodal points, by
    rw [CPolynomial.degreeLT_toPoly, Polynomial.mem_degreeLT, nodal_toPoly, Lagrange.degree_nodal]
    exact_mod_cast (show points.card < 2 + 1 by decide)⟩

private def falsePolynomial : Poly F 2 :=
  ⟨CPolynomial.C 1, by
    rw [CPolynomial.degreeLT_toPoly, CPolynomial.C_toPoly, Polynomial.mem_degreeLT]
    exact Polynomial.degree_C_le.trans_lt (by decide)⟩

private def zeroQuotient : Poly F (2 - points.card) := 0

example : eval (quotient points honestPolynomial) (2 : F) = 1 := by decide +kernel

run_cmd do
  unless eval (quotient points honestPolynomial) (2 : F) == 1 do
    throwError "The honest quotient must be constant one."

/-- The nonzero constant `1`, a dividend within the input budget `d = 0`. -/
private def constantDividend : Poly F 0 :=
  ⟨CPolynomial.C 1, by
    rw [CPolynomial.degreeLT_toPoly, CPolynomial.C_toPoly, Polynomial.mem_degreeLT]
    exact Polynomial.degree_C_le.trans_lt (by decide)⟩

/-- Division by the vanishing polynomial of `{0}` at input budget `0`, which `#{0} = 1` exhausts.
The ascription checks that `quotient` returns a polynomial of cutoff `1`. -/
private def exhaustedQuotient : CPolynomial.DegreeLT F 1 :=
  quotient ({0} : Finset F) constantDividend

-- Monic division leaves the cutoff `1 - natDegree X = 0`, and `quotient` widens it to cutoff `1`.
example : exhaustedQuotient =
    CPolynomial.DegreeLT.castLE (Nat.sub_le 1 _)
      (CPolynomial.DegreeLT.divByMonic constantDividend (nodal {0}) (nodal_monic {0})) :=
  rfl

example : ∀ z : F, eval constantDividend z = 1 := by decide +kernel

example : ∀ z : F, eval exhaustedQuotient z = 0 := by decide +kernel

run_cmd do
  for z in List.finRange 5 do
    unless eval constantDividend (z.val : F) == 1 do
      throwError "The dividend must be the constant one."
    unless eval exhaustedQuotient (z.val : F) == 0 do
      throwError "Division with an exhausted degree budget must return zero."

example :
    Pr{let z ← $ᵗ F}[eval falsePolynomial z =
      eval zeroQuotient z * domain.evalNodal z] ≤ (2 : ℝ≥0∞) / 5 := by
  have hfalse : ¬ Polynomial.ZeroOn points falsePolynomial.val.toPoly := by
    intro h
    have hzero := h 0 (by decide)
    simp [falsePolynomial] at hzero
  have hbound := Polynomial.prob_eval_eq_mul_nodal_le (S := points) (d := 2)
    (by decide) hfalse (natDegree_toPoly_le falsePolynomial) (natDegree_toPoly_le zeroQuotient)
  have hpoints : domain.points = points := rfl
  simpa only [eval_eq, domain.evalNodal_eq, hpoints, ZMod.card, Nat.cast_ofNat] using hbound

example (z : F) :
    (FiniteDomainQuotient.subgroupDomain (⊤ : Subgroup Fˣ)).evalNodal z = z ^ 4 - 1 := by
  simp [FiniteDomainQuotient.subgroupDomain, F, Nat.totient_prime (by decide : Nat.Prime 5)]

run_cmd do
  unless (FiniteDomainQuotient.subgroupDomain (⊤ : Subgroup Fˣ)).evalNodal 2 == 0 do
    throwError "Subgroup powering must vanish at a nonzero field element."

end ArkLibTest.FiniteDomainQuotientTest
