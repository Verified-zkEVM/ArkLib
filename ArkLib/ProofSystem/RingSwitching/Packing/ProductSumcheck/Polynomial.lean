/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.Data.MvPolynomial.Hypercube

/-!
# Polynomials for multilinear product sumcheck

A public multiplier and a coefficient-transported multilinear witness have a product of
individual degree at most two. The round polynomial sums the product's restrictions
over the remaining Boolean coordinates.

## Main definitions

* `RingSwitching.Packing.ProductSumcheck.productPoly`: challenge-algebra product of a multilinear
  multiplier and a coefficient-transported packed polynomial.
* `RingSwitching.Packing.ProductSumcheck.roundMessage`: degree-two univariate honest round
  polynomial.

## Main statements

* `RingSwitching.Packing.ProductSumcheck.productPoly_eval`: evaluation of `productPoly`.
* `RingSwitching.Packing.ProductSumcheck.roundMessage_eval`,
  `RingSwitching.Packing.ProductSumcheck.roundMessage_sum`: round evaluation and Boolean-sum
  identities.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

noncomputable section

namespace RingSwitching.Packing.ProductSumcheck

open Polynomial MvPolynomial
open scoped BigOperators

variable {P C : Type} [CommRing P] [CommRing C] [Algebra P C] {m : ℕ}

/-- The challenge-algebra product of the multiplier and coefficient-mapped packed polynomial. -/
def productPoly (A : C⦃≤ 1⦄[X Fin m]) (p : P⦃≤ 1⦄[X Fin m]) : C⦃≤ 2⦄[X Fin m] :=
  ⟨A.val * MvPolynomial.map (algebraMap P C) p.val, by
    rw [mem_restrictDegree_iff_degreeOf_le]
    intro i
    have hA : A.val.degreeOf i ≤ 1 := degreeOf_le_iff.mpr fun _ h => A.property h i
    have hp : (MvPolynomial.map (algebraMap P C) p.val).degreeOf i ≤ 1 :=
      degreeOf_le_iff.mpr fun _ h => p.property (support_map_subset _ _ h) i
    exact (degreeOf_mul_le i _ _).trans (by omega)⟩

/-- Evaluating the product uses coefficient transport for the original packed polynomial. -/
theorem productPoly_eval (A : C⦃≤ 1⦄[X Fin m]) (p : P⦃≤ 1⦄[X Fin m]) (r : Fin m → C) :
    (productPoly A p).val.eval r = A.val.eval r * aeval r p.val := by
  simp [productPoly, MvPolynomial.eval_map, MvPolynomial.aeval_def]

/-- The degree-two honest message for any round, without an arity typeclass. -/
def roundMessage (i : Fin m) (H : C⦃≤ 2⦄[X Fin m]) (r : Fin i → C) : C⦃≤ 2⦄[X] :=
  ⟨∑ x : Fin (m - (i + 1)) → Fin 2, H.val.evalExcept i (hypercubeSuffix i r x),
    Submodule.sum_mem _ fun _ _ => evalExcept_mem_degreeLE i _ H.property⟩

/-- The honest round message evaluates to the next remaining cube sum. -/
theorem roundMessage_eval (i : Fin m) (H : C⦃≤ 2⦄[X Fin m]) (r : Fin i → C) (c : C) :
    (roundMessage i H r).val.eval c = hypercubeSum m H.val (i + 1) (Fin.snoc r c) := by
  cases m with
  | zero => exact i.elim0
  | succ n => exact eval_sum_evalExcept_hypercube H.val i r c

/-- The two Boolean values of the honest message add to the previous cube sum. -/
theorem roundMessage_sum (i : Fin m) (H : C⦃≤ 2⦄[X Fin m]) (r : Fin i → C) :
    (roundMessage i H r).val.eval 0 + (roundMessage i H r).val.eval 1 =
      hypercubeSum m H.val i r := by
  cases m with
  | zero => exact i.elim0
  | succ n => exact sum_eval_sum_evalExcept_hypercube H.val i r

end RingSwitching.Packing.ProductSumcheck
