/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

import ArkLib.Data.Fin.Basic
public import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Polynomial
public import ArkLib.ProofSystem.Sumcheck.Impl.Representation
public import ArkLib.ToCompPoly.Multilinear.Basic
public import CompPoly.Univariate.ToPoly.Degree
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Product sumcheck on Boolean tables

Evaluate multilinear extensions from their little-endian Boolean tables. For a round message,
interpolate each factor at zero and one on each remaining Boolean face, multiply the resulting
affine polynomials, and sum their products. No division is needed.

## Main definitions

* `RingSwitching.Packing.ProductSumcheck.Computable.evalTable`: computable multilinear evaluation
  of a Boolean table via `CompPoly.CMlPolynomialEval.evalMle`.
* `RingSwitching.Packing.ProductSumcheck.Computable.roundMessage`: computable degree-two honest
  sumcheck message from the Boolean tables of two multilinear factors.

## Main statements

* `RingSwitching.Packing.ProductSumcheck.Computable.evalTable_eq_evalMle`,
  `RingSwitching.Packing.ProductSumcheck.Computable.evalTable_eq`: agreement between `evalTable`,
  `CMlPolynomialEval.evalMle`, and `MvPolynomial.MLE`.
* `RingSwitching.Packing.ProductSumcheck.Computable.roundMessage_toMessage`: agreement between the
  computable round message and `ProductSumcheck.roundMessage`.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace RingSwitching.Packing.ProductSumcheck.Computable

open CompPoly MvPolynomial
open scoped BigOperators

variable {C : Type} [CommRing C] {m : ℕ}

/-! ### Multilinear evaluation on Boolean tables -/

@[no_expose] private def evalTableAt {n : ℕ}
    (table : (Fin n → Fin 2) → C) (r : Vector C n) : C :=
  CMlPolynomialEval.evalMle (.ofFn fun j => table (finFunctionFinEquiv.symm j)) r

/-- Evaluate a Boolean table by recursively interpolating its multilinear extension. -/
@[no_expose]
def evalTable {n : ℕ} (table : (Fin n → Fin 2) → C) (r : Fin n → C) : C :=
  evalTableAt table (.ofFn r)

/-- The table evaluator uses CompPoly's little-endian Boolean table representation. -/
theorem evalTable_eq_evalMle {n : ℕ} (table : (Fin n → Fin 2) → C) (r : Fin n → C) :
    evalTable table r = CMlPolynomialEval.evalMle
      (Vector.ofFn fun i => table (finFunctionFinEquiv.symm i)) (Vector.ofFn r) := by
  rw [evalTable, evalTableAt]

/-- A challenge array of the correct length gives the same evaluation as a typed point. -/
theorem evalTable_eq_evalMle_array_point {n : ℕ} (table : (Fin n → Fin 2) → C)
    (point : Array C) (hPoint : point.size = n) :
    evalTable table (fun i => point[i.val]?.getD 0) =
      CMlPolynomialEval.evalMle (Vector.ofFn fun i => table (finFunctionFinEquiv.symm i))
        (⟨point, hPoint⟩ : Vector C n) := by
  rw [evalTable_eq_evalMle]
  congr 1
  apply Vector.ext
  intro i hi
  simp [getElem?_pos point i (hPoint.symm ▸ hi)]

/-- The runtime table evaluator agrees with the polynomial multilinear extension. -/
theorem evalTable_eq {n : ℕ} (table : (Fin n → Fin 2) → C) (r : Fin n → C) :
    evalTable table r = (MLE table).eval r := by
  rw [evalTable_eq_evalMle, CMlPolynomialEval.eval_mle_eq_eval,
    CMlPolynomialEval.eval_eq_MvPolynomial_MLE]

private theorem evalTable_append_bool {n k : ℕ} (table : (Fin (n + k) → Fin 2) → C)
    (r : Fin n → C) (z : Fin k → Fin 2) :
    evalTable (fun b => table (Fin.append b z)) r =
      evalTable table (Fin.append r (z : Fin k → C)) := by
  rw [evalTable_eq, evalTable_eq, MLE_eval, MLE_eval, ← (Fin.appendEquiv n k).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.appendEquiv_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [show ∀ y : Fin k → Fin 2, ((Fin.append b y : Fin (n + k) → Fin 2) :
      Fin (n + k) → C) = Fin.append (b : Fin n → C) (y : Fin k → C)
    from fun _ => (Fin.append_comp fun x : Fin 2 => (x : C)).symm, eqTilde_append]
  simp only [eqTilde, eqPolynomial_eval_zeroOne]
  rw [Finset.sum_eq_single z]
  · simp [Fin.appendEquiv]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

private theorem evalTable_append_cast {n k : ℕ} (h : m = n + k)
    (table : (Fin m → Fin 2) → C) (r : Fin n → C) (z : Fin k → Fin 2) :
    evalTable (fun b => table (Fin.append b z ∘ Fin.cast h)) r =
      evalTable table (Fin.append r (z : Fin k → C) ∘ Fin.cast h) := by
  subst m
  simpa using evalTable_append_bool table r z

/-- Evaluate only the challenge prefix of the Boolean face with fixed suffix. -/
@[no_expose] private def evalFace (i : ℕ) (hi : i ≤ m) (r : Vector C i)
    (x : Fin (m - i) → Fin 2)
    (table : (Fin m → Fin 2) → C) : C :=
  evalTableAt (fun b => table (Fin.append b x ∘ Fin.cast (by omega))) r

private theorem evalFace_eq (i : ℕ) (hi : i ≤ m) (r : Fin i → C) (x : Fin (m - i) → Fin 2)
    (table : (Fin m → Fin 2) → C) :
    evalFace i hi (Vector.ofFn r) x table = (MLE table).eval (hypercubePoint m i r x) := by
  change evalTable (fun b => table (Fin.append b x ∘ Fin.cast (by omega))) r = _
  rw [evalTable_append_cast, evalTable_eq, hypercubePoint_eq_append m i hi]

/-! ### Honest quadratic round messages from Boolean tables -/

section Prover
variable [BEq C] [LawfulBEq C]

/-- The affine polynomial with given values at 0 and 1. -/
@[no_expose] private def affine (a b : C) : CPolynomial C :=
  CPolynomial.ofFn ![a, b - a]

private theorem affine_toPoly (a b : C) :
    (affine a b).toPoly = Polynomial.C (b - a) * Polynomial.X + Polynomial.C a := by
  ext (_ | _ | j)
  · simp [affine, ← CPolynomial.coeff_toPoly, CPolynomial.coeff_ofFn]
  · simp [affine, ← CPolynomial.coeff_toPoly, CPolynomial.coeff_ofFn]
  · simp [affine, ← CPolynomial.coeff_toPoly, CPolynomial.coeff_ofFn,
      show ¬j + 1 + 1 < 2 by omega]

private theorem affine_degree (a b : C) : (affine a b).degree ≤ 1 := by
  rw [CPolynomial.degree_le_iff_coeff_zero]
  intro k hk
  have : ¬k < 2 := by
    have : 1 < k := WithBot.coe_lt_coe.mp hk
    omega
  simp [affine, CPolynomial.coeff_ofFn, this]

/-- The restriction of a multilinear factor to the free coordinate of a Boolean face. -/
@[no_expose] private def factor (i : Fin m) (table : (Fin m → Fin 2) → C) (r : Vector C i)
    (x : Fin (m - (i + 1)) → Fin 2) : CPolynomial C :=
  let face (b : Fin 2) : Fin (m - i) → Fin 2 :=
    Fin.cons b x ∘ finCongr (by omega)
  affine (evalFace i i.isLt.le r (face 0) table) (evalFace i i.isLt.le r (face 1) table)

/-- The honest quadratic message from the Boolean tables of the two multilinear factors.
All suffix faces reuse one materialized challenge prefix. -/
@[no_expose]
def roundMessage (i : Fin m) (a p : (Fin m → Fin 2) → C) (r : Fin i → C) :
    Sumcheck.Impl.Representation.Message C 2 :=
  let prefixPoint := Vector.ofFn r
  ⟨∑ x, factor i a prefixPoint x * factor i p prefixPoint x, by
    rw [CPolynomial.degree_toPoly, CPolynomial.toPoly_sum, ← Polynomial.mem_degreeLE]
    refine Submodule.sum_mem _ fun x _ => Polynomial.mem_degreeLE.mpr ?_
    rw [← CPolynomial.degree_toPoly]
    apply (CPolynomial.degree_mul_le _ _).trans
    exact (add_le_add (affine_degree _ _) (affine_degree _ _)).trans_eq (by norm_num)⟩

private theorem affine_eq (q : Polynomial C) (hq : q.degree ≤ 1) :
    (affine (q.eval 0) (q.eval 1)).toPoly = q := by
  rw [affine_toPoly]
  have h0 : q.eval 0 = q.coeff 0 := q.coeff_zero_eq_eval_zero.symm
  have h1 : q.eval 1 = q.coeff 1 + q.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hq]
    simp
  rw [h0, h1, add_sub_cancel_right]
  exact (Polynomial.eq_X_add_C_of_degree_le_one hq).symm

private theorem factor_toPoly {n : ℕ} (i : Fin (n + 1)) (table : (Fin (n + 1) → Fin 2) → C)
    (r : Fin i → C) (x : Fin (n + 1 - (i + 1)) → Fin 2) :
    (factor i table (Vector.ofFn r) x).toPoly =
      (MLE table).evalExcept i (hypercubeSuffix i r x) := by
  unfold factor
  simp only [evalFace_eq, hypercubePoint_cons, Fin.val_zero, Nat.cast_zero, Fin.val_one,
    Nat.cast_one]
  have hpoint (t : C) :
      (MLE table).eval (hypercubePoint (n + 1) (i + 1) (Fin.snoc r t) x) =
        ((MLE table).evalExcept i (hypercubeSuffix i r x)).eval t := by
    rw [eval_evalExcept, hypercubeSuffix, Fin.insertNth_append_cast i r _ t (by omega),
      hypercubePoint_eq_append _ _ i.isLt]
  rw [hpoint, hpoint]
  exact affine_eq _ (Polynomial.mem_degreeLE.mp
    (evalExcept_mem_degreeLE i _ (MLE_mem_restrictDegree table)))

omit [BEq C] [LawfulBEq C] in
/-- A Boolean table obtained by coefficient transport interpolates to the transported polynomial. -/
theorem mle_eq_map_of_aeval {P : Type} [CommRing P] [Algebra P C]
    (p : (Fin m → Fin 2) → C) (Q : P⦃≤ 1⦄[X Fin m])
    (hp : ∀ b, p b = aeval (b : Fin m → C) Q.val) :
    MLE p = map (algebraMap P C) Q.val := by
  apply Eq.symm
  refine eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq p _ (fun j => ?_) (fun b => ?_)
  · exact degreeOf_le_iff.mpr fun _ h => Q.property (support_map_subset _ _ h) j
  · rw [hp b, eval_map, aeval_def]

/-- The honest runtime message interprets as the specified degree-two round polynomial. -/
theorem roundMessage_toMessage {P : Type} [CommRing P] [Algebra P C]
    (i : Fin m) (a p : (Fin m → Fin 2) → C) (r : Fin i → C)
    (A : C⦃≤ 1⦄[X Fin m]) (Q : P⦃≤ 1⦄[X Fin m])
    (ha : ∀ b, a b = A.val.eval (b : Fin m → C))
    (hp : ∀ b, p b = aeval (b : Fin m → C) Q.val) :
    Sumcheck.Impl.Representation.toMessage C 2 (roundMessage i a p r) =
      ProductSumcheck.roundMessage i (productPoly A Q) r := by
  have ha' : MLE a = A.val :=
    (eq_MLE_of_degreeOf_le_one_of_eval_zeroOne_eq a A.val
      ((mem_restrictDegree_iff_degreeOf_le _ _).mp A.property)
      fun b => (ha b).symm).symm
  have hp' := mle_eq_map_of_aeval p Q hp
  cases m with
  | zero => exact i.elim0
  | succ n =>
    apply Subtype.ext
    rw [Sumcheck.Impl.Representation.toMessage_val]
    change (∑ x, factor i a (Vector.ofFn r) x * factor i p (Vector.ofFn r) x).toPoly =
      ∑ x, (A.val * map (algebraMap P C) Q.val).evalExcept i (hypercubeSuffix i r x)
    rw [CPolynomial.toPoly_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [CPolynomial.toPoly_mul, factor_toPoly, factor_toPoly, ha', hp']
    simp only [evalExcept_eq_eval₂_insertNth, eval₂_mul]

end Prover

end RingSwitching.Packing.ProductSumcheck.Computable
