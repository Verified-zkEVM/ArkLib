/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import ArkLib.Commitments.Functional.BitZ.GrandProduct.LayerTree

/-!
# BitZ grand product: layer sumcheck identities and polynomial folding

This file formalizes the algebraic sumcheck identities of [BGKLSW26, Construction 6.2] connecting
adjacent layers of the grand-product tree.

At layer `i < r₁` with challenge point `α : Fin (i + r₂) → K`, the layer claim equals a sum over
the Boolean hypercube of the product of the two child evaluations in `L_{i+1}` weighted by
`eqTilde z α`. Peeling one variable at a time produces a univariate polynomial `univarStep` of
degree at most `3`, and after all `i + r₂` variables are bound, a unification challenge `β` merges
the two child claims `eval (Fin.cons 0 r) (MLE L_{i+1})` and `eval (Fin.cons 1 r) (MLE L_{i+1})`
into a single claim `eval (Fin.cons β r) (MLE L_{i+1})` for layer `i + 1`.

## Main definitions and statements

* `BitZ.GrandProduct.linPoly`: degree-`≤ 1` interpolant `a₀ * (1 - X) + a₁ * X`.
* `BitZ.GrandProduct.foldAt`: partial Boolean-table evaluation `F (0, z) * (1 - r) + F (1, z) * r`.
* `BitZ.GrandProduct.univarStep`: degree-`≤ 3` round polynomial for one variable of the layer
  sumcheck.
* `BitZ.GrandProduct.mle_prefixLayer_eq_sum`: the layer-`i` sumcheck identity.
* `BitZ.GrandProduct.natDegree_univarStep_le`: `(univarStep A B E).natDegree ≤ 3`.
* `BitZ.GrandProduct.univarStep_eval_zero_add_one`: sumcheck consistency at `0` and `1`.
* `BitZ.GrandProduct.univarStep_eval_eq_fold`: evaluation at `r` matches the folded hypercube sum.
* `BitZ.GrandProduct.mle_foldAt`: folding a table matches evaluating its MLE at `Fin.cons r x`.
* `BitZ.GrandProduct.eqTilde_table_eval`: the MLE of `z ↦ eqTilde z α` evaluates to `eqTilde r α`.
* `BitZ.GrandProduct.unify_mle_cons`: combining the two child claims at `β` equals the unified
  claim at `Fin.cons β r`.

## References

* [Bloemen, R., Garreta, A., Kostrzewa, M., Londhe, S., Soukhanov, L., and Wu, J.,
    *BitZ: proofs and commitments in arbitrary rings through binary fields*][BGKLSW26]
-/

@[expose] public section

open Finset MvPolynomial

namespace BitZ.GrandProduct

section Sumcheck

variable {K : Type*} [CommRing K]

/-- Linear interpolant `a₀ * (1 - X) + a₁ * X` over `K[X]`. -/
noncomputable def linPoly (a₀ a₁ : K) : Polynomial K :=
  Polynomial.C a₀ * (1 - Polynomial.X) + Polynomial.C a₁ * Polynomial.X

@[simp]
theorem linPoly_eval (a₀ a₁ r : K) : (linPoly a₀ a₁).eval r = a₀ * (1 - r) + a₁ * r := by
  simp [linPoly]

theorem linPoly_eval_zero (a₀ a₁ : K) : (linPoly a₀ a₁).eval 0 = a₀ := by simp [linPoly]

theorem linPoly_eval_one (a₀ a₁ : K) : (linPoly a₀ a₁).eval 1 = a₁ := by simp [linPoly]

theorem natDegree_linPoly_le (a₀ a₁ : K) : (linPoly a₀ a₁).natDegree ≤ 1 := by
  unfold linPoly
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (1 - Polynomial.X : Polynomial K).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ Polynomial.natDegree_X_le)
      simp
    simpa [Polynomial.natDegree_C] using h1
  · refine (Polynomial.natDegree_mul_le).trans ?_
    simpa [Polynomial.natDegree_C] using Polynomial.natDegree_X_le (R := K)

/-- Fold the leading Boolean coordinate of a table `F` at challenge `r`. -/
def foldAt {m : ℕ} (F : (Fin (m + 1) → Fin 2) → K) (r : K) (z : Fin m → Fin 2) : K :=
  F (Fin.cons 0 z) * (1 - r) + F (Fin.cons 1 z) * r

/-- Sum over `Fin (m + 1) → Fin 2` split into `0` and `1` on the first coordinate. -/
theorem sum_fin_cons {m : ℕ} (g : (Fin (m + 1) → Fin 2) → K) :
    ∑ x : Fin (m + 1) → Fin 2, g x =
      ∑ z : Fin m → Fin 2, (g (Fin.cons 0 z) + g (Fin.cons 1 z)) := by
  let e : (Fin 2 × (Fin m → Fin 2)) ≃ (Fin (m + 1) → Fin 2) := Fin.consEquiv (fun _ => Fin 2)
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type_right]
  refine sum_congr rfl fun z _ => ?_
  simp [e, Fin.sum_univ_two]

/-- Evaluating `MLE (foldAt F r)` at `x` equals evaluating `MLE F` at `Fin.cons r x`. -/
theorem mle_foldAt {m : ℕ} (F : (Fin (m + 1) → Fin 2) → K) (r : K) (x : Fin m → K) :
    MvPolynomial.eval x (MLE (foldAt F r)) = MvPolynomial.eval (Fin.cons r x) (MLE F) := by
  rw [MLE_eval, MLE_eval, sum_fin_cons]
  refine sum_congr rfl fun z _ => ?_
  have h0 : eqTilde ((Fin.cons (0 : Fin 2) z : Fin (m + 1) → Fin 2) : Fin (m + 1) → K)
      (Fin.cons r x) = (1 - r) * eqTilde (z : Fin m → K) x := by
    have hcast : ((Fin.cons (0 : Fin 2) z : Fin (m + 1) → Fin 2) : Fin (m + 1) → K) =
        Fin.cons (0 : K) (z : Fin m → K) := by
      ext j; cases j using Fin.cases <;> simp
    rw [hcast, eqTilde_cons]
    simp
  have h1 : eqTilde ((Fin.cons (1 : Fin 2) z : Fin (m + 1) → Fin 2) : Fin (m + 1) → K)
      (Fin.cons r x) = r * eqTilde (z : Fin m → K) x := by
    have hcast : ((Fin.cons (1 : Fin 2) z : Fin (m + 1) → Fin 2) : Fin (m + 1) → K) =
        Fin.cons (1 : K) (z : Fin m → K) := by
      ext j; cases j using Fin.cases <;> simp
    rw [hcast, eqTilde_cons]
    simp
  rw [h0, h1, foldAt]
  ring

/-- The MLE of the equality-kernel table `z ↦ eqTilde z α` evaluates to `eqTilde r α`. -/
theorem mle_eqTilde_eval {m : ℕ} (α r : Fin m → K) :
    MvPolynomial.eval r (MLE fun z : Fin m → Fin 2 => eqTilde (z : Fin m → K) α) =
      eqTilde r α := by
  rw [MLE_eval]
  have hprod : ∑ z : Fin m → Fin 2, eqTilde (z : Fin m → K) r * eqTilde (z : Fin m → K) α =
      ∏ i : Fin m, ((1 - r i) * (1 - α i) + r i * α i) := by
    have hterm : ∀ z : Fin m → Fin 2,
        eqTilde (z : Fin m → K) r * eqTilde (z : Fin m → K) α =
          ∏ i : Fin m, (if z i = 0 then (1 - r i) * (1 - α i) else r i * α i) := by
      intro z
      rw [eqTilde_eq_prod, eqTilde_eq_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      generalize hz : z i = b
      fin_cases b <;> simp
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (i : Fin m) (b : Fin 2) =>
      if b = 0 then (1 - r i) * (1 - α i) else r i * α i)]
    refine prod_congr rfl fun i _ => ?_
    simp [Fin.sum_univ_two]
  rw [hprod, eqTilde_eq_prod]
  refine prod_congr rfl fun i _ => add_comm _ _

/-- Univariate polynomial of degree `≤ 3` sent in one round of the layer sumcheck. -/
noncomputable def univarStep {m : ℕ}
    (A B E : (Fin (m + 1) → Fin 2) → K) : Polynomial K :=
  ∑ z : Fin m → Fin 2,
    linPoly (A (Fin.cons 0 z)) (A (Fin.cons 1 z)) *
    linPoly (B (Fin.cons 0 z)) (B (Fin.cons 1 z)) *
    linPoly (E (Fin.cons 0 z)) (E (Fin.cons 1 z))

/-- Each sumcheck round polynomial has degree at most `3`. -/
theorem natDegree_univarStep_le {m : ℕ} (A B E : (Fin (m + 1) → Fin 2) → K) :
    (univarStep A B E).natDegree ≤ 3 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun z _ => ?_
  calc
    (linPoly (A (Fin.cons 0 z)) (A (Fin.cons 1 z)) *
      linPoly (B (Fin.cons 0 z)) (B (Fin.cons 1 z)) *
      linPoly (E (Fin.cons 0 z)) (E (Fin.cons 1 z))).natDegree
      ≤ (linPoly (A (Fin.cons 0 z)) (A (Fin.cons 1 z)) *
          linPoly (B (Fin.cons 0 z)) (B (Fin.cons 1 z))).natDegree +
        (linPoly (E (Fin.cons 0 z)) (E (Fin.cons 1 z))).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((linPoly (A (Fin.cons 0 z)) (A (Fin.cons 1 z))).natDegree +
          (linPoly (B (Fin.cons 0 z)) (B (Fin.cons 1 z))).natDegree) +
        (linPoly (E (Fin.cons 0 z)) (E (Fin.cons 1 z))).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ (1 + 1) + 1 := Nat.add_le_add
          (Nat.add_le_add (natDegree_linPoly_le _ _) (natDegree_linPoly_le _ _))
          (natDegree_linPoly_le _ _)
    _ = 3 := rfl

/-- Sumcheck endpoint consistency: `g(0) + g(1)` equals the full hypercube sum. -/
theorem univarStep_eval_zero_add_one {m : ℕ} (A B E : (Fin (m + 1) → Fin 2) → K) :
    (univarStep A B E).eval 0 + (univarStep A B E).eval 1 =
      ∑ x : Fin (m + 1) → Fin 2, A x * B x * E x := by
  unfold univarStep
  change (Polynomial.evalRingHom 0) _ + (Polynomial.evalRingHom 1) _ = _
  simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, linPoly_eval_zero, linPoly_eval_one,
    ← sum_add_distrib]
  exact (sum_fin_cons fun x => A x * B x * E x).symm

/-- Evaluating `univarStep A B E` at `r` yields the triple-product sum on the folded tables. -/
theorem univarStep_eval_eq_fold {m : ℕ} (A B E : (Fin (m + 1) → Fin 2) → K) (r : K) :
    (univarStep A B E).eval r =
      ∑ z : Fin m → Fin 2, foldAt A r z * foldAt B r z * foldAt E r z := by
  unfold univarStep
  change (Polynomial.evalRingHom r) _ = _
  simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, linPoly_eval, foldAt]

/-- Layer `i` MLE claim identity: evaluating `MLE L_i` at `α` equals the weighted product sum
over the two halves of layer `i + 1`. -/
theorem mle_prefixLayer_eq_sum {r₁ r₂ : ℕ} (leaf : (Fin (r₁ + r₂) → Fin 2) → K)
    {i : ℕ} (hi : i < r₁) (α : Fin (i + r₂) → K) :
    MvPolynomial.eval α (MLE (prefixLayer leaf i (Nat.le_of_lt hi))) =
      ∑ z : Fin (i + r₂) → Fin 2,
        prefixLayer leaf (i + 1) hi
          (castIdx (by omega : i + r₂ + 1 = (i + 1) + r₂) (Fin.cons 0 z)) *
        prefixLayer leaf (i + 1) hi
          (castIdx (by omega : i + r₂ + 1 = (i + 1) + r₂) (Fin.cons 1 z)) *
        eqTilde (z : Fin (i + r₂) → K) α := by
  rw [MLE_eval]
  refine sum_congr rfl fun z _ => ?_
  rw [prefixLayer_eq_mul_children leaf hi z, mul_comm]

/-- Combining the two child evaluations `(0, r)` and `(1, r)` at unification challenge `β` yields
the evaluation at `Fin.cons β r`. -/
theorem unify_mle_cons {m : ℕ} (F : (Fin (m + 1) → Fin 2) → K) (β : K) (r : Fin m → K) :
    (1 - β) * MvPolynomial.eval (Fin.cons 0 r) (MLE F) +
      β * MvPolynomial.eval (Fin.cons 1 r) (MLE F) =
    MvPolynomial.eval (Fin.cons β r) (MLE F) := by
  rw [MLE_eval, MLE_eval, MLE_eval, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hx : (x : Fin (m + 1) → K) = Fin.cons (x 0 : K) (fun j => (x j.succ : K)) := by
    ext j; cases j using Fin.cases <;> simp
  rw [hx, eqTilde_cons, eqTilde_cons, eqTilde_cons]
  ring

/-- Folding a table iteratively along a vector of challenges `r`. -/
def foldAll {m : ℕ} : (F : (Fin m → Fin 2) → K) → (r : Fin m → K) → K :=
  match m with
  | 0 => fun F _ => F Fin.elim0
  | _ + 1 => fun F r => foldAll (foldAt F (r 0)) (Fin.tail r)

/-- Iterated folding equals evaluating `MLE F` at `r`. -/
theorem foldAll_eq_mle_eval : ∀ {m : ℕ} (F : (Fin m → Fin 2) → K) (r : Fin m → K),
    foldAll F r = MvPolynomial.eval r (MLE F)
  | 0, F, r => by
    simp only [foldAll, MLE_eval]
    rw [Fintype.sum_eq_single Fin.elim0]
    · simp [eqTilde_eq_prod]
    · intro x hx; exfalso; exact hx (Subsingleton.elim x Fin.elim0)
  | m + 1, F, r => by
    dsimp only [foldAll]
    rw [foldAll_eq_mle_eval, mle_foldAt]
    have hr : Fin.cons (r 0) (Fin.tail r) = r := Fin.cons_self_tail r
    rw [hr]

end Sumcheck

end BitZ.GrandProduct
