/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: František Silváši, Ilia Vlasov
-/
module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public import CompPoly.Data.MvPolynomial.Notation
public import ArkLib.Data.MvPolynomial.LinearMvExtension
public import ArkLib.Data.MvPolynomial.WeightedDegree

/-!
# ArkLib.Data.MvPolynomial.EvenAndOdd

Definitions and results for this component of ArkLib.

Parts of this file were produced with Aristotle (Harmonic).
-/

@[expose] public section

namespace MvPolynomial

open BigOperators Fintype Finset

variable {R : Type} [Field R]
variable {n : ℕ} [NeZero n]
variable {p : MvPolynomial (Fin n) R}

noncomputable def substPlus (p : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R :=
  p.aeval (fun i ↦ if i = 0 then 1 else (MvPolynomial.X i : MvPolynomial (Fin n) R))

noncomputable def substMinus (p : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) R :=
  p.aeval (fun i ↦ if i = 0 then -1 else MvPolynomial.X i)

private lemma substPlus_mem_restrictDegree
  (hp : p ∈ restrictDegree (Fin n) R 1) :
  substPlus p ∈ restrictDegree (Fin n) R 1 := by
  have h_support : ∀ m ∈ p.support, ∀ i, m i ≤ 1 := by
    rwa [mem_restrictDegree] at hp
  unfold substPlus
  have h_monomial : ∀ m ∈ p.support,
    (MvPolynomial.monomial m (p.coeff m)).aeval
      (fun i ↦ if i = 0 then 1 else (MvPolynomial.X i : MvPolynomial (Fin n) R)) ∈
        restrictDegree (Fin n) R 1 := by
    intro m hm
    have h_monomial :
      (MvPolynomial.monomial m (p.coeff m)).aeval (fun i ↦
        if i = 0 then 1 else (MvPolynomial.X i : MvPolynomial (Fin n) R)) =
          MvPolynomial.monomial (m.erase 0) (p.coeff m) := by
      simp [MvPolynomial.monomial_eq, Finset.prod_ite, Finset.filter_ne', Finsupp.erase]
    rw [mem_restrictDegree]
    intro s hs i
    by_cases hi : i = 0 <;> aesop
  rw [MvPolynomial.as_sum p]
  convert Submodule.sum_mem _ h_monomial using 1
  rw [map_sum]

private lemma substMinus_mem_restrictDegree
  (hp : p ∈ restrictDegree (Fin n) R 1) :
  substMinus p ∈ restrictDegree (Fin n) R 1 := by
  have := substPlus_mem_restrictDegree hp
  unfold substPlus substMinus at *
  have h_subst :
    ∀ i : Fin n,
      (MvPolynomial.degreeOf i
        (MvPolynomial.aeval
          (fun i ↦ if i = 0 then -1 else X i : Fin n → MvPolynomial (Fin n) R) p)) ≤ 1 := by
    intro i
    have h_subst : ∀ m ∈ p.support,
      (MvPolynomial.degreeOf i
        (MvPolynomial.aeval
          (fun i ↦ if i = 0 then -1 else X i : Fin n → MvPolynomial (Fin n) R)
            (MvPolynomial.monomial m (p.coeff m)))) ≤ 1 := by
      intro m hm
      have h_deg : ∀ i, m i ≤ 1 := by aesop
      simp_all only [mem_support_iff, ne_eq, aeval_monomial, algebraMap_eq, Finsupp.prod, ite_pow,
        ge_iff_le]
      apply le_trans (MvPolynomial.degreeOf_mul_le _ _ _) _
      simp_all only [degreeOf_C, zero_add]
      apply le_trans (MvPolynomial.degreeOf_prod_le _ _ _) _
      rw [Finset.sum_eq_add_sum_sdiff_singleton i _ (by aesop)]
      rw [Finset.sum_equiv
            (t := m.support \ {i})
            (Equiv.refl _)
            (by simp)
            (g := fun x ↦ 0)
            (fun j hj ↦ by
              split_ifs with hjeq0
              · have : m 0 = 1 := by grind
                aesop
              · have : i ≠ j := by aesop
                exact Nat.eq_zero_of_le_zero <|
                  le_trans (MvPolynomial.degreeOf_pow_le _ _ _) <| by
                  simp [MvPolynomial.degreeOf_X, this])]
      split_ifs
      · by_cases hm0 : m 0 = 0
        · aesop
        · have : m 0 = 1 := by grind
          aesop
      · simp only [sum_const_zero, add_zero]
        apply le_trans (MvPolynomial.degreeOf_pow_le _ _ _)
        simp [MvPolynomial.degreeOf, h_deg]
    rw [MvPolynomial.as_sum p, map_sum]
    exact le_trans
      (MvPolynomial.degreeOf_sum_le _ _ _)
      (Finset.sup_le fun m hm => h_subst m hm)
  aesop
    (add simp [MvPolynomial.degreeOf_eq_sup, mem_restrictDegree, mem_support_iff])

omit [NeZero n] in
private lemma mul_C_mem_restrictDegree
  (hp : p ∈ restrictDegree (Fin n) R 1)
  (c : R) : p * C c ∈ restrictDegree (Fin n) R 1 := by
  convert Submodule.smul_mem _ c hp using 1
  rw [mul_comm, MvPolynomial.C_mul']

lemma even_mem (p : R⦃≤ 1⦄[X (Fin n)]) :
    (substPlus p.val + substMinus p.val) * C (2⁻¹) ∈ restrictDegree (Fin n) R 1 :=
  mul_C_mem_restrictDegree ((restrictDegree (Fin n) R 1).add_mem
    (substPlus_mem_restrictDegree p.property) (substMinus_mem_restrictDegree p.property)) _

lemma odd_mem (p : R⦃≤ 1⦄[X (Fin n)]) :
    (substPlus p.val - substMinus p.val) * C (2⁻¹) ∈ restrictDegree (Fin n) R 1 :=
  mul_C_mem_restrictDegree ((restrictDegree (Fin n) R 1).sub_mem
    (substPlus_mem_restrictDegree p.property) (substMinus_mem_restrictDegree p.property)) _

noncomputable def even (p : R⦃≤ 1⦄[X (Fin n)]) :
  R⦃≤ 1⦄[X (Fin n)] :=
    ⟨(substPlus p.val + substMinus p.val) * C (2⁻¹), even_mem p⟩

noncomputable def odd (p : R⦃≤ 1⦄[X (Fin n)]) :
  R⦃≤ 1⦄[X (Fin n)] :=
    ⟨(substPlus p.val - substMinus p.val) * C (2⁻¹), odd_mem p⟩

private lemma formula_for_monomial
  (h2ne0 : (2 : R) ≠ 0)
  (m : Fin n →₀ ℕ) (c : R) (hm : ∀ i, m i ≤ 1) :
  (substPlus (monomial m c) + substMinus (monomial m c)) * C (2⁻¹) +
  X 0 * ((substPlus (monomial m c) - substMinus (monomial m c)) * C (2⁻¹)) = monomial m c := by
  by_cases h0 : m 0 = 0
  · have h_subst :
      substPlus (MvPolynomial.monomial m c) =
        MvPolynomial.monomial m c ∧
          substMinus (MvPolynomial.monomial m c) = MvPolynomial.monomial m c := by
      simp [substPlus, substMinus, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod]
      simp [MvPolynomial.monomial_eq, Finset.prod_ite, Finset.filter_ne', Finset.filter_eq', h0]
    simp only [h_subst, sub_self, zero_mul, mul_zero, add_zero]
    rw [←two_smul R, smul_mul_assoc, ←MvPolynomial.C_mul']
    ring_nf
    rw [mul_right_comm, ←MvPolynomial.C_mul, mul_inv_cancel₀ h2ne0, MvPolynomial.C_1, one_mul]
  · have h_monomial : monomial m c = C c * X 0 * ∏ i ∈ m.support \ {0}, X i ^ (m i) := by
      rw [MvPolynomial.monomial_eq]
      simp only [Finsupp.prod, prod_X_pow_eq_monomial, mul_assoc, mul_eq_mul_left_iff, map_eq_zero]
      have hsup : 0 ∈ m.support := by simp [h0]
      have : (X 0 : R[X (Fin n)]) = X 0 ^ (m 0) := by simp [show m 0 = 1 by grind]
      rw [this,
          ←Finset.prod_eq_mul_prod_sdiff_singleton (s := m.support) 0
            (f := fun i ↦ X i ^ m i) (by aesop)]
      aesop
    aesop
      (add simp [
        substPlus, substMinus,
        Finset.prod_ite, Finset.filter_ne', Finset.filter_eq',
        mul_assoc, inv_mul_cancel₀])
      (add unsafe [(by ring_nf), (by erw [←map_mul])])

private lemma formula_generic
  (h2ne0 : (2 : R) ≠ 0)
  (p : MvPolynomial (Fin n) R) (hp : p ∈ restrictDegree (Fin n) R 1) :
  (substPlus p + substMinus p) * C (2⁻¹) +
  X 0 * ((substPlus p - substMinus p) * C (2⁻¹)) = p := by
  have h_expand :
    ∀ m ∈ p.support,
      (substPlus (monomial m (p.coeff m)) +
        substMinus (monomial m (p.coeff m))) * C (2⁻¹) +
          X 0 * ((substPlus (monomial m (p.coeff m)) -
          substMinus (monomial m (p.coeff m))) * C (2⁻¹)) = monomial m (p.coeff m) := by
      intro m hm
      exact formula_for_monomial h2ne0 m (p.coeff m)
        (fun i ↦ (mem_restrictDegree _ p 1).mp hp m hm i)
  rw [MvPolynomial.as_sum p]
  convert Finset.sum_congr rfl h_expand using 1
  simp only [substPlus, support_sum_monomial_coeff, substMinus, mul_comm, mul_add,
    sum_add_distrib]
  conv_lhs => rw [MvPolynomial.as_sum p]
  simp only [map_sum]
  simp [mul_sub, Finset.mul_sum]

lemma even_and_odd_formula
    (hchar : ¬CharP R 2)
  {p : R⦃≤ 1⦄[X (Fin n)]} :
  (even p).val + (MvPolynomial.X 0) * (odd p).val = p.val := formula_generic
    (by aesop (add simp [CharP.charP_iff_prime_eq_zero, Nat.prime_two])) p.val p.property

private noncomputable def shiftDown (q : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n - 1)) R :=
  q.aeval (fun i ↦ if h : i = (0 : Fin n) then 0 else X ⟨i.val - 1, by omega⟩)

private lemma shiftDown_shiftUp_eq (q : MvPolynomial (Fin n) R) :
  (shiftDown q).aeval
    (fun i : Fin (n - 1) ↦ (X (⟨i.val + 1, by omega⟩ : Fin n) : MvPolynomial (Fin n) R)) =
    q.aeval (fun i ↦ if h : i = (0 : Fin n) then 0 else X i) := by
  unfold MvPolynomial.shiftDown
  rw [MvPolynomial.comp_aeval_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp only [aeval_X]
  by_cases hi : i = 0
  · subst i
    simp
  · simp only [hi, ↓reduceDIte, aeval_X]
    apply congrArg X
    apply Fin.ext
    have hiPos : 0 < i.val := by
      apply Nat.pos_of_ne_zero
      intro h
      apply hi
      apply Fin.ext
      exact h
    change i.val - 1 + 1 = i.val
    omega

private lemma substNoX0_eq_self_of_aeval (c : R) (q : MvPolynomial (Fin n) R) :
    (q.aeval (fun i ↦ if i = 0 then C c else X i)).aeval
      (fun i ↦ if i = 0 then 0 else X i) =
        q.aeval (fun i ↦ if i = 0 then C c else X i) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q i hq =>
    simp only [map_mul, aeval_X]
    rw [hq]
    by_cases hi : i = 0
    · subst i
      simp
    · simp only [hi, ↓reduceIte, aeval_X]

private lemma substNoX0_eq_self_of_substPlus (q : MvPolynomial (Fin n) R) :
    (substPlus q).aeval (fun i ↦ if i = 0 then 0 else X i) = substPlus q := by
  simpa only [substPlus, map_one] using substNoX0_eq_self_of_aeval 1 q

private lemma substNoX0_eq_self_of_substMinus (q : MvPolynomial (Fin n) R) :
    (substMinus q).aeval (fun i ↦ if i = 0 then 0 else X i) = substMinus q := by
  simpa only [substMinus, map_neg, map_one] using substNoX0_eq_self_of_aeval (-1) q

private lemma substNoX0_eq_self_of_even
  (p : restrictDegree (Fin n) R 1) :
  (even p).val.aeval
    (fun i : Fin n ↦
      if _ : i = (0 : Fin n) then (0 : MvPolynomial (Fin n) R) else X i) = (even p).val := by
  unfold even
  simp only [map_mul, map_add, algHom_C, algebraMap_eq]
  exact congrArg (fun q : MvPolynomial (Fin n) R ↦ q * C (2⁻¹))
    (congrArg₂ (fun a b ↦ a + b)
      (substNoX0_eq_self_of_substPlus p.val)
      (substNoX0_eq_self_of_substMinus p.val))

private lemma substNoX0_eq_self_of_odd
  (p : restrictDegree (Fin n) R 1) :
  (odd p).val.aeval
    (fun i : Fin n ↦
      if _ : i = (0 : Fin n) then (0 : MvPolynomial (Fin n) R) else X i) = (odd p).val := by
  unfold odd
  simp only [map_mul, map_sub, algHom_C, algebraMap_eq]
  exact congrArg (fun q : MvPolynomial (Fin n) R ↦ q * C (2⁻¹))
    (congrArg₂ (fun a b ↦ a - b)
      (substNoX0_eq_self_of_substPlus p.val)
      (substNoX0_eq_self_of_substMinus p.val))

lemma aeval_shift_mem_restrictDegree
    (q : MvPolynomial (Fin n) R) (hq : q ∈ restrictDegree (Fin n) R 1) :
    q.aeval (fun i ↦ if h : i = (0 : Fin n) then (0 : MvPolynomial (Fin (n - 1)) R)
      else X ⟨i.val - 1, by omega⟩) ∈ restrictDegree (Fin (n - 1)) R 1 := by
  rw [mem_restrictDegree_iff_forall_mem_restrictWeightedDegree_piSingle]
  intro i
  let source : Fin n := ⟨i.val + 1, by omega⟩
  let w : Fin n → ℕ := Pi.single source 1
  apply aeval_mem_restrictWeightedDegree (w := w) (v := Pi.single i 1)
  · intro j
    by_cases hj0 : j = 0
    · rw [dite_eq_left hj0]
      exact (restrictWeightedDegree (R := R) (Pi.single i 1) (w j)).zero_mem
    · rw [dite_eq_right hj0]
      apply X_mem_restrictWeightedDegree
      by_cases hjs : j = source
      · subst j
        simp [w, source]
      · have hne : (⟨j.val - 1, by omega⟩ : Fin (n - 1)) ≠ i := by
          intro h
          apply hjs
          apply Fin.ext
          have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
          have hv := congrArg Fin.val h
          change j.val - 1 = i.val at hv
          change j.val = i.val + 1
          omega
        simp [w, hjs, hne]
  · change q ∈ restrictWeightedDegree (Pi.single source 1) 1
    exact (mem_restrictDegree_iff_forall_mem_restrictWeightedDegree_piSingle q 1).mp hq source

lemma aeval_shift_monomial_mem {n : ℕ} [NeZero n]
    (m : Fin n →₀ ℕ) (c : R) (hm : ∀ i, m i ≤ 1) :
    (monomial m c).aeval (fun i : Fin n ↦ if h : i = (0 : Fin n)
      then (0 : MvPolynomial (Fin (n - 1)) R)
      else X ⟨i.val - 1, by omega⟩) ∈ restrictDegree (Fin (n - 1)) R 1 := by
  apply aeval_shift_mem_restrictDegree
  rw [restrictDegree, monomial_mem_restrictSupport]
  exact Or.inl hm

noncomputable def even_pred (p : R⦃≤ 1⦄[X (Fin n)]) : R⦃≤ 1⦄[X (Fin (n - 1))] :=
  ⟨(even p).val.aeval
    (fun i ↦ if h : i = 0 then 0 else X (σ := Fin (n - 1)) ⟨i.val - 1, by omega⟩),
      by exact aeval_shift_mem_restrictDegree (even p).val (even p).property
  ⟩

noncomputable def odd_pred (p : R⦃≤ 1⦄[X (Fin n)]) : R⦃≤ 1⦄[X (Fin (n - 1))] :=
  ⟨(odd p).val.aeval
    (fun i ↦ if h : i = 0 then 0 else X (σ := Fin (n - 1)) ⟨i.val - 1, by omega⟩),
      by exact aeval_shift_mem_restrictDegree (odd p).val (odd p).property⟩

lemma even_and_odd_formula'
    (hchar : ¬CharP R 2)
  {p : R⦃≤ 1⦄[X (Fin n)]} :
  (even_pred p).val.aeval
    (fun i ↦ X (⟨i.val + 1, by omega⟩ : Fin n)) +
      (MvPolynomial.X 0) * (odd_pred p).val.aeval
        (fun i ↦ X (⟨i.val + 1, by omega⟩ : Fin n)) = p.val := by
  change
    (shiftDown (even p).val).aeval _ + X 0 * (shiftDown (odd p).val).aeval _ = p.val
  rw [shiftDown_shiftUp_eq, shiftDown_shiftUp_eq]
  rw [substNoX0_eq_self_of_even, substNoX0_eq_self_of_odd]
  exact even_and_odd_formula hchar

lemma even_and_odd_eval
    (hchar : ¬CharP R 2)
  {p : R⦃≤ 1⦄[X (Fin n)]}
  {α : R} :
  p.val.aeval
    (fun i ↦ if h : i = 0 then C α else (X ⟨i.val - 1, by omega⟩ :  R[X (Fin (n - 1))])) =
    (even_pred p).val + C α * (odd_pred p).val := by
  let evalAt : Fin n → R[X (Fin (n - 1))] := fun i ↦
    if h : i = 0 then C α else X ⟨i.val - 1, by omega⟩
  let shiftUp : Fin (n - 1) → R[X (Fin n)] := fun i ↦ X ⟨i.val + 1, by omega⟩
  have hcomp (q : R[X (Fin (n - 1))]) : (q.aeval shiftUp).aeval evalAt = q := by
    rw [MvPolynomial.comp_aeval_apply]
    have hvars : (fun i ↦ (shiftUp i).aeval evalAt) = fun i ↦ X i := by
      funext i
      simp [evalAt, shiftUp]
    rw [hvars, aeval_X_left_apply]
  change p.val.aeval evalAt = _
  rw [← even_and_odd_formula' hchar, map_add, map_mul, hcomp, hcomp]
  simp [evalAt]

noncomputable def shiftedPowAlgHom :
    MvPolynomial (Fin (n - 1)) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval fun j : Fin (n - 1) => Polynomial.X ^ (2 ^ (j.val + 1))

omit [NeZero n] in
open LinearMvExtension in
lemma shiftedPowAlgHom_eq_powAlgHom_comp_sq_x
    {p : MvPolynomial (Fin (n - 1)) R} :
  shiftedPowAlgHom p = (powAlgHom p).comp (Polynomial.X ^ 2) := by
  induction p using MvPolynomial.induction_on
    <;> aesop
      (add simp [shiftedPowAlgHom, powAlgHom])
      (add unsafe (by ring_nf))

omit [NeZero n] in
open LinearMvExtension in
private lemma powAlgHom_aeval_shift (q : MvPolynomial (Fin (n - 1)) R) :
  powAlgHom (q.aeval (fun i : Fin (n - 1) ↦
    (X (⟨i.val + 1, by omega⟩ : Fin n) : MvPolynomial (Fin n) R))) =
  shiftedPowAlgHom q := by
  induction q using MvPolynomial.induction_on
    <;> aesop (add simp [powAlgHom, shiftedPowAlgHom])

open LinearMvExtension in
lemma powAlgHom_eq_even_add_odd
    (hchar : ¬CharP R 2)
  {p : R⦃≤ 1⦄[X (Fin n)]} :
  powAlgHom p.val =
    shiftedPowAlgHom (even_pred p).val +
    Polynomial.X * shiftedPowAlgHom (odd_pred p).val := by
  conv_lhs => rw [←even_and_odd_formula' hchar]
  aesop
    (add simp [powAlgHom_aeval_shift, powAlgHom_aeval_shift])
    (add unsafe (by rw [powAlgHom]))

open LinearMvExtension in
lemma powAlgHom_eq_even_add_odd_powAlgHom
    (hchar : ¬CharP R 2)
  {p : R⦃≤ 1⦄[X (Fin n)]} :
  powAlgHom p.val =
    (powAlgHom (even_pred p).val).comp (Polynomial.X ^ 2) +
    Polynomial.X * (powAlgHom (odd_pred p).val).comp (Polynomial.X ^ 2) := by
  conv_lhs => rw [powAlgHom_eq_even_add_odd hchar]
  simp [shiftedPowAlgHom_eq_powAlgHom_comp_sq_x]

end MvPolynomial
