/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.FoldingRound.Affine
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Multiplication by `X` in the novel polynomial basis

This module defines `Whir.MulX.novelBasis`, multiplication by `X` on row messages written in the
novel polynomial basis of [LCH14], and states that it matches the product encoding
`Whir.ProductEncoding.novelBasis` (`Whir.MulX.novelBasis_spec`). The affine folding rounds of
`ArkLib.ProofSystem.Whir.FoldingRound.Affine` need such a shift: the folded row
`G + (α + β X) F` multiplies the even row by `X`.

The novel basis of `2 ^ c` polynomials is `X_w = ∏ l, Ŵ_l ^ (w_l)`, where `w_l` is bit `l` of
`w` and `Ŵ_l` is the normalized subspace polynomial of the basis `β`
(`AdditiveNTT.Coset.normalized`). Write `W_l` for the subspace polynomial
(`AdditiveNTT.Coset.vanishing`) and `w_l = W_l (β l)`. In characteristic two `W_l` is additive,
so `W_{l+1} (x) = W_l (x) (W_l (x) + w_l)`. Dividing by `w_l²` gives the product rule

  `Ŵ_l² = Ŵ_l + a_l Ŵ_{l+1}`, with `a_l = w_{l+1} / w_l²` (`MulX.novelBasisRatio β l`).

Since `W_0 (x) = x` and `w_0 = β 0`, the variable is `X = β 0 · Ŵ_0`. Multiplying `X_w` by
`Ŵ_l` sets bit `l` of `w` if it is clear. If it is set, the product rule gives `X_w` plus `a_l`
times the product of `Ŵ_{l+1}` with `X_{w - 2 ^ l}`. So `X · X_w` is a sum over the trailing
ones of `w`: with `t` trailing ones,

  `X · X_w = β 0 · (∑ s < t, (∏ r < s, a_r) X_{w - (2 ^ s - 1)} + (∏ r < t, a_r) X_{w + 1})`.

`MulX.novelBasisMulWTerms` computes these terms, and `MulX.novelBasisMatrix` collects them into
the matrix of the shift on `2 ^ c` coefficients. The top term `X_{w + 1}` falls outside the
message for `w = 2 ^ c - 1` and is dropped, as `MulX.Spec` allows.

[LCH14] defines the basis but does not state this product rule. Annex D of the leanVM
specification at commit `c2212e53be` (`doc/leanvm/body/d-novel-basis.tex`, Lemma `lem:mulx`)
states the product as a row formula: coefficient `0` of `X H` is zero, and coefficient `c ≥ 1`,
where `c` has `s` trailing zeros, is `(∏ r < s, a_r) (h_{c-1} + h_{c+2^s-1})`, with `h_i = 0` past
the message. Reading the sum above by coefficient gives the same formula times `β 0`.

## Main definitions

* `Whir.MulX.novelBasisRatio`: the ratio `a_l = w_{l+1} / w_l²` of the product rule.
* `Whir.MulX.novelBasisMulWTerms`: the terms of `Ŵ_l · X_w` in the novel basis.
* `Whir.MulX.novelBasisColumn`: the terms of `X · X_w` in the novel basis.
* `Whir.MulX.novelBasisMatrix`: the matrix of multiplication by `X` on `2 ^ c` coefficients.
* `Whir.MulX.novelBasis`: the shift, a computable linear map.

## Main statements

* `Whir.MulX.novelBasis_mulX_apply`: the shift is the product with `novelBasisMatrix`.
* `Whir.MulX.novelBasis_spec`: in characteristic two, for an independent basis `β`, the shift
  matches the encoding `ProductEncoding.novelBasis dom c β hβ`.

## References

* [Lin, S.-J., Chung, W.-H., and Han, Y. S., *Novel polynomial basis and its application to
    Reed–Solomon erasure codes*][LCH14]
* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace Whir

open AdditiveNTT.Coset

variable {F : Type*} [Field F]

namespace MulX

/-- **The ratio of the product rule** `Ŵ_l² = Ŵ_l + a_l Ŵ_{l+1}` of the novel basis:
`a_l = W_{l+1} (β (l + 1)) / W_l (β l) ²`. -/
def novelBasisRatio (β : ℕ → F) (l : ℕ) : F :=
  vanishing β (l + 1) (β (l + 1)) / vanishing β l (β l) ^ 2

/-- **The terms of `Ŵ_l · X_w`** in the novel basis, as pairs of an index and a coefficient. If
bit `l` of `w` is clear, the product is `X_{w + 2 ^ l}`. If it is set, the product rule gives
`X_w` plus `a_l` times the terms of `Ŵ_{l+1} · X_{w - 2 ^ l}`. The first argument bounds the
recursion. With no fuel left the result is `X_{w + 2 ^ l}`, which is the product whenever bit `l`
of `w` is clear, so fuel `c` is enough for every `w < 2 ^ c`. -/
def novelBasisMulWTerms (β : ℕ → F) : (fuel l w : ℕ) → List (ℕ × F)
  | 0, l, w => [(w + 2 ^ l, 1)]
  | fuel + 1, l, w =>
    if w.testBit l then
      (w, 1) :: (novelBasisMulWTerms β fuel (l + 1) (w - 2 ^ l)).map
        fun p => (p.1, novelBasisRatio β l * p.2)
    else [(w + 2 ^ l, 1)]

/-- **The terms of `X · X_w`** in the novel basis of `2 ^ c` polynomials: `X = β 0 · Ŵ_0`, so
they are the terms of `Ŵ_0 · X_w` scaled by `β 0`. The top index is `w + 1`. -/
def novelBasisColumn (β : ℕ → F) (c w : ℕ) : List (ℕ × F) :=
  (novelBasisMulWTerms β c 0 w).map fun p => (p.1, β 0 * p.2)

/-- **The matrix of multiplication by `X`** on `2 ^ c` novel-basis coefficients: entry `(i, w)`
is the coefficient of `X_i` in `X · X_w`. The term of index `2 ^ c` in the column of
`w = 2 ^ c - 1` has no row and is dropped. -/
def novelBasisMatrix (c : ℕ) (β : ℕ → F) : Matrix (Fin (2 ^ c)) (Fin (2 ^ c)) F :=
  fun i w => (((novelBasisColumn β c w.val).filter fun p => p.1 == i.val).map Prod.snd).sum

/-- **Multiplication by `X` in the novel basis** of the basis `β`, on `2 ^ c` coefficients. The
coefficient vector of `X · p` is `novelBasisMatrix c β` times that of `p`. The top term of
`X · X_{2 ^ c - 1}` is dropped. -/
def novelBasis (c : ℕ) (β : ℕ → F) : MulX F c where
  mulX := Matrix.mulVecLin (novelBasisMatrix c β)

/-- The shift of the novel basis is the product with `novelBasisMatrix`. -/
theorem novelBasis_mulX_apply (c : ℕ) (β : ℕ → F) (m : Fin (2 ^ c) → F) :
    (novelBasis c β).mulX m = (novelBasisMatrix c β).mulVec m :=
  rfl

open Finset

/-- Setting a clear bit leaves all other bits unchanged. -/
private theorem testBit_set_clear {w l j : ℕ} (hw : w.testBit l = false) (hj : j ≠ l) :
    (w + 2 ^ l).testBit j = w.testBit j := by
  rcases lt_or_gt_of_ne hj with h | h
  · rw [add_comm, Nat.testBit_two_pow_add_gt h]
  · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hw
    rw [show j = (j - l - 1 + 1) + l by omega, Nat.testBit_add, Nat.testBit_add w,
      Nat.add_div_right _ (Nat.two_pow_pos l), Nat.testBit_add_one, Nat.testBit_add_one]
    rw [show (w / 2 ^ l + 1) / 2 = w / 2 ^ l / 2 by omega]

/-- Setting bit `l` inserts the factor `Ŵ_l` into the novel basis product. -/
private theorem novel_set_clear (β : ℕ → F) {c w l : ℕ} (hl : l < c)
    (hw : w.testBit l = false) (x : F) :
    novel β c (w + 2 ^ l) x = normalized β l x * novel β c w x := by
  have h := mem_range.mpr hl
  unfold novel
  rw [← mul_prod_erase _ _ h, ← mul_prod_erase (range c)
    (fun j => if w.testBit j then normalized β j x else 1) h]
  simp only [Nat.add_comm w, Nat.testBit_two_pow_add_eq, hw, Bool.not_false, ↓reduceIte,
    Bool.false_eq_true, one_mul]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Nat.add_comm _ w, testBit_set_clear hw (mem_erase.mp hj).1]

/-- Squaring a normalized subspace polynomial gives a linear combination of it and the next. -/
private theorem normalized_sq [CharP F 2] {β : ℕ → F} {c l : ℕ} (hβ : Independent β c)
    (hl : l + 1 < c) (x : F) :
    normalized β l x ^ 2 =
      normalized β l x + novelBasisRatio β l * normalized β (l + 1) x := by
  have h₀ := vanishing_basis_ne_zero β hβ (show l < c by omega)
  have h₁ := vanishing_basis_ne_zero β hβ hl
  rw [add_comm, ← CharTwo.sub_eq_add, eq_sub_iff_add_eq]
  unfold normalized novelBasisRatio
  field_simp
  rw [vanishing_succ' β l x]

/-- Each term of the product has index at most `w + 2 ^ l`. -/
private theorem terms_bound (β : ℕ → F) (fuel l w : ℕ) (p : ℕ × F)
    (hp : p ∈ novelBasisMulWTerms β fuel l w) : p.1 ≤ w + 2 ^ l := by
  induction fuel generalizing l w p with
  | zero =>
    simp only [novelBasisMulWTerms, List.mem_singleton] at hp
    exact hp ▸ le_rfl
  | succ fuel ih =>
    rw [novelBasisMulWTerms] at hp
    split at hp
    next hw =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.le_add_right _ _
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have h := ih _ _ _ hq
      rw [pow_succ] at h
      have := Nat.ge_two_pow_of_testBit hw
      exact h.trans (by omega)
    next =>
      simp only [List.mem_singleton] at hp
      exact hp ▸ le_rfl

/-- Scaling the coefficients scales the value of a list of terms. -/
private theorem sum_scaled (ps : List (ℕ × F)) (a : F) (f : ℕ → F) :
    ((ps.map fun p => (p.1, a * p.2)).map fun p => p.2 * f p.1).sum =
      a * (ps.map fun p => p.2 * f p.1).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.sum_cons, ih, mul_add, mul_assoc]

/-- When the product fits, the terms evaluate to `Ŵ_l · X_w`. -/
private theorem terms_eval [CharP F 2] {β : ℕ → F} {c : ℕ} (hβ : Independent β c)
    (fuel l w : ℕ) (hf : fuel + l = c) (hw : w + 2 ^ l < 2 ^ c) (x : F) :
    ((novelBasisMulWTerms β fuel l w).map fun p => p.2 * novel β c p.1 x).sum =
      normalized β l x * novel β c w x := by
  have hl : l < c := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  induction fuel generalizing l w with
  | zero => omega
  | succ fuel ih =>
    rw [novelBasisMulWTerms]
    split
    next hbit =>
      have hw' : w - 2 ^ l + 2 ^ (l + 1) < 2 ^ c := by
        have := Nat.ge_two_pow_of_testBit hbit
        rw [pow_succ]
        omega
      have hl' : l + 1 < c := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        omega
      have he : 2 ^ l + (w - 2 ^ l) = w :=
        Nat.add_sub_of_le (Nat.ge_two_pow_of_testBit hbit)
      have hb : (w - 2 ^ l).testBit l = false := by
        have ht := Nat.testBit_two_pow_add_eq (w - 2 ^ l) l
        rw [he, hbit] at ht
        simpa using ht.symm
      have hn := novel_set_clear β hl hb x
      rw [Nat.add_comm, he] at hn
      rw [List.map_cons, List.sum_cons, one_mul, sum_scaled _ _ (fun j => novel β c j x)]
      rw [ih (l + 1) (w - 2 ^ l) (by omega) hw' hl', hn,
        ← mul_assoc (normalized β l x), ← sq, normalized_sq hβ hl' x]
      ring
    next hbit =>
      simp [novel_set_clear β hl (Bool.eq_false_iff.mpr hbit) x]

/-- The column for `X · X_w` has no terms above index `w + 1`. -/
private theorem column_bound (β : ℕ → F) (c w : ℕ) (p : ℕ × F)
    (hp : p ∈ novelBasisColumn β c w) : p.1 ≤ w + 1 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  simpa using terms_bound β c 0 w q hq

/-- Grouping terms by index preserves their value when every index fits in the vector. -/
private theorem sum_grouped (n : ℕ) (f : ℕ → F) (ps : List (ℕ × F))
    (hp : ∀ p ∈ ps, p.1 < n) :
    (∑ i : Fin n, f i * ((ps.filter fun p => p.1 == i.val).map Prod.snd).sum) =
      (ps.map fun p => p.2 * f p.1).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hi := hp p List.mem_cons_self
    let k : Fin n := ⟨p.1, hi⟩
    rw [List.map_cons, List.sum_cons, ← ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    have hs : p.2 * f p.1 = ∑ i : Fin n, if k = i then p.2 * f i else 0 := by
      simp [k]
    rw [hs, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : k = i
    · subst i
      simp [k, mul_add, mul_comm]
    · have hne : p.1 ≠ i.val := fun e => h (Fin.ext e)
      simp [h, hne]

/-- A column with space for the leading term evaluates to `x · X_w(x)`. -/
private theorem column_eval [CharP F 2] {β : ℕ → F} {c : ℕ} (hβ : Independent β c)
    (w : Fin (2 ^ c)) (hw : w.val + 1 < 2 ^ c) (x : F) :
    (∑ i : Fin (2 ^ c), novel β c i x * novelBasisMatrix c β i w) =
      x * novel β c w x := by
  unfold novelBasisMatrix
  rw [sum_grouped _ (fun i => novel β c i x) _ (fun p hp =>
    (column_bound β c w p hp).trans_lt hw)]
  rw [novelBasisColumn, sum_scaled _ _ (fun j => novel β c j x)]
  rw [terms_eval hβ c 0 w (by omega) (by simpa using hw) x, ← mul_assoc]
  have hc : 0 < c := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hw
  have hn : β 0 ≠ 0 := by simpa using vanishing_basis_ne_zero β hβ hc
  simp only [normalized, vanishing_zero]
  field_simp

/-- The novel-basis encoder is the finite sum of the weighted message coefficients. -/
private theorem enc_sum {ι : Type*} (dom : ι ↪ F) {c : ℕ} {β : ℕ → F}
    (hβ : Independent β c) (m : Fin (2 ^ c) → F) (x : ι) :
    (ProductEncoding.novelBasis dom c β hβ).toEvaluableCode.enc m x =
      ∑ i, novel β c i.val (dom x) * m i := by
  rw [ProductEncoding.novelBasis_enc_apply, novelEval, ← Fin.sum_univ_eq_sum_range]
  simp

/-- **The shift of the novel basis matches the novel-basis encoding.** In characteristic two, for
a basis `β` whose first `c` elements are independent, `MulX.novelBasis c β` satisfies
`MulX.Spec` for `ProductEncoding.novelBasis dom c β hβ` on every domain `dom`: it keeps a
message with room to grow within one more coefficient, and multiplies its encoding by the domain
point. -/
theorem novelBasis_spec [CharP F 2] {ι : Type*} (dom : ι ↪ F) (c : ℕ) (β : ℕ → F)
    (hβ : Independent β c) :
    (novelBasis c β).Spec (ProductEncoding.novelBasis dom c β hβ) := by
  intro D m hD hm
  rw [novelBasis_mulX_apply]
  constructor
  · intro i hi
    unfold Matrix.mulVec dotProduct
    refine sum_eq_zero fun w _ => ?_
    by_cases hw : D ≤ w.val
    · rw [hm w hw, mul_zero]
    have he : ((novelBasisColumn β c w).filter fun p => p.1 == i.val) = [] := by
      refine List.filter_eq_nil_iff.mpr fun p hp => ?_
      have := column_bound β c w p hp
      simp only [beq_iff_eq]
      omega
    simp [novelBasisMatrix, he]
  · intro x
    rw [enc_sum, enc_sum]
    change dom x * _ = _
    simp only [Matrix.mulVec, dotProduct, mul_sum]
    rw [sum_comm (s := univ) (t := univ)]
    refine sum_congr rfl fun w _ => ?_
    simp only [← mul_assoc, ← sum_mul]
    by_cases hw : D ≤ w.val
    · simp [hm w hw]
    rw [column_eval hβ w (by omega)]

end MulX

end Whir
