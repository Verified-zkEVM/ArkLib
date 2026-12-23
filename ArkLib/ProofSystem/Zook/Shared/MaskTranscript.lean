/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.Fold
public import ArkLib.ProofSystem.Zook.Shared.MaskSumcheck

/-! # ZOOK: the sumcheck transcript of the mask polynomial

Lemma 6.2 of [CFW26], item 2, for the mask polynomial `U_{σ,m}` of Definition 6.1 with masking
degree `dₛ = d + 2`.

Fixing the first variable of `ŝ` to `x` gives the polynomial `ŝ` of the mask `maskFix σ x`
(`s_hat_cons`). The mask polynomial with a prefix of fixed variables is `maskPolyAt`: the weights
`g` hold the power sums of the prefix. Its sums over the hypercube are computed by
`Shared/MaskSumcheck.lean` from the columns `maskCols m σ`.

## Main statements

* `sum_maskPolyAt`, `eval_maskRoundPoly_maskCols`: the total and the round polynomials computed
  from the columns are the sums of the mask polynomial over the hypercube.
* `exists_mask_of_consistent`: if `m` generates `M`, every consistent transcript is the transcript
  of some mask.

## Correspondence with [CFW26]

* `foldRows_s_b`: Lemma 6.2, item 1, for one fold. After `k` folds the table has the single entry
  `∑ᵢ σᵢ · γᵢ₊₁ ⋯ γₖ` of the lemma.
* `U_eq_maskPolyAt`: Definition 6.1.
* `sum_maskPolyAt`, `eval_maskRoundPoly_maskCols`: Lemma 6.2.
* `exists_mask_of_consistent`: Lemma 6.2, item 2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

variable {R M : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {k dₘ dₛ d : ℕ}

/-- The mask after the first variable is fixed to `x`: `(σ₁ + σ₀ · x, σ₂, …)`. -/
def maskFix (σ : Mask R (k + 1) dₘ dₛ) (x : R) : Mask R k dₘ dₛ :=
  fun i ue ↦ σ i.succ ue + if i = 0 then σ 0 ue * x else 0

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] in
/-- Fixing the first variable of `ŝ` gives the polynomial `ŝ` of the fixed mask. -/
theorem s_hat_cons (σ : Mask R (k + 1) dₘ dₛ) (x : R) (X : Fin k → R) :
    s_hat σ (Fin.cons x X : Fin (k + 1) → R) = s_hat (maskFix σ x) X := by
  funext ue
  have h_zero : (((List.finRange (k + 1)).filter fun j ↦ (0 : Fin (k + 2)).val ≤ j.val).map
      (Fin.cons x X : Fin (k + 1) → R)).prod =
      x * (((List.finRange k).filter fun j ↦ (0 : Fin (k + 1)).val ≤ j.val).map X).prod := by
    simp [List.finRange_succ, List.filter_map, Function.comp_def]
  have h_succ (i : Fin (k + 1)) :
      (((List.finRange (k + 1)).filter fun j ↦ i.succ.val ≤ j.val).map
        (Fin.cons x X : Fin (k + 1) → R)).prod =
      (((List.finRange k).filter fun j ↦ i.val ≤ j.val).map X).prod := by
    have h_lt (j : Fin k) : i < j.succ ↔ i.val ≤ j.val := by
      rw [Fin.lt_def, Fin.val_succ, Nat.lt_succ_iff]
    simp [List.finRange_succ, List.filter_map, Function.comp_def, h_lt]
  simp only [s_hat, maskFix, Fin.sum_univ_succ (n := k + 1), h_zero, h_succ, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]
  abel

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] in
/-- **The fold of the masks of the rows.** Folding the table of the masks `s_b(σ)` at a central `x`
gives the table of the masks of `maskFix σ x`. -/
theorem foldRows_s_b (σ : Mask R (k + 1) dₘ dₛ) (x : R) (h_x : ∀ y, Commute x y) :
    foldRows (fun b ↦ s_b σ b) x = fun c ↦ s_b (maskFix σ x) c := by
  funext c ue
  have h_fix (y : R) : s_hat (maskFix σ y) (c : Fin k → R) ue =
      ∑ i : Fin (k + 1), σ i.succ ue *
          (((List.finRange k).filter fun j ↦ i.val ≤ j.val).map (c : Fin k → R)).prod +
        σ 0 ue * y *
          (((List.finRange k).filter fun j ↦ (0 : Fin (k + 1)).val ≤ j.val).map
            (c : Fin k → R)).prod := by
    simp only [s_hat, maskFix, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [foldRows, s_b, coe_cons, s_hat_cons, h_fix, Fin.val_zero, Nat.cast_zero,
    Fin.val_one, Nat.cast_one, mul_zero, zero_mul, add_zero, mul_one]
  rw [mul_assoc (σ 0 ue) x, (h_x _).eq, ← mul_assoc]
  noncomm_ring

/-- The columns of a mask: `A e i = ∑ᵤ mᵤ · σᵢᵤₑ`. -/
def maskCols (m : Fin dₘ → M) (σ : Mask R k dₘ (d + 2)) : Fin (d + 1) → Fin (k + 1) → M :=
  fun e i ↦ ∑ u, m u <• σ i (finProdFinEquiv (u, e))

theorem maskCols_add (m : Fin dₘ → M) (σ σ' : Mask R k dₘ (d + 2)) :
    maskCols m (σ + σ') = maskCols m σ + maskCols m σ' := by
  funext e i
  simp [maskCols, add_smul, Finset.sum_add_distrib]

theorem maskCols_maskFix (m : Fin dₘ → M) (σ : Mask R (k + 1) dₘ (d + 2)) (x : R) :
    maskCols m (maskFix σ x) = fixCols (maskCols m σ) x := by
  funext e i
  by_cases h_i : i = 0
  · simp [maskCols, maskFix, fixCols, h_i, Fin.tail, add_smul, Finset.sum_add_distrib,
      Finset.smul_sum, smul_smul]
  · simp [maskCols, maskFix, fixCols, h_i, Fin.tail]

/-- If `m` generates `M`, every family of columns is the family of columns of a mask. -/
theorem maskCols_surjective {m : Fin dₘ → M}
    (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ) :
    Function.Surjective (maskCols (R := R) (k := k) (d := d) m) := by
  intro A
  choose c h_c using fun (e : Fin (d + 1)) (i : Fin (k + 1)) ↦ h_m (A e i)
  refine ⟨fun i ue ↦ c (finProdFinEquiv.symm ue).2 i (finProdFinEquiv.symm ue).1, ?_⟩
  funext e i
  simp [maskCols, h_c]

/-- The mask polynomial after a prefix of its variables is fixed. The weight `g e` is the sum of
the `(e + 1)`-th powers of the prefix, and `X` holds the other variables. -/
def maskPolyAt (σ : Mask R k dₘ (d + 2)) (m : Fin dₘ → M) (g : Fin d → R) (X : Fin k → R) : M :=
  ∑ u, m u <• ∑ e : Fin (d + 1), s_hat σ X (finProdFinEquiv (u, e)) *
    (Fin.cases 1 (fun e' ↦ g e' + ∑ j, X j ^ (e'.val + 1)) e : R)

/-- The mask polynomial `U_{σ,m}` is `maskPolyAt` at the weights `0`, those of the empty prefix. -/
theorem U_eq_maskPolyAt (σ : Mask R k dₘ (d + 2)) (m : Fin dₘ → M) (X : Fin k → R) :
    U σ m X = maskPolyAt σ m 0 X := by
  unfold U maskPolyAt
  refine Finset.sum_congr rfl fun u _ ↦
    congrArg (fun c : R ↦ m u <• c) (Finset.sum_congr rfl fun e _ ↦ ?_)
  congr 1
  induction e using Fin.cases with
  | zero => simp [pow_e]
  | succ e' => simp [pow_e]

/-- Fixing the first variable of the mask polynomial: the mask is fixed and the weights gain the
powers of the value. -/
theorem maskPolyAt_cons (σ : Mask R (k + 1) dₘ (d + 2)) (m : Fin dₘ → M) (g : Fin d → R) (x : R)
    (X : Fin k → R) :
    maskPolyAt σ m g (Fin.cons x X : Fin (k + 1) → R) =
      maskPolyAt (maskFix σ x) m (nextWeights g x) X := by
  unfold maskPolyAt
  rw [s_hat_cons]
  refine Finset.sum_congr rfl fun u _ ↦
    congrArg (fun c : R ↦ m u <• c) (Finset.sum_congr rfl fun e _ ↦ ?_)
  congr 1
  induction e using Fin.cases with
  | zero => simp
  | succ e' => simp [nextWeights, Fin.sum_univ_succ, add_assoc]

/-- **The total of the mask polynomial**: the total computed from the columns is the sum of the mask
polynomial over the hypercube. -/
theorem sum_maskPolyAt (m : Fin dₘ → M) : ∀ (k : ℕ) (σ : Mask R k dₘ (d + 2)) (g : Fin d → R),
    ∑ b : BHypercube k, maskPolyAt σ m g (b : Fin k → R) = maskTotal k (maskCols m σ) g
  | 0, σ, g => by
    rw [Fintype.sum_subsingleton _ (Fin.elim0 : BHypercube 0)]
    simp only [maskPolyAt, s_hat, maskTotal, maskSum, maskWeightSum, maskCols,
      Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, mul_one, List.finRange_zero, List.filter_nil, List.map_nil,
      List.prod_nil, Finset.smul_sum, smul_smul]
    have h_sum (c : M) (f : Fin d → R) : c <• ∑ i, f i = ∑ i, c <• f i := by
      change MulOpposite.opAddEquiv (∑ i, f i) • c = _
      rw [map_sum, Finset.sum_smul]
      rfl
    simp only [MulOpposite.op_add, add_smul, Finset.sum_add_distrib, h_sum, MulOpposite.op_mul]
    rw [Finset.sum_comm]
  | k + 1, σ, g => by
    rw [← (Fin.consEquiv fun _ ↦ Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, coe_cons, maskPolyAt_cons, sum_maskPolyAt m k,
      maskCols_maskFix, Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one]
    exact (maskTotal_succ _ _).symm

/-- **The round polynomial of the mask polynomial**: at a central `x`, the round polynomial computed
from the columns is the sum of the mask polynomial over the hypercube, with its first variable fixed
to `x`. -/
theorem eval_maskRoundPoly_maskCols (m : Fin dₘ → M) (σ : Mask R (k + 1) dₘ (d + 2))
    (g : Fin d → R) (x : R) (h_x : ∀ y, Commute x y) :
    UniPoly.eval (maskRoundPoly k (maskCols m σ) g) x =
      ∑ b : BHypercube k, maskPolyAt σ m g (Fin.cons x (b : Fin k → R) : Fin (k + 1) → R) := by
  rw [eval_maskRoundPoly _ _ _ h_x, ← maskCols_maskFix, ← sum_maskPolyAt]
  exact Finset.sum_congr rfl fun b _ ↦ (maskPolyAt_cons σ m g x _).symm

/-- **Every consistent transcript is the transcript of a mask.** If `m` generates `M` and the
challenges are central, the map from masks to sumcheck transcripts of the mask polynomial is onto
the consistent transcripts. -/
theorem exists_mask_of_consistent {m : Fin dₘ → M}
    (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ) (g : Fin d → R) (γ : Fin k → R)
    (h_γ : ∀ i y, Commute (γ i) y) (μ : M) (h : Fin k → UniPoly M (d + 2))
    (h_cons : Consistent k γ μ h) :
    ∃ σ : Mask R k dₘ (d + 2),
      maskTotal k (maskCols m σ) g = μ ∧ maskRounds k (maskCols m σ) g γ = h := by
  obtain ⟨A, h_A⟩ := exists_maskRounds_eq k g γ h_γ μ h h_cons
  obtain ⟨σ, rfl⟩ := maskCols_surjective (k := k) (d := d) h_m A
  exact ⟨σ, h_A⟩

end Zook


end Whir
