/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Bounds

/-! # ZOOK: bounds for instances over a field

Facts that instantiate the hypotheses of the soundness theorems of ZOOK [CFW26] on concrete codes
over a finite field.

## Main statements

* `lt_minRelHammingDistCode`: a code with two distinct codewords has relative minimum distance
  above every `δ` with `δ · |ι| < 1`.
* `lt_minRelHammingDistCode_range`: the same for the image of an injective encoding.
* `isZeroEvaderR_pow`, `isZeroEvaderM_pow`: the row and the column `(1, ρ, …, ρ^(n - 1))` are
  zero-evaders with error `(n - 1) / |F|`.
* `ϵ_mca_le_inv_card`: below the distance `1 / |ι|`, a code over a field that is closed under
  subtraction and scalars has mutual correlated agreement error at most `1 / |Ch|`.
* `ϵ_pil_le`: over a field, `ϵ_pil(Ch, 1, d) ≤ (d - 1) / |Ch|`.

## Correspondence with [CFW26]

* `isZeroEvaderR_pow`: Definition 3.5.
* `isZeroEvaderM_pow`: Definition 3.6.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Zook

open OracleComp
open scoped ENNReal RightActions
open Finset

/-- Two distinct words differ at one position at least, so a code with two distinct codewords has
relative minimum distance above every `δ` with `δ · |ι| < 1`. -/
theorem lt_minRelHammingDistCode {ι A : Type} [Fintype ι] [Nonempty ι] [DecidableEq A]
    (C : Set (ι → A)) {u v : ι → A} (h_u : u ∈ C) (h_v : v ∈ C) (h_ne : u ≠ v) {δ : ℝ}
    (h_δ : δ * Fintype.card ι < 1) : δ < (Code.minRelHammingDistCode C : ℝ) := by
  have h : (Code.possibleRelHammingDists C).Nonempty :=
    ⟨Code.relHammingDist u v, (u, v), ⟨h_u, h_v, h_ne⟩, rfl⟩
  obtain ⟨p, ⟨-, -, h_p⟩, h_q⟩ := Code.minRelHammingDistCode_mem h
  rw [← h_q, Code.relHammingDist]
  have h_pos : (1 : ℝ) ≤ hammingDist p.1 p.2 := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hammingDist_ne_zero.mpr h_p)
  have h_card : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [lt_div_iff₀ h_card]
  linarith

/-- The image of an injective encoding with two distinct messages has relative minimum distance
above every `δ` with `δ · |ι| < 1`. -/
theorem lt_minRelHammingDistCode_range {ι A X : Type} [Fintype ι] [Nonempty ι] [DecidableEq A]
    (f : X → ι → A) (h_inj : Function.Injective f) {x y : X} (h_ne : x ≠ y) {δ : ℝ}
    (h_δ : δ * Fintype.card ι < 1) : δ < (Code.minRelHammingDistCode (Set.range f) : ℝ) :=
  lt_minRelHammingDistCode _ (Set.mem_range_self x) (Set.mem_range_self y) (h_inj.ne h_ne) h_δ

section Field

variable {F : Type} [Field F]

/-- The polynomial with a nonzero vector of `n` coefficients has at most `n - 1` roots. -/
theorem card_filter_sum_pow_eq_zero_le [Fintype F] [DecidableEq F] {n : ℕ} (v : Fin n → F)
    (h_v : v ≠ 0) :
    (univ.filter fun ρ : F ↦ ∑ i, ρ ^ i.val * v i = 0).card ≤ n - 1 := by
  let P : Polynomial F := ∑ i, Polynomial.C (v i) * Polynomial.X ^ i.val
  have h_P : P ≠ 0 := by
    intro h_0
    refine h_v (funext fun i ↦ ?_)
    have := congrArg (fun q ↦ q.coeff i.val) h_0
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this
  have h_deg : P.natDegree ≤ n - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt i.isLt)
  refine le_trans (card_le_card fun ρ h_ρ ↦ ?_) ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' P).trans h_deg))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots h_P, Polynomial.IsRoot.def]
  have := (mem_filter.mp h_ρ).2
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← this]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The row `(1, ρ, …, ρ^(n - 1))` at a uniform point `ρ` of a finite field is a zero-evader over
the field with error `(n - 1) / |F|`. -/
theorem isZeroEvaderR_pow [Fintype F] [SampleableType F] (n : ℕ) :
    IsZeroEvaderR F (fun ρ : F ↦ (Matrix.of fun (_ : Fin 1) (j : Fin n) ↦ ρ ^ j.val))
      (((n - 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  classical
  intro v h_v
  rw [SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (le_trans (card_le_card fun ρ h_ρ ↦ ?_)
    (card_filter_sum_pow_eq_zero_le v h_v))) _
  have := congrFun (mem_filter.mp h_ρ).2 0
  exact mem_filter.mpr ⟨mem_univ _, by simpa [lcMatVec, innerProd] using this⟩

/-- The column `(1, ρ, …, ρ^(n - 1))` at a uniform point `ρ` of a finite field is a zero-evader
over the field as a module with error `(n - 1) / |F|`. -/
theorem isZeroEvaderM_pow [Fintype F] [SampleableType F] (n : ℕ) :
    IsZeroEvaderM F (fun ρ : F ↦ (Matrix.of fun (j : Fin n) (_ : Fin 1) ↦ ρ ^ j.val))
      (((n - 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  classical
  intro v h_v
  rw [SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (le_trans (card_le_card fun ρ h_ρ ↦ ?_)
    (card_filter_sum_pow_eq_zero_le v h_v))) _
  have := congrFun (mem_filter.mp h_ρ).2 0
  exact mem_filter.mpr ⟨mem_univ _, by
    simpa [lcVecMat, Fintype.linearCombination_apply, mul_comm] using this⟩

/-- Below the distance `1 / |ι|` a word is close to a codeword only when it is one. For a code
closed under subtraction and scalars, at most one combination `f₀ + f₁ · γ` is then a codeword
unless both words are, so the mutual correlated agreement error is at most `1 / |Ch|`. -/
theorem ϵ_mca_le_inv_card {ι A : Type} [Fintype ι] [AddCommGroup A] [Module Fᵐᵒᵖ A]
    (Ch : Set F) [SampleableType Ch] [Fintype Ch] (C : Set (ι → A))
    (h_sub : ∀ u ∈ C, ∀ v ∈ C, u - v ∈ C) (h_smul : ∀ (c : F), ∀ u ∈ C, u <• c ∈ C)
    {δ : ℝ} (h_δ : δ * Fintype.card ι < 1) :
    ϵ_mca Ch C δ ≤ 1 / Fintype.card Ch := by
  classical
  refine iSup_le fun f ↦ ?_
  rw [SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right ?_ _
  have h_full (T : Finset ι) (h_T : (1 - δ) * Fintype.card ι ≤ T.card) : T = univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm T.card_le_univ ?_)
    have : (Fintype.card ι : ℝ) < T.card + 1 := by linarith
    have : Fintype.card ι < T.card + 1 := by exact_mod_cast this
    omega
  suffices h : (univ.filter fun γ : Ch ↦ ∃ S : Finset ι,
      (1 - δ) * Fintype.card ι ≤ S.card ∧
      (∃ u ∈ C, ∀ x ∈ S, f 0 x + f 1 x <• (γ : F) = u x) ∧
      (∃ i, ∀ u ∈ C, ∃ x ∈ S, f i x ≠ u x)).card ≤ 1 by exact_mod_cast h
  refine Finset.card_le_one.mpr fun γ h_γ γ' h_γ' ↦ ?_
  by_contra h_ne
  obtain ⟨S, h_S, ⟨u, h_u, h_Su⟩, i, h_bad⟩ := (mem_filter.mp h_γ).2
  obtain ⟨S', h_S', ⟨u', h_u', h_Su'⟩, -⟩ := (mem_filter.mp h_γ').2
  obtain rfl := h_full S h_S
  obtain rfl := h_full S' h_S'
  have h_eq : u = f 0 + f 1 <• (γ : F) := funext fun x ↦ (h_Su x (mem_univ x)).symm
  have h_eq' : u' = f 0 + f 1 <• (γ' : F) := funext fun x ↦ (h_Su' x (mem_univ x)).symm
  have h_c : (γ : F) - γ' ≠ 0 := sub_ne_zero.mpr fun h ↦ h_ne (Subtype.ext h)
  have h_1 : f 1 ∈ C := by
    have h := h_smul ((γ : F) - γ')⁻¹ _ (h_sub u h_u u' h_u')
    have h_d : u - u' = f 1 <• ((γ : F) - γ') := by
      rw [h_eq, h_eq', MulOpposite.op_sub, sub_smul]; abel
    rwa [h_d, smul_smul, ← MulOpposite.op_mul, mul_inv_cancel₀ h_c, MulOpposite.op_one,
      one_smul] at h
  have h_0 : f 0 ∈ C := by
    have h := h_sub u h_u _ (h_smul (γ : F) _ h_1)
    rwa [h_eq, add_sub_cancel_right] at h
  have h_i : f i ∈ C := by fin_cases i <;> assumption
  obtain ⟨x, -, h_x⟩ := h_bad _ h_i
  exact h_x rfl

/-- A nonzero polynomial over a field in one variable of degree below `d` vanishes at a uniform
challenge with probability at most `(d - 1) / |Ch|`. -/
theorem ϵ_pil_le [Finite F] (Ch : Set F) [SampleableType Ch] [Fintype Ch] (d : ℕ) :
    ϵ_pil F Ch 1 d ≤ ((d - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ch := by
  classical
  have := Fintype.ofFinite F
  refine iSup₂_le fun P h_P ↦ ?_
  have h_eval (τ : Fin 1 → Ch) :
      eval P (fun j ↦ (τ j : F)) = ∑ i : Fin d, (τ 0 : F) ^ i.val * P fun _ ↦ i := by
    unfold eval
    rw [← (Equiv.funUnique (Fin 1) (Fin d)).symm.sum_comp]
    simp only [show List.finRange 1 = [0] from rfl, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_i : (Equiv.funUnique (Fin 1) (Fin d)).symm i = fun _ ↦ i :=
      funext fun j ↦ by rw [Subsingleton.elim j default]; rfl
    rw [h_i]
    exact mul_comm _ _
  simp only [h_eval]
  rw [prEvent_uniformSample_fin_one Ch fun ε ↦ ∑ i : Fin d, (ε : F) ^ i.val * P (fun _ ↦ i) = 0,
    SampleableType.prEvent_uniformSample]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
  refine le_trans ?_ (card_filter_sum_pow_eq_zero_le (fun i ↦ P fun _ ↦ i) fun h_0 ↦
    h_P (funext fun e ↦ by
      have := congrFun h_0 (e 0)
      rwa [show (fun _ ↦ e 0) = e from funext fun j ↦ by rw [Subsingleton.elim j 0]] at this))
  refine Finset.card_le_card_of_injOn (fun ε ↦ (ε : F)) (fun ε h_ε ↦ ?_)
    (Subtype.val_injective.injOn)
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h_ε).2⟩

end Field

end Zook
