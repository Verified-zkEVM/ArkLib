/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.MaskTranscript

/-! # ZOOK: the honest round polynomials of the mask polynomial

Construction 6.4 of [CFW26] reads the randomness of the interleaved code as a mask `σ` and the
seeds of the rows: the mask of the row `b` is `s_b(σ)`. The honest prover sends the mask sum
`∑_b U_{σ,m}(b)` and, in every round, the round polynomial of the mask polynomial `U_{σ,m}` with
the challenges so far fixed. This file computes both from the columns of `σ`
(`Shared/MaskSumcheck.lean`), and relates them to the sum `Ψ_j` of the proof of Lemma 6.6.

After the prefix `γ` is fixed, the mask polynomial depends on `γ` through the mask with its first
variables fixed (`maskFix`) and through the power sums of `γ` (`roundWeights`).

## Main statements

* `sum_U`: the mask sum is the total computed from the columns.
* `Ψ_s_b`: the sum `Ψ_j` at the masks `s_b(σ)` of the rows is the total of the mask polynomial
  with the weights of the prefix.
* `eval_maskStepPoly`, `maskStepPoly_sum`: the value of the round polynomial `maskStepPoly` at a
  central challenge is the sum `Ψ_{j+1}` after the round, and its values at `0` and `1` add up to
  the sum `Ψ_j` before the round.
* `rowMasks_flatRand`, `foldFlat_flatRand`: the randomness `flatRand σ seed` has the masks
  `s_b(σ)`, and one fold of it is the randomness of the fixed mask and the folded seeds.

## Correspondence with [CFW26]

* `sum_U`: the mask sum of Construction 6.4.
* `innerProd_slᵤ_s_hat`: Lemma 6.2, item 1, with a prefix.
* `Ψ_s_b`: the sum `Ψ_j` of the proof of Lemma 6.6.
* `maskStepPoly`: Construction 6.4.
* `eval_maskStepPoly`: equation (8) for the table `v_b = s_b(σ)`, whose fold at `x` is the table of
  the masks of `maskFix σ x` (`foldRows_s_b`). The round `j` of the paper is `j + 1` here.
* `maskStepPoly_sum`: the identity `P_j(0) + P_j(1) = Ψ_{j-1}` after equation (8). The round `j` of
  the paper is `j + 1` here, so the right-hand side is `Ψ_j`.
* `flatRand`: Construction 6.4.
* `interpretRandomness_eq_flatRand`: the randomness of Construction 6.4.
* `foldFlat_flatRand`: Lemma 6.2, item 1, for one fold.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

variable {R M : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {j k dₘ dₛ d r : ℕ}

/-- The weights of the mask polynomial once the prefix `γ` is fixed: the power sums of `γ`. -/
def roundWeights (γ : Fin j → R) : Fin d → R :=
  fun e ↦ ∑ i, γ i ^ (e.val + 1)

/-- The empty prefix has the weights `0`. -/
theorem roundWeights_elim0 : roundWeights (d := d) (Fin.elim0 : Fin 0 → R) = 0 := by
  funext e
  simp [roundWeights]

/-- One more challenge adds its powers to the weights. -/
theorem roundWeights_snoc (γ : Fin j → R) (x : R) :
    roundWeights (d := d) (Fin.snoc γ x : Fin (j + 1) → R) = nextWeights (roundWeights γ) x := by
  funext e
  simp [roundWeights, nextWeights, Fin.sum_univ_castSucc]

/-- The mask sum of the zero-knowledge sumcheck, `∑_b U_{σ,m}(b)`, from the columns of the mask. -/
theorem sum_U (m : Fin dₘ → M) (σ : Mask R k dₘ (d + 2)) :
    ∑ b : BHypercube k, U σ m (b : Fin k → R) = maskTotal k (maskCols m σ) (0 : Fin d → R) := by
  rw [← sum_maskPolyAt]
  exact Finset.sum_congr rfl fun b _ ↦ U_eq_maskPolyAt σ m _

/-- The weight `pow_e` of an exponent at the point `(γ, X)`: it is `1` for the exponent `0`, and
the power sum of `γ` plus the power sum of `X` otherwise. -/
theorem pow_e_append (γ : Fin j → R) (X : Fin k → R) (e : Fin (d + 1)) :
    pow_e e.val (Fin.append γ X) =
      (Fin.cases 1 (fun e' ↦ roundWeights γ e' + ∑ i, X i ^ (e'.val + 1)) e : R) := by
  induction e using Fin.cases with
  | zero => simp [pow_e]
  | succ e' => simp [pow_e, roundWeights, Fin.sum_univ_add]

/-- The weight `pow_e` at a central point is central. -/
theorem commute_pow_e {X : Fin k → R} (h_X : ∀ i y, Commute (X i) y) (e : ℕ) (y : R) :
    Commute (pow_e e X) y := by
  unfold pow_e
  split_ifs
  · exact Commute.one_left y
  · exact Commute.sum_left _ _ _ fun i _ ↦ (h_X i y).pow_left e

/-- The pairing of the linear form `slᵤ` of the mask polynomial with a vector, as a sum over the
generators `u` and the exponents `e`. -/
theorem innerProd_slᵤ (m : Fin dₘ → M) (X : Fin k → R) (v : Fin (p dₘ dₛ) → R) :
    ⟪slᵤ k dₘ dₛ (X, m) 0, v⟫ =
      ∑ u : Fin dₘ, ∑ e : Fin (dₛ - 1), m u <• pow_e e.val X <• v (finProdFinEquiv (u, e)) := by
  unfold innerProd
  rw [← (finProdFinEquiv (m := dₘ) (n := dₛ - 1)).sum_comp, Fintype.sum_prod_type]
  simp only [slᵤ, Matrix.of_apply, Equiv.symm_apply_apply]

/-- The mask polynomial with the prefix `γ` fixed, at a central point `X`, is the pairing of the
linear form `slᵤ` at `(γ, X)` with the vector `ŝ(X)`. -/
theorem innerProd_slᵤ_s_hat (m : Fin dₘ → M) (σ : Mask R k dₘ (d + 2)) (γ : Fin j → R)
    (h_γ : ∀ i y, Commute (γ i) y) (X : Fin k → R) (h_X : ∀ i y, Commute (X i) y) :
    ⟪slᵤ (j + k) dₘ (d + 2) (Fin.append γ X, m) 0, s_hat σ X⟫ =
      maskPolyAt σ m (roundWeights γ) X := by
  have h_central (i : Fin (j + k)) (y : R) : Commute (Fin.append γ X i) y := by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [Fin.append_left]
      exact h_γ i y
    · rw [Fin.append_right]
      exact h_X i y
  have h_sum (c : M) (f : Fin (d + 1) → R) : c <• ∑ e, f e = ∑ e, c <• f e := by
    change MulOpposite.opAddEquiv (∑ e, f e) • c = _
    rw [map_sum, Finset.sum_smul]
    rfl
  calc ⟪slᵤ (j + k) dₘ (d + 2) (Fin.append γ X, m) 0, s_hat σ X⟫
      = ∑ u : Fin dₘ, ∑ e : Fin (d + 1),
          m u <• pow_e e.val (Fin.append γ X) <• s_hat σ X (finProdFinEquiv (u, e)) :=
        innerProd_slᵤ m _ _
    _ = ∑ u : Fin dₘ, ∑ e : Fin (d + 1), m u <• (s_hat σ X (finProdFinEquiv (u, e)) *
          (Fin.cases 1 (fun e' ↦ roundWeights γ e' + ∑ i, X i ^ (e'.val + 1)) e : R)) := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
        rw [smul_smul, ← MulOpposite.op_mul, (commute_pow_e h_central _ _).eq, pow_e_append]
    _ = maskPolyAt σ m (roundWeights γ) X := by
        unfold maskPolyAt
        exact Finset.sum_congr rfl fun u _ ↦ (h_sum _ _).symm

/-- For a central prefix `γ`, the sum `Ψ_j = ∑_b ⟨slᵤ((γ, b), m), v_b⟩` at the masks `v_b = s_b(σ)`
of the rows is the total of the mask polynomial with the weights of the prefix. -/
theorem Ψ_s_b (m : Fin dₘ → M) (σ : Mask R k dₘ (d + 2)) (γ : Fin j → R)
    (h_γ : ∀ i y, Commute (γ i) y) :
    Ψ j m γ (fun b ↦ s_b σ b) = maskTotal k (maskCols m σ) (roundWeights γ) := by
  rw [← sum_maskPolyAt]
  unfold Ψ
  exact Finset.sum_congr rfl fun b _ ↦
    innerProd_slᵤ_s_hat m σ γ h_γ _ fun i y ↦ Nat.cast_commute _ y

/-- The round polynomial of the mask polynomial of the mask `σ` after the prefix `γ`. It is `0` for
a masking degree below `2`. -/
def maskStepPoly : (dₛ : ℕ) → (Fin dₘ → M) → Mask R (k + 1) dₘ dₛ → (Fin j → R) → UniPoly M dₛ
  | d + 2, m, σ, γ => maskRoundPoly (d := d) k (maskCols m σ) (roundWeights γ)
  | _, _, _, _ => 0

/-- The value of the round polynomial of the mask polynomial at a central challenge `x` is the sum
`Ψ_{j+1}` at the prefix `(γ, x)` and the masks of the rows of the mask with its first variable fixed
to `x`. -/
theorem eval_maskStepPoly (h_d : 2 ≤ dₛ) (m : Fin dₘ → M) (σ : Mask R (k + 1) dₘ dₛ)
    (γ : Fin j → R) (h_γ : ∀ i y, Commute (γ i) y) (x : R) (h_x : ∀ y, Commute x y) :
    UniPoly.eval (maskStepPoly dₛ m σ γ) x =
      Ψ (j + 1) m (Fin.snoc γ x) (fun c ↦ s_b (maskFix σ x) c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h_d
  have h_snoc (i : Fin (j + 1)) (y : R) : Commute ((Fin.snoc γ x : Fin (j + 1) → R) i) y := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · rw [Fin.snoc_last]
      exact h_x y
    · rw [Fin.snoc_castSucc]
      exact h_γ i y
  change UniPoly.eval (maskRoundPoly k (maskCols m σ) (roundWeights γ)) x = _
  rw [eval_maskRoundPoly _ _ _ h_x, ← maskCols_maskFix, ← roundWeights_snoc,
    Ψ_s_b m (maskFix σ x) (Fin.snoc γ x) h_snoc]

/-- The values of the round polynomial of the mask polynomial at `0` and `1` add up to the sum `Ψ_j`
at the prefix `γ` and the masks of the rows. -/
theorem maskStepPoly_sum (h_d : 2 ≤ dₛ) (m : Fin dₘ → M) (σ : Mask R (k + 1) dₘ dₛ)
    (γ : Fin j → R) (h_γ : ∀ i y, Commute (γ i) y) :
    UniPoly.eval (maskStepPoly dₛ m σ γ) (0 : R) + UniPoly.eval (maskStepPoly dₛ m σ γ) (1 : R) =
      Ψ j m γ (fun b ↦ s_b σ b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h_d
  change UniPoly.eval (maskRoundPoly k (maskCols m σ) (roundWeights γ)) (0 : R) +
    UniPoly.eval (maskRoundPoly k (maskCols m σ) (roundWeights γ)) (1 : R) = _
  rw [eval_maskRoundPoly _ _ _ Commute.zero_left, eval_maskRoundPoly _ _ _ Commute.one_left,
    ← maskTotal_succ, Ψ_s_b m σ γ h_γ]

/-- The randomness of the interleaved code whose rows have the masks `s_b(σ)` and the seeds
`seed`. -/
def flatRand (σ : Mask R k dₘ dₛ) (seed : Rows R k r) : Fin (2 ^ k * (p dₘ dₛ + r)) → R :=
  (rowBlocks R k (p dₘ dₛ + r)).symm fun b ↦ Fin.append (s_b σ b) (seed b)

/-- The randomness of the zero-knowledge sumcheck, read as a mask and the seeds of the rows, is
`flatRand` of this mask and these seeds. -/
theorem interpretRandomness_eq_flatRand (rand : Fin ((k + 1) * p dₘ dₛ + 2 ^ k * r) → R) :
    interpretRandomness rand =
      flatRand (blocks R (k + 1) (p dₘ dₛ) fun i ↦ rand (Fin.castAdd _ i))
        (rowBlocks R k r fun i ↦ rand (Fin.natAdd _ i)) :=
  rfl

/-- The masks of the rows of `flatRand σ seed` are the masks `s_b(σ)`. -/
theorem rowMasks_flatRand (σ : Mask R k dₘ dₛ) (seed : Rows R k r) :
    rowMasks (flatRand σ seed) = fun b ↦ s_b σ b := by
  funext b i
  simp [rowMasks, flatRand]

/-- One fold of the randomness `flatRand σ seed` at a central `x` is the randomness of the mask with
its first variable fixed to `x` and of the folded seeds. -/
theorem foldFlat_flatRand (σ : Mask R (k + 1) dₘ dₛ) (seed : Rows R (k + 1) r) (x : R)
    (h_x : ∀ y, Commute x y) :
    foldFlat (flatRand σ seed) x = flatRand (maskFix σ x) (foldRows seed x) := by
  unfold foldFlat flatRand
  rw [Equiv.apply_symm_apply]
  congr 1
  funext c t
  have h_s : s_b (maskFix σ x) c = foldRows (fun b ↦ s_b σ b) x c :=
    (congrFun (foldRows_s_b σ x h_x) c).symm
  rw [h_s]
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) t <;> simp [foldRows]

end Zook

end Whir
