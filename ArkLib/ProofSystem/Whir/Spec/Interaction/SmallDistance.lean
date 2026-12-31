/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Interaction.Soundness
public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa

/-! # WHIR: soundness below the distance `1 / |L|`

`whir_rbrSoundness` takes the list sizes and the mutual correlated agreement errors of the
Reed–Solomon codes as hypotheses. This file discharges them when every distance `δ i` is positive
and below `1 / |Lᵢ|`, and every code has rate at most `1 / 2`. In that regime a word is close to a
codeword only when it is one: every list size is one, and the library's bound for the
unique-decoding range gives the mutual correlated agreement error `|L| / |F|`.

The result shows that the hypotheses of `whir_rbrSoundness` hold together and that its error
function is below one on instances. It says nothing about larger distances.

## Main statements

* `whir_rbrSoundness_of_mul_card_lt_one`: round-by-round soundness of WHIR [ACFY24] with list
  size `1` and the errors `2 ^ (log |Lᵢ| - 1) / |F|`, from `δ i · |Lᵢ| < 1` and `mᵢ < log |Lᵢ|`.
* `whirError_le`: a bound on each error term bounds every round-by-round error of WHIR.

## Correspondence with [ACFY24] and [BCIKS20]

* `whir_rbrSoundness_of_mul_card_lt_one`: Theorem 5.2 of [ACFY24], in the unique-decoding range.
* `mcaError_rs_two_pow_le`: the bound of [BCIKS20] in the unique-decoding range, as
  `ProximityGap.rs_mcaError_le_of_le_relUDR` states it.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Ben-Sasson, E., Carmon, D., Ishai, Y., Kopparty, S., and Saraf, S., *Proximity Gaps
    for Reed–Solomon Codes*][BCIKS20]
-/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo Interaction OracleComp PFunctor FreeM
open scoped NNReal ENNReal
open CoreDefinitions

variable {F : Type} [Field F]

omit [Field F] in
/-- Below the distance `1 / n` every code on `n` positions has list size one. -/
theorem isListDecodable_one_of_mul_card_lt_one {n : ℕ} (C : Set (Fin n → F)) {δ : ℝ≥0}
    (h : (δ : ℝ) * n < 1) : Code.IsListDecodable C δ 1 := by
  have h_Λ := Code.Lambda_le_one_of_mul_card_lt_one (C := C) (δ := δ) (by simpa using h)
  simpa [Code.IsListDecodable] using h_Λ

/-- A Reed–Solomon code of dimension `2 ^ b` on `2 ^ a` points, with `b < a`, has rate at most
`1 / 2`. -/
theorem rate_rs_two_pow {a b : ℕ} (emb : Fin (2 ^ a) ↪ F) (h : b < a) :
    ((LinearCode.rate (ReedSolomon.code emb (2 ^ b)) : ℚ≥0) : ℝ≥0) ≤ 1 / 2 := by
  rw [ReedSolomon.rateOfLinearCode_eq_div (by simpa using Nat.pow_le_pow_right two_pos h.le)]
  have h_le : (2 : ℝ≥0) ^ b * 2 ≤ 2 ^ a := by
    rw [← pow_succ]; exact pow_le_pow_right₀ one_le_two h
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, NNRat.cast_div, NNRat.cast_pow,
    NNRat.cast_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using h_le

variable [DecidableEq F] [Fintype F] [SampleableType F]

omit [DecidableEq F] in
/-- The mutual correlated agreement error of a Reed–Solomon code of rate at most `1 / 2`, at a
positive distance of at most `1 / 4`, is at most `|L| / |F|`: the distance is in the
unique-decoding range. -/
theorem mcaError_rs_two_pow_le {a b : ℕ} (emb : Fin (2 ^ a) ↪ F) (h : b < a) {δ : ℝ≥0}
    (h_pos : 0 < δ) (h_δ : δ ≤ 1 / 4) :
    mcaError (univariatePowersGenerator F 1) (ReedSolomon.code emb (2 ^ b)) (δ : ℝ) ≤
      (((2 : ℝ≥0) ^ a / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  classical
  have h_le : 2 ^ b ≤ Fintype.card (Fin (2 ^ a)) := by
    simpa using Nat.pow_le_pow_right two_pos h.le
  have h_half : ((2 ^ b : ℕ) : ℝ≥0) / (Fintype.card (Fin (2 ^ a)) : ℝ≥0) ≤ 1 / 2 := by
    have h_le' : (2 : ℝ≥0) ^ b * 2 ≤ 2 ^ a := by
      rw [← pow_succ]; exact pow_le_pow_right₀ one_le_two h
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa using h_le'
  rw [univariatePowersGenerator_one_eq_affineLineGenerator]
  refine (ProximityGap.rs_mcaError_le_of_le_relUDR h_pos ?_).trans (by simp)
  rw [ReedSolomon.relativeUniqueDecodingRadius_RS_eq h_le]
  refine h_δ.trans ?_
  rw [le_div_iff₀ two_pos]
  refine le_tsub_of_add_le_left ?_
  refine (add_le_add_left h_half _).trans (le_of_eq ?_)
  norm_num

variable {numVars degZ degX : ℕ}

/-- **Round-by-round soundness of WHIR below the distance `1 / |L|`.** Let every distance `δ i` be
positive with `δ i · |Lᵢ| < 1`, and let every code have fewer variables than `log |Lᵢ|`. Then the
hypotheses of `whir_rbrSoundness` hold with list size `1` and the mutual correlated agreement
errors `2 ^ (log |Lᵢ| - 1) / |F|`. -/
theorem whir_rbrSoundness_of_mul_card_lt_one [NeZero degZ] [NeZero degX]
    (params : FoldingParams numVars) (domains : Domains F params) (δ : ℕ → ℝ≥0)
    (h_pos : ∀ i ≤ params.numWhirRounds, 0 < δ i)
    (h_δ : ∀ i ≤ params.numWhirRounds, (δ i : ℝ) * 2 ^ domains.logOrder i < 1)
    (h_lt : ∀ i ≤ params.numWhirRounds,
      numVarsRec numVars params.numSumcheckRounds i < domains.logOrder i) :
    (oracleVerifier (whir (degZ := degZ) (degX := degX) params domains)).rbrSoundness
      (cRoundLanguage (domains.domain 0) (δ 0) 0) Set.univ
      (whirError degZ degX params domains δ (fun _ ↦ 1)
        fun i ↦ 2 ^ (domains.logOrder i - 1) / Fintype.card F) := by
  have h_k (i : ℕ) (h_i : i ≤ params.numWhirRounds) :
      params.numSumcheckRounds i ≤ numVarsRec numVars params.numSumcheckRounds i :=
    Nat.lt_succ_iff.mp
      (params.numSumcheckRounds_lt (round := ⟨i, Nat.lt_succ_of_le h_i⟩))
  have h_list (i : ℕ) (h_i : i ≤ params.numWhirRounds) (j : ℕ)
      (C : Set (Fin (2 ^ (domains.logOrder i - j)) → F)) :
      Code.IsListDecodable C (δ i) 1 := by
    refine isListDecodable_one_of_mul_card_lt_one C (lt_of_le_of_lt ?_ (h_δ i h_i))
    refine mul_le_mul_of_nonneg_left ?_ (δ i).coe_nonneg
    exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)
  have h_quarter (i : ℕ) (h_i : i ≤ params.numWhirRounds)
      (h_m : 1 ≤ numVarsRec numVars params.numSumcheckRounds i) : δ i ≤ 1 / 4 := by
    have h_L : 2 ≤ domains.logOrder i := by have := h_lt i h_i; omega
    have h_4 : (4 : ℝ) ≤ 2 ^ domains.logOrder i := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ domains.logOrder i := pow_le_pow_right₀ one_le_two h_L
    have h_1 := h_δ i h_i
    have h_nn : (0 : ℝ) ≤ δ i := (δ i).coe_nonneg
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith
  refine whir_rbrSoundness params domains δ _ _ (fun i h_i j _ ↦ h_list i h_i j _)
    (fun i h_i j h_j ↦ ?_) (fun i h_i j h_j ↦ ?_) (fun i h_i ↦ ?_)
  · have h_ki := h_k i h_i
    have h_Li := h_lt i h_i
    refine (mcaError_rs_two_pow_le _ (by omega) (h_pos i h_i)
      (h_quarter i h_i (by omega))).trans (ENNReal.coe_le_coe.mpr ?_)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (by omega)) zero_le
  · have h_ki := h_k i h_i
    have h_Li := h_lt i h_i
    have h_r := rate_rs_two_pow ((domains.domain i).subdomain (j + 1) :
      Fin (2 ^ (domains.logOrder i - (j + 1))) ↪ F)
      (b := numVarsRec numVars params.numSumcheckRounds i - (j + 1)) (by omega)
    have h_q := h_quarter i h_i (by omega)
    refine lt_tsub_iff_right.mpr (lt_of_le_of_lt (add_le_add h_q h_r) ?_)
    norm_num
  · have := h_list (i + 1) h_i 0
    exact this _
omit [DecidableEq F] [SampleableType F] in
/-- **A bound on the errors of WHIR.** If the sumcheck, out-of-domain, shift and final errors of
every iteration are at most `B`, so is every round-by-round error. -/
theorem whirError_le (params : FoldingParams numVars) (domains : Domains F params)
    (δ ℓ err : ℕ → ℝ≥0) {B : ℝ≥0∞}
    (h_sum : ∀ i ≤ params.numWhirRounds,
      (sumcheckError F degZ degX (ℓ i) (err i) : ℝ≥0∞) ≤ B)
    (h_ood : ∀ i < params.numWhirRounds,
      (outOfDomainError F (numVarsRec numVars params.numSumcheckRounds (i + 1)) (ℓ (i + 1)) :
        ℝ≥0∞) ≤ B)
    (h_shift : ∀ i < params.numWhirRounds,
      (shiftError F (params.numQueries i) (δ i) (ℓ (i + 1)) : ℝ≥0∞) ≤ B)
    (h_fin : (finalError (params.numQueries params.numWhirRounds) (δ params.numWhirRounds) :
      ℝ≥0∞) ≤ B) :
    ∀ c, whirError degZ degX params domains δ ℓ err c ≤ B :=
  repeatNodes_le params.numWhirRounds _ _ _
    (fun i ↦ repeatNodes_le _ _ _ _ (fun _ _ ↦ h_sum i i.isLt.le) fun c ↦ by
      unfold codeSwitchError
      split
      exacts [h_ood i i.isLt, h_shift i i.isLt])
    (repeatNodes_le _ _ _ _ (fun _ _ ↦ h_sum _ le_rfl) fun _ ↦ h_fin)

end Spec

end Whir
