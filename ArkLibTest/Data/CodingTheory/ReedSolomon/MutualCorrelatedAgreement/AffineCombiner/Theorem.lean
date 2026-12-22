/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Coratger
-/

import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Theorem
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Acceptance cases for the affine MCA bound -/

open ReedSolomon

private theorem sqrt_degreeFraction : √((16 : ℝ) / 100) = 2 / 5 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

/-- The bound applies at `d = 16`, `n = 100`, `η = 1/2`, where `√ρ = 2/5` and `A = 90`. -/
example {F : Type*} [Field F] [DecidableEq F] [Fintype F] (domain : Fin 100 ↪ F) :
    affineMcaError domain 16 90 1 ≤
      ENNReal.ofReal (8 / Fintype.card F + 2 ^ 22 * 5 ^ 10 / (Fintype.card F : ℝ) ^ 2) := by
  have hsqrt : √((16 : ℕ) / ((Fintype.card (Fin 100) : ℕ) : ℝ)) = 2 / 5 := by
    simpa using sqrt_degreeFraction
  have h := affineMcaError_le domain (d := 16) (η := 1 / 2) (by norm_num) (by simp)
    (by norm_num) (by rw [hsqrt]; norm_num) (by simp; norm_num)
  rw [hsqrt, Fintype.card_fin] at h
  convert h using 2
  · norm_num
  · field_simp
    ring

private noncomputable instance : Fintype (GaloisField 2 64) := Fintype.ofFinite _

private noncomputable instance : SampleableType (GaloisField 2 64) :=
  SampleableType.ofFintype _

private theorem field_card : Fintype.card (GaloisField 2 64) = 2 ^ 64 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 64 (by norm_num)]

/-- A 100-point domain in the field with `2^64` elements. -/
private noncomputable def largeDomain : Fin 100 ↪ GaloisField 2 64 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin, field_card]; norm_num))

-- A concrete finite-field instance with an error bound below 2⁻⁶⁰.
open Classical in
private theorem largeDomain_error_lt :
    affineMcaError largeDomain 16 90 1 < (1 : ENNReal) / 2 ^ 60 := by
  have hsqrt : √((16 : ℕ) / ((Fintype.card (Fin 100) : ℕ) : ℝ)) = 2 / 5 := by
    simpa using sqrt_degreeFraction
  have h := affineMcaError_le largeDomain (d := 16) (η := 1 / 2)
    (by norm_num) (by simp) (by norm_num) (by rw [hsqrt]; norm_num) (by simp; norm_num)
  rw [hsqrt, Fintype.card_fin, field_card] at h
  have hA : ⌈((2 : ℝ) / 5 + 1 / 2) * 100⌉₊ = 90 := by norm_num
  simp only [hA, Nat.cast_pow, Nat.cast_ofNat] at h
  apply lt_of_le_of_lt h
  calc _ < ENNReal.ofReal ((1 : ℝ) / 2 ^ 60) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        norm_num
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-! ### The floored Johnson factor

At `d = 16`, `n = 100` and `η = 1/2`, the thresholds are `A = 90` and `B = 64`, and the budgets are
`m = 4`, `D = 42` and `M = 19`. The real Johnson factor is `4700/2396 ≈ 1.96`, and its floor is `1`.
-/

private theorem threshold_eq : affineThreshold 16 100 (1 / 2) = 90 := by
  simp only [affineThreshold, Nat.cast_ofNat]
  rw [sqrt_degreeFraction]
  norm_num

private theorem persistenceThreshold_eq : affinePersistenceThreshold 16 100 1 (1 / 2) = 64 := by
  simp only [affinePersistenceThreshold, Nat.cast_ofNat]
  rw [sqrt_degreeFraction]
  norm_num

private theorem multiplicity_eq : affineMultiplicity (1 / 2) = 4 := by
  simp only [affineMultiplicity]
  norm_num

private theorem yzBudget_eq : affineYZBudget 16 100 (1 / 2) = 42 := by
  have h : ⌈((4 : ℕ) + 1 / 2 : ℝ) ^ 2 / (3 * ((16 : ℕ) / (100 : ℕ) : ℝ))⌉₊ = 43 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  simp only [affineYZBudget, multiplicity_eq, h]

private theorem rootBudget_eq : affineRootBudget 16 100 1 (1 / 2) = 19 := by
  simp only [affineRootBudget, yzBudget_eq, multiplicity_eq, threshold_eq]
  decide

-- With the floor, the bound of Theorem 4.10 at `q = 2⁶⁴` is `(2⁶⁴ + N) / 2¹²⁸`, with
-- `N = D² + 4d²M²D³(n/(A - B))² < 2⁶³`, so it is below `3/2⁶⁵`.
open Classical in
private theorem largeDomain_error_lt_floor :
    affineMcaError largeDomain 16 90 1 < (3 : ENNReal) / 2 ^ 65 := by
  have hsqrt : √((16 : ℕ) / ((Fintype.card (Fin 100) : ℕ) : ℝ)) = 2 / 5 := by
    simpa using sqrt_degreeFraction
  have hP : AffineParams 16 (Fintype.card (Fin 100)) 1 (1 / 2) :=
    ⟨by norm_num, by simp, le_rfl, by norm_num, by rw [hsqrt]; norm_num, by simp; norm_num⟩
  have h := affineMcaError_le_of_interpolation largeDomain (d := 16) (η := 1 / 2)
    (m := affineMultiplicity (1 / 2)) (D := affineYZBudget 16 (Fintype.card (Fin 100)) (1 / 2))
    (M := affineRootBudget 16 (Fintype.card (Fin 100)) 1 (1 / 2)) hP.one_le
    hP.degree_lt_length hP.pos hP.lt_one_sub (by simpa only [one_mul] using hP.surplus)
    hP.card_mul_add_lt_sq
  rw [Fintype.card_fin, threshold_eq, persistenceThreshold_eq, yzBudget_eq, rootBudget_eq,
    field_card] at h
  have hfloor : 100 * (64 - (16 + 1)) / (64 ^ 2 - 100 * (16 + 1)) *
      max (2 ^ 64) (Nat.choose 100 2) = 2 ^ 64 := by
    rw [Nat.choose_two_right, max_eq_left (by norm_num)]
    norm_num
  rw [hfloor] at h
  refine h.trans_lt ?_
  calc _ < ENNReal.ofReal ((3 : ℝ) / 2 ^ 65) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        norm_num
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

-- Theorem 4.10 under the paper's hypotheses at the same parameters: (4.1) gives
-- `M = min 42 ⌊(4 · 90 - 43) / 16⌋ = 19`, and (4.5) holds. The bound is again below `3/2⁶⁵`.
open Classical in
example : affineMcaError largeDomain 16 90 1 < (3 : ENNReal) / 2 ^ 65 := by
  have hsqrt : √((16 : ℕ) / ((Fintype.card (Fin 100) : ℕ) : ℝ)) = 2 / 5 := by
    simpa using sqrt_degreeFraction
  have h := affineMcaError_le_of_sum_lt largeDomain (d := 16) (η := 1 / 2) (m := 4) (D := 42)
    (M := 19) (by simp) (by norm_num) (by rw [hsqrt]; norm_num)
    (by rw [Fintype.card_fin, threshold_eq]; decide) (by norm_num)
    (by rw [Fintype.card_fin, threshold_eq]; decide)
    (by rw [Fintype.card_fin, persistenceThreshold_eq]; norm_num)
  rw [Fintype.card_fin, threshold_eq, persistenceThreshold_eq, field_card] at h
  have hfloor : 100 * (64 - (16 + 1)) / (64 ^ 2 - 100 * (16 + 1)) *
      max (2 ^ 64) (Nat.choose 100 2) = 2 ^ 64 := by
    rw [Nat.choose_two_right, max_eq_left (by norm_num)]
    norm_num
  rw [hfloor] at h
  refine h.trans_lt ?_
  calc _ < ENNReal.ofReal ((3 : ℝ) / 2 ^ 65) := by
        apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        norm_num
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

-- Without the floor, the persistent term alone is `(4700/2396) · 2⁶⁴/2¹²⁸`, above `3/2⁶⁵`.
-- So the bound above does not follow from the real Johnson factor.
example : (3 : ℝ) / 2 ^ 65 <
    (100 : ℝ) * ((64 : ℝ) - 16 - 1) / ((64 : ℝ) ^ 2 - 100 * (16 + 1)) *
      max ((2 : ℝ) ^ 64) ((Nat.choose 100 2 : ℕ) : ℝ) / ((2 : ℝ) ^ 64) ^ 2 := by
  rw [Nat.choose_two_right, max_eq_left (by norm_num)]
  norm_num

open scoped ProbabilityTheory in
-- The floored bound for each word pair under native uniform sampling.
open Classical in
example (f g : Fin 100 → GaloisField 2 64) :
    Pr{let c ← $ᵗ (GaloisField 2 64 × GaloisField 2 64)}[∃ P,
      IsAffineExceptional largeDomain f g 16 90 1 c.1 c.2 P] < (3 : ENNReal) / 2 ^ 65 :=
  (prob_isAffineExceptional_le largeDomain f g 16 90 1).trans_lt largeDomain_error_lt_floor

/-- An embedding of `𝔽_{2^64}` into `𝔽_{2^128}`, which exists since `64 ∣ 128`. -/
private noncomputable def embed₆₄ : GaloisField 2 64 →+* GaloisField 2 128 :=
  (Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2)
    (by rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]
        norm_num))).toRingHom

/-- The 100-point domain carried into `𝔽_{2^128}`. -/
private noncomputable def wideDomain : Fin 100 ↪ GaloisField 2 128 :=
  largeDomain.trans ⟨embed₆₄, embed₆₄.injective⟩

-- Words over `𝔽_{2^128}` with challenges from `𝔽_{2^64}` at `d = 16`, `n = 100`, `η = 1/2`:
-- the exceptional challenges are below a `2⁻⁶⁰` fraction of `|𝔽_{2^64}|² = 2¹²⁸`.
open Classical in
example (f g : Fin 100 → GaloisField 2 128) :
    ∃ S : Finset (GaloisField 2 64 × GaloisField 2 64),
      (S.card : ℝ) / (Fintype.card (GaloisField 2 64) : ℝ) ^ 2 < 1 / 2 ^ 60 ∧
      ∀ c ∉ S, ∀ P, ¬ IsAffineExceptional wideDomain f g 16 90 1
        (embed₆₄ c.1) (embed₆₄ c.2) P := by
  have hsqrt : √((16 : ℕ) / ((Fintype.card (Fin 100) : ℕ) : ℝ)) = 2 / 5 := by
    simpa using sqrt_degreeFraction
  obtain ⟨S, hS, hgood⟩ := exists_affineExceptional_finset_card_map_le wideDomain f g
    ⟨embed₆₄, embed₆₄.injective⟩
    (d := 16) (η := 1 / 2) (by norm_num) (by simp) (by norm_num) (by rw [hsqrt]; norm_num)
    (by simp; norm_num)
  have hA : ⌈((2 : ℝ) / 5 + 1 / 2) * ((100 : ℕ) : ℝ)⌉₊ = 90 := by norm_num
  rw [Fintype.card_fin, field_card] at hS
  rw [hsqrt, Fintype.card_fin, hA] at hgood
  refine ⟨S, ?_, hgood⟩
  rw [field_card, div_lt_iff₀ (by positivity)]
  norm_num at hS ⊢
  linarith

/-- info: 'ReedSolomon.affineMcaError_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.affineMcaError_le

/-- info: 'ReedSolomon.exists_affineExceptional_finset_card_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_affineExceptional_finset_card_le

/-- info: 'ReedSolomon.exists_affineExceptional_finset_card_map_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_affineExceptional_finset_card_map_le

/-- info: 'ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_affineExceptional_finset_card_map_le_of_interpolation

/-- info: 'ReedSolomon.affineMcaError_le_of_interpolation' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.affineMcaError_le_of_interpolation

/-- info: 'ReedSolomon.affineMcaError_le_of_sum_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.affineMcaError_le_of_sum_lt

/-- info: 'ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolation' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_affineExceptional_finset_card_le_of_interpolation

/-- info: 'ReedSolomon.exists_finset_card_le_forall_isAffinePersistent_of_interpolant' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ReedSolomon.exists_finset_card_le_forall_isAffinePersistent_of_interpolant

open scoped ProbabilityTheory

-- The same concrete security bound applies to each word pair under native uniform sampling.
open Classical in
example (f g : Fin 100 → GaloisField 2 64) :
    Pr{let c ← $ᵗ (GaloisField 2 64 × GaloisField 2 64)}[∃ P,
      IsAffineExceptional largeDomain f g 16 90 1 c.1 c.2 P] < (1 : ENNReal) / 2 ^ 60 :=
  (prob_isAffineExceptional_le largeDomain f g 16 90 1).trans_lt largeDomain_error_lt
