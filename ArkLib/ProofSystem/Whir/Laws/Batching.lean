/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
public import ArkLib.Data.Polynomial.CoefficientAgreement
public import ArkLib.Data.MvPolynomial.MultilinearCollision
public import ArkLib.ProofSystem.Whir.Weight
public import Mathlib.Data.Fintype.Pi

/-!
# Batching schedules

A verifier that holds `t` linear claims combines them into one with coefficients that depend on a
seed `ρ : C`. If the claims have errors `v i` (the inner product of the message with the weight
minus the claimed value, as in `LinearClaim.error`: `cl.weight.inner m - cl.value`), the combined
claim has the error `∑ i, coeffs ρ i * v i`. When some claim is false, `v ≠ 0`, and the combined
claim is false unless this sum vanishes. A *batching schedule* is a coefficient map together with
a bound on the number of seeds at which the sum vanishes, for every reachable nonzero error
vector. This is the zero-evasion law of the schedule.

A schedule fixes which coefficient multiplies which claim, and the stage that draws the seed fixes
when the prover learns it. The schedule itself states only the coefficients and the law.

## Main definitions

* `Whir.BatchSchedule F C t`: a seed space `C`, coefficients `coeffs : C → Fin t → F`, a
  predicate `Reach` on the error vectors a prover can produce, and a bound `errCount`.
* `Whir.BatchSchedule.Law`: the zero-evasion law of a schedule.
* `Whir.BatchSchedule.error`: the zero-evasion count bound divided by the size of the seed space.
  For a uniform draw from a nonempty seed space, it bounds the probability that a reachable
  nonzero error vector vanishes.
* `Whir.BatchSchedule.power F t`: the powers `1, ρ, …, ρ ^ (t - 1)` of one challenge `ρ : F`.
* `Whir.BatchSchedule.independent F t`: independent coefficients, whose seed is the vector of
  coefficients. Its error is at most `1 / |F|` when `1 ≤ t`.
* `Whir.BatchSchedule.eqTensor F κ`: the equality tensor on the Boolean cube. The claims are
  indexed by `Fin (2 ^ κ)`, and the coefficient of claim `j` is `eqKernel (bitsOf j) τ` for
  `τ : Fin κ → F`.

## Main statements

* `Whir.BatchSchedule.power_law`, `independent_law`, `eqTensor_law`: the three schedules obey
  their zero-evasion laws.
* `Whir.BatchSchedule.power_error`: the powers schedule has error `(t - 1) / |F|`, from
  `Polynomial.card_powerBatch_eq_zero_le`.
* `Whir.BatchSchedule.independent_evasion_le`: for `v ≠ 0`, at most `|F| ^ (t - 1)` seeds make
  the combined error vanish.
* `Whir.BatchSchedule.independent_error_le`: for `1 ≤ t`, independent coefficients have error at
  most `1 / |F|`.
* `Whir.BatchSchedule.eqTensor_error_le`: the equality tensor has error at most `κ / |F|`, from
  the Schwartz–Zippel bound for the multilinear extension
  (`MvPolynomial.card_eval_MLE'_eq_le`).
* `Whir.BatchSchedule.power_coeffs_eq_generator`: the powers schedule is the proximity generator
  `CoreDefinitions.powerBatchGenerator`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], for power batching.
* [Setty, S., *Spartan: Efficient and general-purpose zkSNARKs without trusted setup*][spartan],
  for the independent and equality coefficients.
-/

@[expose] public section

namespace Whir

open Finset

/-- A batching schedule for `t` claims over `F`, with seed space `C`. The seed `ρ` gives the
coefficient `coeffs ρ i` of claim `i`. The predicate `Reach` holds on the error vectors that a
prover can reach. For each reachable `v ≠ 0`, at most `errCount` seeds are meant to make the
combined error `∑ i, coeffs ρ i * v i` vanish; `BatchSchedule.Law` states this. -/
structure BatchSchedule (F : Type*) [Field F] (C : Type*) (t : ℕ) where
  /-- The coefficient that the seed `ρ` gives to claim `i`. -/
  coeffs : C → Fin t → F
  /-- The error vectors that a prover can reach. -/
  Reach : (Fin t → F) → Prop
  /-- The bound on the number of seeds at which a reachable nonzero error vector vanishes. -/
  errCount : ℕ

namespace BatchSchedule

variable {F : Type*} [Field F] {C : Type*} {t : ℕ}

/-- The combined error `∑ i, coeffs ρ i * v i` of the error vector `v` under the seed `ρ`. -/
def combine (B : BatchSchedule F C t) (ρ : C) (v : Fin t → F) : F :=
  ∑ i, B.coeffs ρ i * v i

/-- The number of seeds at which the combined error of `v` vanishes. -/
def evasionCount [DecidableEq F] [Fintype C] (B : BatchSchedule F C t) (v : Fin t → F) : ℕ :=
  (univ.filter fun ρ : C => B.combine ρ v = 0).card

/-- The zero-evasion error of a schedule, as a fraction of the seed space. -/
def error [Fintype C] (B : BatchSchedule F C t) : ℚ :=
  (B.errCount : ℚ) / Fintype.card C

/-- **Zero-evasion law.** For a reachable error vector `v ≠ 0`, at most `errCount` seeds make the
combined error `∑ i, coeffs ρ i * v i` zero. -/
structure Law [DecidableEq F] [Fintype C] (B : BatchSchedule F C t) : Prop where
  /-- At most `errCount` seeds make a reachable nonzero error vector vanish. -/
  zero_evasion : ∀ v : Fin t → F, B.Reach v → v ≠ 0 → B.evasionCount v ≤ B.errCount

/-- The count of seeds at which a reachable nonzero error vector vanishes, divided by the size of
the seed space, is at most `B.error`. For a uniform draw from a nonempty seed space, this bounds
the probability that the error vector vanishes. -/
theorem Law.evasion_prob_le [DecidableEq F] [Fintype C] {B : BatchSchedule F C t} (hB : B.Law)
    (v : Fin t → F) (hv : B.Reach v) (hne : v ≠ 0) :
    (B.evasionCount v : ℚ) / Fintype.card C ≤ B.error := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hB.zero_evasion v hv hne))
    (Nat.cast_nonneg _)

/-! ## Powers of one challenge -/

/-- **Zero evasion of powers.** A nonzero error vector has `∑ i, v i * ρ ^ i = 0` at no more than
`t - 1` values of `ρ`. This is `Polynomial.card_powerBatch_eq_zero_le`. -/
theorem power_evasion_le [DecidableEq F] [Fintype F] (t : ℕ) (v : Fin t → F) (hne : v ≠ 0) :
    (univ.filter fun ρ : F => ∑ i : Fin t, ρ ^ (i : ℕ) * v i = 0).card ≤ t - 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  simpa only [mul_comm _ (v _)] using
    Polynomial.card_powerBatch_eq_zero_le v ⟨i, hi⟩

/-- The powers of one challenge. The seed is `ρ : F`, claim `i` has the coefficient `ρ ^ i`, and
every error vector is reachable. The zero-evasion error is `(t - 1) / |F|` (`power_law`). -/
def power (F : Type*) [Field F] (t : ℕ) : BatchSchedule F F t where
  coeffs := fun ρ i => ρ ^ (i : ℕ)
  Reach := fun _ => True
  errCount := t - 1

/-- The powers schedule obeys the zero-evasion law with `errCount = t - 1`. -/
theorem power_law [DecidableEq F] [Fintype F] (t : ℕ) : (power F t).Law where
  zero_evasion := fun v _ hne => power_evasion_le t v hne

/-- The coefficient of claim `i` in the powers schedule is the `i`-th power of the seed. -/
@[simp]
theorem power_coeffs (t : ℕ) (ρ : F) (i : Fin t) :
    (power F t).coeffs ρ i = ρ ^ (i : ℕ) := rfl

/-- The error of the powers schedule is `(t - 1) / |F|`. -/
theorem power_error [Fintype F] (t : ℕ) :
    (power F t).error = ((t - 1 : ℕ) : ℚ) / Fintype.card F := rfl

/-- The powers schedule is the proximity generator `powerBatchGenerator`. -/
theorem power_coeffs_eq_generator {F : Type} [Field F] (t : ℕ) :
    (power F t).coeffs = CoreDefinitions.powerBatchGenerator F t := by
  rfl

/-! ## Independent coefficients -/

/-- **Zero evasion of independent coefficients.** For `v ≠ 0`, at most `|F| ^ (t - 1)` of the
`|F| ^ t` coefficient vectors `ρ` have `∑ i, ρ i * v i = 0`. -/
theorem independent_evasion_le [DecidableEq F] [Fintype F] (t : ℕ) (v : Fin t → F) (hne : v ≠ 0) :
    (univ.filter fun ρ : Fin t → F => ∑ i, ρ i * v i = 0).card ≤ Fintype.card F ^ (t - 1) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  let I := (univ : Finset (Fin t)).erase j
  let restrict (ρ : Fin t → F) (i : I) := ρ i
  have hcard : (univ : Finset (I → F)).card = Fintype.card F ^ (t - 1) := by
    simp [I]
  rw [← hcard]
  refine card_le_card_of_injOn restrict (fun _ _ => mem_univ _) ?_
  intro ρ hρ σ hσ heq
  have hrest (i : Fin t) (hi : i ∈ I) : ρ i = σ i := congrFun heq ⟨i, hi⟩
  funext i
  by_cases hi : i = j
  · subst i
    have hsum : ∑ i, ρ i * v i = ∑ i, σ i * v i :=
      (mem_filter.mp hρ).2.trans (mem_filter.mp hσ).2.symm
    rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ (fun i => σ i * v i)
      (mem_univ j)] at hsum
    have he : ∑ i ∈ I, ρ i * v i = ∑ i ∈ I, σ i * v i :=
      sum_congr rfl fun k hk => by rw [hrest k hk]
    rw [he] at hsum
    exact mul_right_cancel₀ hj (add_left_cancel hsum)
  · exact hrest i (mem_erase.mpr ⟨hi, mem_univ _⟩)

/-- Independent coefficients. The seed is the vector `ρ : Fin t → F` of coefficients, and every
error vector is reachable. For `1 ≤ t`, the zero-evasion error is at most `1 / |F|`
(`independent_law`, `independent_error_le`). -/
def independent (F : Type*) [Field F] [Fintype F] (t : ℕ) : BatchSchedule F (Fin t → F) t where
  coeffs := fun ρ => ρ
  Reach := fun _ => True
  errCount := Fintype.card F ^ (t - 1)

/-- Independent coefficients obey the zero-evasion law with `errCount = |F| ^ (t - 1)`. -/
theorem independent_law [DecidableEq F] [Fintype F] (t : ℕ) : (independent F t).Law where
  zero_evasion := fun v _ hne => independent_evasion_le t v hne

/-- The coefficient of claim `i` under independent coefficients is entry `i` of the seed. -/
@[simp]
theorem independent_coeffs [Fintype F] (t : ℕ) (ρ : Fin t → F) :
    (independent F t).coeffs ρ = ρ := rfl

/-- For at least one claim, the error of independent coefficients is at most `1 / |F|`. -/
theorem independent_error_le [Fintype F] {t : ℕ} (ht : 1 ≤ t) :
    (independent F t).error ≤ 1 / Fintype.card F := by
  obtain _ | t := t
  · omega
  simp only [error, independent, Nat.succ_sub_one, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, pow_succ]
  rw [div_mul_eq_div_div, div_self (by positivity)]

/-! ## The equality tensor -/

/-- **Zero evasion of the equality tensor.** For a nonzero table `v` of length `2 ^ κ`, the
multilinear extension `∑ j, eqKernel (bitsOf j) τ * v j` vanishes at no more than
`κ * |F| ^ (κ - 1)` points `τ : Fin κ → F`. This is `MvPolynomial.card_eval_MLE'_eq_le` against the
zero table. -/
theorem eqTensor_evasion_le [DecidableEq F] [Fintype F] (κ : ℕ) (v : Fin (2 ^ κ) → F)
    (hne : v ≠ 0) :
    (univ.filter fun τ : Fin κ → F => ∑ j, eqKernel (bitsOf j) τ * v j = 0).card ≤
      κ * Fintype.card F ^ (κ - 1) := by
  simpa only [← tableEval_eq_eval_MLE', tableEval_zero] using!
    MvPolynomial.card_eval_MLE'_eq_le hne

/-- The equality tensor on the Boolean cube. The `2 ^ κ` claims are indexed by the points of the
cube, the seed is `τ : Fin κ → F`, and claim `j` has the coefficient `eqKernel (bitsOf j) τ`.
Every error vector is reachable. The zero-evasion error is at most `κ / |F|`
(`eqTensor_law`, `eqTensor_error_le`). -/
def eqTensor (F : Type*) [Field F] [Fintype F] (κ : ℕ) : BatchSchedule F (Fin κ → F) (2 ^ κ) where
  coeffs := fun τ j => eqKernel (bitsOf j) τ
  Reach := fun _ => True
  errCount := κ * Fintype.card F ^ (κ - 1)

/-- The equality tensor obeys the zero-evasion law with `errCount = κ * |F| ^ (κ - 1)`. -/
theorem eqTensor_law [DecidableEq F] [Fintype F] (κ : ℕ) : (eqTensor F κ).Law where
  zero_evasion := fun v _ hne => eqTensor_evasion_le κ v hne

/-- The coefficient of claim `j` in the equality tensor is the equality kernel of its bits with
the seed. -/
@[simp]
theorem eqTensor_coeffs [Fintype F] (κ : ℕ) (τ : Fin κ → F) (j : Fin (2 ^ κ)) :
    (eqTensor F κ).coeffs τ j = eqKernel (bitsOf j) τ := rfl

/-- The error of the equality tensor is at most `κ / |F|`. -/
theorem eqTensor_error_le [Fintype F] (κ : ℕ) :
    (eqTensor F κ).error ≤ κ / Fintype.card F := by
  cases κ with
  | zero => simp [error, eqTensor]
  | succ κ =>
    simp only [error, eqTensor, Nat.succ_sub_one, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, pow_succ]
    rw [div_mul_eq_div_div, mul_div_cancel_right₀ _ (by positivity)]

end BatchSchedule

end Whir
