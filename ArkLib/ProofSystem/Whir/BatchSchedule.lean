/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
public import ArkLib.Data.Polynomial.CoefficientAgreement
public import ArkLib.Data.Polynomial.FrobeniusMap
public import ArkLib.Data.MvPolynomial.MultilinearCollision
public import ArkLib.ProofSystem.Whir.Claim
public import ArkLib.ProofSystem.Whir.PositionSampler
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import Mathlib.Data.Fintype.Pi

/-!
# Batching schedules

A verifier that holds `t` linear claims combines them into one with coefficients that depend on a
seed `ρ : C`. If the claims have errors `v i` (the inner product of the message with the weight
minus the claimed value, as in `LinearClaim.error`: `cl.weight.inner m - cl.value`), the combined
claim has the error `∑ i, coeffs ρ i * v i`. When some claim is false, `v ≠ 0`, and the combined
claim is false unless this sum vanishes. A *batching schedule* is a coefficient map together with
a bound on the number of seeds at which the sum vanishes, for every reachable nonzero error
vector. The schedule is *zero-evading* when this bound holds.

A schedule fixes which coefficient multiplies which claim, and the stage that draws the seed fixes
when the prover learns it. The schedule itself states only the coefficients and the bound.
`IsZeroEvading` is the separate statement that the bound holds.

## Main definitions

* `Whir.CombinedFails` means that a message fails a pending claim but passes the combined claim.
* `Whir.evasionError` is the zero-evasion bound in the extended nonnegative reals.

* `Whir.BatchSchedule F C t`: a seed space `C`, coefficients `coeffs : C → Fin t → F`, a
  predicate `Reachable` on the error vectors a prover can produce, and a bound `evasionBound`.
* `Whir.BatchSchedule.IsZeroEvading`: the zero-evading property of a schedule.
* `Whir.BatchSchedule.evasionProbBound`: the zero-evasion count bound divided by the size of the
  seed space. If `B.IsZeroEvading` holds, fix a reachable `v ≠ 0` before the draw. For a uniform
  seed `ρ` from a nonempty seed space, `B.evasionProbBound` bounds the probability of the event
  `B.combine ρ v = 0`.
* `Whir.BatchSchedule.power F t`: the powers `1, ρ, …, ρ ^ (t - 1)` of one challenge `ρ : F`.
* `Whir.BatchSchedule.independent F t`: independent coefficients, whose seed is the vector of
  coefficients. Its error is at most `1 / |F|` when `1 ≤ t`.
* `Whir.BatchSchedule.eqTensor F κ`: the equality tensor on the Boolean cube. The claims are
  indexed by `Fin (2 ^ κ)`, and the coefficient of claim `j` is `eqKernel (bitsOf j) τ` for
  `τ : Fin κ → F`.

## Main statements

* `Whir.prob_combinedFails_le` bounds the probability that batching hides a fixed error vector.

* `Whir.BatchSchedule.power_isZeroEvading`, `independent_isZeroEvading`,
  `eqTensor_isZeroEvading`: the three schedules are zero-evading.
* `Whir.BatchSchedule.power_evasionProbBound`: the powers schedule has error `(t - 1) / |F|`, from
  `Polynomial.card_powerBatch_eq_zero_le`.
* `FrobeniusMap.card_linear_zero_le`: for `v ≠ 0`, at most `|F| ^ (t - 1)` coefficient vectors
  make the combined error of independent coefficients vanish.
* `Whir.BatchSchedule.independent_evasionProbBound_le`: for `1 ≤ t`, independent coefficients
  have error at most `1 / |F|`.
* `Whir.BatchSchedule.eqTensor_evasionProbBound_le`: the equality tensor has error at most
  `κ / |F|`, from the Schwartz–Zippel bound for the multilinear extension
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
coefficient `coeffs ρ i` of claim `i`. The predicate `Reachable` holds on the error vectors that a
prover can reach. For each reachable `v ≠ 0`, at most `evasionBound` seeds are meant to make the
combined error `∑ i, coeffs ρ i * v i` vanish; `BatchSchedule.IsZeroEvading` states this. -/
structure BatchSchedule (F : Type*) [Field F] (C : Type*) (t : ℕ) where
  /-- The coefficient that the seed `ρ` gives to claim `i`. -/
  coeffs : C → Fin t → F
  /-- The error vectors that a prover can reach. -/
  Reachable : (Fin t → F) → Prop
  /-- The bound on the number of seeds at which a reachable nonzero error vector vanishes. -/
  evasionBound : ℕ

namespace BatchSchedule

variable {F : Type*} [Field F] {C : Type*} {t : ℕ}

/-- The combined error `∑ i, coeffs ρ i * v i` of the error vector `v` under the seed `ρ`. -/
def combine (B : BatchSchedule F C t) (ρ : C) (v : Fin t → F) : F :=
  ∑ i, B.coeffs ρ i * v i

/-- The number of seeds at which the combined error of `v` vanishes. -/
def evasionCount [DecidableEq F] [Fintype C] (B : BatchSchedule F C t) (v : Fin t → F) : ℕ :=
  (univ.filter fun ρ : C => B.combine ρ v = 0).card

/-- The zero-evasion error of a schedule, as a fraction of the seed space. If `B.IsZeroEvading`
holds, fix a reachable `v ≠ 0` before the draw. For a uniform seed `ρ` from a nonempty seed space,
it bounds the probability of the event `B.combine ρ v = 0`. -/
def evasionProbBound [Fintype C] (B : BatchSchedule F C t) : ℚ :=
  (B.evasionBound : ℚ) / Fintype.card C

/-- **Zero-evading property.** For a reachable error vector `v ≠ 0`, at most `evasionBound`
seeds make the combined error `∑ i, coeffs ρ i * v i` zero. -/
structure IsZeroEvading [DecidableEq F] [Fintype C] (B : BatchSchedule F C t) : Prop where
  /-- At most `evasionBound` seeds make a reachable nonzero error vector vanish. -/
  zero_evasion : ∀ v : Fin t → F, B.Reachable v → v ≠ 0 → B.evasionCount v ≤ B.evasionBound

/-- Under `B.IsZeroEvading`, the count of seeds `ρ` with `B.combine ρ v = 0` for a reachable
`v ≠ 0`, divided by the size of the seed space, is at most `B.evasionProbBound`. Fix `v` before the
draw. For a uniform seed from a nonempty seed space, this bounds the probability of the event
`B.combine ρ v = 0`. -/
theorem IsZeroEvading.evasion_prob_le [DecidableEq F] [Fintype C] {B : BatchSchedule F C t}
    (hB : B.IsZeroEvading) (v : Fin t → F) (hv : B.Reachable v) (hne : v ≠ 0) :
    (B.evasionCount v : ℚ) / Fintype.card C ≤ B.evasionProbBound := by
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
every error vector is reachable. The zero-evasion error is `(t - 1) / |F|`
(`power_isZeroEvading`). -/
def power (F : Type*) [Field F] (t : ℕ) : BatchSchedule F F t where
  coeffs := fun ρ i => ρ ^ (i : ℕ)
  Reachable := fun _ => True
  evasionBound := t - 1

/-- The powers schedule is zero-evading with `evasionBound = t - 1`. -/
theorem power_isZeroEvading [DecidableEq F] [Fintype F] (t : ℕ) : (power F t).IsZeroEvading where
  zero_evasion := fun v _ hne => power_evasion_le t v hne

/-- The coefficient of claim `i` in the powers schedule is the `i`-th power of the seed. -/
@[simp]
theorem power_coeffs (t : ℕ) (ρ : F) (i : Fin t) :
    (power F t).coeffs ρ i = ρ ^ (i : ℕ) := rfl

/-- The error of the powers schedule is `(t - 1) / |F|`. -/
theorem power_evasionProbBound [Fintype F] (t : ℕ) :
    (power F t).evasionProbBound = ((t - 1 : ℕ) : ℚ) / Fintype.card F := rfl

/-- The powers schedule is the proximity generator `powerBatchGenerator`. -/
theorem power_coeffs_eq_generator {F : Type} [Field F] (t : ℕ) :
    (power F t).coeffs = CoreDefinitions.powerBatchGenerator F t := by
  rfl

/-! ## Independent coefficients -/

/-- Independent coefficients. The seed is the vector `ρ : Fin t → F` of coefficients, and every
error vector is reachable. For `1 ≤ t`, the zero-evasion error is at most `1 / |F|`
(`independent_isZeroEvading`, `independent_evasionProbBound_le`). -/
def independent (F : Type*) [Field F] [Fintype F] (t : ℕ) : BatchSchedule F (Fin t → F) t where
  coeffs := fun ρ => ρ
  Reachable := fun _ => True
  evasionBound := Fintype.card F ^ (t - 1)

/-- Independent coefficients are zero-evading with `evasionBound = |F| ^ (t - 1)`. -/
theorem independent_isZeroEvading [DecidableEq F] [Fintype F] (t : ℕ) :
    (independent F t).IsZeroEvading where
  zero_evasion := fun _ _ hne => FrobeniusMap.card_linear_zero_le hne

/-- The coefficient of claim `i` under independent coefficients is entry `i` of the seed. -/
@[simp]
theorem independent_coeffs [Fintype F] (t : ℕ) (ρ : Fin t → F) :
    (independent F t).coeffs ρ = ρ := rfl

/-- For at least one claim, the error of independent coefficients is at most `1 / |F|`. -/
theorem independent_evasionProbBound_le [Fintype F] {t : ℕ} (ht : 1 ≤ t) :
    (independent F t).evasionProbBound ≤ 1 / Fintype.card F := by
  obtain _ | t := t
  · omega
  simp only [evasionProbBound, independent, Nat.succ_sub_one, Fintype.card_fun, Fintype.card_fin,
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
(`eqTensor_isZeroEvading`, `eqTensor_evasionProbBound_le`). -/
def eqTensor (F : Type*) [Field F] [Fintype F] (κ : ℕ) : BatchSchedule F (Fin κ → F) (2 ^ κ) where
  coeffs := fun τ j => eqKernel (bitsOf j) τ
  Reachable := fun _ => True
  evasionBound := κ * Fintype.card F ^ (κ - 1)

/-- The equality tensor is zero-evading with `evasionBound = κ * |F| ^ (κ - 1)`. -/
theorem eqTensor_isZeroEvading [DecidableEq F] [Fintype F] (κ : ℕ) :
    (eqTensor F κ).IsZeroEvading where
  zero_evasion := fun v _ hne => eqTensor_evasion_le κ v hne

/-- The coefficient of claim `j` in the equality tensor is the equality kernel of its bits with
the seed. -/
@[simp]
theorem eqTensor_coeffs [Fintype F] (κ : ℕ) (τ : Fin κ → F) (j : Fin (2 ^ κ)) :
    (eqTensor F κ).coeffs τ j = eqKernel (bitsOf j) τ := rfl

/-- The error of the equality tensor is at most `κ / |F|`. -/
theorem eqTensor_evasionProbBound_le [Fintype F] (κ : ℕ) :
    (eqTensor F κ).evasionProbBound ≤ κ / Fintype.card F := by
  cases κ with
  | zero => simp [evasionProbBound, eqTensor]
  | succ κ =>
    simp only [evasionProbBound, eqTensor, Nat.succ_sub_one, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, pow_succ]
    rw [div_mul_eq_div_div, mul_div_cancel_right₀ _ (by positivity)]

end BatchSchedule

open OracleComp
open scoped ENNReal

variable {F : Type} [Field F] {n : ℕ}

/-- **A message that the combination hides.** The message `m` fails some claim of the list
`pending`, and yet it satisfies the combined claim `cb`. -/
def CombinedFails (pending : List (LinearClaim F n)) (cb : LinearClaim F n)
    (m : Fin (2 ^ n) → F) : Prop :=
  ¬ AllHold pending m ∧ cb.Holds m

/-- **The error of one message.** The zero-evasion error of the schedule `B` as an extended
nonnegative real. Let `B` be zero-evading, and let the message be fixed before the seed is drawn,
with a reachable error vector. Then the probability that the message fails a pending claim and
passes the combination is at most this error (`prob_combinedFails_le`). -/
def evasionError {C : Type} [Fintype C] {t : ℕ} (B : BatchSchedule F C t) : ℝ≥0∞ :=
  ENNReal.ofReal (B.evasionProbBound : ℝ)

variable [DecidableEq F] {C : Type} [Fintype C] [SampleableType C] {t : ℕ}
  {B : BatchSchedule F C t}

/-- **One fixed message fails a claim and passes the combination with probability at most
`evasionError B`.** Let the schedule be zero-evading, let the indexed claims cover the pending
list, and let the error vector of the message `m` be reachable. Then a uniform seed is such that
`m` fails a pending claim and satisfies the combined claim with probability at most
`evasionError B`. -/
theorem prob_combinedFails_le (hB : B.IsZeroEvading) {pending : List (LinearClaim F n)}
    {cls : Fin t → LinearClaim F n} (hcover : ∀ cl ∈ pending, ∃ i, cls i = cl)
    {m : Fin (2 ^ n) → F} (hreach : B.Reachable fun i => (cls i).error m) :
    Pr{let ρ ← $ᵗ C}[CombinedFails pending (LinearClaim.combine (B.coeffs ρ) cls) m] ≤
      evasionError B := by
  by_cases h : AllHold pending m
  · exact (prEvent_mono _ _ (fun _ => False) fun _ hb => hb.1 h).trans
      ((prEvent_false _).le.trans zero_le)
  let v := fun i => (cls i).error m
  have hne : v ≠ 0 := by
    intro hz
    apply h
    intro cl hcl
    obtain ⟨i, rfl⟩ := hcover cl hcl
    exact (LinearClaim.holds_iff_error_eq_zero _ _).mpr (congrFun hz i)
  refine (prEvent_mono _ _ (fun ρ => B.combine ρ v = 0) ?_).trans ?_
  · intro ρ hb
    have he := (LinearClaim.holds_iff_error_eq_zero _ _).mp hb.2
    rw [LinearClaim.error_combine] at he
    exact he
  · rw [SampleableType.prEvent_uniformSample]
    exact nat_div_le_of_rat_div_le (by positivity) (hB.evasion_prob_le v hreach hne)

end Whir
