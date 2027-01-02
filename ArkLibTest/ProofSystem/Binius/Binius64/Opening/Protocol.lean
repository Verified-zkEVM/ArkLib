/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.Binius64.Opening.ArrayEquiv
import ArkLib.ProofSystem.Binius.Binius64.Opening.Completeness
import ArkLib.ProofSystem.Binius.Binius64.Opening.Soundness

/-!
# Acceptance and axiom tests for the Binius64 single-oracle opening protocol

Verifies that all headline completeness, soundness, and verifier-equivalence theorems of
`Binius.Binius64.Opening` depend only on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`, and checks a concrete valid configuration whose
`openingTotalError` is strictly less than `1`.

## Main statements

* `#guard_msgs` `#print axioms` pins for `opening_completeness`, `opening_rbrKnowledgeSoundness`,
  `opening_rbrSoundness`, `opening_nonAdaptiveKnowledgeSoundness`, and
  `openingVerifier_verifyWith_eq_some_iff_verify`.
* `Binius.Binius64.OpeningTest.sampleConfig_totalError_lt_one`: concrete parameter check showing
  `openingTotalError sampleConfig < 1`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

/--
info: 'Binius.Binius64.Opening.opening_completeness' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.Opening.opening_completeness

/--
info: 'Binius.Binius64.Opening.opening_rbrKnowledgeSoundness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.Opening.opening_rbrKnowledgeSoundness

/--
info: 'Binius.Binius64.Opening.opening_rbrSoundness' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.Opening.opening_rbrSoundness

/--
info: 'Binius.Binius64.Opening.opening_nonAdaptiveKnowledgeSoundness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.Opening.opening_nonAdaptiveKnowledgeSoundness

/--
info: 'Binius.Binius64.Opening.openingVerifier_verifyWith_eq_some_iff_verify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.Opening.openingVerifier_verifyWith_eq_some_iff_verify

namespace Binius.Binius64.OpeningTest

open Binius.Binius64 Binius.Binius64.Opening Binius.BinaryBasefold.Scheduled
open scoped ENNReal NNReal

/-- Concrete valid interleaved single-oracle opening configuration (`logBatchSize = 1`,
`foldArities = [2, 1]`, `logDimension = 4`, `logInvRate = 1`, `queryCount = 2`). -/
def sampleConfig : AdditiveFri.Config :=
  { logDimension := 4
    logInvRate := 1
    logBatchSize := 1
    foldArities := [2, 1]
    queryCount := 2 }

/-- `sampleConfig` satisfies `IsValid` and fits inside the 128-bit GHASH domain. -/
theorem sampleConfig_valid : sampleConfig.IsValid ∧ FitsGhash sampleConfig.logLength := by
  decide

/-- `openingTotalError sampleConfig < 1`, confirming nontrivial GHASH soundness on concrete
parameters. -/
theorem sampleConfig_totalError_lt_one : openingTotalError sampleConfig < 1 := by
  unfold openingTotalError
  change (5 : ℝ≥0∞) * (2 / (2 ^ 128 : ℝ≥0∞)) +
    (1 : ℝ≥0∞) * ((2 ^ 5 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
    (∑ b : Fin 2,
      ((toFoldSchedule sampleConfig).blockWidth b : ℝ≥0∞) *
        ((2 ^ (5 - (toFoldSchedule sampleConfig).prefixWidth (b + 1)) : ℝ≥0∞) /
          (2 ^ 128 : ℝ≥0∞))) +
    (1 : ℝ≥0∞) * ((2 ^ 1 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
    ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ 1)) ^ 2 < 1
  rw [Fin.sum_univ_two]
  change (5 : ℝ≥0∞) * (2 / (2 ^ 128 : ℝ≥0∞)) +
    (1 : ℝ≥0∞) * ((2 ^ 5 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
    ((2 : ℝ≥0∞) * ((2 ^ 3 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
      (1 : ℝ≥0∞) * ((2 ^ 2 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞))) +
    (1 : ℝ≥0∞) * ((2 ^ 1 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
    ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ 1)) ^ 2 < 1
  have hcast :
      (((5 : ℝ≥0) * (2 / 2 ^ 128) + 1 * (2 ^ 5 / 2 ^ 128) +
        (2 * (2 ^ 3 / 2 ^ 128) + 1 * (2 ^ 2 / 2 ^ 128)) +
        1 * (2 ^ 1 / 2 ^ 128) + (1 / 2 + 1 / (2 * 2 ^ 1)) ^ 2 : ℝ≥0) : ℝ≥0∞) <
      ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe]
    norm_num
  rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add,
    ENNReal.coe_pow, ENNReal.coe_add,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul,
    ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num),
    ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num),
    ENNReal.coe_div (by norm_num), ENNReal.coe_mul] at hcast
  simpa only [ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one] using hcast

end Binius.Binius64.OpeningTest
