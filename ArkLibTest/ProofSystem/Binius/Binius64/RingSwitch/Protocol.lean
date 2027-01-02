/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.ArrayEquiv
import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Completeness
import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Soundness

/-!
# Acceptance and axiom tests for the Binius64 single-oracle ring-switched opening

Verifies that all headline completeness, soundness, and verifier-equivalence theorems of
`Binius.Binius64.RingSwitch` depend only on Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`, checks a concrete interleaved multi-block
configuration with `ringSwitchTotalError < 1`, and instantiates the headline completeness and
soundness theorems on concrete parameters.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

/--
info: 'Binius.Binius64.RingSwitch.ringSwitch_completeness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.RingSwitch.ringSwitch_completeness

/--
info: 'Binius.Binius64.RingSwitch.ringSwitch_rbrKnowledgeSoundness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.RingSwitch.ringSwitch_rbrKnowledgeSoundness

/--
info: 'Binius.Binius64.RingSwitch.ringSwitch_rbrSoundness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.RingSwitch.ringSwitch_rbrSoundness

/--
info: 'Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveKnowledgeSoundness

/--
info: 'Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveSoundness' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.RingSwitch.ringSwitch_nonAdaptiveSoundness

/--
info: 'Binius.Binius64.RingSwitch.ringSwitchVerifier_verifyWith_eq_some_iff_verify' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binius.Binius64.RingSwitch.ringSwitchVerifier_verifyWith_eq_some_iff_verify

namespace ArkLibTest.Binius64.RingSwitchProtocol

open Interactive Interactive.Choreo OracleComp
open Binius.Binius64 Binius.Binius64.RingSwitch Binius.Binius64.Opening
open scoped ENNReal NNReal

/-- Concrete valid interleaved ring-switched opening configuration (`logDimension = 4`,
`logInvRate = 1`, `logBatchSize = 1`, `foldArities = [2, 1]`, `queryCount = 2`). -/
def sampleConfig : AdditiveFri.Config :=
  { logDimension := 4
    logInvRate := 1
    logBatchSize := 1
    foldArities := [2, 1]
    queryCount := 2 }

local instance : NeZero sampleConfig.logDimension := ⟨by decide⟩
local instance : NeZero sampleConfig.logInvRate := ⟨by decide⟩

/-- `sampleConfig` satisfies `IsValid` and fits inside the 128-bit GHASH domain. -/
theorem sampleConfig_valid : sampleConfig.IsValid ∧ FitsGhash sampleConfig.logLength := by
  decide

/-- `ringSwitchTotalError sampleConfig < 1`, confirming nontrivial GHASH soundness on concrete
parameters. -/
theorem sampleConfig_totalError_lt_one : ringSwitchTotalError sampleConfig < 1 := by
  unfold ringSwitchTotalError openingTotalError
  change (7 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞) +
    ((5 : ℝ≥0∞) * (2 / (2 ^ 128 : ℝ≥0∞)) +
      (1 : ℝ≥0∞) * ((2 ^ 5 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
      (∑ b : Fin 2,
        ((toFoldSchedule sampleConfig).blockWidth b : ℝ≥0∞) *
          ((2 ^ (5 - (toFoldSchedule sampleConfig).prefixWidth (b + 1)) : ℝ≥0∞) /
            (2 ^ 128 : ℝ≥0∞))) +
      (1 : ℝ≥0∞) * ((2 ^ 1 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
      ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ 1)) ^ 2) < 1
  rw [Fin.sum_univ_two]
  change (7 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞) +
    ((5 : ℝ≥0∞) * (2 / (2 ^ 128 : ℝ≥0∞)) +
      (1 : ℝ≥0∞) * ((2 ^ 5 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
      ((2 : ℝ≥0∞) * ((2 ^ 3 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
        (1 : ℝ≥0∞) * ((2 ^ 2 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞))) +
      (1 : ℝ≥0∞) * ((2 ^ 1 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
      ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ 1)) ^ 2) < 1
  have hcast :
      (((7 : ℝ≥0) / 2 ^ 128 +
        ((5 : ℝ≥0) * (2 / 2 ^ 128) + 1 * (2 ^ 5 / 2 ^ 128) +
          (2 * (2 ^ 3 / 2 ^ 128) + 1 * (2 ^ 2 / 2 ^ 128)) +
          1 * (2 ^ 1 / 2 ^ 128) + (1 / 2 + 1 / (2 * 2 ^ 1)) ^ 2) : ℝ≥0) : ℝ≥0∞) <
      ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_lt_coe]
    norm_num
  rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add,
    ENNReal.coe_add, ENNReal.coe_pow, ENNReal.coe_add,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_mul,
    ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num),
    ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num),
    ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num), ENNReal.coe_mul] at hcast
  simpa only [ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_one] using hcast

example (oracle : StatefulOracle unifSpec
    (challengeSpec oracleRoles (ringSwitchProtocolSpec sampleConfig))) :
    (oracleReduction (ringSwitchProtocol sampleConfig 0)).completenessWithOracle oracle
      (ringSwitchInputRel sampleConfig 0) Set.univ 0 :=
  ringSwitch_completeness sampleConfig 0 (by decide) (by decide) oracle

example : (ringSwitchVerifier sampleConfig 0).rbrKnowledgeSoundness
    (ringSwitchKnowledgeRel sampleConfig 0 (by decide) (by decide))
    Set.univ.unitRelation
    (ringSwitchKnowledgeError sampleConfig) :=
  ringSwitch_rbrKnowledgeSoundness sampleConfig 0 (by decide) (by decide)

example : (ringSwitchVerifier sampleConfig 0).nonAdaptiveSoundness
    (ringSwitchLanguage sampleConfig 0 (by decide) (by decide))
    Set.univ
    (ringSwitchTotalError sampleConfig) :=
  ringSwitch_nonAdaptiveSoundness sampleConfig 0 (by decide) (by decide)

end ArkLibTest.Binius64.RingSwitchProtocol
