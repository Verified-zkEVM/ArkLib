/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Completeness
import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Soundness
import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.ArrayEquiv

/-!
# Acceptance tests for Binius64 lifted multi-opening over GHASH

Pins the exact axiom footprints (`[propext, Classical.choice, Quot.sound]`) of all headline
completeness, soundness, extraction, and verifier-level equivalence theorems of
`Binius.Binius64.LiftedMultiOpening`, and checks concrete GHASH soundness bounds.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

namespace ArkLibTest.Binius64LiftedMultiOpeningTest

open Binius.Binius64
open Binius.Binius64.LiftedMultiOpening

/-! ### Axiom pins on all headline theorems -/

/--
info: 'Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_completeness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liftedMultiOpening_completeness

/--
info: 'Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_rbrKnowledgeSoundness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liftedMultiOpening_rbrKnowledgeSoundness

/--
info: 'Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_rbrSoundness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liftedMultiOpening_rbrSoundness

/--
info: 'Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveKnowledgeSoundness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liftedMultiOpening_nonAdaptiveKnowledgeSoundness

/--
info: 'Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveSoundness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liftedMultiOpening_nonAdaptiveSoundness

/--
info: 'Binius.Binius64.LiftedMultiOpening.sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le

/--
info: 'Binius.Binius64.LiftedMultiOpening.closeToLocalOracle_of_closeToMultiOracle'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closeToLocalOracle_of_closeToMultiOracle

/--
info: 'Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningVerifier_verifyWith_eq_some_iff_verify'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liftedMultiOpeningVerifier_verifyWith_eq_some_iff_verify

/-! ### Concrete GHASH lifted multi-opening configuration sanity checks -/

private def sampleConfig : AdditiveFri.Batch.Config :=
  { logDimension := 3
    logInvRate := 2
    oracles := #[
      { logLift := 0, logEarlyBatchSize := 1, logLaterBatchSize := 0 },
      { logLift := 1, logEarlyBatchSize := 0, logLaterBatchSize := 0 }
    ]
    foldArities := [1, 1]
    queryCount := 4 }

private theorem sampleConfig_hasOpeningProfile : hasOpeningProfile sampleConfig = true := by
  simp [hasOpeningProfile, sampleConfig, AdditiveFri.Batch.Config.isValid,
    AdditiveFri.Batch.Config.toFri, AdditiveFri.Config.isValid,
    messageLogLength, xVariableCount, AdditiveFri.Batch.Config.maxLater]

example : FitsGhash sampleConfig.toFri.logLength := by
  decide

example : (toLiftedSchedule sampleConfig).hasOpeningProfile = true :=
  toLiftedSchedule_hasOpeningProfile sampleConfig_hasOpeningProfile

example : (toLiftedSchedule sampleConfig).isMasked = true := by
  decide

example : liftedMultiOpeningTotalError sampleConfig 2 < 1 := by
  unfold liftedMultiOpeningTotalError
  dsimp only
  rw [show toLiftedSchedule sampleConfig = ⟨[⟨0, 1, 0⟩, ⟨1, 0, 0⟩], [1, 1], 1, 2, 4⟩ by decide]
  let s : Binius.BinaryBasefold.Scheduled.FoldSchedule := ⟨1, [1, 1], 1, 2, 4⟩
  change (((2 - 1 : ℕ) : ENNReal) / 2 ^ 128 +
      (if true = true then (1 : ENNReal) / 2 ^ 128 + 2 ^ 5 / 2 ^ 128 else 0)) +
    ((4 : ℕ) : ENNReal) * (2 / 2 ^ 128) + ((1 : ℕ) : ENNReal) * (2 ^ 5 / 2 ^ 128) +
    (∑ b : Fin 2, ((s.blockWidth b.val : ℕ) : ENNReal) *
      ((2 : ENNReal) ^ (5 - s.prefixWidth (b.val + 1)) / 2 ^ 128)) +
    ((1 : ℕ) : ENNReal) * (2 ^ 2 / 2 ^ 128) + (1 / 2 + 1 / (2 * 2 ^ 2)) ^ 4 < 1
  rw [Fin.sum_univ_two]
  simp only [s, Binius.BinaryBasefold.Scheduled.FoldSchedule.blockWidth,
    Binius.BinaryBasefold.Scheduled.FoldSchedule.prefixWidth, Fin.val_zero, Fin.val_one,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    Nat.cast_one, Nat.cast_ofNat, ite_true, Nat.zero_add, Nat.reduceSub, Nat.reduceAdd]
  have hpow : (2 : ENNReal) ^ 10 ≤ (2 : ENNReal) ^ 128 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ ((1 : ENNReal) / 2 ^ 10 + (1 / 2 ^ 10 + 2 ^ 5 / 2 ^ 10)) + 4 * (2 / 2 ^ 10) +
        1 * (2 ^ 5 / 2 ^ 10) + (1 * (2 ^ 4 / 2 ^ 10) + 1 * (2 ^ 3 / 2 ^ 10)) +
        1 * (2 ^ 2 / 2 ^ 10) + (1 / 2 + 1 / (2 * 2 ^ 2)) ^ 4 := by
          gcongr
    _ < 1 := by
      have hq : ((1 : NNReal) / 2 ^ 10 + (1 / 2 ^ 10 + 2 ^ 5 / 2 ^ 10)) + 4 * (2 / 2 ^ 10) +
          1 * (2 ^ 5 / 2 ^ 10) + (1 * (2 ^ 4 / 2 ^ 10) + 1 * (2 ^ 3 / 2 ^ 10)) +
          1 * (2 ^ 2 / 2 ^ 10) + (1 / 2 + 1 / (2 * 2 ^ 2)) ^ 4 < 1 := by norm_num
      have hcoe := ENNReal.coe_lt_coe.mpr hq
      simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div, ENNReal.coe_pow,
        ENNReal.coe_ofNat, ENNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        pow_eq_zero_iff, mul_eq_zero, or_self] using hcoe

end ArkLibTest.Binius64LiftedMultiOpeningTest
