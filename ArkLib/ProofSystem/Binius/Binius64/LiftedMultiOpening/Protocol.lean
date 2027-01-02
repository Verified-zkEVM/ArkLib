/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Spec
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Protocol
public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Protocol

/-!
# Main specification of the Binius64 lifted multi-opening protocol

This module defines the main interactive specification of the Binius64 lifted multi-opening proof
by directly instantiating `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProtocol` at
the GHASH field (`Ghash`) with its ordered 128-element Gao–Mateer basis (`gaoMateerBasisFn`) and
the lifted schedule `toLiftedSchedule config` derived from `AdditiveFri.Batch.Config`.

Because it reuses `BinaryBasefold.LiftedMultiOpening` directly in `protocol` notation on
`ArkLib.Interactive`, every definition is 100% computable, and completeness
(`LiftedMultiOpening.Completeness`) and round-by-round knowledge soundness
(`LiftedMultiOpening.Soundness`) are direct instantiations of the generic theorems.
`LiftedMultiOpening.ArrayEquiv` ties this main specification to the Rust-matching array verifier
(`LiftedMultiOpening.Spec.verify`).

## Main definitions

* `Binius.Binius64.LiftedMultiOpening.toOracleLayout`,
  `Binius.Binius64.LiftedMultiOpening.toLiftedSchedule`: converts `AdditiveFri.Batch.Config` to
  `Binius.BinaryBasefold.LiftedMultiOpening.LiftedSchedule`.
* `Binius.Binius64.LiftedMultiOpening.suffixFriConfig`: single-oracle `AdditiveFri.Config`
  describing the shared suffix after Horner batching and optional 1-bit mask folding.
* `Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningProtocolSpec`,
  `liftedMultiOpeningProtocol`, `liftedMultiOpeningVerifier`, `liftedMultiOpeningProver`: main
  interactive lifted multi-opening specification, verifier, and honest prover over GHASH.

## Main statements

* `Binius.Binius64.LiftedMultiOpening.toLiftedSchedule_logOracleCount`,
  `toLiftedSchedule_maxEarly`, `toLiftedSchedule_maxLater`, `toLiftedSchedule_logDimension`,
  `toLiftedSchedule_logDomain`, `toLiftedSchedule_hasOpeningProfile`,
  `toLiftedSchedule_suffixSchedule_eq`, `toLiftedSchedule_blockWidth_pos`,
  `liftedSchedule_rate_lt_ghash`: parameter bridge identities between `AdditiveFri.Batch.Config`
  and `LiftedSchedule`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Section 4.
* [Binius64 opening verifier][binius64-opening]

[binius64-opening]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/opening.rs

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening

open Interactive Interactive.Choreo
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Binius.BinaryBasefold.LiftedMultiOpening (LiftedSchedule LiftedRelation LiftedWitness
  multiOracleBundle)
open Binius.Binius64.Opening (gaoMateerBasisFn gaoMateerBasisFn_eq toFoldSchedule)

/-! ### Schedule translation from `AdditiveFri.Batch.Config` -/

/-- Convert a Binius64 `AdditiveFri.Batch.OracleLayout` into a generic
`BinaryBasefold.LiftedMultiOpening.OracleLayout`. -/
def toOracleLayout (layout : AdditiveFri.Batch.OracleLayout) :
    BinaryBasefold.LiftedMultiOpening.OracleLayout where
  logLift := layout.logLift
  logEarlyBatchSize := layout.logEarlyBatchSize
  logLaterBatchSize := layout.logLaterBatchSize

/-- Convert a Binius64 `AdditiveFri.Batch.Config` into a generic `LiftedSchedule`. -/
def toLiftedSchedule (config : AdditiveFri.Batch.Config) : LiftedSchedule where
  oracles := config.oracles.toList.map toOracleLayout
  widths := config.foldArities
  logTerm := config.logDimension - config.foldArities.sum
  logInvRate := config.logInvRate
  queryCount := config.queryCount

/-- Single-oracle `AdditiveFri.Config` for the shared suffix after Horner batching and optional
1-bit mask folding (lanes pack `(oracleIdx, laterLane)`). -/
def suffixFriConfig (config : AdditiveFri.Batch.Config) : AdditiveFri.Config where
  logDimension := config.logDimension
  logInvRate := config.logInvRate
  logBatchSize := config.logOracleCount + config.maxLater
  foldArities := config.foldArities
  queryCount := config.queryCount

/-- Validity of `config.toFri` extracted from `config.isValid = true`. -/
theorem toFri_isValid_of_isValid {config : AdditiveFri.Batch.Config}
    (hValid : config.isValid = true) : config.toFri.IsValid := by
  simp only [AdditiveFri.Batch.Config.isValid, Bool.and_eq_true] at hValid
  exact hValid.1.2

/-- Validity of `suffixFriConfig config` extracted from `config.isValid = true`. -/
theorem suffixFriConfig_isValid {config : AdditiveFri.Batch.Config}
    (hValid : config.isValid = true) : (suffixFriConfig config).IsValid := by
  have h := toFri_isValid_of_isValid hValid
  unfold AdditiveFri.Config.IsValid AdditiveFri.Config.isValid at h ⊢
  exact h

/-- Oracle count of `toLiftedSchedule config`. -/
@[simp] theorem toLiftedSchedule_numOracles (config : AdditiveFri.Batch.Config) :
    (toLiftedSchedule config).oracles.length = config.oracles.size := by
  simp [toLiftedSchedule]

/-- Log oracle count of `toLiftedSchedule config`. -/
@[simp] theorem toLiftedSchedule_logOracleCount (config : AdditiveFri.Batch.Config) :
    (toLiftedSchedule config).logOracleCount = config.logOracleCount := by
  simp [LiftedSchedule.logOracleCount, AdditiveFri.Batch.Config.logOracleCount, toLiftedSchedule]

/-- Maximum early batch size of `toLiftedSchedule config`. -/
theorem toLiftedSchedule_maxEarly (config : AdditiveFri.Batch.Config) :
    (toLiftedSchedule config).maxEarly = config.maxEarly := by
  simp only [LiftedSchedule.maxEarly, AdditiveFri.Batch.Config.maxEarly, toLiftedSchedule,
    ← Array.foldl_toList, List.foldl_map]
  rfl

/-- Maximum later batch size of `toLiftedSchedule config`. -/
theorem toLiftedSchedule_maxLater (config : AdditiveFri.Batch.Config) :
    (toLiftedSchedule config).maxLater = config.maxLater := by
  simp only [LiftedSchedule.maxLater, AdditiveFri.Batch.Config.maxLater, toLiftedSchedule,
    ← Array.foldl_toList, List.foldl_map]
  rfl

/-- Masking flag of `toLiftedSchedule config`. -/
theorem toLiftedSchedule_isMasked (config : AdditiveFri.Batch.Config) :
    (toLiftedSchedule config).isMasked = (config.maxEarly == 1) := by
  rw [LiftedSchedule.isMasked, toLiftedSchedule_maxEarly]

/-- The suffix `FoldSchedule` of `toLiftedSchedule config` matches
`toFoldSchedule (suffixFriConfig config)`. -/
theorem toLiftedSchedule_suffixSchedule_eq (config : AdditiveFri.Batch.Config) :
    (toLiftedSchedule config).suffixSchedule = toFoldSchedule (suffixFriConfig config) := by
  unfold LiftedSchedule.suffixSchedule toFoldSchedule suffixFriConfig
  have h1 := toLiftedSchedule_logOracleCount config
  have h2 := toLiftedSchedule_maxLater config
  dsimp only [toLiftedSchedule] at h1 h2 ⊢
  congr 1
  exact congrArg₂ (· + ·) h1 h2

/-- For a valid `config`, `(toLiftedSchedule config).logDimension = config.logDimension`. -/
theorem toLiftedSchedule_logDimension {config : AdditiveFri.Batch.Config}
    (hValid : config.isValid = true) :
    (toLiftedSchedule config).logDimension = config.logDimension := by
  rw [LiftedSchedule.logDimension, toLiftedSchedule_suffixSchedule_eq]
  exact Opening.toFoldSchedule_logDimension (suffixFriConfig_isValid hValid)

/-- For a valid `config`, `(toLiftedSchedule config).logDomain = config.toFri.logLength`. -/
theorem toLiftedSchedule_logDomain {config : AdditiveFri.Batch.Config}
    (hValid : config.isValid = true) :
    (toLiftedSchedule config).logDomain = config.toFri.logLength := by
  unfold LiftedSchedule.logDomain FoldSchedule.logDomain AdditiveFri.Config.logLength
    AdditiveFri.Batch.Config.toFri
  change (toLiftedSchedule config).logDimension + config.logInvRate =
    config.logDimension + config.logInvRate
  rw [toLiftedSchedule_logDimension hValid]

/-- For a valid `config`, every committed fold block has positive width. -/
theorem toLiftedSchedule_blockWidth_pos {config : AdditiveFri.Batch.Config}
    (hValid : config.isValid = true) :
    ∀ b < (toLiftedSchedule config).suffixSchedule.numBlocks,
      0 < (toLiftedSchedule config).suffixSchedule.blockWidth b := by
  rw [toLiftedSchedule_suffixSchedule_eq]
  exact Opening.toFoldSchedule_blockWidth_pos (suffixFriConfig_isValid hValid)

/-- A Binius64 opening-profile config yields a generic `LiftedSchedule` satisfying
`LiftedSchedule.hasOpeningProfile`. -/
theorem toLiftedSchedule_hasOpeningProfile {config : AdditiveFri.Batch.Config}
    (hProfile : hasOpeningProfile config = true) :
    (toLiftedSchedule config).hasOpeningProfile = true := by
  have hValid : config.isValid = true := by
    simp only [hasOpeningProfile, Bool.and_eq_true] at hProfile; exact hProfile.1.1
  have hDim : (toLiftedSchedule config).logDimension = config.logDimension :=
    toLiftedSchedule_logDimension hValid
  have hMaxLater : (toLiftedSchedule config).maxLater = config.maxLater :=
    toLiftedSchedule_maxLater config
  simp only [hasOpeningProfile, AdditiveFri.Batch.Config.isValid, Bool.and_eq_true,
    Bool.not_eq_true'] at hProfile
  rcases hProfile with ⟨⟨⟨⟨hNonEmpty, _⟩, hLiftAll⟩, hLayoutAll⟩, hAnyFull⟩
  unfold LiftedSchedule.hasOpeningProfile
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [toLiftedSchedule] using hNonEmpty
  · intro layout hmem
    simp only [toLiftedSchedule, List.mem_map] at hmem
    obtain ⟨o, ho, rfl⟩ := hmem
    have hLift := Array.all_eq_true_iff_forall_mem.mp hLiftAll o (Array.mem_toList_iff.mp ho)
    have hLay := Array.all_eq_true_iff_forall_mem.mp hLayoutAll o (Array.mem_toList_iff.mp ho)
    simp only [decide_eq_true_eq] at hLift
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hLay
    rw [hDim]
    exact ⟨hLift, hLay⟩
  · rw [← Array.any_toList, List.any_eq_true] at hAnyFull
    obtain ⟨o, ho, hEq⟩ := hAnyFull
    refine ⟨toOracleLayout o, ?_, ?_⟩
    · exact List.mem_map_of_mem ho
    · simp only [beq_iff_eq, messageLogLength, xVariableCount] at hEq
      unfold LiftedSchedule.messageLogLength LiftedSchedule.xVariableCount
      rw [hDim, hMaxLater]
      exact hEq

/-- Fitting `config.toFri.logLength` inside `ghashDegree = 128` supplies the strict rate
inequality needed by `BinaryBasefold.LiftedMultiOpening` soundness. -/
theorem liftedSchedule_rate_lt_ghash {config : AdditiveFri.Batch.Config}
    (hValid : config.isValid = true) (hDom : FitsGhash config.toFri.logLength) :
    (toLiftedSchedule config).logDimension + (toLiftedSchedule config).logInvRate <
      ghashDegree := by
  rw [toLiftedSchedule_logDimension hValid]
  exact hDom

/-! ### Main interactive protocol, verifier, and honest prover -/

/-- Protocol spec of the Binius64 lifted multi-opening protocol over GHASH. -/
abbrev liftedMultiOpeningProtocolSpec (config : AdditiveFri.Batch.Config) : OracleProtocolSpec :=
  BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProtocolSpec Ghash (toLiftedSchedule config)

/-- Main interactive specification of the Binius64 lifted multi-opening protocol over GHASH,
instantiating `BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProtocol` at `Ghash` with the
Gao–Mateer basis `gaoMateerBasisFn`. -/
def liftedMultiOpeningProtocol (config : AdditiveFri.Batch.Config) :
    OracleScript
      (List (LiftedRelation Ghash (toLiftedSchedule config)))
      (multiOracleBundle Ghash (toLiftedSchedule config))
      Unit OracleBundle.empty
      (liftedMultiOpeningProtocolSpec config)
      (LiftedWitness Ghash (toLiftedSchedule config))
      (Sumcheck.Input Ghash 1 (toLiftedSchedule config).suffixSchedule.totalRounds) :=
  BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProtocol gaoMateerBasisFn
    (toLiftedSchedule config)

/-- Main oracle verifier of the Binius64 lifted multi-opening protocol over GHASH. -/
def liftedMultiOpeningVerifier (config : AdditiveFri.Batch.Config) :=
  oracleVerifier (liftedMultiOpeningProtocol config)

/-- Honest oracle prover of the Binius64 lifted multi-opening protocol over GHASH. -/
def liftedMultiOpeningProver (config : AdditiveFri.Batch.Config) :=
  oracleProver (liftedMultiOpeningProtocol config)

end Binius.Binius64.LiftedMultiOpening
