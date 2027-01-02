/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Protocol
public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Soundness

/-!
# Soundness of the Binius64 lifted multi-opening proof

Instantiates `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_rbrKnowledgeSoundness`,
`liftedMultiOpening_rbrSoundness`, `liftedMultiOpening_nonAdaptiveKnowledgeSoundness`,
`liftedMultiOpening_nonAdaptiveSoundness`,
`sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le`, and
`closeToLocalOracle_of_closeToMultiOracle` at `Ghash` (`|Ghash| = 2^128`) with
`gaoMateerBasis` and `toLiftedSchedule config`.

## Main definitions

* `Binius.Binius64.LiftedMultiOpening.liftedKnowledgeRel`, `liftedLanguage`: input knowledge
  relation and language of `liftedMultiOpeningProtocol`.
* `Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningKnowledgeError`,
  `liftedMultiOpeningTotalError`: per-challenge-node RBR knowledge error and its explicit GHASH
  path-sum upper bound with `2^128` field-size denominator.

## Main statements

* `Binius.Binius64.LiftedMultiOpening.sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le`:
  path-sum bound with explicit `2^128` denominator.
* `Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_rbrKnowledgeSoundness`: headline
  `OracleVerifier.rbrKnowledgeSoundness`.
* `Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_rbrSoundness`: headline
  `OracleVerifier.rbrSoundness`.
* `Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_nonAdaptiveKnowledgeSoundness`,
  `liftedMultiOpening_nonAdaptiveSoundness`: non-adaptive knowledge soundness and soundness
  bounded by `liftedMultiOpeningTotalError`.
* `Binius.Binius64.LiftedMultiOpening.closeToLocalOracle_of_closeToMultiOracle`: per-oracle UDR
  extraction on each local Gao–Mateer domain.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening

open Interactive Interactive.Choreo
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Binius.BinaryBasefold.LiftedMultiOpening (LiftedRelation LiftedWitness multiOracleBundle
  CloseToMultiOracle CloseToLocalOracle)
open Binius.Binius64.Opening (gaoMateerBasisFn gaoMateerBasisFn_eq)
open scoped ENNReal Binius.Binius64

noncomputable section

/-- Validity extracted from `hasOpeningProfile config = true`. -/
theorem isValid_of_hasOpeningProfile {config : AdditiveFri.Batch.Config}
    (hProfile : hasOpeningProfile config = true) : config.isValid = true := by
  simp only [hasOpeningProfile, Bool.and_eq_true] at hProfile
  exact hProfile.1.1

/-- Input knowledge relation of `liftedMultiOpeningProtocol`: at most `cap` evaluation relations
hold on the extracted witness `w`, and the multi-oracle bundle is within unique-decoding radius of
`encodeMultiOracle gaoMateerBasisFn (toLiftedSchedule config) w`. -/
def liftedKnowledgeRel (config : AdditiveFri.Batch.Config)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (cap : ℕ) :
    Set ((List (LiftedRelation Ghash (toLiftedSchedule config)) ×
        (multiOracleBundle Ghash (toLiftedSchedule config)).Data) ×
      LiftedWitness Ghash (toLiftedSchedule config)) :=
  haveI : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  haveI : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  haveI : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  haveI : NeZero (toLiftedSchedule config).logDimension := by
    rw [toLiftedSchedule_logDimension (isValid_of_hasOpeningProfile hProfile)]; infer_instance
  haveI : NeZero (toLiftedSchedule config).logInvRate := ‹NeZero config.logInvRate›
  BinaryBasefold.LiftedMultiOpening.liftedKnowledgeRel (ZMod 2) gaoMateerBasis
    (toLiftedSchedule config)
    (liftedSchedule_rate_lt_ghash (isValid_of_hasOpeningProfile hProfile) hDom)
    gaoMateerBasisFn cap

/-- Input language of `liftedMultiOpeningProtocol`: existence of a witness `w` satisfying
`liftedKnowledgeRel`. -/
abbrev liftedLanguage (config : AdditiveFri.Batch.Config)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (cap : ℕ) :
    Set (List (LiftedRelation Ghash (toLiftedSchedule config)) ×
      (multiOracleBundle Ghash (toLiftedSchedule config)).Data) :=
  (liftedKnowledgeRel config hProfile hDom cap).language

/-- Per-challenge-node RBR knowledge error of `liftedMultiOpeningProtocol`. -/
def liftedMultiOpeningKnowledgeError (config : AdditiveFri.Batch.Config) (cap : ℕ) :
    ChallengeNode oracleRoles (liftedMultiOpeningProtocolSpec config) → ℝ≥0∞ :=
  BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningKnowledgeError Ghash
    (toLiftedSchedule config) cap

/-- Explicit GHASH total-error upper bound across all challenge nodes of
`liftedMultiOpeningProtocol`, with `2 ^ 128` field-size denominator. -/
def liftedMultiOpeningTotalError (config : AdditiveFri.Batch.Config) (cap : ℕ) : ℝ≥0∞ :=
  let cfg := toLiftedSchedule config
  let s := cfg.suffixSchedule
  ((cap - 1 : ℕ) : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞) +
  (if cfg.isMasked then
      (1 : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞) + (2 ^ cfg.logDomain : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)
    else 0) +
  (s.totalRounds : ℝ≥0∞) * (2 / (2 ^ 128 : ℝ≥0∞)) +
  (s.logBatchSize : ℝ≥0∞) * ((2 ^ s.logDomain : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
  (∑ b : Fin s.numBlocks,
    (s.blockWidth b : ℝ≥0∞) *
      ((2 ^ (s.logDomain - s.prefixWidth (b + 1)) : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞))) +
  (s.logTerm : ℝ≥0∞) * ((2 ^ s.logInvRate : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
  ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ s.logInvRate)) ^ s.queryCount

/-- **GHASH path-sum error bound**: along every transcript path of `liftedMultiOpeningProtocolSpec`,
the per-node RBR knowledge errors sum to at most `liftedMultiOpeningTotalError config cap`. -/
theorem sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le
    (config : AdditiveFri.Batch.Config) (cap : ℕ)
    (path : PFunctor.FreeM.Path (liftedMultiOpeningProtocolSpec config)) :
    ∑ c ∈ challengeNodesOn oracleRoles (liftedMultiOpeningProtocolSpec config) path,
        liftedMultiOpeningKnowledgeError config cap c ≤
      liftedMultiOpeningTotalError config cap := by
  have h :=
    BinaryBasefold.LiftedMultiOpening.sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le
      (L := Ghash) (toLiftedSchedule config) cap path
  have hcard : (Fintype.card Ghash : ℝ≥0∞) = (2 ^ 128 : ℝ≥0∞) := by
    rw [card_ghash]; norm_cast
  simpa only [liftedMultiOpeningKnowledgeError, liftedMultiOpeningTotalError,
    BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningTotalError, hcard] using h

/-- **Round-by-round knowledge soundness of the Binius64 lifted multi-opening proof**. -/
theorem liftedMultiOpening_rbrKnowledgeSoundness (config : AdditiveFri.Batch.Config)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (cap : ℕ) :
    (liftedMultiOpeningVerifier config).rbrKnowledgeSoundness
      (liftedKnowledgeRel config hProfile hDom cap) Set.univ.unitRelation
      (liftedMultiOpeningKnowledgeError config cap) := by
  have hValid := isValid_of_hasOpeningProfile hProfile
  have : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have : NeZero (toLiftedSchedule config).logDimension := by
    rw [toLiftedSchedule_logDimension hValid]; infer_instance
  have : NeZero (toLiftedSchedule config).logInvRate := ‹NeZero config.logInvRate›
  exact BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_rbrKnowledgeSoundness
    (ZMod 2) gaoMateerBasis (toLiftedSchedule config)
    (liftedSchedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn gaoMateerBasisFn_eq
    (toLiftedSchedule_hasOpeningProfile hProfile)
    (toLiftedSchedule_blockWidth_pos hValid) cap

/-- **Round-by-round soundness of the Binius64 lifted multi-opening proof**. -/
theorem liftedMultiOpening_rbrSoundness (config : AdditiveFri.Batch.Config)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (cap : ℕ) :
    (liftedMultiOpeningVerifier config).rbrSoundness
      (liftedLanguage config hProfile hDom cap) Set.univ
      (liftedMultiOpeningKnowledgeError config cap) :=
  OracleVerifier.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput
    (V := liftedMultiOpeningVerifier config)
    (draw := challengeQueryImpl oracleRoles (liftedMultiOpeningProtocolSpec config))
    (inputRelation := liftedKnowledgeRel config hProfile hDom cap)
    (outputLanguage := Set.univ)
    (ε := liftedMultiOpeningKnowledgeError config cap)
    (liftedMultiOpening_rbrKnowledgeSoundness config hProfile hDom cap)

/-- **Non-adaptive knowledge soundness of the Binius64 lifted multi-opening proof** with explicit
GHASH total error `liftedMultiOpeningTotalError config cap`. -/
theorem liftedMultiOpening_nonAdaptiveKnowledgeSoundness (config : AdditiveFri.Batch.Config)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (cap : ℕ)
    (ProverOut : OracleTranscript (liftedMultiOpeningProtocolSpec config) → Type) :
    (liftedMultiOpeningVerifier config).nonAdaptiveKnowledgeSoundness (ProverOut := ProverOut)
      (liftedKnowledgeRel config hProfile hDom cap) Set.univ.unitRelation
      Extractor.OutputDecoder.unit
      (liftedMultiOpeningTotalError config cap) :=
  OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le
    (liftedMultiOpening_rbrKnowledgeSoundness config hProfile hDom cap)
    Extractor.OutputDecoder.unit
    (sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le config cap)

/-- **Non-adaptive soundness of the Binius64 lifted multi-opening proof** with explicit GHASH
total error `liftedMultiOpeningTotalError config cap`. -/
theorem liftedMultiOpening_nonAdaptiveSoundness (config : AdditiveFri.Batch.Config)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (cap : ℕ) :
    (liftedMultiOpeningVerifier config).nonAdaptiveSoundness
      (liftedLanguage config hProfile hDom cap) Set.univ
      (liftedMultiOpeningTotalError config cap) :=
  OracleVerifier.nonAdaptiveSoundnessWithOracle_mono
    (OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing
      (liftedMultiOpening_rbrSoundness config hProfile hDom cap))
    (iSup_le (sum_challengeNodesOn_liftedMultiOpeningKnowledgeError_le config cap))

/-- **Per-oracle unique-decoding extraction over GHASH**: if the multi-oracle bundle satisfies
`CloseToMultiOracle`, then each individual oracle `i` is within unique-decoding radius of its
honest local encoding on the local Gao–Mateer domain. -/
theorem closeToLocalOracle_of_closeToMultiOracle (config : AdditiveFri.Batch.Config)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (data : (multiOracleBundle Ghash (toLiftedSchedule config)).Data)
    (w : LiftedWitness Ghash (toLiftedSchedule config))
    (i : Fin (toLiftedSchedule config).oracles.length) :
    haveI : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
    haveI : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
      ⟨linearIndependent_gaoMateerBasis⟩
    haveI : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
    haveI : NeZero (toLiftedSchedule config).logDimension := by
      rw [toLiftedSchedule_logDimension (isValid_of_hasOpeningProfile hProfile)]; infer_instance
    haveI : NeZero (toLiftedSchedule config).logInvRate := ‹NeZero config.logInvRate›
    CloseToMultiOracle (ZMod 2) gaoMateerBasis (toLiftedSchedule config)
        (liftedSchedule_rate_lt_ghash (isValid_of_hasOpeningProfile hProfile) hDom)
        gaoMateerBasisFn data w →
      CloseToLocalOracle (ZMod 2) gaoMateerBasis (toLiftedSchedule config)
        (liftedSchedule_rate_lt_ghash (isValid_of_hasOpeningProfile hProfile) hDom)
        gaoMateerBasisFn data w i
        ((toLiftedSchedule config).opening_profile_oracle
          (toLiftedSchedule_hasOpeningProfile hProfile) i).1 := by
  have hValid := isValid_of_hasOpeningProfile hProfile
  have : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have : NeZero (toLiftedSchedule config).logDimension := by
    rw [toLiftedSchedule_logDimension hValid]; infer_instance
  have : NeZero (toLiftedSchedule config).logInvRate := ‹NeZero config.logInvRate›
  intro hClose
  exact BinaryBasefold.LiftedMultiOpening.closeToLocalOracle_of_closeToMultiOracle
    (ZMod 2) gaoMateerBasis (toLiftedSchedule config)
    (liftedSchedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn gaoMateerBasisFn_eq
    (toLiftedSchedule_hasOpeningProfile hProfile) hClose i

end

end Binius.Binius64.LiftedMultiOpening
