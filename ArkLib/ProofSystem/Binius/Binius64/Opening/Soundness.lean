/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Implications.KnowledgeSoundness
public import ArkLib.Interactive.Security.RoundByRound.SoundnessOfKnowledge
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Protocol
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Soundness

/-!
# Soundness of the Binius64 single-oracle opening proof

Instantiates `Binius.BinaryBasefold.Scheduled.scheduledBasefold_rbrKnowledgeSoundness` and
`sum_challengeNodesOn_scheduledKnowledgeError_le` at `Ghash` (`|Ghash| = 2^128`) with
`gaoMateerBasis` and `toFoldSchedule config`, obtaining:

* **Round-by-round knowledge soundness** (`opening_rbrKnowledgeSoundness`) and
  **round-by-round soundness** (`opening_rbrSoundness`),
* **Concrete GHASH error sum** (`sum_challengeNodesOn_openingKnowledgeError_le`) with
  denominator `2^128`,
* **Non-adaptive knowledge soundness** (`opening_nonAdaptiveKnowledgeSoundness`).

## Main definitions

* `Binius.Binius64.Opening.openingKnowledgeRel`, `openingLanguage`: input knowledge relation
  and language of `openingProtocol`.
* `Binius.Binius64.Opening.openingKnowledgeError`, `openingTotalError`: per-challenge-node
  RBR knowledge error and its explicit GHASH path-sum upper bound.

## Main statements

* `Binius.Binius64.Opening.sum_challengeNodesOn_openingKnowledgeError_le`: path-sum bound
  with explicit `2^128` field-size denominator.
* `Binius.Binius64.Opening.opening_rbrKnowledgeSoundness`: headline
  `OracleVerifier.rbrKnowledgeSoundness`.
* `Binius.Binius64.Opening.opening_rbrSoundness`: headline `OracleVerifier.rbrSoundness`.
* `Binius.Binius64.Opening.opening_nonAdaptiveKnowledgeSoundness`: headline
  `OracleVerifier.nonAdaptiveKnowledgeSoundness`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open Interactive Interactive.Choreo
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Sumcheck (Input)
open scoped ENNReal Binius.Binius64

noncomputable section

/-- Input knowledge relation of `openingProtocol`: the product-sum claim equals
`tableInnerProduct` and the initial interleaved oracle `w₀` is within unique-decoding radius of
`encodeInterleaved gaoMateerBasisFn (toFoldSchedule config) t`. -/
def openingKnowledgeRel (config : AdditiveFri.Config) [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    Set (((Ghash × (ℕ → Ghash)) × (Ghash → Fin (2 ^ config.logBatchSize) → Ghash)) ×
      Input Ghash 1 (toFoldSchedule config).totalRounds) :=
  haveI : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  haveI : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  haveI : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  haveI : NeZero (toFoldSchedule config).logInvRate := ‹NeZero config.logInvRate›
  scheduledKnowledgeRel (ZMod 2) gaoMateerBasis (toFoldSchedule config)
    (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn

/-- Input language of `openingProtocol`: existence of a witness `t` satisfying
`openingKnowledgeRel`. -/
abbrev openingLanguage (config : AdditiveFri.Config) [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    Set ((Ghash × (ℕ → Ghash)) × (Ghash → Fin (2 ^ config.logBatchSize) → Ghash)) :=
  (openingKnowledgeRel config hValid hDom).language

/-- Per-challenge-node RBR knowledge error of `openingProtocol`. -/
def openingKnowledgeError (config : AdditiveFri.Config) :
    ChallengeNode oracleRoles (openingProtocolSpec config) → ℝ≥0∞ :=
  scheduledKnowledgeError Ghash (toFoldSchedule config)

/-- Explicit GHASH total-error upper bound across all challenge nodes of `openingProtocol`. -/
def openingTotalError (config : AdditiveFri.Config) : ℝ≥0∞ :=
  let s := toFoldSchedule config
  (s.totalRounds : ℝ≥0∞) * (2 / (2 ^ 128 : ℝ≥0∞)) +
  (s.logBatchSize : ℝ≥0∞) * ((2 ^ s.logDomain : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
  (∑ b : Fin s.numBlocks,
    (s.blockWidth b : ℝ≥0∞) *
      ((2 ^ (s.logDomain - s.prefixWidth (b + 1)) : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞))) +
  (s.logTerm : ℝ≥0∞) * ((2 ^ s.logInvRate : ℝ≥0∞) / (2 ^ 128 : ℝ≥0∞)) +
  ((1 / 2 : ℝ≥0∞) + 1 / (2 * 2 ^ s.logInvRate)) ^ s.queryCount

/-- **GHASH path-sum error bound**: along every transcript path of `openingProtocolSpec`,
the per-node RBR knowledge errors sum to at most `openingTotalError config`. -/
theorem sum_challengeNodesOn_openingKnowledgeError_le (config : AdditiveFri.Config)
    (path : PFunctor.FreeM.Path (openingProtocolSpec config)) :
    ∑ c ∈ challengeNodesOn oracleRoles (openingProtocolSpec config) path,
        openingKnowledgeError config c ≤
      openingTotalError config := by
  have h := sum_challengeNodesOn_scheduledKnowledgeError_le (L := Ghash)
    (toFoldSchedule config) path
  have hcard : (Fintype.card Ghash : ℝ≥0∞) = (2 ^ 128 : ℝ≥0∞) := by
    rw [card_ghash]; norm_cast
  simpa only [openingKnowledgeError, openingTotalError, hcard] using h

/-- **Round-by-round knowledge soundness of the Binius64 single-oracle opening proof**. -/
theorem opening_rbrKnowledgeSoundness (config : AdditiveFri.Config)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    (openingVerifier config).rbrKnowledgeSoundness
      (openingKnowledgeRel config hValid hDom) Set.univ.unitRelation
      (openingKnowledgeError config) := by
  have : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have : NeZero (toFoldSchedule config).logDimension := by
    rw [toFoldSchedule_logDimension hValid]; infer_instance
  have : NeZero (toFoldSchedule config).logInvRate := ‹NeZero config.logInvRate›
  exact scheduledBasefold_rbrKnowledgeSoundness (ZMod 2) gaoMateerBasis (toFoldSchedule config)
    (schedule_rate_lt_ghash hValid hDom) gaoMateerBasisFn gaoMateerBasisFn_eq
    (toFoldSchedule_blockWidth_pos hValid)

/-- **Round-by-round soundness of the Binius64 single-oracle opening proof** (derived directly
from `opening_rbrKnowledgeSoundness` via
`OracleVerifier.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput`). -/
theorem opening_rbrSoundness (config : AdditiveFri.Config)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    (openingVerifier config).rbrSoundness
      (openingLanguage config hValid hDom) Set.univ
      (openingKnowledgeError config) :=
  OracleVerifier.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unitOutput
    (V := openingVerifier config)
    (draw := challengeQueryImpl oracleRoles (openingProtocolSpec config))
    (inputRelation := openingKnowledgeRel config hValid hDom)
    (outputLanguage := Set.univ)
    (ε := openingKnowledgeError config)
    (opening_rbrKnowledgeSoundness config hValid hDom)

/-- **Non-adaptive knowledge soundness of the Binius64 single-oracle opening proof** with
explicit GHASH error `openingTotalError config`. -/
theorem opening_nonAdaptiveKnowledgeSoundness (config : AdditiveFri.Config)
    [NeZero config.logDimension] [NeZero config.logInvRate]
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength)
    (ProverOut : OracleTranscript (openingProtocolSpec config) → Type) :
    (openingVerifier config).nonAdaptiveKnowledgeSoundness (ProverOut := ProverOut)
      (openingKnowledgeRel config hValid hDom) Set.univ.unitRelation
      Extractor.OutputDecoder.unit
      (openingTotalError config) :=
  OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le
    (opening_rbrKnowledgeSoundness config hValid hDom)
    Extractor.OutputDecoder.unit
    (sum_challengeNodesOn_openingKnowledgeError_le config)

end

end Binius.Binius64.Opening
