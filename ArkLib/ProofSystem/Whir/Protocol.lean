/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Chain
public import ArkLib.ProofSystem.Whir.Protocol.Level
public import ArkLib.ProofSystem.Whir.Protocol.LevelSecurity
public import ArkLib.ProofSystem.Whir.Protocol.MeasuredKnowledge
public import ArkLib.ProofSystem.Whir.Protocol.Overflow
public import ArkLib.ProofSystem.Whir.Protocol.Security

/-!
# The generic multi-level WHIR protocol

This module imports the generic WHIR protocol, built from the stage library
(`ArkLib.ProofSystem.Whir.Stage`) and the stage security lemmas
(`ArkLib.ProofSystem.Whir.Security`).
Each level either commits the full folded message or sends the high coefficients in the clear
and commits the low part. The closing stage can run Sum-check before its terminal check.

## Main definitions

* `Whir.LevelSpec`, `Whir.levelStep`, `Whir.LevelSpec.withFamily` (`Protocol/Level.lean`):
  ordinary levels with configurable sampling, replies and fixed or count-indexed batching.
* `Whir.OverflowSpec`, `Whir.overflowStep` (`Protocol/Overflow.lean`): working rows with room
  for degree growth, low commitments, clear high coefficients and sampled reads.
* `Whir.CloseSpec`, `Whir.TailMode`, `Whir.closeStage`, `Whir.Levels`, `Whir.WhirSpec`, `Whir.whir`
  (`Protocol/Chain.lean`): the closing stage, the telescope of levels and the protocol.
* `Whir.levelStepKnowledgeStateFunction`, `Whir.overflowStepKnowledgeStateFunction`,
  `Whir.closeStageKnowledgeStateFunction`, `Whir.whirLevelsKnowledgeStateFunction`,
  `Whir.whirKnowledgeStateFunction` in `Protocol/LevelSecurity.lean`, `Protocol/Overflow.lean` and
  `Protocol/Security.lean`: the named, computable state functions.
* `Whir.whirMeasuredKnowledgeStateFunction`, `Whir.whirStraightLineExtractor`,
  `Whir.whirStraightLineProgram` (`Protocol/MeasuredKnowledge.lean`): the measured extractor.
* `Whir.whirSRExtractor`, `Whir.whirFiatShamirExtractor` (`Protocol/MeasuredKnowledge.lean`):
  extraction from a completed view or a verifier log.

## Main statements

* `Whir.levelStep_perfectlyComplete`, `Whir.whir_perfectlyComplete`: perfect completeness.
* `Whir.levelStep_rbrKnowledgeSoundness`, `Whir.whir_rbrKnowledgeSoundness`: round-by-round
  knowledge soundness.
* `Whir.whirRbrError_sum_le`: the errors along a path sum to at most `whirErrorSum`.
* `Whir.whir_classicalKnowledgeSoundnessWithResources`, `Whir.whir_srKnowledgeSoundnessWith`,
  `Whir.whir_fiatShamir_knowledgeSoundnessWith`: knowledge soundness with the named extractors.

## References

* [ACFY24] Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, and Eylon Yogev. *WHIR: Reed–Solomon
  Proximity Testing with Super-Fast Verification*.
-/
