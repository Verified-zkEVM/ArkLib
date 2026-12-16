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
and commits the low part. A split level can start with the first fold or check padding
with a separate challenge. The closing stage checks the full transmitted polynomial and
can run Sum-check on the low coefficients before its terminal check.

## Main definitions

* `Whir.LevelSpec`, `Whir.levelStep`, `Whir.LevelSpec.withFamily` (`Protocol/Level.lean`):
  ordinary levels with configurable sampling, replies and fixed or count-indexed batching.
* `Whir.OverflowSpec`, `Whir.overflowStep` (`Protocol/Overflow.lean`): working rows with room
  for degree growth, low commitments, clear high coefficients and sampled reads.
* `Whir.CloseSpec`, `Whir.TailMode`, `Whir.closeStage` (`Protocol/Close.lean`) describe closing.
* `Whir.Levels`, `Whir.WhirSpec`, `Whir.whir` (`Protocol/Chain.lean`) compose all stages.
* `Whir.StageErrors` (`Protocol/FoldJoint.lean`) describes fixed and joint agreement bounds.
* `Whir.levelStepKnowledgeStateFunction`, `Whir.overflowStepKnowledgeStateFunction`,
  `Whir.closeStageKnowledgeStateFunction`, `Whir.whirLevelsKnowledgeStateFunction`,
  `Whir.whirKnowledgeStateFunction` in `Protocol/LevelSecurity.lean`,
  `Protocol/OverflowSecurity.lean`, `Protocol/CloseSecurity.lean` and `Protocol/Security.lean`
  give the named state functions.
* `Whir.whirMeasuredKnowledgeStateFunction`, `Whir.whirStraightLineExtractor`,
  `Whir.whirStraightLineProgram` (`Protocol/MeasuredKnowledge.lean`): the measured extractor.
* `Whir.whirSRExtractor`, `Whir.whirFiatShamirExtractor` (`Protocol/MeasuredKnowledge.lean`):
  extraction from a completed view or a verifier log.
* `Whir.whirMoves`, `Whir.whirChallenges` (`Protocol/Security.lean`): the number of moves of every
  transcript and of challenges on every path.
* `Whir.whirSRError` (`Protocol/MeasuredKnowledge.lean`): the state-restoration error.

## Main statements

* `Whir.levelStep_perfectlyComplete`, `Whir.whir_perfectlyComplete`: perfect completeness.
* `Whir.levelStep_rbrKnowledgeSoundness`, `Whir.whir_rbrKnowledgeSoundness`: round-by-round
  knowledge soundness.
* `Whir.whirRbrError_sum_le`: the errors along a path sum to at most `whirErrorSum`.
* `Whir.whir_nonAdaptiveKnowledgeSoundnessWithResources`,
  `Whir.whir_srKnowledgeSoundnessWithResources` and
  `Whir.whir_fiatShamir_knowledgeSoundnessWithResources` bound the error and cost of the
  named extractors. The state-restoration and Fiat–Shamir error at query budget `Q` is `Q` times
  the largest node error plus the largest sum of node errors along a path.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section
