/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.Chain
public import ArkLib.ProofSystem.Whir.Protocol.Level
public import ArkLib.ProofSystem.Whir.Protocol.MeasuredKnowledge
public import ArkLib.ProofSystem.Whir.Protocol.Security

/-!
# The generic multi-level WHIR protocol

This module imports the generic WHIR protocol, built from the stage library
(`ArkLib.ProofSystem.Whir.Stage`) and the stage security lemmas
(`ArkLib.ProofSystem.Whir.Security`).
A protocol is a telescope of levels followed by the closing stage, and every script is in the
`protocol` notation.

## Main definitions

* `Whir.LevelSpec`, `Whir.levelStep` (`Protocol/Level.lean`): one level, with its out-of-domain,
  reply and batching modes.
* `Whir.CloseSpec`, `Whir.closeStage`, `Whir.Levels`, `Whir.WhirSpec`, `Whir.whir`
  (`Protocol/Chain.lean`): the closing stage, the telescope of levels and the protocol.
* `Whir.levelStepKnowledgeStateFunction`, `Whir.closeStageKnowledgeStateFunction`,
  `Whir.whirLevelsKnowledgeStateFunction`, `Whir.whirKnowledgeStateFunction`
  (`Protocol/Level.lean`, `Protocol/Security.lean`): the named, computable state functions.
* `Whir.whirMeasuredKnowledgeStateFunction`, `Whir.whirStraightLineExtractor`,
  `Whir.whirStraightLineProgram` (`Protocol/MeasuredKnowledge.lean`): the measured extractor.

## Main statements

* `Whir.levelStep_perfectlyComplete`, `Whir.whir_perfectlyComplete`: perfect completeness.
* `Whir.levelStep_rbrKnowledgeSoundness`, `Whir.whir_rbrKnowledgeSoundness`: round-by-round
  knowledge soundness.
* `Whir.whirRbrError_sum_le`: the errors along a path sum to at most `whirErrorSum`.
* `Whir.whir_classicalKnowledgeSoundnessWithResources`, `Whir.whir_srKnowledgeSoundness`,
  `Whir.whir_fiatShamir_knowledgeSoundness`: knowledge soundness with a measured extractor, and
  its state-restoration and Fiat–Shamir corollaries.

## References

* [ACFY24] Gal Arnon, Alessandro Chiesa, Giacomo Fenzi, and Eylon Yogev. *WHIR: Reed–Solomon
  Proximity Testing with Super-Fast Verification*.
-/
