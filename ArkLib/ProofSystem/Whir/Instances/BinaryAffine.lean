/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Instances.BinaryAffine.MulX
public import ArkLib.ProofSystem.Whir.Instances.BinaryAffine.Protocol
public import ArkLib.ProofSystem.Whir.Instances.BinaryAffine.Security
public import ArkLib.ProofSystem.Whir.Instances.BinaryAffine.Reschedule

/-!
# Binary-field affine WHIR

This module collects the instance of the generic WHIR protocol over binary fields with the affine
folding rounds of [CWYZ26] and the novel polynomial basis of [LCH14].

## Main definitions

* `Whir.MulX.novelBasis` (`BinaryAffine.MulX`): multiplication by `X` in the novel basis.
* `Whir.binaryAffineLevelSpec`, `Whir.binaryAffineCloseSpec`, `Whir.binaryAffineWhirSpec`,
  `Whir.binaryAffineWhir` (`BinaryAffine.Protocol`): the levels, the closing stage and the
  protocol.
* `Whir.binaryAffineExtract` and `Whir.binaryAffineKnowledgeStateFunction` use the computable
  `Whir.binaryAffineBounds`. The security theorems use `Whir.binaryAffineErrors` and the
  closed-form bound `Whir.binaryAffineErrorSum` (`BinaryAffine.Security`).
* `Whir.levelStepDeferredRead` (`BinaryAffine.Reschedule`): a level with the batching seed drawn
  before the reads.

## Main statements

* `Whir.MulX.novelBasis_spec`: the shift matches the novel-basis encoding.
* `Whir.binaryAffine_perfectlyComplete`: perfect completeness.
* `Whir.binaryAffine_rbrKnowledgeSoundness`,
  `Whir.binaryAffine_nonAdaptiveKnowledgeSoundnessWithResources`,
  `Whir.binaryAffine_srKnowledgeSoundnessWithResources` and
  `Whir.binaryAffine_fiatShamir_knowledgeSoundnessWithResources` give knowledge soundness
  and resource bounds for the measured extractors.
* `Whir.levelStepDeferredRead_eval`: the rescheduled level evaluates as the canonical one.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
* [Lin, S.-J., Chung, W.-H., and Han, Y. S., *Novel polynomial basis and its application to
    Reed–Solomon erasure codes*][LCH14]
* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section
