/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Instances.BinaryAffine.MulX
public import ArkLib.ProofSystem.Whir.Instances.BinaryAffine.Protocol
public import ArkLib.ProofSystem.Whir.Instances.BinaryAffine.Security
public import ArkLib.ProofSystem.Whir.Protocol.Reschedule

/-!
# Binary-field affine WHIR

This module collects a generic binary-affine instance of the generic WHIR protocol: WHIR over a
binary field with the affine folding rounds of [CWYZ26] and the novel polynomial basis of
[LCH14]. It exercises the CWYZ26 results of the library from end to end. It models no deployed
system.

## Scope

The closest deployed system is the earlier affine leanVM at commit `c2212e53be`. This instance
matches it in the fold (four scalars, then the challenges `(α, β)`), the interleaved rows, the
rate of each level, the absence of an initial Sum-check and the powers of the batching seed. It
differs from it in these points:

* The prover does not send the high part of the folded rows in the clear. Every level is an
  ordinary level (`Levels.cons`), never a split level (`Levels.overflow`). The levels therefore
  need headroom (see below).
* The out-of-domain sample is univariate in the novel basis by default. The earlier leanVM draws a
  multilinear point `z` and reads `eq(z, ·)`, which the option `Whir.OodSampleKind.multilinear`
  of a level gives.
* There is no tail Sum-check after the final message.
* The positions and the batching seed `λ` are two moves, with the reads between them. The earlier
  leanVM draws the seed right after the positions, before it opens the rows.
  `Whir.levelStepDeferredRead_decision` proves that a level with the seed drawn before the reads
  makes the same decision.
* One field `F` holds the messages and the challenges. The earlier leanVM uses a base field `K`
  and an extension field `E`.
* Positions and rows are not reindexed by bit order (D22 decision 9).
* Every fold round has an extra `PUnit` node for its pre-challenge (D22 decision 8).

Current leanVM (plain WHIR, leanVM `c2ca69cb`) and Plonky3's Boolean `p3-whir` are separate
deliverables (D22 §8). The header of `BinaryAffine.Protocol` names the system or paper that each
mode option serves.

## Headroom

The levels need headroom. A level of `k` rounds on `k' + c'` message bits needs rows below a bound
`D` with `D + k ≤ 2 ^ (k' + c')` (`Whir.BinaryAffineComplete`), because no level sends the high
part of the folded rows. For `k > 0`, a witness with a row of the full degree `2 ^ (k' + c') - 1`
is outside the completeness hypotheses, and the verifier can reject the honest prover on it. The
test of this instance shows such a rejection on GF(16) for some coins.

## Examples

`ArkLibTest.ProofSystem.Whir.Instances.BinaryAffine` runs the protocol over GF(16) and proves
error bounds over GF(256). With one ordinary level that folds once, eight draws at the level
and four at closing give `Whir.binaryAffineErrorSum = 6897 / 32768`. The test applies
`Whir.binaryAffine_rbrKnowledgeSoundness` to these parameters and proves that the
state-restoration error is below one at query budget three.

## Main definitions

* `Whir.MulX.novelBasis` (`BinaryAffine.MulX`): multiplication by `X` in the novel basis.
* `Whir.binaryAffineLevelSpec`, `Whir.binaryAffineCloseSpec`, `Whir.binaryAffineWhirSpec`,
  `Whir.binaryAffineWhir` (`BinaryAffine.Protocol`): the levels, the closing stage and the
  protocol.
* `Whir.OodSampleKind` (`BinaryAffine.Protocol`): the univariate or multilinear out-of-domain
  sample of a level.
* `Whir.binaryAffineExtract` and `Whir.binaryAffineKnowledgeStateFunction` use the computable
  `Whir.binaryAffineBounds`. The security theorems use `Whir.binaryAffineErrors` and the
  closed-form bound `Whir.binaryAffineErrorSum` (`BinaryAffine.Security`).
* `Whir.levelStepDeferredRead` (`ArkLib.ProofSystem.Whir.Protocol.Reschedule`): a level of any
  `LevelSpec` with the batching seed drawn before the reads.

## Main statements

* `Whir.MulX.novelBasis_spec`: the shift matches the novel-basis encoding.
* `Whir.binaryAffine_perfectlyComplete`: perfect completeness.
* `Whir.binaryAffine_rbrKnowledgeSoundness`,
  `Whir.binaryAffine_nonAdaptiveKnowledgeSoundnessWithResources`,
  `Whir.binaryAffine_srKnowledgeSoundnessWithResources` and
  `Whir.binaryAffine_fiatShamir_knowledgeSoundnessWithResources` give knowledge soundness
  and resource bounds for the measured extractors.
* `Whir.levelStepDeferredRead_eval`, `Whir.levelStepDeferredRead_decision`: the rescheduled level
  evaluates as the canonical one and makes the same decision. `Whir.binaryAffineWhir` runs the
  canonical level.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
* [Lin, S.-J., Chung, W.-H., and Han, Y. S., *Novel polynomial basis and its application to
    Reed–Solomon erasure codes*][LCH14]
* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section
