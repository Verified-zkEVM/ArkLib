/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann
-/
module

public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.Combinatorics
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.Homogeneous
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.Basic
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.BlockComposition
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.BlockStructure
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.Composition
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.Layout
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.LayoutBlockFinder
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.LayoutTreeFinder
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.LayoutVecTree
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.NoChallenge

/-!
  # Coordinate-Wise Special Soundness (CWSS)

  Re-exports the coordinate-wise special-soundness development of [FMN24] / [NOZ26]. CWSS is built
  as one instance of the protocol-generic, shape-based tree-soundness machinery in
  `Security.TranscriptTree`:

  * `Combinatorics` — the `SS(S, ℓ, k)` combinatorics (`CoordEq`, `IsSpecialSoundFamily`,
    `IsBlockSpecialSoundFamily`).
  * `Homogeneous` — the intrinsic `CWSSStructure` (per-round challenge decomposition with built-in
    valid soundness parameters) and its induced `ChallengeTreeShape` (`CWSSStructure.toShape`).
  * `Basic` — the notion: the CWSS predicate `Verifier.coordinateWiseSpecialSoundWith` /
    `Verifier.coordinateWiseSpecialSound` at a `BlockCWSSStructure` `D`, obtained by instantiating
    the shape-generic core `Verifier.treeSpecialSoundWith` (`Security.TranscriptTree`) at
    `D.toShape`, its escape-threaded twin `Verifier.coordinateWiseSpecialSoundWithEscape`, and the
    bridges `Verifier.coordinateWiseSpecialSound_toBlock_iff` and its siblings for a homogeneous
    structure read through `CWSSStructure.toBlock`.
  * `Composition` — the pure-verifier acceptance bridge (`Verifier.pure_accepting_of_mem` /
    `mem_of_pure_accepting`), the seam lemma `Verifier.append_run_outputs`, and preservation of
    CWSS under binary verifier append along `BlockCWSSStructure.append`
    (`Verifier.append_coordinateWiseSpecialSoundWith` and `…WithEscape`) as thin wrappers over the
    generic `Verifier.append_treeSpecialSoundWith` / `append_treeSpecialSoundWithEscape`. The
    composed extractor is `Extractor.TreeBased.append`, seamed by the left verifier's verdict
    function passed as data.
  * `Layout` — blocks and layouts of one vector challenge: a block is a star with an alphabet and a
    threshold per coordinate, a layout a sequence of blocks (`CoordinateWise.Block`,
    `CoordinateWise.Layout`, `Layout.IsTree`), with the flat, nested, single and homogeneous
    layouts.
  * `BlockStructure` — `BlockCWSSStructure`, a layout per round, with its shape, tree size and
    error sum, and the embedding `CWSSStructure.toBlock` of the homogeneous structure (same shape).
  * `BlockComposition` — `BlockCWSSStructure.append`, the append of structures with layouts along
    protocol append, whose shape is the append of the shapes (`BlockCWSSStructure.toShape_append`).
  * `LayoutVecTree` — trees of a layout as structured `Rewinding.VecTree`s of the VCVio finders.
  * `LayoutBlockFinder` — a block and VCVio's block finder: stars as block stars, and the block's
    error and arity as the finder's error and cost.
  * `LayoutTreeFinder` — VCVio's multi-round block finder on the blocks of a layout: its tree-finder
    contract at the layout's error and arity, and its returned trees as trees of the layout.
  * `NoChallenge` — the degenerate bridge for protocols with no challenge rounds
    (`IsEmpty pSpec.ChallengeIdx`): tree special soundness collapses to a transcript-level extractor
    (`Verifier.treeSpecialSoundWith_of_isEmpty_challengeIdx`).

  **Composition is deliberately binary**: multi-step chains are built by recursion over the binary
  append (the `CoordinateWise` packages' `▷`, in `CoordinateWiseSpecialSoundness/Escape.lean`),
  which keeps the composed extractor a nameable function instead of a transport across an `n`-ary
  shape identity. The protocol-level `ProtocolSpec.seqCompose` is unaffected.

  Plain `(k)`-special soundness is the `ℓᵢ = 1` instance (`CWSSStructure.ofSpecialSound`); see also
  `Security.SpecialSoundness`.

  ## References

  * [Fenzi, G., Moghaddas, H., and Nguyen, N. K., *Lattice-Based Polynomial Commitments: Towards
      Asymptotic and Concrete Efficiency*][FMN24]
  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section
