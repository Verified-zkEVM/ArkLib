---
kind: paper
bibkey: DBKVBGLZT26
title: "Akita: A High-Performance Lattice-Based Polynomial Commitment Scheme"
year: "2026"
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2026/1983
source_metadata: ../sources/DBKVBGLZT26/metadata.yml
status: seeded
related_modules:
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutVecTree.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutBlockFinder.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutTreeFinder.lean
  - ArkLib/Data/Lattices/CyclotomicRing/CompressionChain.lean
  - ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean
  - ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean
---

# DBKVBGLZT26

## At A Glance

`DBKVBGLZT26` is Akita, a recursive lattice-based polynomial commitment scheme and the successor of
Hachi ([`NOZ26`](NOZ26.md)). It adds a recursion and a cheaper knowledge-extraction argument
(checkpoint extraction) to the non-recursive Hachi that ArkLib already formalizes. The formalization
is tracked in [#1378](https://github.com/Verified-zkEVM/ArkLib/issues/1378); the generic extraction
layer is milestone M0 ([#1472](https://github.com/Verified-zkEVM/ArkLib/issues/1472)).

## What ArkLib Uses From This Paper

- **Lemma 4.3 (compression binding chain) and the sliced outer map (43) to (45).** `sliceStart`
  gives the block ranges (43), the slice length `L^blk_B = ⌈B/S_B⌉` is `blocks ⌈/⌉ slices`,
  `sliceInput` is the padded slice input (44) and `slicedMap` the stacked map (45). Row (48) is
  `ModuleSIS.relation_sub_of_matVecMul_eq` for an unsliced matrix and
  `ModuleSIS.relation_slicedCollision_of_slicedMap_eq` for the sliced map, whose solution is for
  the matrix `B` itself. The rows (47) with `L = 2` are
  `isChainSolution_chainCollision_of_matVecMul` (the H chain) and
  `isChainSolution_chainCollision_of_slicedMap` (the F chain). The recomposition maps `G_{A_j}`
  are arbitrary functions, since the proof uses only that equal digits have equal images. The
  slice count is any positive number: the proof needs neither a power of two nor `S_B ≤ B`. The
  input is given as the `R_{q,d_B}` blocks `t̂^(B)_{p,i}`. The two inputs have coefficients in
  alphabets `A` and `A'` (`CyclotomicModulus.Rq.CoeffsIn`), and the input bound is any `η` that
  bounds `|a − a'|` for `a ∈ A` and `a' ∈ A'`
  (`CyclotomicModulus.vecLInftyNorm_sub_le_of_coeffsIn`). The bound (167) used by Corollary 10.25
  is such an `η` for the certified alphabets of two opening profiles, and `η_in` is the least such
  `η` in the case `A' = A`.
- **Corollary 10.11 (heterogeneous-coordinate CWSS accounting).** A round samples a tuple over
  sets `X_{i,u}` and needs `k_{i,u}` distinct values at coordinate `u`. ArkLib renders the star
  condition as `CoordinateWise.IsBlockSpecialSoundFamily`, one star with an alphabet and a
  threshold per coordinate as `CoordinateWise.Block`, and the two quantities of the corollary as
  `Block.arity` (`1 + ∑ u, (k u - 1)`) and `Block.error` (`∑ u, (k u - 1) / |X u|`).
- **Definition 10.12 and Lemma 10.14 (nested and mixed stages).** A round has a
  `CoordinateWise.Layout`, a sequence of blocks: a flat round is one block, a nested round is one
  coordinate per block (`Layout.nested`), and plain `k`-special soundness is one block with one
  coordinate (`Layout.single`). `Layout.IsTree` is the tree condition: the children of block `b`
  below every prefix form a star of that block. `BlockCWSSStructure` gives every challenge round a
  layout, with the tree shape `BlockCWSSStructure.toShape`, the leaf count `treeSize` and the
  error sum `knowledgeError`.
- **Lemma 10.13 (interpolation on a nested tree).** `MvPolynomial.NestedEvaluationTree` has an
  arity per level, and `Rewinding.VecTree.toNested` and `Rewinding.VecTree.eq_zero_of_vanishes`
  read the challenge tree of a VCVio rewinding finder as such a tree and give its zero test.
  `Layout.isTree_iff_vecTree` reads a tree of a layout as a structured `Rewinding.VecTree`.

## Main ArkLib Touchpoints

- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean)
  defines blocks and layouts, with the special layouts and their arities.
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean)
  defines the structure with a layout per round, and maps the homogeneous structure of
  [`FMN24`](FMN24.md) into it with the same tree shape (`CWSSStructure.toBlock_toShape`). The
  coordinate-wise special-soundness predicates (`Basic.lean`), the binary append theorems
  (`Composition.lean`, `Guarded.lean`) and the packages (`Package.lean`, `Escape.lean`) take such a
  structure; a homogeneous one enters through `CWSSStructure.toBlock`
  (`Verifier.coordinateWiseSpecialSoundWith_toBlock_iff`).
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutVecTree.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutVecTree.lean)
  reads a tree of a layout as a structured `Rewinding.VecTree`.
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutBlockFinder.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutBlockFinder.lean)
  relates a block to VCVio's block finder: a family of `1 + ∑ u, (k u - 1)` points is a star
  exactly when its image is a block star (`isBlockSpecialSoundFamily_iff_isBlockSpecialSound`),
  every block star is the image of a star family, and on a block with nonempty alphabets
  `Block.error` and `Block.arity` read in `ℝ≥0∞` are the error and the cost of
  `OracleComp.isFinder_blockFinder` (`Block.coe_error`, `Block.coe_arity`), so the finder's contract
  holds at `Block.error` and `Block.arity` (`Block.isFinder_blockFinder`). With
  `LayoutVecTree.lean` and `LayoutTreeFinder.lean` it is one of the three files of the
  coordinate-wise special-soundness layer that import the VCVio rewinding finder. `CoordEq` is
  VCVio's `Function.DiffersOnlyAt`.
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutTreeFinder.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutTreeFinder.lean)
  runs VCVio's multi-round block finder `OracleComp.blockTreeFinder` on the blocks of a layout
  (`Layout.treeFinder`). Its contract has the stars of the blocks as node predicate, `Layout.error`
  as error and `Layout.arity` as cost (`Layout.isTreeFinder_treeFinder`), and the leaves of a
  returned tree form a tree of the layout
  (`Layout.isTree_of_mem_support_runFinder_treeFinder`). The finder is computable given computable
  samplers of the points: VCVio takes the order of the coordinates and of every alphabet from their
  `FinEnum` instances.
- [`ArkLib/Data/Lattices/CyclotomicRing/CompressionChain.lean`](../../../ArkLib/Data/Lattices/CyclotomicRing/CompressionChain.lean)
  reduces collisions of compression chains and of the sliced matrix map to Module-SIS.
- [`ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean`](../../../ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean)
  and
  [`ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean`](../../../ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean)
  hold the interpolation lemma and its bridge to the finders.
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean)
  appends structures with layouts along protocol append (`BlockCWSSStructure.append`), with the
  shape of the append the append of the shapes (`BlockCWSSStructure.toShape_append`). It is ArkLib
  composition infrastructure for the structures with layouts, not a statement of the paper.
- Tests: `ArkLibTest/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean`,
  `ArkLibTest/Data/Lattices/CyclotomicRing/CompressionChain.lean`,
  `ArkLibTest/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutBlockFinder.lean`,
  `ArkLibTest/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean`,
  `ArkLibTest/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutTreeFinder.lean`,
  `ArkLibTest/Data/MvPolynomial/VecTreeInterpolation.lean`.

## Version Notes

- Definition and theorem numbers refer to the revision of 22 November 2026 (179-page PDF of ePrint
  2026/1983). Definition 10.15 is the extraction experiment, Definition 10.16 the checkpoint
  structure and Theorem 10.17 checkpoint extraction. Issue #1378 cites the revision of 2026-10-11,
  in which the last two are numbered Definition 10.15 and Theorem 10.16.
- In this revision, Lemma 10.14 (ii) and Theorem 10.17 are stated for oracle keys that hold the
  statement and the prover messages only, which is what `fsChallengeOracle` does. The earlier
  hypothesis that the key encodes the earlier challenges is gone. Two facts replace it: the
  transcript prefix is reconstructed from the entries of earlier stages, and two runs on tables that
  differ at one address agree up to the first query to it.

## Known Divergences From ArkLib

- `BlockCWSSStructure` is a temporary name. It coexists with `CWSSStructure` while the consumers
  of the latter move over. Then it takes the name `CWSSStructure`, and today's structure becomes
  `HomogeneousCWSSStructure`. The star family carries the temporary name
  `IsBlockSpecialSoundFamily` for the same reason.
- A threshold `k u` of `0` or `1` asks for no sibling at that coordinate. The paper requires
  `k ≥ 2`. `Block.Admissible` states `1 ≤ k u ≤ |X u|`, the range in which a star can exist.
- `Block.error` and `BlockCWSSStructure.knowledgeError` are sums. They are the failure probability
  of the search for siblings in each coordinate fibre of a uniformly sampled centre, not a
  collision probability of independent samples. They get that meaning from VCVio's block finder
  `OracleComp.blockFinder`, which draws the siblings of each coordinate without replacement, so no
  two children collide; on a block with nonempty alphabets its error is `Block.error` read in
  `ℝ≥0∞` (`Block.coe_error`).

## Open Formalization Gaps

- The knowledge error and expected tree size of Corollary 10.11 and Lemma 10.14 (i) as statements
  about an extractor. The tree finder of a layout exists (`Layout.isTreeFinder_treeFinder`, with
  error `Layout.error` and cost `Layout.arity`). Three pieces remain: a finder over every block of
  every round of a `BlockCWSSStructure`, whose block index is a lexicographic sigma type and not
  `Fin n`; the bridge from the returned `VecTree` to an accepting `ChallengeTree` of `toShape`; and
  the legacy rewinding instance of [#1410](https://github.com/Verified-zkEVM/ArkLib/issues/1410),
  which runs a prover on the challenges of a tree.
- The permutation of Appendix L.1 that gives the `R_{q,d_B}` view `t̂^(B)_{p,i}` of the opening
  digits, and the concrete recomposition maps `G_{A_j}` of the compression chains. ArkLib states
  Lemma 4.3 for the blocks `t̂^(B)_{p,i}` and for arbitrary recomposition maps.
- The bridge from `Layout.nested` to `Rewinding.VecTree.toNested`: the points of a nested layout
  are `Fin 1 → A b`, so the tree is transported along a round-wise equivalence first.
- Mixed trees with a Fiat–Shamir factor, and checkpoint extraction (Definitions 10.15 and 10.16,
  Theorem 10.17). Everything after the interpolation lemma is open; the design is tracked in
  [#1472](https://github.com/Verified-zkEVM/ArkLib/issues/1472).

## Source Access

- Source metadata: [`../sources/DBKVBGLZT26/metadata.yml`](../sources/DBKVBGLZT26/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
