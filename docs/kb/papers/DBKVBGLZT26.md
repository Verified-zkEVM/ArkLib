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
  - ArkLib/Data/Probability/SharedPool.lean
  - ArkLib/Commitments/Functional/Akita/TraceFold.lean
  - ArkLib/Commitments/Functional/Akita/TraceLift.lean
  - ArkLib/Commitments/Functional/Akita/TraceWitness.lean
  - ArkLib/Security/CoordinateWise/Layout.lean
  - ArkLib/Data/Lattices/CyclotomicRing/SetupView.lean
  - ArkLib/Data/Lattices/CyclotomicRing/SharedSetup.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean
  - ArkLib/Data/Lattices/CyclotomicRing/NormBounds/MultiplicationNorm.lean
  - ArkLib/Security/CoordinateWise/LayoutVecTree.lean
  - ArkLib/ProofSystem/VanishingCheck/DigitRange.lean
  - ArkLib/ProofSystem/VanishingCheck/DigitRangeStage.lean
  - ArkLib/ProofSystem/VanishingCheck/DigitRangeFrontier.lean
  - ArkLib/ProofSystem/VanishingCheck/DigitRangeReduction.lean
  - ArkLib/ProofSystem/RingSwitching/Lift/Batching.lean
  - ArkLib/ProofSystem/VanishingCheck/DigitRangeLift.lean
  - ArkLib/ProofSystem/VanishingCheck/DigitRangeFusion.lean
  - ArkLib/Security/CoordinateWise/LayoutBlockFinder.lean
  - ArkLib/ProofSystem/RingSwitching/Residue/Kernel.lean
  - ArkLib/ProofSystem/RingSwitching/Residue/Recurrence.lean
  - ArkLib/ProofSystem/RingSwitching/Residue/Soundness.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean
  - ArkLib/Data/Lattices/CyclotomicRing/ResponseNorm/Basic.lean
  - ArkLib/Data/Lattices/CyclotomicRing/ResponseNorm/Direct.lean
  - ArkLib/Data/Lattices/CyclotomicRing/ResponseNorm/Expanded.lean
  - ArkLib/Data/Lattices/CyclotomicRing/ResponseNorm/Verification.lean
  - ArkLib/Security/CoordinateWise/LayoutTreeFinder.lean
  - ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean
  - ArkLib/Data/Lattices/CyclotomicRing/SubringEmbedding.lean
  - ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean
  - ArkLib/ProofSystem/RingSwitching/Lift/MixedDegree.lean
  - ArkLib/Data/MvPolynomial/PowerLadder.lean
---

# DBKVBGLZT26

## At A Glance

`DBKVBGLZT26` is Akita, a recursive lattice-based polynomial commitment scheme and the successor of
Hachi ([`NOZ26`](NOZ26.md)). It adds a recursion and a cheaper knowledge-extraction argument
(checkpoint extraction) to the non-recursive Hachi that ArkLib already formalizes. The formalization
is tracked in [#1378](https://github.com/Verified-zkEVM/ArkLib/issues/1378); the generic extraction
layer is milestone M0 ([#1472](https://github.com/Verified-zkEVM/ArkLib/issues/1472)).

## What ArkLib Uses From This Paper

- **Lemma 3.1 (19) (Euclidean product bounds) and the multiplication norm.** Over `ZMod q`
  for a prime `q`, `Rq.negacyclicMatrix a` is the matrix `rot(a)` of Section 3.1, built from the
  centered coefficients of `a`, and `vecNegacyclicMatrix v` is the stacked `rot(v)`.
  `Rq.mulOpNorm` and `vecMulOpNorm` are the norms `‖·‖mul,2`, the Euclidean operator norms of
  these matrices read in `ℝ`. The three bounds of (19) are `vecL2NormSq_scalarVecMul_le`,
  `vecL2NormSq_scalarVecMul_le_mulOpNorm` and `vecL2NormSq_scalarVecMul_le_vecMulOpNorm`, with the
  ring versions `Rq.l2NormSq_mul_le` of the first and `Rq.l2NormSq_mul_le_mulOpNorm` of the
  second. They bound the squared centered `ℓ₂` norms. (18) is `Rq.lInftyNorm_mul_le` for ring
  elements and `vecLInftyNorm_scalarVecMul_le` for vectors, whose hypothesis
  `powTwoCyclotomic_hasMulLInftyBound` discharges. The paper takes `q` odd. The statements hold
  for every prime `q`. The remark of Section 3.1 that multiplication by `a` on `n` blocks has
  operator norm `‖a‖mul,2` is `Rq.l2_opNorm_blockDiagonal_negacyclicMatrix`: for `n > 0` the real
  block-diagonal matrix with `n` copies of `rot(a)` has the spectral norm of `rot(a)`.
- **Lemma 4.2 (challenge-subring embedding).** For dimensions `2^β ≤ 2^α`,
  `CyclotomicModulus.subringEmbedding` is the map (38), `Y ↦ X^{2^{α-β}}`, with `2^{α-β}` in the
  role of `k h_car`. It is a ring homomorphism over every coefficient field, and
  `isUnit_subringEmbedding` is part (1). The lemma's last sentence, that a unit of `S` stays a
  unit after extending scalars to `S_E`, is `isUnit_extendScalars`: `extendScalars f β` applies a
  field homomorphism `f : F →+* E` to each coefficient and is a ring homomorphism
  (`extendScalarsHom`). `subringEmbedding_extendScalars` says that it commutes with the
  embedding. Part (2) is `Rq.l1Norm_subringEmbedding`, `Rq.l2NormSq_subringEmbedding` (squared
  `ℓ₂`) and `Rq.lInftyNorm_subringEmbedding`, for the centered norms over `ZMod q`. Part (3) is
  `Rq.mulOpNorm_subringEmbedding`: over `ZMod q`, `Rq.mulOpNorm (subringEmbedding β α c)` equals
  `Rq.mulOpNorm c`. The proof reindexes the positions of the larger ring by their residue modulo
  `2^{α-β}` (`strideIndexEquiv`). This turns `rot(ι(c))`, with `ι` the map (38), into the
  block-diagonal matrix with `2^{α-β}` copies of `rot(c)` (`Rq.negacyclicMatrix_subringEmbedding`).
- **Corollary 10.11 (heterogeneous-coordinate CWSS accounting).** A round samples a tuple over
  sets `X_{i,u}` and needs `k_{i,u}` distinct values at coordinate `u`. ArkLib renders the star
  condition as `CoordinateWise.IsBlockSpecialSoundFamily`, one star with an alphabet and a
  threshold per coordinate as `CoordinateWise.Block`, and the two quantities of the corollary as
  `Block.arity` (`1 + ∑ u, (k u - 1)`) and `Block.error` (`∑ u, (k u - 1) / |X u|`).
- **Lemma 10.34, deterministic step (184).** ArkLib formalizes only the final deterministic
  step of Lemma 10.34. If the field identities hold, each
  [comparison](../../../ArkLib/Data/Lattices/CyclotomicRing/ResponseNorm/Verification.lean)
  accepts exactly the claims satisfying (184). The sum-check and batching soundness and
  the error bound (185) are not formalized. The caller supplies canonical decoding and
  proves the digit bounds, address correspondence, field identities and schedule bounds.
  Both checks enforce the cap on the decoded claim. `checkDirect` compares the claim
  with a field sum. Lemma 6.3 places the cap and the bound (84) below the modulus.
  The direct equivalence only needs (84) below the modulus because `checkDirect` tests
  the claim itself against the modulus. `checkExpanded` takes the base and the segment
  inner products. It reconstructs a signed integer, so it can accept totals above the
  modulus and reject smaller congruent claims.
- **Definition 10.12 and Lemma 10.14 (nested and mixed stages).** A round has a
  `CoordinateWise.Layout`, a sequence of blocks: a flat round is one block, a nested round is one
  coordinate per block (`Layout.nested`), and plain `k`-special soundness is one block with one
  coordinate (`Layout.single`). `Layout.IsTree` is the tree condition: the children of block `b`
  below every prefix form a star of that block. `BlockCWSSStructure` gives every challenge round a
  layout, with the tree shape `BlockCWSSStructure.toShape`, the leaf count `treeSize` and the
  error sum `knowledgeError`.
- **Lemma 7.3, Theorem 7.4(2) and (3), and (122) (quotient-free checking).** The
  [residue kernel](../../../ArkLib/ProofSystem/RingSwitching/Residue/Kernel.lean)
  reduces each shifted multiplier before evaluation. Equation (118) accounts for
  the wrap sign. The Lean proofs use dimensions `d = 2^α`. The kernel identity and
  recurrence hold in any commutative ring with a ring homomorphism from the coefficient
  field. The [polynomial identity](../../../ArkLib/ProofSystem/RingSwitching/Lift/Presentation.lean)
  equates the lifted defect with the reduced residual when the quotient comes from
  the actual matrix product, even for a false target.

  The [probability bounds](../../../ArkLib/ProofSystem/RingSwitching/Residue/Soundness.lean)
  apply to fixed residuals with a common coefficient field and embedding. If some ring
  residual is nonzero and all dimensions are at most `D`, at most `D - 1` points pass
  every ring row. For a uniform draw from a nonempty finite set `S`, `prEvent_vanishes_le`
  bounds the passing probability by `(D - 1) / |S|`.

  The caller supplies a table in which each ring row has a fixed slot containing
  its evaluated residual. Other slots may hold scalar residuals or padding.
  Batching a nonzero table with `s` independent uniform coordinates over a finite
  field `F` gives zero with probability at most `s / |F|`. If some ring residual is
  nonzero, `prEvent_batch_eq_zero_le_of_mixed` bounds the probability of a zero batch
  by `(D - 1 + s) / |F|` as in (122), for a uniform point in `F` and an independent
  batching challenge. The executable `batchValue` agrees with the equality weights in
  `BatchingRule.eqFold`.

  For Theorem 7.4(1), `prEvent_batch_eq_zero` proves only that an already zero table
  batches to zero. This result and `batch` require only a commutative ring with a
  uniform sampler. No theorem builds the table from the rows in (110). ArkLib has no
  quotient-free reduction and no proof of `dmax`-special soundness in `α`.
  `card_le_of_vanishes` proves the counting step. Constructing the witness layout
  in (121) and deriving the quotient-free row in (124) remain open.
- **Lemma C.1 (residue kernel recurrence).**
  [`kernelTable`](../../../ArkLib/ProofSystem/RingSwitching/Residue/Recurrence.lean)
  evaluates the multiplier by Horner's method, then computes each successive weight
  from the previous weight and one coefficient. For degree `d = 2^α` the scan produces
  all `d` weights in order. Equations (262) and (263) require no division, so the
  table also works at zero and at roots of the modulus. The proofs identify the
  entries with the reduced shifts in Lemma 7.3. They do not count field operations.
- **Lemma 10.13 (interpolation on a nested tree).** `MvPolynomial.NestedEvaluationTree` has an
  arity per level, and `Rewinding.VecTree.toNested` and `Rewinding.VecTree.eq_zero_of_vanishes`
  read the challenge tree of a VCVio rewinding finder as such a tree and give its zero test.
  `Layout.isTree_iff_vecTree` reads a tree of a layout as a structured `Rewinding.VecTree`.
- **Lemma 7.1 (mixed-degree row checks and power weights).** The
  [mixed-degree lift](../../../ArkLib/ProofSystem/RingSwitching/Lift/MixedDegree.lean)
  uses a common coefficient ring and one embedding into the evaluation field. Each row has
  its own presentation, degree and quotient. Honest quotients work at every point for true
  rows. Fix each quotient before the challenge with degree below its modulus. If a row of
  degree `d` is false, at most `2d − 1` points satisfy all the identities in (116).
  For a common degree bound `D`, the probability that all rows pass at a uniform point
  is then at most `(2D − 1)/|F|`. Conversely, `RingRow.holds_of_passes` recovers every
  row equation from `2D` distinct passing points. For a fixed single-degree `LiftedWitness`,
  `card_checkAt_le_of_mulVec_ne` bounds the points passing `checkAt` for a false equation.
  [`MvPolynomial.eval_MLE'_pow`](../../../ArkLib/Data/MvPolynomial/PowerLadder.lean)
  proves the product formula in part (3). A width of `2^n` uses the first `n` powers
  in the ladder `α, α², α⁴, …`. Connecting those weights to (116) remains open.
  ArkLib does not yet formalize the mixed-degree reduction or its coordinate-wise special
  soundness. The caller still supplies the commitment and shared witness addresses.
- **Equation (123) and the interpolation step of Theorem 10.36.** The
  [quotient-lift batch](../../../ArkLib/ProofSystem/RingSwitching/Lift/Batching.lean)
  uses public linear reads of one table for witness and quotient coefficients.
  `readRq` constructs the cyclotomic witness for each column. For a general
  presentation, `Encodes` requires the witness representatives to agree with the reads.
  If each equation holds and the table supplies the honest quotients, every challenge
  pair gives a true row. A false ring row in a fixed slot costs at most
  `(2d − 1 + s) / |F|` for its own degree `d` and `s` batching coordinates.
  A false scalar row costs at most `s / |F|`. At each of `2d` distinct evaluation
  points, a nested binary tree of true batch equations with distinct siblings
  suffices to recover the ring equation. The tree may vary with the point.
- **Equations (79)–(80) and Lemma 10.37(i).**
  [Digit range](../../../ArkLib/ProofSystem/VanishingCheck/DigitRange.lean) pairs the
  roots of the balanced alphabet in (79) and multiplies the factors at each Boolean
  position before interpolation. For a fixed table with an invalid digit,
  `prEvent_rangeSum_eq_zero_le` bounds the probability that (80) vanishes at a uniform
  point by `µ′/|E|`. At the protocol level,
  [`mem_root_zeroCheckLanguage`](../../../ArkLib/ProofSystem/VanishingCheck/DigitRangeStage.lean)
  identifies the root zero-check with pointwise alphabet membership. Together with
  [`Sumcheck.Summand.drawEqFactoredPoint_rbrSoundnessUsing`](../../../ArkLib/ProofSystem/Sumcheck/ZeroCheckGruen.lean),
  this gives the round-by-round charge `µ′/|E|` for drawing the range point.
  If (80) holds at every leaf of a binary challenge tree with distinct sibling labels,
  `balanced_of_vanishes` forces every table entry into the alphabet. For prime-field
  digits and extension-field challenges, `Balanced.map_iff` reflects membership back
  to the prime field. The resulting bound on every centered digit of the table is
  half the alphabet size in absolute value.

## Main ArkLib Touchpoints

- [`ArkLib/Data/Probability/SharedPool.lean`](../../../ArkLib/Data/Probability/SharedPool.lean)
  counts failing tapes, reads and ordered output tuples for a scan of independent uniform blocks.
- [Evaluation-trace fold](../../../ArkLib/Commitments/Functional/Akita/TraceFold.lean)
  constructs the four ring families (103)–(106) and the scalar row (101) of Figure 5.
  It covers one group and one claim. The caller supplies the matrices, weights,
  trace functional and scaled target. The rows alone cannot authenticate these
  inputs. For instance, zero basis values and a zero target make (101) hold on
  every table.
  The response, partial and inner-image digits share the prefix (75). The opening
  and outer matrices read consecutive blocks of those digits in their own dimensions.
  Each block belongs to exactly one outer slice. Every native column fits within
  the ceiling width, and shorter slices end with zero columns as in (43)–(44).
  With a nonzero scale and the matching scaled target, the scalar row gives (98).
- [Lifted fold](../../../ArkLib/Commitments/Functional/Akita/TraceLift.lean)
  assigns the quotient segments in row order and appends the scalar check without
  a quotient. The inner discrepancy in (114) subtracts the challenge sum from A·z.
  The fold in (115) subtracts the recomposed response from the challenge sum.
  For a false fold on a fixed table, `Plan.prEvent_batch_le` bounds the probability of
  a true batch by `(2d_A − 1 + s) / |E|`. A false scalar equation alone gives
  `s / |E|` by `Plan.prEvent_batch_le_of_scalar`. Here `s` counts batching coordinates.
  `Plan.nonAdaptiveSoundness` adds the range and fusion errors for acceptance
  with a true final evaluation by the verifier in `Fusion.lifted`. Its input
  language on embedded tables is exactly the fold relation (`Plan.mem_foldInput_iff`).
  The verifier sends (α, τ₁) before τ₀. Figure 6 (p. 59) and Figure 4, step 4
  draw α, τ₀, τ₁. The order leaves this bound unchanged because the table is
  fixed, the draws are independent and uniform, and no prover message intervenes.
  `Plan.holds_of_trees` recovers the fold from full binary trees with distinct
  sibling labels at `2d_A` distinct evaluation points.
- [Quotient extension](../../../ArkLib/Commitments/Functional/Akita/TraceWitness.lean)
  proves that changing the suffix preserves the native equations and scalar row.
  `Plan.exists_complete` extends a true prefix to a field table with honest quotients
  that passes every row challenge.
- [`ArkLib/Security/CoordinateWise/Layout.lean`](../../../ArkLib/Security/CoordinateWise/Layout.lean)
  defines blocks and layouts, with the special layouts and their arities.
- [`SetupView.split`](../../../ArkLib/Data/Lattices/CyclotomicRing/SetupView.lean) implements
  (35). Matrix entries occupy a prefix in row-major order, with consecutive coefficients
  per entry. `SetupView.read_uniform` shows that sampling a uniform matrix and an independent
  tail gives the same joint law of matrix and setup as reading the matrix from a uniform setup.
- [`SharedSetup.advantage_eq_sum`](../../../ArkLib/Data/Lattices/CyclotomicRing/SharedSetup.lean)
  proves the probability claim of Lemma 10.20(i), equation (168), for any family of splits
  into a matrix and a tail. At most one tag succeeds per run, so the constructed solvers'
  advantages sum to the finder's advantage. For Lemma 10.20(ii), equation (169),
  `advantage_le_div_add_sum` assumes expected reported cost at most `T`. Discarding outputs
  above a positive threshold `t` costs at most `T / t` in success probability across all tags.
  Apply both theorems to `SharedSetup.Prefix.view` for (35). The expected and strict
  running-time bounds, embedding cost and seed expansion remain open.
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean)
  defines the structure with a layout per round, and maps the homogeneous structure of
  [`FMN24`](FMN24.md) into it with the same tree shape (`CWSSStructure.toBlock_toShape`). The
  coordinate-wise special-soundness predicates (`Basic.lean`), the binary append theorems
  (`Composition.lean`, `Guarded.lean`) and the packages (`Package.lean`, `Escape.lean`) take such a
  structure; a homogeneous one enters through `CWSSStructure.toBlock`
  (`Verifier.coordinateWiseSpecialSoundWith_toBlock_iff`).
- [`ArkLib/Security/CoordinateWise/LayoutVecTree.lean`](../../../ArkLib/Security/CoordinateWise/LayoutVecTree.lean)
  reads a tree of a layout as a structured `Rewinding.VecTree`.
- [Digit range stage](../../../ArkLib/ProofSystem/VanishingCheck/DigitRangeStage.lean)
  uses the equality-factored rounds of §3.5 for one product level of §6.1 without
  norm fusion. The input interpolates the pointwise products at a common point.
  The output multiplies the child interpolants at the round challenges. At the
  leaves, all of these values depend on one evaluation of the interpolant of
  `w(x)(w(x) + 1)`. The prover sends the `d` nonconstant coefficients of each
  degree-at-most-`d` message. The verifier recovers its constant from the target.
  Even if every round check passes, the output claim can be false.
  At any common point, `mem_next_stage_language` identifies the following input
  with a weighted sum of the child evaluations, ordered by parent and then by child.
  Here `F` is the challenge field denoted by `E` in the paper.
  For fixed child oracles derived from the witness, `pr_stage_valid_le` gives ordinary
  soundness error at most `k d / |F|` from a false aggregate in `k` variables.
  `pr_root_valid_le` starts from a bad digit and adds `k / |F|` for drawing the point.
  The decoded round polynomial has degree at most `d`, giving ordinary soundness
  error at most `d / |F|` per round for acceptance with a true output.
  Equation (187) charges `(d + 1) / |F|` per coordinate for interactive knowledge
  error and includes a separate term for fresh batching across levels.
- [Digit range frontier](../../../ArkLib/ProofSystem/VanishingCheck/DigitRangeFrontier.lean)
  joins two successive product levels of §6.1. The verifier receives all `n` child
  claims and checks that their weighted products give the preceding target. It then
  draws a seed `ρ` and uses successive powers starting at `1` to batch the claims
  at the preceding challenge point. The next quaternary level uses §3.5.
  `validAcceptance_stage_iff_mem` relates the first decoded transcript to this input.
  `validAcceptance_transition_iff` gives the equations for the new transcript.
  If another product level follows, `validAcceptance_transition_iff_mem` identifies
  its input using the weights determined by the previous seed.
  `transition_perfectlyComplete`, `transition_rbrSoundness` and
  `transition_nonAdaptiveSoundness` state completeness and soundness in ArkLib's
  standard notions. For a fixed false input, the verifier accepts with a true output
  with probability at most `(n - 1 + 4k) / |F|`. For nonempty batches the
  seed costs `(n - 1) / |F|`, the frontier term in (187). The next `k` unfused
  rounds cost at most `4k / |F|` for ordinary soundness. The knowledge theorem
  uses a `Unit` witness for the oracle claims. It supplies no extractor for the
  underlying digit table.
- [Digit range reduction](../../../ArkLib/ProofSystem/VanishingCheck/DigitRangeReduction.lean)
  composes all product levels in §6.1 for bases 4, 8, 16, 32 and 64. The input is
  one fixed table of field elements in the image of the balanced alphabet.
  Each stage keeps the challenge point in the public statement. At the leaves the
  prover reports a scalar. The verifier checks the weighted products.
  The remaining claim says that the scalar evaluates the multilinear extension of
  `x ↦ w(x)(w(x) + 1)` at the last point. The original table stays fixed, even on
  rejected transcripts. The verifier does not read it.
  `perfectlyComplete` proves that the honest prover passes the checks and leaves
  a true claim. With a bad digit, `nonAdaptiveSoundness` bounds the probability of
  these two events together for any prover. In order of increasing base, the ordinary
  soundness bounds are `3k`, `5k`, `7k + 1`, `9k + 3` and `11k + 8`, divided by
  the challenge field size. `exists_rbrSoundness` also bounds the error at each
  challenge. The initial point costs `k / |F|`. After that the largest degree
  charged is 2, 4, 4, 4 or 7, respectively. The degree 7 comes from batching
  eight reports at the second boundary for base 64.
- [Digit range fusion](../../../ArkLib/ProofSystem/VanishingCheck/DigitRangeFusion.lean)
  formalizes the fused relation Sum-check of §7.4, equation (125), for a public
  row `m` and target `V` that the caller supplies. One cubic Sum-check checks the
  relation term `row m w = V`, the range tree's last claim and the binary
  constraint of Remark 6.2. The module doc gives the protocol step by step and a
  table of Lean names and paper symbols. The binary term uses `eqOn`, the
  multilinear extension of the masked equality table from Remark 6.2.
  `sum_polynomial` splits the Boolean sum into the three terms. `input_of_sums`
  separates the mixing coefficients given certified sums at sibling challenges.
  `binary_of_vanishes` proves the interpolation step of Lemma 10.37(ii) on a
  supplied tree with at least two children per internal node and pairwise
  distinct sibling challenges.
  The verifier skips the binary challenge for empty support. Each cubic round
  omits the linear coefficient. The last scalar claims an evaluation of the
  original witness. For the fused step alone, `nonAdaptiveSoundness` tests the
  binary constraint only at the incoming point (`maskedPaired`). Its numerator
  is `3k + 1` for empty support and `3k + 2` otherwise.
  `combined_perfectlyComplete` and `combined_nonAdaptiveSoundness` cover the range
  tree followed by fusion, in ArkLib's standard notions. Fix a table that
  violates a range, row or binary constraint. The sum of the two numerators
  divided by the field size bounds the probability of acceptance with a true
  output. As in the proof of Lemma 10.42 (p. 98), the binary check reuses the
  last range point. If a selected digit is nonbinary, the masked paired table
  vanishes there with probability at most `k / |F|`. Splitting on the fixed
  table keeps this cost within the range bound.
- [Quotient lift and digit checks](../../../ArkLib/ProofSystem/VanishingCheck/DigitRangeLift.lean)
  connects (123) to (125). The verifier in `lifted` sends (α, τ₁) before
  `combined` draws the range point τ₀. Figure 6 (p. 59) and Figure 4, step 4
  draw α, τ₀, τ₁. The table is fixed, all three draws are independent and
  uniform, and no prover message intervenes. This suffices for the same
  fixed-table bound. The test proves equality in distribution for a fixed
  continuation after the draws. A full verifier must preserve or justify
  the transcript order.
  The range tree produces a paired evaluation claim. Only the fused Sum-check
  reads the public row and checks it with that claim against the same table.
  `lifted_nonAdaptiveSoundness` adds the batch error to the range and fusion
  errors for any prover of the entire script. `ring_nonAdaptiveSoundness`
  charges at most `(2d − 1 + s) / |F|` for the batch when the fixed layout
  decodes a false ring equation in the designated slot. On tables encoding a
  witness under the injective coefficient map, `mem_ringInput_iff` identifies
  the input language with the original ring equation. The proof leaves
  the existence of a decoding and the final opening to the caller.
- [`ArkLib/Security/CoordinateWise/LayoutBlockFinder.lean`](../../../ArkLib/Security/CoordinateWise/LayoutBlockFinder.lean)
  relates a block to VCVio's block finder: a family of `1 + ∑ u, (k u - 1)` points is a star
  exactly when its image is a block star (`isBlockSpecialSoundFamily_iff_isBlockSpecialSound`),
  every block star is the image of a star family, and on a block with nonempty alphabets
  `Block.error` and `Block.arity` read in `ℝ≥0∞` are the error and the cost of
  `OracleComp.isFinder_blockFinder` (`Block.coe_error`, `Block.coe_arity`), so the finder's contract
  holds at `Block.error` and `Block.arity` (`Block.isFinder_blockFinder`). With
  `LayoutVecTree.lean` and `LayoutTreeFinder.lean` it is one of the three files of the
  coordinate-wise special-soundness layer that import the VCVio rewinding finder. `CoordEq` is
  VCVio's `Function.DiffersOnlyAt`.
- [`ResponseNorm.energy`](../../../ArkLib/Data/Lattices/CyclotomicRing/ResponseNorm/Basic.lean)
  is the integer squared norm of (81) and (82). `vecL2NormSq_le_energy` bounds the squared
  norm of the centered response by it, as in (184). Both checks below use this file.
- [Direct response norms](../../../ArkLib/Data/Lattices/CyclotomicRing/ResponseNorm/Direct.lean)
  use the digit bound in (84) to recover the integer square sum from (85).
  [Digit-plane reconstruction](../../../ArkLib/Data/Lattices/CyclotomicRing/ResponseNorm/Expanded.lean)
  lifts the inner products on each segment using (87). The paper uses consecutive
  segments. The Lean proofs allow any partition given by a segment map. Each pair of
  distinct planes contributes twice. This yields the same square sum even when the
  total exceeds the modulus. The results cover Lemmas 6.3 and 6.4 and Proposition 6.5
  given the digit layout, range bounds and field identities. The correctness theorems
  take field digits and bounds on their centered representatives. They recover the
  energy of those representatives even if several encodings give the same residue.
- [`ArkLib/Security/CoordinateWise/LayoutTreeFinder.lean`](../../../ArkLib/Security/CoordinateWise/LayoutTreeFinder.lean)
  runs VCVio's multi-round block finder `OracleComp.blockTreeFinder` on the blocks of a layout
  (`Layout.treeFinder`). Its contract has the stars of the blocks as node predicate, `Layout.error`
  as error and `Layout.arity` as cost (`Layout.isTreeFinder_treeFinder`), and the leaves of a
  returned tree form a tree of the layout
  (`Layout.isTree_of_mem_support_runFinder_treeFinder`). The finder is computable given computable
  samplers of the points: VCVio takes the order of the coordinates and of every alphabet from their
  `FinEnum` instances.
- [`ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean`](../../../ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean)
  and
  [`ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean`](../../../ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean)
  hold the interpolation lemma and its bridge to the finders.
- [`ArkLib/Data/Lattices/CyclotomicRing/NormBounds/MultiplicationNorm.lean`](../../../ArkLib/Data/Lattices/CyclotomicRing/NormBounds/MultiplicationNorm.lean)
  defines the negacyclic matrices and the multiplication norms, proves the Euclidean product
  bounds by these norms, and proves that the subring embedding preserves the multiplication norm.
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean)
  appends structures with layouts along protocol append (`BlockCWSSStructure.append`), with the
  shape of the append the append of the shapes (`BlockCWSSStructure.toShape_append`). It is ArkLib
  composition infrastructure for the structures with layouts, not a statement of the paper.
- [`ArkLib/Data/Lattices/CyclotomicRing/SubringEmbedding.lean`](../../../ArkLib/Data/Lattices/CyclotomicRing/SubringEmbedding.lean)
  embeds the power-of-two cyclotomic ring of dimension `2^β` into that of dimension `2^α`, for
  `β ≤ α`, and extends its scalars along a field homomorphism.
- Tests: `ArkLibTest/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean`,
  `ArkLibTest/Security/CoordinateWise/LayoutBlockFinder.lean`,
  `ArkLibTest/Data/Lattices/CyclotomicRing/NormBounds/MultiplicationNorm.lean`,
  `ArkLibTest/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean`,
  `ArkLibTest/Data/Lattices/CyclotomicRing/SubringEmbedding.lean`,
  `ArkLibTest/Security/CoordinateWise/LayoutTreeFinder.lean`,
  `ArkLibTest/Data/Probability/SharedPool.lean`,
  `ArkLibTest/Data/MvPolynomial/VecTreeInterpolation.lean`,
  `ArkLibTest/ProofSystem/RingSwitching/Lift/MixedDegree.lean`,
  `ArkLibTest/Data/MvPolynomial/PowerLadder.lean`,
  `ArkLibTest/Commitments/Functional/Akita/TraceLift.lean`,
  `ArkLibTest/ProofSystem/VanishingCheck/DigitRangeLift.lean`,
  `ArkLibTest/ProofSystem/VanishingCheck/DigitRange.lean`.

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

- `Akita.TraceFold` takes one group and one claim with batching weight one,
  evaluation trace, no compression and no offloading. It takes the matrices,
  payloads, challenges, position and block weights, trace basis values, scale
  and fused target as inputs. It does not derive them from the preceding protocol.
  The algebra allows more general weights and dimensions than an admitted schedule.
  A radix can vanish modulo the prime. The table and row cubes may have spare
  cells. The rows ignore unused table cells.
  The extension in `Plan.exists_honest` places each field coefficient in digit zero.
  This witnesses the layout over the field, with no guarantee of balanced digits.
- The lift accepts a public linear layout on any finite index type. Figure 6 uses
  a Boolean table with quotient slices appended before the challenges. The caller
  supplies the layout, any scalar rows and padding. Overlapping reads need not admit
  an encoding of every honest witness. The verifier uses dense weights and direct
  powers instead of sharing the ladder of Lemma 7.1(3).
- Lemma 10.1 gives each coordinate its own draw limit. The implementation's
  [sparse challenge stream](https://github.com/LayerZero-Labs/akita/blob/b5cd0fb1736bcbfc7ce39d4f96d4a19095471f96/specs/sparse-challenge-stream.md#L181-L251)
  uses one pool per fold group when filtering by operator norm. `Probability.SharedPool`
  assumes independent uniform blocks and also bounds the mean number of reads.
  If success within the pool has positive probability, equal multiplicities imply conditional
  uniformity over ordered tuples. Unfiltered families do not use a pool.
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
- `DigitRange.Fusion` fixes the public row and target before the run. It allows
  arbitrary binary positions and evaluates the public weights from dense tables.
  The paper derives the row from earlier challenges and uses contiguous spans.
  We read “distinct” in §7.4 as a separate uniform draw, as in Remark 6.2.
  The two values can coincide. Siblings for the same challenge in the
  interpolation argument must have different values.
- `DigitRange.stage` permits any arity, offsets and fixed weights at a common point.
  The root uses the binary or quaternary product for each of the five bases in §6.1.
- `Frontier.transition` allows any preceding arity and weights and any fixed
  multilinear input oracles. It uses the powers of one seed for the scalar batch
  (p. 98). For an empty batch the seed costs zero.

## Open Formalization Gaps

- The fused Sum-check leaves one evaluation claim to check against the
  committed witness. Figure 5 still needs multiple claims and groups, coefficient
  packing and compression. Other open work includes proving scheduled bounds on
  quotient digits, deriving (124), evaluating weights succinctly, fusing norm checks,
  backward extraction and the knowledge bound of Lemma 10.37.
  Equation (187) adds one per coordinate of each
  Sum-check to that stage’s ordinary soundness numerator. It excludes the
  initial range point `τ₀`. Equation (189) charges `k / |F|` for `τ₀` separately.
  `Reduction.numerator` already includes the `k` for this draw.
- The knowledge error and expected tree size of Corollary 10.11 and Lemma 10.14 (i) as statements
  about an extractor. The tree finder of a layout exists (`Layout.isTreeFinder_treeFinder`, with
  error `Layout.error` and cost `Layout.arity`). Three pieces remain: a finder over every block of
  every round of a `BlockCWSSStructure`, whose block index is a lexicographic sigma type and not
  `Fin n`; the bridge from the returned `VecTree` to an accepting `ChallengeTree` of `toShape`; and
  a rewinding runner that executes a prover on the challenges of a tree
  ([#1410](https://github.com/Verified-zkEVM/ArkLib/issues/1410)).
- The bridge from `Layout.nested` to `Rewinding.VecTree.toNested`: the points of a nested layout
  are `Fin 1 → A b`, so the tree is transported along a round-wise equivalence first.
- The closed forms of the multiplication norms in Section 3.1, `‖a‖mul,2 = max_t |a(ζ_t)|` and
  `‖v‖mul,2 = max_t (Σ_j |v_j(ζ_t)|²)^{1/2}`. These are norms of real matrices with the multiplier
  lifted to centered coefficients, before reduction modulo `q`.
- Mixed trees with a Fiat–Shamir factor, and checkpoint extraction (Definitions 10.15 and 10.16,
  Theorem 10.17). Everything after the interpolation lemma is open; the design is tracked in
  [#1472](https://github.com/Verified-zkEVM/ArkLib/issues/1472).

## Source Access

- Source metadata: [`../sources/DBKVBGLZT26/metadata.yml`](../sources/DBKVBGLZT26/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
