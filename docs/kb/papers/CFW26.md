---
kind: paper
bibkey: CFW26
title: "Zero-Knowledge IOPPs for Constrained Interleaved Codes"
year: 2026
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2026/391
source_metadata: ../sources/CFW26/metadata.yml
status: seeded
related_concepts:
  - reed-solomon-proximity
related_modules:
  - ArkLib/ProofSystem/Whir/Hiding.lean
  - ArkLib/ProofSystem/Whir/MaskWeight.lean
  - ArkLib/ProofSystem/Whir/EntryWeight.lean
---

# CFW26

## At A Glance

`CFW26` is ePrint 2026/391 by Chiesa, Fenzi and Weissenberg. The paper gives an honest-verifier
zero-knowledge IOP of proximity for constrained interleaved codes. ArkLib plans to formalize it as
zero-knowledge WHIR. The design record
[D24](../../design/interaction-rebuild/D24-zero-knowledge-whir.md) holds the plan. The tracking
issue is #1753.

## Paper Components

- Zero-knowledge encodings: Definition 3.21, spare coordinates in Definition 3.25, and the
  Reed-Solomon instance in Lemma 3.29.
- Honest-verifier zero knowledge for interactive oracle reductions, with composition:
  Definitions 4.1 to 4.10 and Theorem 4.7.
- The zero-knowledge sum-check reduction: Definition 6.1 and Construction 6.4.
- The masked base case: Construction 7.2.
- The zero-knowledge code switch: Definition 9.2, Lemma 9.4 and Construction 9.9.
- The composed protocol: Theorem 10.2. It has a seed length `r_i` and a query count `t_i` for
  each stage, and its miss terms use `t_i`. The Reed-Solomon instantiation in Section 10.1 takes
  `r_1 ≥ t_1` and `r_i = t_i` for the later stages, and gives Corollary 2.

## What ArkLib Uses From This Paper

- [`Hiding.lean`](../../../ArkLib/ProofSystem/Whir/Hiding.lean) proves the linear-algebra form of
  the hiding condition of Lemma 3.29 as `Whir.ProductEncoding.monomial_queryHiding`. The theorem
  also covers a window of seed coefficients that starts above 0.
- [`MaskWeight.lean`](../../../ArkLib/ProofSystem/Whir/MaskWeight.lean) gives the weights of the
  degree-3 mask polynomial of Definition 6.1. The sum of that polynomial over the cube is a
  linear claim about two entries of every row. The weights apply to every mask table. ArkLib does
  not yet define the map from the coefficients `σ` of Definition 6.1 to the mask table.
- [`EntryWeight.lean`](../../../ArkLib/ProofSystem/Whir/EntryWeight.lean) places a weight on the
  row bits at one entry of every row. The mask weight uses it.

## Main ArkLib Touchpoints

- [`ArkLib/ProofSystem/Whir/Hiding.lean`](../../../ArkLib/ProofSystem/Whir/Hiding.lean):
  `Whir.EvaluableCode.QueryHiding`, `Whir.windowSeed` and
  `Whir.ProductEncoding.monomial_queryHiding`.
- [`ArkLib/ProofSystem/Whir/MaskWeight.lean`](../../../ArkLib/ProofSystem/Whir/MaskWeight.lean):
  `Whir.EvaluableWeight.ones`, `Whir.EvaluableWeight.bitSum`, `Whir.maskWeight` and
  `Whir.inner_maskWeight`.
- [`ArkLib/ProofSystem/Whir/EntryWeight.lean`](../../../ArkLib/ProofSystem/Whir/EntryWeight.lean):
  `Whir.EvaluableWeight.atEntry` and `Whir.EvaluableWeight.inner_atEntry`.

## Known Divergences From ArkLib

- `QueryHiding` is a statement of linear algebra: on any `t` positions the seed coordinates reach
  every view. For a finite field and a uniform seed, it gives the condition on viewing
  distributions of the strong form of Definition 3.21, with error 0. ArkLib proves no statement
  about distributions yet. Definition 3.21 also asks for an encoder that is injective with the
  code as its image, for an efficient inverse and for an efficient simulator. `QueryHiding` gives
  none of the three. `ProductEncoding.enc_injective` and `ProductEncoding.range_enc` give the
  first for all `2 ^ c` coefficients when `2 ^ c ≤ |ι|`. ArkLib does not yet have it for the rows
  below a support bound, and it states no running time.
- `monomial_queryHiding` takes the seed in any window of `t` coefficients, `s ≤ j < s + t`. The
  case `s = 0` is the hiding condition of Lemma 3.29. For `s > 0` the theorem assumes a domain that
  avoids `0`, a hypothesis the paper does not need.
- The paper gives an encoding a separate randomness argument. ArkLib keeps one message vector and
  marks coordinates as lanes (design record D24, section 3.1).
- `maskWeight` covers masking degree 3 with scalars in a commutative ring. Section 10.1 is the case
  of a field. The paper's Definition 6.1 allows higher degrees and modules over rings. At a higher
  degree the sum over the cube is still linear in the mask table, because `x ^ e = x` for a Boolean
  `x` and `e ≥ 1`. The mask polynomial then differs, off the cube, from the product of multilinear
  extensions that `maskWeight` describes.

## Open Formalization Gaps

- ArkLib formalizes no protocol, soundness or zero-knowledge statement of the paper yet.
- The design record D24 plans the remaining components. Issue #1753 tracks the work.

## Source Access

- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
- Related page: [`ACFY24`](ACFY24.md) for the WHIR protocol that this paper extends.
