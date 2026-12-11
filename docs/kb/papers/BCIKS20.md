---
kind: paper
bibkey: BCIKS20
title: "Proximity Gaps for Reed-Solomon Codes"
year: 2020
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2020/654
source_metadata: ../sources/BCIKS20/metadata.yml
status: seeded
related_concepts:
  - reed-solomon-proximity
related_modules:
  - ArkLib/Data/CodingTheory/ProximityGap/Basic.lean
  - ArkLib/Data/CodingTheory/ProximityGap/BCIKS20
  - ArkLib/Data/Polynomial/RationalFunctions.lean
  - ArkLib/Data/CodingTheory/GuruswamiSudan
  - ArkLib/ProofSystem/Fri/Choreo/Batched/Knowledge.lean
---

# BCIKS20

## At A Glance

`BCIKS20` is the core reference for ArkLib's current Reed-Solomon proximity-gap development.
It is the central paper behind the `Data/CodingTheory/ProximityGap` subtree and also appears in
supporting formalizations around list decoding, Guruswami-Sudan ingredients, and rational-function
machinery.

## What ArkLib Uses From This Paper

- The main proximity-gap and correlated-agreement statements formalized under
  [`ArkLib/Data/CodingTheory/ProximityGap/Basic.lean`](../../../ArkLib/Data/CodingTheory/ProximityGap/Basic.lean)
  and the `BCIKS20/` subtree.
- Supporting list-decoding ingredients formalized under
  [`ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/ListDecoding/`](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/ListDecoding).
- Appendix-style rational-function infrastructure in
  [`ArkLib/Data/Polynomial/RationalFunctions.lean`](../../../ArkLib/Data/Polynomial/RationalFunctions.lean).

## Main ArkLib Touchpoints

- [`ArkLib/Data/CodingTheory/ProximityGap/Basic.lean`](../../../ArkLib/Data/CodingTheory/ProximityGap/Basic.lean)
  defines the reusable proximity-gap and correlated-agreement interfaces.
- [`ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/ReedSolomonGap.lean`](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/ReedSolomonGap.lean)
  contains the Reed-Solomon gap theorem layer.
- [`ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/AffineLines/Main.lean`](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/AffineLines/Main.lean)
  and
  [`ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/AffineSpaces.lean`](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/AffineSpaces.lean)
  hold the main correlated-agreement directions.
- [`ArkLib/ProofSystem/Stir/ProximityGap.lean`](../../../ArkLib/ProofSystem/Stir/ProximityGap.lean)
  reuses this line of theory in protocol-level work.
- [`ArkLib/ProofSystem/BatchedFri/Security.lean`](../../../ArkLib/ProofSystem/BatchedFri/Security.lean)
  proves batching-round perfect completeness and ordinary and round-by-round soundness
  using correlated agreement at the actual initial FRI degree bound.
- [`ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/AffineCoefficients.lean`](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/AffineCoefficients.lean)
  transports uniform coefficient sampling to the affine image and exposes the coefficient-form
  correlated-agreement theorem used by Batched FRI.
- [`ArkLib/ProofSystem/Fri/Choreo/Batched/Knowledge.lean`](../../../ArkLib/ProofSystem/Fri/Choreo/Batched/Knowledge.lean)
  proves round-by-round knowledge soundness of interaction-layer batched FRI
  (`Fri.Choreo.batchedFri_rbrKnowledgeSoundness`). Its input relation
  `batchedProximityRelation` asks for joint agreement: one common agreement set for all input
  words, the closed `jointProximity` convention. The seed error is the closed correlated-agreement
  error `caError G C δ δ`. The
  [FRI design record, section 9.4](../../design/interaction-rebuild/D17-fri.md#94-knowledge-soundness)
  describes the proof.

## Known Divergences From ArkLib

- ArkLib often packages the mathematics through reusable coding-theory abstractions rather than the
  exact paper statement shape.
- Some paper concepts are represented indirectly through general interfaces instead of a dedicated
  symbol matching the paper's notation.
- Interaction-layer batched FRI knowledge soundness follows the paper in its use of common-set
  (joint) agreement and in the structure of the batching bound: one correlated-agreement term at
  the seed, then FRI's errors. The seed term is the symbolic closed correlated-agreement error
  `caError G C δ δ` for a parameterized generator, not the paper's concrete weighted bound for
  its batching protocol (Lemma 8.2, Theorem 8.3).
- Some development branches tied to this paper still contain proof gaps or incomplete branches; see
  dedicated audit pages for exact status.

## Open Formalization Gaps

- Keep persistent theorem/status matrices in audit pages rather than overloading this landing page.
  The Appendix A rational-function layer is tracked in
  [`../audits/bciks20-appendix-a-rational-functions.md`](../audits/bciks20-appendix-a-rational-functions.md).
- Record when paper-level statements are only represented through more abstract ArkLib interfaces.
- Revisit once the existing paper audit is migrated or mirrored under `docs/kb/audits/`.

## Source Access

- Source metadata: [`../sources/BCIKS20/metadata.yml`](../sources/BCIKS20/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
