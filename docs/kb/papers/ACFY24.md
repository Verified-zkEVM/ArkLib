---
kind: paper
bibkey: ACFY24
title: "WHIR: Reed-Solomon Proximity Testing with Super-Fast Verification"
year: 2024
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2024/1586
source_metadata: ../sources/ACFY24/metadata.yml
status: seeded
related_concepts:
  - reed-solomon-proximity
related_modules:
  - ArkLib/Data/CodingTheory/ReedSolomon.lean
  - ArkLib/Data/CodingTheory/ListDecodability.lean
  - ArkLib/Data/CodingTheory/ProximityGap/Folding.lean
  - ArkLib/Data/CodingTheory/ProximityGap/Errors.lean
  - ArkLib/ProofSystem/Whir/Weight.lean
  - ArkLib/ProofSystem/Whir/EvaluableCode.lean
  - ArkLib/ProofSystem/Whir/ProductEncoding.lean
  - ArkLib/ProofSystem/Whir/Claim.lean
  - ArkLib/ProofSystem/Whir/Constrained.lean
---

# ACFY24

## At A Glance

`ACFY24` is the ePrint reference for WHIR. ArkLib uses it in two places. The coding-theory layer
holds the Reed-Solomon definitions, the list-decodability notions and the folding and
proximity-gap development. `ArkLib/ProofSystem/Whir/` holds the data layer of the WHIR protocol,
specialized to linear claims: evaluable codes, Reed-Solomon product encodings, executable weights
and linear claims, with the read-back of the paper's constrained Reed-Solomon code. The design record
[D22](../../design/interaction-rebuild/D22-whir.md) plans the stages, the security proofs and the
instances.

## What ArkLib Uses From This Paper

- WHIR-specific Reed-Solomon definitions in
  [`ArkLib/Data/CodingTheory/ReedSolomon.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon.lean).
- The list-decoding notion `Λ (C, y, r)` in
  [`ListDecodability.lean`](../../../ArkLib/Data/CodingTheory/ListDecodability.lean).
- Folding and mutual-correlated-agreement material under
  [`ArkLib/Data/CodingTheory/ProximityGap/`](../../../ArkLib/Data/CodingTheory/ProximityGap/).
- The data layer of WHIR for linear claims in `ArkLib/ProofSystem/Whir/`:
  [`Weight.lean`](../../../ArkLib/ProofSystem/Whir/Weight.lean) (executable multilinear weights),
  [`EvaluableCode.lean`](../../../ArkLib/ProofSystem/Whir/EvaluableCode.lean) (evaluable codes,
  interleaved words and folding),
  [`ProductEncoding.lean`](../../../ArkLib/ProofSystem/Whir/ProductEncoding.lean) (Reed-Solomon
  product encodings, including the paper's encoding `powMultilinear`),
  [`Claim.lean`](../../../ArkLib/ProofSystem/Whir/Claim.lean) (linear claims and their
  combination) and
  [`Constrained.lean`](../../../ArkLib/ProofSystem/Whir/Constrained.lean) (Definition 4.5's
  constrained code for a weight linear in the claimed value).
- The ePrint lineage for the published version's unique-decoding MCA consequence. The Lean
  declaration uses the `ACFY25` key and is described on that paper's KB page.

## Main ArkLib Touchpoints

- [`ArkLib/Data/CodingTheory/ReedSolomon.lean`](../../../ArkLib/Data/CodingTheory/ReedSolomon.lean)
  cites the paper directly for WHIR-specific definitions.
- [`ProximityGap/Folding.lean`](../../../ArkLib/Data/CodingTheory/ProximityGap/Folding.lean)
  carries the folding lemmas the WHIR analysis needs.

## Version Notes

- `ACFY24` is the ePrint version currently cited in ArkLib.
- `ACFY25` and `WHIR` also exist in `references.bib` for published variants of the same paper
  lineage.
- Keep version distinctions explicit when a PR depends on theorem numbering or publication status.

## Known Divergences From ArkLib

- ArkLib frequently lifts paper notions into more reusable abstractions than the paper's original
  presentation.
- ArkLib carries the coding-theory side of WHIR as general abstractions under
  `ArkLib/Data/CodingTheory/`. The protocol layer in `ArkLib/ProofSystem/Whir/` states only
  linear claims, `w(Z, b) = Z * Ŵ(b)`; the paper's general weights are not formalized.

## Open Formalization Gaps

- The WHIR stages, their round-by-round soundness and the instances are planned in D22 and not
  yet formalized.
- Clarify when the repo should cite `ACFY24`, `ACFY25`, or `WHIR` for new files.
- Record paper-version choices in audit pages if a PR depends on exact numbering or wording.

## Source Access

- Source metadata: [`../sources/ACFY24/metadata.yml`](../sources/ACFY24/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
