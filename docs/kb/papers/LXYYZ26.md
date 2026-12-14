---
kind: paper
bibkey: LXYYZ26
title: "How to Fold Linear Error-Correcting Codes with Optimal Proximity Gaps"
year: 2026
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2026/2133
source_metadata: ../sources/LXYYZ26/metadata.yml
status: seeded
related_concepts:
  - reed-solomon-proximity
related_modules:
  - ArkLib/Data/CodingTheory/ProximityGap/CurveDecoding.lean
  - ArkLib/Data/CodingTheory/ProximityGap/LineDecoding.lean
---

# LXYYZ26

## At A Glance

`LXYYZ26` is Li, Xing, Yao, Yuan and Zhu, *How to Fold Linear Error-Correcting Codes with Optimal
Proximity Gaps*, ePrint 2026/2133. It gives a folding framework for folded Reed--Solomon and
univariate multiplicity codes and refines the proximity-gap analysis of `GG25` for them.

## What ArkLib Uses From This Paper

- **Theorem 4.9**: `(ℓ, δ, a, ⌊ℓ δ N + ℓ⌋ + 1)`-curve decodability gives `(ℓ, δ, a/q)` mutual
  correlated agreement, with no condition on `q`. ArkLib's
  `CodingTheory.IsCurveDecodable.mcaError_le_of_mul_floor_add_one` proves the conclusion from
  `b ≥ ℓ (⌊δ n⌋ + 1) + 1`, which is at most `⌊ℓ δ n + ℓ⌋ + 1`, under the extra hypothesis
  `n < q`. The two thresholds agree for `ℓ = 1`, the case of
  `CodingTheory.IsLineDecodable.mcaError_le_of_floor_add_two`.

## Main ArkLib Touchpoints

- [`ArkLib/Data/CodingTheory/ProximityGap/CurveDecoding.lean`](../../../ArkLib/Data/CodingTheory/ProximityGap/CurveDecoding.lean)
  — `IsCurveDecodable` and its MCA bounds.
- [`ArkLib/Data/CodingTheory/ProximityGap/LineDecoding.lean`](../../../ArkLib/Data/CodingTheory/ProximityGap/LineDecoding.lean)
  — the degree-one case.

## Version Notes

- ArkLib cites ePrint 2026/2133, received September 21, 2026.

## Known Divergences From ArkLib

- ArkLib states the bound on `CoreDefinitions.mcaError` for `univariatePowersGenerator F ℓ`, with
  `n = |ι|`, `1 ≤ ℓ` and `δ < 1`.
- ArkLib does not formalize Theorem 4.9 in its stated generality: the version with the smaller
  threshold assumes `n < |F|`, and without that hypothesis ArkLib proves only the `ℓ n + 1` case
  (`CodingTheory.IsCurveDecodable.mcaError_le`).

## Open Formalization Gaps

- Theorem 4.9 without the hypothesis `n < |F|`.
- Corollary 4.10, the curve MCA bound for general linear codes.
- Theorem 4.14, the curve MCA bounds for folded Reed--Solomon and multiplicity codes.

## Source Access

- Source metadata: [`../sources/LXYYZ26/metadata.yml`](../sources/LXYYZ26/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
