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

## The Protocol In `ProofSystem/Whir/Spec`

`ArkLib/ProofSystem/Whir/Spec/` formalizes Construction 5.1 and Theorem 5.2 with general weight
polynomials, in the interaction layer. It is separate from the WHIR for linear claims in the
files directly under `ArkLib/ProofSystem/Whir/`.

| Paper item | Lean declaration | Relation |
| --- | --- | --- |
| Construction 5.1 | `Whir.Spec.whir` | same protocol, on a family of domains `Lᵢ` with `mᵢ ≤ log |Lᵢ|` |
| Theorem 5.2 | `Whir.Spec.whir_rbrSoundness` | same error terms, with the differences below |
| Claim 5.3 | `Whir.Spec.sumcheckRound_mass`, `sumcheck_challenge_spec` | same bound |
| Lemma 4.25 | `Whir.Spec.oodCollision_mass`, `outOfDomain_challenge_spec` | same bound |
| Claim 5.4 | `Whir.Spec.shift_mass`, `shift_challenge_spec` | same bound |
| Claim 4.15 | `Whir.Spec.honest_foldOracle` | same statement |
| completeness of Construction 5.1 | `Whir.Spec.whir_perfectlyComplete` | perfect completeness |

Differences from Theorem 5.2:

- The theorem takes one list size `ℓ i` and one mutual correlated agreement error `err i` for each
  iteration `i`, as hypotheses on every fold level of that iteration. The paper indexes them by
  iteration and fold level.
- The proximity generator is the univariate-powers generator.
- The sumcheck error uses the degree `degZ + degX + 1` in every iteration, where `degZ` and `degX`
  bound the degrees of the weight polynomial and are nonzero.
- The scripts compute on CompPoly carriers. The languages and relations of the theorems are the
  preimages, under the map `toSpec` to Mathlib polynomials, of those of the specification, and
  `toSpec` is surjective.
- Round-by-round knowledge soundness is not stated.
- The input language of `whir_rbrSoundness` is the round language before the first sumcheck round,
  on claims with an empty vector of challenges. `mem_cRoundLanguage_zero_iff` shows that it is the
  language of the constrained code.

### Statement checks

- **Hypotheses.** `whir_rbrSoundness` asks for list decodability, the mutual correlated agreement
  error and the rate bound at the iterations `i ≤ M` and the fold levels `j < kᵢ`, the levels that
  the protocol uses. `Whir.Spec.whir_rbrSoundness_of_mul_card_lt_one` discharges all of them when
  each distance is positive and below `1 / |Lᵢ|` and each code has rate at most `1 / 2`, with list
  size `1` and the error `2 ^ (log |Lᵢ| - 1) / |F|` from the unique-decoding bound of [BCIKS20].
  `ArkLibTest/ProofSystem/Whir/SmallDistance.lean` instantiates it over `ZMod 97`.
- **Output relation.** It is `Set.univ`. WHIR ends with the final queries, which accept or reject
  and output no claim.
- **Rejection.** In `ArkLibTest/ProofSystem/Whir/Computable.lean` the verifier rejects a false
  target, and the final check fails on a word changed at a queried position.
- **Degenerate cases.** The distance to an empty constrained code is `⊤`, so a claim whose
  constraint no codeword satisfies is outside the language.
- **Error bound.** On the instance over `ZMod 97` every round-by-round error is below one
  (`whirError_lt_one`): `11 / 97` at a sumcheck round, `1 / 97` at the out-of-domain sample,
  `(31 / 32)² + 3 / 97` at the shift queries and `(31 / 32)²` at the final queries. Below
  `1 / |L|` a word is close to a codeword only when it is one, so this regime tests no proximity
  gap. No instance is formalized at larger distances.
- **Trivial proofs.** `trivial`, `simp`, `decide` and `aesop` do not prove `whir_rbrSoundness` or
  `whir_perfectlyComplete`, and `exact?` finds only the theorems themselves.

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
