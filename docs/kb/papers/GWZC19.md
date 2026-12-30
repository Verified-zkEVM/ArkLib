---
kind: paper
bibkey: GWZC19
title: "Plonk: Permutations over lagrange-bases for oecumenical noninteractive arguments of knowledge"
year: 2019
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2019/953.pdf
source_metadata: ../sources/GWZC19/metadata.yml
status: seeded
related_modules:
  - ArkLib/ProofSystem/Plonk/Index.lean
  - ArkLib/ProofSystem/Plonk/Residuals.lean
  - ArkLib/ProofSystem/Plonk/Fingerprint.lean
  - ArkLib/ProofSystem/Plonk/Protocol.lean
  - ArkLib/ProofSystem/Plonk/Security.lean
  - ArkLib/ProofSystem/Plonk/Completeness.lean
  - ArkLib/ProofSystem/Plonk/Circuit.lean
  - ArkLib/ProofSystem/VanishingCheck/Univariate/GrandProduct.lean
  - ArkLib/ProofSystem/Plonk/Relation/Basic.lean
  - ArkLib/Data/Polynomial/EvaluationDomain.lean
  - ArkLib/Data/Polynomial/CyclicAccumulator.lean
  - ArkLib/Data/Polynomial/FiniteDomainQuotient.lean
---

# GWZC19

## At A Glance

`GWZC19` is ArkLib's reference for PLONK. ArkLib formalizes the polynomial IOP of Sections 5 to 8,
without blinding, commitments or the opening round, as a protocol block on the interaction layer
(`Plonk.plonk`). It proves completeness with error `3N / |F|`, round-by-round soundness, and
round-by-round and straight-line knowledge soundness with error `(7N - 3) / |F|`, for the wire
relation and for the circuit relation of Section 6. Design record
[D20](../../design/interaction-rebuild/D20-plonk.md) gives the plan, the conventions (section 3.1)
and the departures from the paper (section 12).

## What ArkLib Uses From This Paper

- The constraint system, the prepared circuit with its public-input rows, and the copy
  constraints of Sections 5 to 7.
- The five rounds of Section 8.3 up to the quotient check, as stages of one protocol block: the
  wire polynomials, the copy fingerprint `(β, γ)`, the grand-product accumulator `Z`, the power
  batch under `α`, and the zero test at `ζ`.

## Main ArkLib Touchpoints

- [`ArkLib/ProofSystem/Plonk/Protocol.lean`](../../../ArkLib/ProofSystem/Plonk/Protocol.lean)
  composes the block `Plonk.plonk` and proves its read-back theorems: `Plonk.eval_plonk` states
  the verifier's decision in terms of the evaluations at `ζ`, and `Plonk.eval_plonk_residuals`
  states it in terms of the residual polynomials.
- [`ArkLib/ProofSystem/Plonk/Security.lean`](../../../ArkLib/ProofSystem/Plonk/Security.lean)
  proves `Plonk.plonk_rbrSoundness`, `Plonk.plonk_nonAdaptiveSoundness`,
  `Plonk.plonk_rbrKnowledgeSoundness` and the straight-line
  `Plonk.plonk_nonAdaptiveKnowledgeSoundnessWithExtractor` by composing the theorems of the stages.
  These theorems use fresh uniform challenges, as does `Plonk.plonk_completeness`.
  The extractor `Plonk.plonkExtractor` reads the wire table from round 1.
- [`ArkLib/ProofSystem/Plonk/Completeness.lean`](../../../ArkLib/ProofSystem/Plonk/Completeness.lean)
  proves `Plonk.plonk_completeness` with error `3N / |F|`. The honest prover fails only when a
  factor `a_c(h) + β S_σc(h) + γ` of the accumulator's denominator vanishes at `(β, γ)`, the event
  of footnote 9 of Section 5. The paper's prover aborts there. The port's prover continues with
  division that returns `0` for a zero denominator, and the theorem claims acceptance only
  outside that event.
- [`ArkLib/ProofSystem/Plonk/Circuit.lean`](../../../ArkLib/ProofSystem/Plonk/Circuit.lean)
  restates completeness, soundness and knowledge soundness for the circuit relation, whose witness
  is an assignment of the circuit's private variables. The reduction `Plonk.plonkCircuit`
  interpolates the wire table from the assignment, and `Plonk.plonkCircuitExtractor` decodes the
  assignment from the wire table.
- [`ArkLib/ProofSystem/Plonk/Index.lean`](../../../ArkLib/ProofSystem/Plonk/Index.lean),
  [`Residuals.lean`](../../../ArkLib/ProofSystem/Plonk/Residuals.lean) and
  [`Fingerprint.lean`](../../../ArkLib/ProofSystem/Plonk/Fingerprint.lean) define the common
  preprocessed input, the wire relation, the gate, permutation and boundary residuals, and the
  copy-fingerprint stage.
- [`ArkLib/ProofSystem/VanishingCheck/Univariate/GrandProduct.lean`](../../../ArkLib/ProofSystem/VanishingCheck/Univariate/GrandProduct.lean)
  defines the grand-product stage that sends `Z`.
- [`ArkLib/ProofSystem/Plonk/Relation/Basic.lean`](../../../ArkLib/ProofSystem/Plonk/Relation/Basic.lean)
  relates a full assignment of the circuit's variables to the values at the wire positions, and
  states when the copy constraints let wire values extend to an assignment.
- [`ArkLib/Data/Polynomial/EvaluationDomain.lean`](../../../ArkLib/Data/Polynomial/EvaluationDomain.lean)
  defines the evaluation domains and the roots-of-unity domain with nodal polynomial `X ^ n - 1`.
- [`ArkLib/Data/Polynomial/CyclicAccumulator.lean`](../../../ArkLib/Data/Polynomial/CyclicAccumulator.lean)
  formalizes the grand-product accumulator of Sections 5 and 8.3, with the recurrence residual
  in the orientation `Z(ωX) · Q - Z · N`, the negation of the paper's permutation residual.
- [`ArkLib/Data/Polynomial/FiniteDomainQuotient.lean`](../../../ArkLib/Data/Polynomial/FiniteDomainQuotient.lean)
  proves the quotient zero test of Lemma 4.5 over any finite domain.

## Version Notes

- The BibTeX entry points at the 2019 ePrint PDF.
- ArkLib currently uses this paper as the canonical Plonk reference for the `ProofSystem/Plonk`
  subtree.

## Known Divergences From ArkLib

D20, section 12, lists the departures. In short:

- No blinding and no zero knowledge. Oracles replace KZG commitments, and the opening round and
  the linearisation are out of scope.
- Rows start at `ω ^ 0`, and the accumulator is normalized by `Z(1) = 1`. The public-input
  polynomial has the sign of Section 7, `PI = −∑ᵢ xᵢ Lᵢ`.
- The domain has at least two rows, where the paper assumes a positive number of gates.

## Open Formalization Gaps

- Blinding, zero knowledge and the compilation with a polynomial commitment scheme are not yet
  specified.

## Source Access

- Source metadata: [`../sources/GWZC19/metadata.yml`](../sources/GWZC19/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
