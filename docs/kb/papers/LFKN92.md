---
kind: paper
bibkey: LFKN92
title: "Algebraic methods for interactive proof systems"
year: 1992
bib_source: blueprint/src/references.bib
canonical_url: https://doi.org/10.1145/146585.146605
source_metadata: ../sources/LFKN92/metadata.yml
status: seeded
related_modules:
  - ArkLib/ProofSystem/Sumcheck/Basic.lean
  - ArkLib/ProofSystem/Sumcheck/Round.lean
  - ArkLib/ProofSystem/Sumcheck/Loop.lean
---

# LFKN92

## At A Glance

`LFKN92` is the classical sum-check reference.
In ArkLib it serves as the main historical and mathematical reference point for the general
sum-check protocol formalization under `ProofSystem/Sumcheck`.

## What ArkLib Uses From This Paper

- The structure of a sum-check round and the update of its target after each challenge.

## Main ArkLib Touchpoints

- [Basic.lean](../../../ArkLib/ProofSystem/Sumcheck/Basic.lean) cites `LFKN92` and defines the
  honest round polynomial.
- [Round.lean](../../../ArkLib/ProofSystem/Sumcheck/Round.lean) defines `Summand.round`.
  [Loop.lean](../../../ArkLib/ProofSystem/Sumcheck/Loop.lean) repeats it once per variable.

## Version Notes

- `LFKN92` gives the mathematical background. [BBS24](BBS24.md) offers a comparison with
  another formalization.

## Known Divergences From ArkLib

- ArkLib formalizes sum-check as an oracle reduction in the interaction layer.
- The repo uses modern Lean abstractions for oracle statements and round composition rather than the
  original paper's presentation.
- **Indexed domain.** The Sum-check (`ArkLib/ProofSystem/Sumcheck/`) sums over
  an indexed domain `D : Fin d → R`, not over a set: `sumcheckLang` and `Summand.language` sum over
  `x : Fin k → Fin d`. A point that `D` lists twice is counted twice, and the round check
  `∑ i, g(D i) = t` counts it twice as well. The modern presentation of the protocol (Thaler,
  *Proofs, Arguments, and Zero-Knowledge*, §4.1; see `Thaler2023.md`) sums over a set of distinct
  points. LFKN92 §3 itself works with the permanent: it expands into matrix minors, restricts to
  random lines, and ends by checking a one-by-one permanent.
- **Terminal claim.** The Sum-check chain is a reduction. It outputs its final claim, a
  target about the summand with every variable fixed to the challenges, and does not check it. In
  the modern presentation (Thaler §4.1) the verifier ends by evaluating the polynomial at the
  random point and comparing the
  value with the last claim. A client of the loop must check the final claim or reduce it
  further; `Summand.checkedSumcheck` checks it. The soundness error `k * deg / |R|` of
  `Summand.sumcheck_nonAdaptiveSoundness` bounds the probability that the verifier accepts a
  false input claim and outputs a true final claim under fresh uniform challenges.

## Open Formalization Gaps

- This page is a landing page, not a theorem matrix.
- If reviewers need a line-by-line comparison between the original sum-check statement and ArkLib's
  native Sum-check, add a dedicated audit page under `docs/kb/audits/`.

## Source Access

- Source metadata: [`../sources/LFKN92/metadata.yml`](../sources/LFKN92/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
