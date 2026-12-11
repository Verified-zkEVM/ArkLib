---
kind: paper
bibkey: BBHR18FRI
title: "Fast Reed–Solomon Interactive Oracle Proofs of Proximity"
year: "2018"
bib_source: blueprint/src/references.bib
canonical_url: https://doi.org/10.4230/LIPIcs.ICALP.2018.14
source_metadata: ../sources/BBHR18FRI/metadata.yml
status: seeded
related_modules:
  - ArkLib/ProofSystem/Fri/Choreo/Rounds.lean
  - ArkLib/ProofSystem/Fri/Choreo/Protocol.lean
  - ArkLib/ProofSystem/Fri/Choreo/Completeness.lean
  - ArkLib/ProofSystem/Fri/Choreo/Soundness.lean
---

# BBHR18FRI

## At A Glance

The FRI paper: an interactive oracle proof of proximity to Reed–Solomon codes. The prover folds
the word round by round with the verifier's challenges and commits to each folded word. At the
end it reveals a small final word or polynomial, and the verifier spot-checks that consecutive
words are consistent with the folds. The key `BBHR18` names a different paper by the same
authors, the STARK paper.

## What ArkLib Uses From This Paper

The protocol shape: the challenge of each fold is drawn after the word it folds is fixed and
before the next word is committed, and every consistency read happens after the final reveal.

## Main ArkLib Touchpoints

- `ArkLib/ProofSystem/Fri/Choreo/` and design record D17
  (`docs/design/interaction-rebuild/D17-fri.md`): FRI as one `protocol` block over `Choreo`
  round scripts, with completeness, round-by-round soundness and soundness.
- The legacy specification `ArkLib/ProofSystem/Fri/Spec/` follows the same parameters.

## Version Notes

The ICALP 2018 version (LIPIcs vol. 107, paper 14). A full version is ECCC TR17-134.

## Known Divergences From ArkLib

- **Domain.** The paper's formal presentation uses additive subspaces of binary fields and
  describes the multiplicative variant. ArkLib follows the multiplicative variant: a smooth
  multiplicative coset, where a fold by `2 ^ s` raises points to the power `2 ^ s`.
- **Final message.** The paper's introductory protocol ends with a constant. ArkLib ends with a
  polynomial of degree less than `d` sent in the clear, and `d = 1` recovers the constant.
- **Folding schedule.** ArkLib allows a different folding exponent `s i` in each round.
- **Query reads.** The paper reads the point shared by adjacent fibers once for both checks.
  ArkLib reads it again.

## Open Formalization Gaps

FRI soundness in the interaction layer, planned in D17 §7 through the bad-event theorem of D16.

## Source Access

- Source metadata: [`../sources/BBHR18FRI/metadata.yml`](../sources/BBHR18FRI/metadata.yml)
