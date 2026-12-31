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
  - interactive-oracle-proofs
related_modules:
  - ArkLib/ProofSystem/Zook/Defs.lean
  - ArkLib/ProofSystem/Zook/SoundnessRelations.lean
  - ArkLib/ProofSystem/Zook/Interaction/Protocol.lean
  - ArkLib/ProofSystem/Zook/Interaction/ProtocolKnowledge.lean
  - ArkLib/ProofSystem/Zook/Interaction/Completeness.lean
---

# CFW26

## At A Glance

`CFW26` is the ePrint reference for ZOOK, an IOPP for constrained interleaved codes over a ring
`R` that need not be commutative, with a right module `M` and central challenges.
`ArkLib/ProofSystem/Zook/` formalizes the protocol of Theorem 10.2 in the interaction layer, in
that generality, with round-by-round soundness, round-by-round knowledge soundness and perfect
completeness.

## What ArkLib Uses From This Paper

| Paper item | Lean declaration | Relation |
| --- | --- | --- |
| Construction 6.4, the zero-knowledge sumcheck | `Zook.sumcheck` | same protocol |
| Lemma 6.6, its round-by-round knowledge soundness | `Zook.sumcheck_rbrSoundness`, `Zook.sumcheck_rbrKnowledgeSoundness` | same errors, no extraction time |
| Construction 9.9, the code switch | `Zook.codeSwitch` | same protocol |
| Lemma 9.11 | `Zook.codeSwitch_rbrSoundness`, `Zook.codeSwitch_rbrKnowledgeSoundness` | same errors, no extraction time |
| Construction 7.2, the base case | `Zook.baseCase` | same protocol |
| Lemma 7.4 | `Zook.baseCase_rbrSoundness`, `Zook.baseCase_rbrKnowledgeSoundness` | same errors, no extraction time |
| Theorem 9.12, a stage | `Zook.stage`, `Zook.stage_rbrSoundness`, `Zook.stage_rbrKnowledgeSoundness`, `Zook.stage_perfectlyComplete` | same errors, no extraction time |
| Theorem 10.2, the protocol | `Zook.zook`, `Zook.zook_rbrSoundness`, `Zook.zook_rbrKnowledgeSoundness`, `Zook.zook_perfectlyComplete` | soundness, knowledge soundness and completeness only |

The module docstring of each file lists its declarations with their items.

## Main ArkLib Touchpoints

- [`Zook/Defs.lean`](../../../ArkLib/ProofSystem/Zook/Defs.lean): codes and encodings, succinct
  linear forms, zero-evaders, interleaved encodings and folds, the mask polynomial, the relations
  and the two error quantities `ϵ_pil` and `ϵ_mca`.
- [`Zook/Interaction/Protocol.lean`](../../../ArkLib/ProofSystem/Zook/Interaction/Protocol.lean):
  the script `zook` and `zook_rbrSoundness`.
- [`Zook/Interaction/ProtocolKnowledge.lean`](../../../ArkLib/ProofSystem/Zook/Interaction/ProtocolKnowledge.lean):
  `zook_rbrKnowledgeSoundness`.
- [`Zook/Interaction/Completeness.lean`](../../../ArkLib/ProofSystem/Zook/Interaction/Completeness.lean):
  `zook_perfectlyComplete`.
- [`ArkLibTest/ProofSystem/Zook/Interaction/Protocol.lean`](../../../ArkLibTest/ProofSystem/Zook/Interaction/Protocol.lean):
  runs of the scripts over `ZMod 7` and over a noncommutative ring.

## Known Divergences From ArkLib

- Zero knowledge (Lemmas 6.5, 7.3 and 9.10, and the zero-knowledge part of Theorem 10.2) is not
  formalized here.
- The knowledge-soundness theorems bound no extraction time. The extractors of the combination
  randomness and of the code switch are explicit. The extractors of a sumcheck round and of the
  base case choose a witness by erasure correction on the agreement set and are not computed.
- Theorem 10.2 gives the last code no mask (`p_n = 0`, `k_n = 0`). In `zook` every code has a mask
  of length `p`.
- The list size, the mutual correlated agreement error and the zero-evader errors are hypotheses
  or abstract quantities. No instance, such as a Reed-Solomon code, is given.
- `ϵ_mca` is stated for the function `γ ↦ (1, γ)` of Definition 3.19.

## Statement Checks

- **Hypotheses.** The soundness theorems ask for injective encodings at the levels `i ≤ N` and for
  zero-evaders at the stages `i < N`, the levels that the protocol uses.
  `ArkLibTest/ProofSystem/Zook/Interaction/Protocol.lean` instantiates `zook_perfectlyComplete`,
  `zook_rbrSoundness` and `zook_rbrKnowledgeSoundness` on a one-stage instance over `ZMod 7`. The
  soundness instances take the distance `-1` and zero-evader errors `1`, so they show that the
  hypotheses are consistent and give no useful bound. An instance with a positive distance needs a
  lower bound on the minimum distance of a concrete code.
- **Output relation.** It is `Set.univ` in all three theorems. ZOOK ends with the base case, which
  accepts or rejects and outputs no claim.
- **Rejection.** In the same test the verifier rejects a false claim and a word changed at a
  queried position, and accepts a word changed at a position that no query reads.
- **Error bound.** `zookError` is stated with `ϵ_pil`, `ϵ_mca`, the list sizes and the zero-evader
  errors. No parameter set at which it is below one is formalized.

## Source Access

- Source metadata: [`../sources/CFW26/metadata.yml`](../sources/CFW26/metadata.yml)
- Bibliographic record: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
