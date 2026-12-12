---
kind: paper
bibkey: KZG10
title: "Constant-Size Commitments to Polynomials and Their Applications"
year: 2010
bib_source: blueprint/src/references.bib
canonical_url: https://www.iacr.org/archive/asiacrypt2010/6477178/6477178.pdf
source_metadata: ../sources/KZG10/metadata.yml
status: seeded
related_modules:
  - ArkLib/Commitments/Functional/KZG/Basic.lean
  - ArkLib/Commitments/Functional/KZG/FunctionalCommitment.lean
  - ArkLib/Commitments/FunctionalCommitment/Basic.lean
  - ArkLib/Commitments/FunctionalCommitment/Security.lean
---

# KZG10

## At A Glance

`KZG10` is the ASIACRYPT paper introducing the KZG polynomial commitment scheme used by ArkLib's
core KZG definitions.

## What ArkLib Uses From This Paper

- The constant-size polynomial commitment construction.
- The commit, open, and verify operations instantiated in `Basic.lean`.
- The evaluation clause of correctness in Definition 5 (§3.1), which the interaction-layer
  predicate `FunctionalCommitment.Correctness` generalizes. See
  [Interaction-Layer Functional Commitments](#interaction-layer-functional-commitments).

## Main ArkLib Touchpoints

- [`ArkLib/Commitments/Functional/KZG/Basic.lean`](../../../ArkLib/Commitments/Functional/KZG/Basic.lean)
  cites `KZG10` directly.
- [`ArkLib/Commitments/FunctionalCommitment/`](../../../ArkLib/Commitments/FunctionalCommitment/)
  defines functional commitments and their correctness games on the interaction layer.
  `Basic.lean`, `Security.lean`, `OneMessage.lean` and `Merkle.lean` cite `KZG10` for the
  correctness clause.
- [`ArkLib/Commitments/Functional/KZG/FunctionalCommitment.lean`][kzg-fc]
  presents KZG as an interaction-layer functional commitment and proves its correctness.

## Interaction-Layer Functional Commitments

The interaction layer states correctness for any functional commitment and compares it with the
evaluation clause of Definition 5. Binding on the interaction layer follows the function-binding
event of [CGKY25](CGKY25.md) Definition 3.17. That page records the binding comparison.

- **`FunctionalCommitment`** (`FunctionalCommitment/Basic.lean`). It matches the Setup, Commit,
  CreateWitness and VerifyEval algorithms, for any data type `Data` with a query interface
  `I : OracleInterface Data` instead of polynomials only. Differences:
  - In this paper, setup also returns a secret key that no later algorithm uses. `setup` returns
    only the public parameters.
  - An opening proves one evaluation, as CreateWitness and VerifyEval do. The interface has no
    counterpart of the whole-polynomial Open and VerifyPoly.
  - The opening is an interaction-layer protocol for each query, with a challenge sampler as a
    parameter of the games. Setup, commit and the honest prover may use private coins and a shared
    oracle `ambient`. KZG uses no shared oracle (`ambient = emptySpec0`) and has one-message
    openings.
- **`FunctionalCommitment.Correctness`** (`FunctionalCommitment/Security.lean`). It matches the
  evaluation clause of correctness in Definition 5: the verifier accepts the honest opening of
  every honest evaluation. Differences:
  - Definition 5 is a requirement on every honest output, with no adversary and no circuit
    budget. The paper's security notions, by contrast, quantify over probabilistic
    polynomial-time adversaries. `Correctness init impl chal Adv ε` instead asks that, for each
    chooser in the class `Adv`, the verifier accepts with probability at least `1 - ε`.
  - With no shared oracle, error `0` and a class that contains every constant data and query
    pair (the chooser `fixed d (fun _ _ => pure q)` for every `d` and `q`), `Correctness`
    recovers the pointwise requirement for every honest output reachable under the challenge
    sampler. KZG openings have no challenges. The requirement therefore covers every honest
    output. For an opening with challenges, a sampler without full support leaves some
    challenges unchecked: a verifier that rejects one challenge branch can still satisfy the
    predicate when the sampler never draws that branch. Matching a paper's interactive
    distribution also needs uniform challenges.
  - A class that omits some constant pairs, or a positive error, can weaken the guarantee. The
    probability averages over setup and the chooser, and a positive error allows rare failures.
    An empty class satisfies the predicate for every scheme.
  - The chooser is adaptive. It sees the public parameters before it chooses the data, and the
    commitment before it chooses the query. With a stateful shared oracle the chooser's own
    queries can disturb the honest run. The game is then a stronger robustness test than the
    paper's clause.
- **`FunctionalCommitment.FixedDataCorrectness`** (`FunctionalCommitment/Security.lean`). It
  quantifies over the data outside setup, and a query chooser picks the query after it sees the
  public parameters and the commitment. With no shared oracle, error `0` and every constant query
  chooser in the class, it also recovers the pointwise requirement. `Correctness.toFixedData`
  derives it from `Correctness` when the adaptive class contains every embedding `fixed d a`.
- **`FunctionalCommitment.FixedClaimBinding`** and **`BindingOutcome.Wins`**. The winning event
  is the function-binding event of [CGKY25](CGKY25.md) Definition 3.17, not a binding notion of
  this paper. With `L = 2` and two claims at one point with different answers, a win is the
  evaluation-binding event of this paper. The game also counts conflicts across points. For
  `n = 0`, the claims `(0, 0)` and `(1, 1)` win if accepted, since no constant polynomial fits
  both.
- **`KZG.functionalCommitmentOfSampler`** and **`KZG.functionalCommitment`**
  (`KZG/FunctionalCommitment.lean`). For `n ≥ 1`, and conditioned on the generator that the
  paper's setup samples, they match the construction `PolyCommit_DL` of §3.2 for evaluation
  openings. The data are the `n + 1` coefficients of a polynomial of degree at most `n`. Setup
  publishes the powers of the trapdoor through `n` in `G₁` and the two verifier points in `G₂`.
  The commitment evaluates the polynomial in the exponent, the proof commits to the quotient by
  `X - q`, and the verifier checks `e(cm - r • g₁, g₂) = e(π, (τ - q) • g₂)`. Differences:
  - At `n = 0` the public keys differ. The paper publishes the powers of the trapdoor through
    `t = 0`, which is `g` alone. Setup here still publishes the verifier point `τ • g₂`, even
    for constant polynomials. For `t ≥ 1` with a symmetric pairing, the paper's key already
    contains that point.
  - The field, the two source modules, the target module, the bilinear map and the generators
    are parameters. This generalizes the paper's symmetric pairing on prime-order groups. The
    paper's setup samples a random generator `g`. Setup here takes `g₁` and `g₂` as fixed
    inputs. The comparison therefore holds for each fixed generator.
  - The nonzero trapdoor sampler is a parameter and need not be uniform. The binding bounds ask
    for the distribution of `SDH.sampleTrapdoor`, the uniform distribution on nonzero field
    elements.
- **`KZG.correctness_functionalCommitmentOfSampler`** and
  **`KZG.correctness_functionalCommitment`**. They prove `Correctness` with error `0` for every
  class of choosers and every trapdoor sampler. With the class of all constant choosers they give
  the evaluation clause of Definition 5 for every honest output. The proof needs neither a
  nondegenerate pairing nor a uniform trapdoor. With the zero pairing the verifier accepts
  everything. Correctness alone therefore says nothing about security.

## Version Notes

- This page tracks the ASIACRYPT 2010 proceedings version currently recorded in `references.bib`.
- The extended technical report is tracked separately as `KZG10TR`.

## Open Formalization Gaps

- A fuller audit should record which paper notation corresponds to each concrete definition in
  `Basic.lean`.
- The interaction layer states only the evaluation clause of correctness. The Open and VerifyPoly
  clause, polynomial binding and hiding have no interaction-layer statement.

## Source Access

- Source metadata: [`../sources/KZG10/metadata.yml`](../sources/KZG10/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)

[kzg-fc]: ../../../ArkLib/Commitments/Functional/KZG/FunctionalCommitment.lean
