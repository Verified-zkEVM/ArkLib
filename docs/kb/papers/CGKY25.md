---
kind: paper
bibkey: CGKY25
title: "On the Fiat-Shamir Security of Succinct Arguments from Functional Commitments"
year: 2025
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2025/902
source_metadata: ../sources/CGKY25/metadata.yml
status: investigated
related_modules:
  - ArkLib/Commitments/Functional/Basic.lean
  - ArkLib/Commitments/Functional/KZG/FunctionBinding/Reduction.lean
  - ArkLib/Commitments/Functional/KZG/Security.lean
  - ArkLib/Commitments/FunctionalCommitment/Basic.lean
  - ArkLib/Commitments/FunctionalCommitment/Security.lean
  - ArkLib/Commitments/FunctionalCommitment/OneMessage.lean
  - ArkLib/Commitments/FunctionalCommitment/Merkle.lean
  - ArkLib/Commitments/Functional/KZG/FunctionalCommitment.lean
  - ArkLib/Commitments/Functional/KZG/FunctionalCommitmentBounds.lean
---

# CGKY25

## At A Glance

`CGKY25` defines and analyzes the Funky protocol, compiling functional IOPs and functional
commitments into succinct interactive arguments secure under state restoration. It is also
the reference used by ArkLib's KZG function-binding reduction. The general compiler theorem
is an active coverage target, not an already proved consequence of that KZG client.

## What ArkLib Uses From This Paper

- Function binding (Definition 3.17), which `KZG.functionBindingExperiment` states for KZG: every
  opening is accepted and no message fits all of them.
- The ARSDH assumption (Definition 9.6), which VCVio states as `ARSDH.experiment`.
- The reduction from KZG function binding to ARSDH. ArkLib's version,
  `KZG.FunctionBinding.functionBindingReduction`, treats three cases: two conflicting openings,
  the trapdoor among the queries, and interpolation through `n + 1` distinct openings.
- The broader compiler target: functional query classes, state-restoration function binding,
  query solving and tail bounds. See the
  [interaction literature map](../audits/interaction-literature-map.md#fiops-iors-and-funky-separate-two-independent-axes).

## Main ArkLib Touchpoints

- [`ArkLib/Commitments/Functional/KZG/FunctionBinding/Reduction.lean`](../../../ArkLib/Commitments/Functional/KZG/FunctionBinding/Reduction.lean)
  cites `CGKY25` directly.
- [`ArkLib/Commitments/Functional/Basic.lean`](../../../ArkLib/Commitments/Functional/Basic.lean)
  cites the paper as a reference for the general interface.
- [`ArkLib/Commitments/Functional/KZG/Security.lean`](../../../ArkLib/Commitments/Functional/KZG/Security.lean)
  states `KZG.functionBindingExperiment` and the ARSDH bounds, and cites `CGKY25`.
- [`ArkLib/Commitments/FunctionalCommitment/`](../../../ArkLib/Commitments/FunctionalCommitment/)
  defines functional commitments on the interaction layer (`Basic.lean`), their correctness and
  fixed-claim binding games (`Security.lean`), the one-message constructor (`OneMessage.lean`)
  and the Merkle instance (`Merkle.lean`).
- [`KZG/FunctionalCommitment.lean`][kzg-fc]
  and
  [`KZG/FunctionalCommitmentBounds.lean`][kzg-fc-bounds]
  present KZG as an interaction-layer functional commitment and transfer its ARSDH, AGM and
  generic group bounds to the fixed-claim binding game.

## Interaction-Layer Functional Commitments

The interaction layer follows §3.3 for the syntax and Definition 3.17 for the binding event.
Correctness compares with [KZG10](KZG10.md) Definition 5, and that page records the
comparison.

- **`FunctionalCommitment`** (`FunctionalCommitment/Basic.lean`). It matches the syntax of
  §3.3.1: setup, a commitment with auxiliary state, and an opening for each query. Differences:
  - The paper commits to vectors of a given length over an alphabet, with queries that are
    functions into one answer space, and indexes setup by the security parameter and the length.
    ArkLib allows any data type `Data` with a query interface `I : OracleInterface Data`, whose
    answer type may depend on the query. A bundle fixes one choice of parameters.
  - `commit` returns a public handle and private state. The honest prover also receives the data
    and the handle, besides the auxiliary state. This is equivalent to the paper's syntax when
    the auxiliary state stores both, possibly at a storage cost.
  - The opening is an interaction-layer protocol for each query. §3.3.2 has fixed public-coin
    rounds with fresh random bit strings. ArkLib allows dependent message types, an arbitrary
    order of moves, a shared oracle `ambient`, and a challenge sampler supplied as a parameter
    of the games. `ChallengeSampler.uniform` gives the uniform challenges that the paper
    assumes. An arbitrary sampler can be biased or predictable.
- **`BindingOutcome.Wins`** (`FunctionalCommitment/Security.lean`). It matches the winning event
  of Definition 3.17: every opening is accepted and no data answers all claims. The existential
  ranges over all data, independently of the commitment. The event is weaker than requiring an
  opening witness that realizes the commitment, or an efficient extractor.
- **`FunctionalCommitment.FixedClaimBinding`** (`FunctionalCommitment/Security.lean`). For
  one-message openings, which have no challenges, the fixed-claim game has the shape of the game
  of Definition 3.17. Differences:
  - Definition 3.17 quantifies over the security parameter, the length, the number of claims,
    an independent auxiliary-input distribution and the circuit size. Remark 3.18 gives a
    monotone family of errors. `FixedClaimBinding` fixes the scheme, the shared oracle and its
    initial state, the challenge sampler, the number of claims `L`, the adversary class `Adv`
    and one error `ε`. It translates no resource bound.
  - `FixedClaimBinding` takes no auxiliary input. Auxiliary input must enter through the class
    `Adv`: an adversary can hardwire the auxiliary input or sample it itself. To cover the
    auxiliary input of Definition 3.17, the class must be closed under hardwiring or sampling
    it. A bound that holds for every hardwired value then extends to sampled auxiliary input by
    averaging. ArkLib supplies neither the closure nor a cost bound for it.
  - A class may omit attacks or include unbounded computation. An empty class satisfies every
    bound. At `L = 0` every check succeeds, and a win means that `Data` is empty.
  - §3.3.2 gives functional commitments an interactive syntax and a state-restoration binding
    game. For openings with challenges, the fixed-claim game runs a fixed list of separate
    opening strategies, and it is not that game. All claims are fixed before the first opening.
    Later prover actions can use information that earlier provers write to the shared oracle.
    No state-restoration, joint or batched
    binding result follows.
- **`FunctionalCommitment.oneMessage`** (`FunctionalCommitment/OneMessage.lean`).
  `fixedClaimBindingGame_oneMessage` and `fixedClaimBindingGame_ofPlainAdversary` identify the
  fixed-claim game of a one-message scheme with a plain game in which the adversary returns the
  commitment, claims and proofs at once. This plain game has the shape of the game of
  Definition 3.17 at fixed parameters.
- **`KZG.functionalCommitmentOfSampler`** and **`KZG.functionalCommitment`**
  (`KZG/FunctionalCommitment.lean`). For the same paper parameters, the same trapdoor and a
  true answer, their algorithms agree with Construction 9.5 (p. 66). Agreement in distribution
  also needs the uniform law on nonzero trapdoors. When `|F| > 2`, a sampler that always returns
  `1` gives the same algorithms with a different setup distribution. Over `F₂` the only nonzero
  trapdoor is `1`, and that sampler is uniform. Differences:
  - The query class follows the convention of the algorithms in §9.1, not the displayed class.
    The data `c : Fin (n + 1) → F` are the coefficients of `X⁰` through `Xⁿ`: `n + 1`
    coefficients of a polynomial of degree at most `n`. The answer to a point `q` is
    `c 0 + c 1 * q + ... + c n * q ^ n`. The algorithms of Construction 9.5 publish `[1]₁`
    through `[τ^D]₁` and commit to `[p(τ)]₁`, and Lemma 9.1 (p. 65) states the error at message
    length `D + 1`. The proof of Lemma 5.7 (p. 39) also interpolates to degree at most `ℓ - 1`.
    Eq. (3) (p. 8) instead defines `Q_UniPoly` with the powers `γ¹` through `γ^ℓ`, and
    Construction 9.5 names this class as its query class. The two classes differ. Under Eq. (3)
    every vector answers `0` at the point `0`, while the constant polynomial `1`, with
    coefficients `![1, 0]` at `n = 1`, answers `1` there. Function binding (Definition 3.17)
    quantifies over the functions of the query class. Its event therefore depends on the
    convention. The KZG comparisons on this page hold under the §9.1 convention.
  - The honest prover receives the polynomial as the data, instead of from the auxiliary state.
  - The field, the two source modules, the target module, the bilinear map and the generators
    are parameters. This generalizes the paper's prime-order groups.
  - The nonzero trapdoor sampler is a parameter. The binding bounds below hold for any sampler
    with the distribution of `SDH.sampleTrapdoor`, the uniform distribution on nonzero field
    elements. `KZG.fixedClaimBindingAdvantage_congr_sampler` and
    `KZG.fixedClaimBindingAdvantage_ofSampler_eq` transport the advantage between such samplers.
- **`KZG.fixedClaimBindingAdvantage_eq`**. It equates the fixed-claim advantage of `A` with the
  success probability of `toKZGAdversary A` in `KZG.functionBindingExperiment`. The projection
  keeps the order of the claims and their duplicates.
- **`KZG.fixedClaimBindingAdvantage_le_arsdh`** and its `_ofSampler` variant. They bound the
  advantage by the ARSDH advantage of `functionBindingAdversary pts (toKZGAdversary A)`, with no
  loss in probability. The reduction runs the adversary once. Differences:
  - The hypotheses are `e g₁ g₂ ≠ 0`, that scaling `g₁` reaches every element of `G₁`, and a
    list `pts` of `n + 2` distinct field elements. The last needs `|F| ≥ n + 2`.
  - The theorem gives no running-time estimate for the reduction, unlike Lemma 9.1.
- **AGM and generic group bounds** (`KZG/FunctionalCommitmentBounds.lean`).
  `KZG.fixedClaimBindingAdvantage_le_agm`, `KZG.fixedClaimBindingAdvantage_le_agmFirst`,
  `KZG.fixedClaimBindingAdvantage_ofAGM_le_agm`, `KZG.fixedClaimBindingAdvantage_ofAGM_le_agmFirst`
  and `KZG.fixedClaimBindingAdvantage_le_generic`, with their `_ofSampler` variants, transfer
  ArkLib's AGM and generic group bounds for KZG function binding to the fixed-claim game. Only
  the winning event comes from Definition 3.17. ArkLib's AGM proofs cite [KZG10TR](KZG10TR.md)
  and the algebraic group model of Fuchsbauer, Kiltz and Loss. Notes:
  - The AGM bounds add `1 / |F|` to the PairingDLog success probability of the reduction. They
    need a complete root finder, which may enumerate the whole field. They therefore give no
    efficiency statement.
  - `KZG.ofAGM L M` reads the claims of the algebraic adversary `M` with `padClaims L`, which
    truncates or pads with `(0, 0)`. The `ofAGM` bounds hold for every `M`.
  - The other bounds ask that the KZG projection of `A` and the adversary that the strategy
    induces have the same joint law of the commitment, claims and proofs on every key pair.
    Equality on the keys that honest setup produces would suffice. Equal separate marginals
    would not.
  - The generic bound counts the group operations of the strategy `M` only. If `M` makes at
    most `q` of them, the bound is `((n + 1) * (q + 2 * n + 3) * (q + 2 * n + 4) + 2) / |F|`.
    It is below one exactly when `|F|` exceeds the numerator.
- **`FunctionalCommitment.Merkle.functionalCommitment`** (`FunctionalCommitment/Merkle.lean`).
  It presents VCVio's inductive Merkle tree as a functional commitment in the random oracle
  model. The binding event of Definition 3.17 therefore applies to it. For a fixed tree shape
  the data are the leaf values, a query is a leaf index and the answer is the leaf value. The
  public parameters are `PUnit`, and the proof is an authentication path whose length is the
  depth of the leaf. `Merkle.correctness` proves correctness with error `0` from every starting
  cache of the lazy random oracle. `Merkle.exists_leafData_of_agree` shows that claims which
  never disagree at one leaf index are consistent. It proves consistency only and says nothing
  about the root.

## Version Notes

- Inspected the June 2, 2026 revision, 90 pages; retain the original 2025 bibliography key.
- Exact PDF hash is recorded in source metadata. Definition and theorem numbers in the
  broader audit refer to this revision.

## Open Formalization Gaps

- A paper-to-Lean audit of the KZG reduction remains separate from this framework audit. It should
  record which steps of the paper reduction correspond to each major lemma in
  `FunctionBinding/Wins.lean`.
- ArkLib proves the pointwise statement `KZG.FunctionBinding.functionBindingReduction_wins` and the
  game-level bound `KZG.functionBinding_le_arsdh` against VCVio's `ARSDH.experiment`. The
  corollary `KZG.functionBinding_le_of_arsdh` assumes the ARSDH bound only over an explicit
  adversary class.
- The general Funky theorem needs its actual SR experiments, query solver/tail obligations,
  resource substitutions and extractor access. Full-message extractability is not a universal
  prerequisite of this route.
- Funky has an accept/reject endpoint. An extension to arbitrary native output-oracle reductions
  requires a separate theorem.
- The interaction-layer functional commitments have no state-restoration, joint or extraction
  binding game. No theorem translates `FixedClaimBinding` at fixed parameters into the circuit
  and auxiliary-input quantifiers of Definition 3.17.

## Source Access

- Source metadata: [`../sources/CGKY25/metadata.yml`](../sources/CGKY25/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)

[kzg-fc]: ../../../ArkLib/Commitments/Functional/KZG/FunctionalCommitment.lean
[kzg-fc-bounds]: ../../../ArkLib/Commitments/Functional/KZG/FunctionalCommitmentBounds.lean
