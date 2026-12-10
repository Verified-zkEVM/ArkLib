# Protocol definitions, statements and proofs

**Status:** target design, 2026-12-10. Parts marked *intended, not existing* are not built yet.
Every other declaration this chapter cites exists on `main`.

Each protocol in ArkLib is defined once, by a protocol description that reads like the protocol
in a paper. Its security theorems are stated about that description in a short file, and their
proofs live in a separate folder. A reviewer reads the description and the statements, and
nothing else. This chapter applies to every protocol on the interaction layer, including
Sum-check, Spartan, FRI, BaseFold and WHIR, and later to the interaction layer itself.

Two observations motivate the design. First, proofs have become cheap to produce with agents,
while definitions and theorem statements still need human review. The files a reviewer reads
should therefore contain only definitions and statements. Second, a protocol assembled from
combinators, such as `(residualSummand R pp).zeroCheckChain pp.ℓ_m`, hides its messages,
challenges and checks from a reader: reviewing that definition means reviewing the combinators.

## The review surface

Each protocol has this layout (*intended, not existing*):

| File | Contents | A reviewer reads it |
|---|---|---|
| `Spec.lean` | The protocol description, its parameters, and its input and output relations | Yes |
| `Statements.lean` | The headline theorems: completeness, soundness, round-by-round and knowledge soundness, each with its error written out or named in `Spec.lean` | Yes |
| `Proofs/` | Everything else: building blocks used only in proofs, intermediate lemmas, certificates and the proofs themselves | No |

Three rules keep the surface small and honest:

- **`Spec.lean` imports no module from `Proofs/`.** A CI check enforces the rule. Every name in
  a headline statement is defined in `Spec.lean`, in the interaction layer, in Mathlib or in
  CompPoly.
- **Each headline proof is one line** that applies a theorem from `Proofs/`. `Statements.lean`
  may import `Proofs/`, but contains only these theorems and their docstrings.
- **Statements are pinned.** A check file prints each headline theorem with
  `#guard_msgs in #check @name` and fails to build when a statement changes. A second check
  restricts the axioms of every headline theorem to `propext`, `Classical.choice` and
  `Quot.sound`. Both live in `ArkLibTest`.

The layout follows [leanSphincs](https://github.com/ethereum/lean-sphincs) (at `1758c48`). Its
README asks reviewers to read three folders: `Model/` (the security notions, 443 lines), `Scheme/`
(the scheme written as plain algorithms, 481 lines) and `Statements/` (the headline theorems, 161
lines). The proofs take another 115,095 lines. `StatementsCheck.lean` pins every headline
theorem and model definition with `#guard_msgs`, and `AxiomsCheck.lean` restricts their axioms.

The interaction layer plays the role of leanSphincs's `Model/`: the semantics of a protocol
description (`Choreo.eval` and its projections to prover and verifier) and the security notions
(`OracleVerifier.soundness`, `rbrSoundness`, completeness) are what a statement means. The
interaction layer will get the same split into definitions, statements and proofs after the
protocols (*intended, not existing*).

## The protocol description is the definition

A protocol has one definition, written with the `protocol` notation
(`Interactive/Choreo/Notation.lean`). The notation writes a script one step per line. It is a
macro: Lean expands it into a `Choreo` term, and the notation adds no meaning of its own. A Sum-check round on `main`
(`Sumcheck/Relative/Round.lean`) reads

```
protocol
  input (t, x), oracles o
  prover sends g : Message R deg := roundMessage deg D (S.poly x o)
  verifier checks "sum" : ∑ i, evaluate R deg g (D i) = t
  verifier sends challenge r : R
  output (evaluate R deg g r, S.fixStmt r x), oracles (S.fixOracle r).comp o
```

Two line forms let one block describe a whole protocol (*intended, not existing*):

- `repeat` runs a block of lines a given number of times and passes the statement, the oracles
  and the witness from one iteration to the next, as "for each of the `k` rounds" does on paper.
- `run` calls another protocol description and binds its output statement to names that later
  lines use, as "run Sum-check on the claim `Σ_x F(x) = 0`" does on paper.

With them, Spartan's first stage would read roughly as follows (illustrative syntax):

```
protocol
  input x, oracles (M, w)
  verifier sends challenge τ : Fin ℓ_m → R
  run (e, r) ← sumcheck (residual τ) ℓ_m 0
  prover sends v : MatrixIdx → R
  verifier checks "row" : e = eq τ r * (v A * v B - v C)
  output (r, v), oracles (M, w)
```

Both forms elaborate to the existing composition machinery: sequential composition of stages
(`StageChain.Composed.append`, `Choreo.bind`) and iteration with a round-dependent statement type
(`StageChain.Composed.iterateDownFree`). The security theorems apply to the block directly, or
through lemmas proved once for `repeat` and `run`; no protocol needs its own proof that a readable
copy agrees with a modular one. The block is therefore the modular definition and its readable
form at once, and the separate "unrolled" definition of an earlier draft of this chapter is not
needed.

**Every definition is computable.** Provers, verifiers and scripts run on concrete inputs as
they stand, and there is no separate executable version. Where a mathematical type is not
computable, as with Mathlib polynomials, the definition uses a computable type with a proved
equivalence, such as a CompPoly polynomial. `noncomputable` is acceptable only on definitions
used in proofs, such as soundness certificates. A computable definition need not be fast: it may
evaluate each sum directly.

**Building blocks state relative claims.** A building block's input and output claims refer to
the block's own data, not to its position in the enclosing protocol. A Sum-check round reduces
`Σ_{x ∈ D^(k+1)} f(x) = t` to `Σ_{x ∈ D^k} f(r, x) = g(r)`, where `f` is what the verifier can
query. It does not reduce a claim about "round `i` of `n`" that carries the challenges drawn so
far: the next `f` is the previous one with its first variable fixed, a virtual oracle over the
input. A FRI folding round likewise reduces proximity of `f` to one code to proximity of the
folded function to the next code.

Absolute claims cost three things, all seen in the interaction-layer Sum-check that the relative
Sum-check replaced: every split of a run needs index arithmetic and transports along equalities
such as `count + 1 + start = count + (1 + start)`; a round-by-round state that refers to the last
round limits soundness to suffixes of the run; and a full run, a partial run and a single round
each need their own completeness and soundness statements. With relative claims, a partial run is
an iteration of fewer rounds, and each block's security is proved once, at the block.

**Security follows from composition.** A protocol proves completeness and round-by-round
soundness for each building block, and the chain theorems compose them:
`StageChain.Provers.completeness` for completeness, `StageChain.RbrSoundnessStages.composed` for
round-by-round soundness and `StageChain.RbrKnowledgeStages` for round-by-round knowledge
soundness. `OracleVerifier.soundness_of_rbrSoundness_uniform` turns a uniform round-by-round
bound into soundness. The relative Sum-check (`Sumcheck.Relative.Summand.chain_completeness`,
`chain_rbrSoundness`, `chain_soundness`) is proved this way.

## Efficient implementations and data refinement

An efficient implementation uses different algorithms and datatypes from the definition: field
elements in Montgomery form, multilinear polynomials as evaluation tables that the prover halves
each round, mutable arrays, and messages as bytes. Some concrete values have no counterpart in
the definition, and the definition's operations have no counterpart step for step. Equal
behavior on the definition's types therefore cannot be stated directly. The connection is a data
refinement:

- an abstraction function, or relation, from each concrete type to the definition's type;
- each concrete prover and verifier step commutes with the abstraction;
- messages cross the boundary through encoding and decoding functions that are inverse on valid
  inputs, and the concrete verifier rejects every input that does not decode.

Since soundness depends only on the verifier, the verifier's refinement is the one that
security rests on. The prover's refinement gives completeness; a randomized prover's refinement is an
equality of output distributions. The verifier's refinement must preserve every check of the
definition, including checks on values the prover sends in the clear. A check lost between
specification and code is the failure mode of the Plonky3 FRI verifier, which did not check
the degree of the final polynomial.

If the efficient code is written outside Lean and extracted, for example from Rust with Hax or
Aeneas, the refinement also depends on the extraction tool.
[End state, section 6](00-end-state.md#6-refinement-obligations-at-the-executable-boundary)
lists further obligations at this boundary: randomness and hash APIs, partiality, memory traces,
resource use, and constant-time behavior.

## A second definition is an exception

**Agreement transfers security.** `Interactive.OracleVerifier.Agrees V V'`
(`Security/Agreement.lean`) says that two oracle verifiers on the same protocol tree decide the
same way on every completed run. Agreeing verifiers satisfy the same security notions:
`Agrees.completeness_iff`, `Agrees.soundness_iff`, `Agrees.knowledgeSoundness_iff`,
`Agrees.rbrSoundness_iff` and `Agrees.rbrKnowledgeSoundness_iff`. `OracleVerifier.cast`
transports a verifier along an equality of protocol trees and keeps its security
(`soundness_cast`, `rbrSoundness_cast`, `rbrKnowledgeSoundness_cast`).

These tools connect a second definition when one is unavoidable, for example a verifier written
to match a specification document line by line. The rules:

- **Prove security once**, on the protocol description. No other definition proves a security
  theorem independently.
- **Give each extra definition a role**, such as an efficient implementation or a
  specification-matching verifier. Two definitions with the same role are duplicates; keep one.
- **Read a hard connection proof as a warning.** If two definitions are costly to connect, they
  model different things, or one of them has the wrong abstraction.
- **Budget for maintenance.** Each definition must be updated when the interaction layer
  changes. Each extra definition and its connection proof should therefore stay small.

The interaction-layer Sum-check showed the cost of ignoring these rules. At `b03032ef92`,
`ArkLib/ProofSystem/Sumcheck` held seven versions of Sum-check in 11,782 lines. Two of its
verifiers, `indexedVerifier` and `intervalVerifier`, were equal by unfolding, yet each had its own
round-by-round soundness proof. The relative Sum-check replaces all of them.

## Status and plan

| Protocol | Today | Target |
|---|---|---|
| Sum-check | `Sumcheck/Relative/` on `main`: the round as a `protocol` block, the chain built with `StageChain.Composed.iterateDownFree`, and its security. Open PRs add summand combinators, the zero-check and the checked final evaluation. | `Sumcheck/Spec.lean` with the `k`-round protocol as one `repeat` block |
| Spartan | Open PRs: the first Sum-check stage with its final evaluation, and the second Sum-check stage | `Spartan/Spec.lean` with the whole protocol as one block that runs both Sum-checks; the stages not yet built are written in it and marked as such |
| FRI, batched FRI | Open PRs: fold, final-fold and query rounds as `protocol` blocks, completeness and soundness | `Fri/Spec.lean` with the fold schedule as one `repeat` block |
| Interaction layer | Definitions, statements and proofs share files | A model of protocol semantics and security notions, the composition theorems as statements, and proofs apart |

The work, in order (*intended, not existing*):

1. Add `repeat` and `run` to the `protocol` notation, with the lemmas that let the chain
   theorems apply to blocks that use them.
2. Restructure Sum-check into `Spec.lean`, `Statements.lean` and `Proofs/`, with the
   statement-pinning and axiom checks.
3. Restructure Spartan the same way. Its `Spec.lean` describes the whole protocol, and the
   remaining stages are then built against that fixed target.
4. Restructure FRI and batched FRI.
5. Split the interaction layer into its model, its statements and its proofs.

The interaction-layer Sum-check outside `Sumcheck/Relative/` is being removed. Eleven of its
modules stay until the legacy Binius, ring-switching and Spartan developments that import them
are ported or retired: `Domain`, `Impl/IndexedProjection`, `Impl/OracleProver`,
`Impl/Projection`, `Impl/Representation`, `Spec/General`, `Spec/PolynomialInterface`,
`Spec/SingleRound`, `Structured`, `Structured/RoundLemmas` and `Structured/SingleRound`.
`Impl/Representation` and `Impl/IndexedProjection` move under the restructured Sum-check, which
uses them.
