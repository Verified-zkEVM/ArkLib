# Protocol definitions, statements and proofs

**Status:** target design, 2026-12-10. Parts marked *intended, not existing* are not built yet.
Every other declaration this chapter cites exists on `main`.

Each protocol in ArkLib has a main specification: a protocol description that reads like the
protocol in a paper. Its security theorems are stated about that description in a short file, and
their proofs live in a separate folder. A reviewer reads the description and the statements, and
nothing else. This chapter applies to every protocol on the interaction layer, including
Sum-check, Spartan, FRI, BaseFold and WHIR, and later to the interaction layer itself.

Specifications and proofs follow different rules. A specification is written for its reader. It
stays as close to the paper as Lean allows, and a reader should have to unfold as few definitions
as possible to understand it, even where a combinator could share a few of its lines with another
protocol. The proofs are modular: building blocks are proved once and composed, and a
specification gets its security from them through theorems that connect the two.

Three observations motivate the design. First, proofs have become cheap to produce with agents,
while definitions and theorem statements still need human review. The files a reviewer reads
should therefore contain only definitions and statements, written so that a reviewer can check
them against the paper line by line. Second, a protocol assembled from combinators, such as
`(residualSummand R pp).zeroCheckChain pp.ℓ_m`, hides its messages, challenges and checks from a
reader: reviewing that definition means reviewing the combinators. Third, seeing one protocol from
several viewpoints shows how it works. The relative Sum-check builds Sum-check by iterating one
round over a generic summand. It is a building block for other protocols and a case study in
composition. Such views stay next to the main specification, and theorems connect them to it.

## The review surface

Each protocol has this layout (*intended, not existing*):

| File | Contents | A reviewer reads it |
|---|---|---|
| `Spec.lean` | The main specification: the protocol description, its parameters, and its input and output relations | Yes |
| `Statements.lean` | The headline theorems: completeness, soundness, round-by-round and knowledge soundness, each with its error written out or named in `Spec.lean` | Yes |
| `Proofs/` | Everything else: building blocks used only in proofs, intermediate lemmas, certificates, the theorems that connect other views to the main specification, and the proofs themselves | No |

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

A second view of a protocol that is meant to be read, such as the relative Sum-check, has the same
layout in its own folder. Its connection to the main specification is a theorem in the main
specification's `Proofs/`.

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

## The specification reads like the paper

A specification is written with the `protocol` notation (`Interactive/Choreo/Notation.lean`).
The notation writes a script one step per line. It is a macro: Lean expands it into a `Choreo`
term, and the notation adds no meaning of its own. A round of the relative Sum-check on `main`
(`Sumcheck/Relative/Round.lean`) reads

```
protocol
  input (t, x), oracles o
  prover sends g : Message R deg := roundMessage deg D (S.poly x o)
  verifier checks "sum" : ∑ i, evaluate R deg g (D i) = t
  verifier sends challenge r : R
  output (evaluate R deg g r, S.fixStmt r x), oracles (S.fixOracle r).comp o
```

This round runs over a generic summand `S`, and a reader has to look up `Summand` to learn what
`S.poly`, `S.fixStmt` and `S.fixOracle` are. That is the right form for a building block and the
wrong one for a main specification. The main Sum-check specification writes the protocol of
Thaler §4.1 (*intended, not existing*; illustrative syntax):

```
protocol
  input t, oracles f
  repeat for i < n, from (c, rs) := (t, [])
    prover sends g : Message R deg := roundPolynomial f rs
    verifier checks "sum" : ∑ j, evaluate g (D j) = c
    verifier sends challenge r : R
    continue with (evaluate g r, rs ++ [r])
  verifier queries a := f rs
  verifier checks "final" : a = c
```

Here `f` is the input oracle in `n` variables, `rs` lists the challenges drawn so far, and
`roundPolynomial f rs` is the honest round polynomial `Σ_x f(rs, X, x)`. Two line forms let one
block describe a whole protocol (*intended, not existing*):

- `repeat` runs a block of lines a given number of times and passes the claim, the oracles and
  the witness from one iteration to the next, as "for each of the `n` rounds" does on paper.
- `run` calls another protocol description and binds its output to names that later lines use,
  as "run Sum-check on the claim `Σ_x F(x) = 0`" does on paper.

With them, Spartan's first stage would read roughly as follows (illustrative syntax):

```
protocol
  input x, oracles (A, B, C, w)
  verifier sends challenge τ : Fin ℓ_m → R
  run (e, r) ← sumcheck rounds over ℓ_m variables on eq τ · (Ãz · B̃z − C̃z) with claim 0
  prover sends (a, b, c) : R × R × R := (Ãz r, B̃z r, C̃z r)
  verifier checks "row" : e = eq τ r * (a * b - c)
  output (r, a, b, c), oracles (A, B, C, w)
```

Here `Ãz` is the multilinear extension of the vector `A·z`, where `z` combines the public input
`x` and the witness `w`. The polynomial is written out as in the paper, not passed as a
`Summand` value. The Sum-check rounds stop before the final query: the verifier checks the
prover's claimed values `a`, `b` and `c` instead, as the paper does.

`repeat` and `run` elaborate to `Choreo` terms. A block that uses them is therefore an ordinary
protocol description, with the usual semantics, and it is the definition: no separate unrolled
definition exists. Its security is proved in `Proofs/`, usually by showing that it agrees with a
composition of building blocks and then applying the composition theorems. Lemmas proved once
for `repeat` and `run` should keep these connection proofs short (*intended, not existing*).

**Every definition is computable.** Provers, verifiers and scripts run on concrete inputs as
they stand, and there is no separate executable version. Where a mathematical type is not
computable, as with Mathlib polynomials, the definition uses a computable type with a proved
equivalence, such as a CompPoly polynomial. `noncomputable` is acceptable only on definitions
used in proofs, such as soundness certificates. A computable definition need not be fast: it may
evaluate each sum directly.

**Building blocks state relative claims.** A specification follows the paper even where the paper
tracks the position in a run: the main Sum-check specification carries the challenges drawn so
far and queries the input oracle once at the end. The building blocks that the proofs compose
state claims about their own data instead. A Sum-check round reduces `Σ_{x ∈ D^(k+1)} f(x) = t`
to `Σ_{x ∈ D^k} f(r, x) = g(r)`, where `f` is what the verifier can query. It does not reduce a
claim about "round `i` of `n`" that carries the challenges drawn so far: the next `f` is the
previous one with its first variable fixed, a virtual oracle over the input. A FRI folding round
likewise reduces proximity of `f` to one code to proximity of the folded function to the next
code.

Absolute claims in the proof machinery cost three things, all seen in the interaction-layer
Sum-check that the relative Sum-check replaced: every split of a run needs index arithmetic and
transports along equalities such as `count + 1 + start = count + (1 + start)`; a round-by-round
state that refers to the last round limits soundness to suffixes of the run; and a full run, a
partial run and a single round each need their own completeness and soundness statements. With
relative claims, a partial run is an iteration of fewer rounds, and each block's security is
proved once, at the block. The theorem that connects a main specification to the composed blocks
handles the absolute bookkeeping once.

**Security follows from composition.** A protocol proves completeness and round-by-round
soundness for each building block, and the chain theorems compose them:
`StageChain.Provers.completeness` for completeness, `StageChain.RbrSoundnessStages.composed` for
round-by-round soundness and `StageChain.RbrKnowledgeStages` for round-by-round knowledge
soundness. `OracleVerifier.soundness_of_rbrSoundness_uniform` turns a uniform round-by-round
bound into soundness. The relative Sum-check (`Sumcheck.Relative.Summand.chain_completeness`,
`chain_rbrSoundness`, `chain_soundness`) is proved this way. A main specification gets these
theorems through its connection to the composed blocks.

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

## Several views of one protocol

A protocol may have several specifications that show it at different levels or from different
viewpoints: the main specification, which follows the paper; a compositional view, such as the
relative Sum-check; an efficient implementation (previous section); or a verifier that matches a
specification document line by line. These views are welcome, since each one shows something
about the protocol that the others hide.

**Agreement transfers security.** `Interactive.OracleVerifier.Agrees V V'`
(`Security/Agreement.lean`) says that two oracle verifiers on the same protocol tree decide the
same way on every completed run. Agreeing verifiers satisfy the same security notions:
`Agrees.completeness_iff`, `Agrees.soundness_iff`, `Agrees.knowledgeSoundness_iff`,
`Agrees.rbrSoundness_iff` and `Agrees.rbrKnowledgeSoundness_iff`. `OracleVerifier.cast`
transports a verifier along an equality of protocol trees and keeps its security
(`soundness_cast`, `rbrSoundness_cast`, `rbrKnowledgeSoundness_cast`).

The rules:

- **Connect every view to the main specification**, by an agreement theorem or a data
  refinement. A view without a connection theorem is a separate protocol.
- **Prove each security theorem once**, on the view where the proof is modular, and transfer it
  to the other views through their connections. The main Sum-check specification is to get its
  security from the relative Sum-check in this way (*intended, not existing*).
- **State each view's purpose** in its module docstring. Two views with the same viewpoint are
  duplicates; keep one.
- **Read a hard connection proof as a warning.** If two views are costly to connect, they model
  different things, or one of them has the wrong abstraction.
- **Budget for maintenance.** Each view must be updated when the interaction layer changes. Each
  view and its connection proof should therefore stay small.

The interaction-layer Sum-check showed the cost of ignoring these rules. At `b03032ef92`,
`ArkLib/ProofSystem/Sumcheck` held seven versions of Sum-check in 11,782 lines, most of them from
the same viewpoint. Two of its verifiers, `indexedVerifier` and `intervalVerifier`, were equal by
unfolding, yet each had its own round-by-round soundness proof. The relative Sum-check replaces
all of them.

## Status and plan

| Protocol | Today | Target |
|---|---|---|
| Sum-check | `Sumcheck/Relative/` on `main`: the round as a `protocol` block, the chain built with `StageChain.Composed.iterateDownFree`, and its security. Open PRs add summand combinators, the zero-check and the checked final evaluation. | `Sumcheck/Spec.lean` with the `n`-round protocol of Thaler §4.1 as one block, its security transferred from the relative Sum-check, which stays as the compositional view |
| Spartan | Open PRs: the first Sum-check stage with its final evaluation, and the second Sum-check stage | `Spartan/Spec.lean` with the whole protocol as one block that runs Sum-check on the paper's polynomials, written out; the stages not yet built are written in it and marked as such |
| FRI, batched FRI | Open PRs: fold, final-fold and query rounds as `protocol` blocks, completeness and soundness | `Fri/Spec.lean` with the fold schedule as one `repeat` block |
| Interaction layer | Definitions, statements and proofs share files | A model of protocol semantics and security notions, the composition theorems as statements, and proofs apart |

The work, in order (*intended, not existing*):

1. Add `repeat` and `run` to the `protocol` notation, with lemmas that keep connection proofs
   short.
2. Write the main Sum-check specification, connect it to the relative Sum-check, and restructure
   Sum-check into `Spec.lean`, `Statements.lean` and `Proofs/`, with the statement-pinning and
   axiom checks.
3. Restructure Spartan the same way. Its `Spec.lean` describes the whole protocol, and the
   remaining stages are then built against that fixed target.
4. Restructure FRI and batched FRI.
5. Split the interaction layer into its model, its statements and its proofs.

The interaction-layer Sum-check outside `Sumcheck/Relative/` is being removed. Twelve of its
modules stay with the legacy specification until the legacy Binius, ring-switching and Spartan
developments that use it are ported or retired: `Domain`, `Impl/IndexedProjection`,
`Impl/OracleProver`, `Impl/Projection`, `Impl/Representation`, `Spec/General`,
`Spec/PolynomialInterface`, `Spec/RoundPolynomial`, `Spec/SingleRound`, `Structured`,
`Structured/RoundLemmas` and `Structured/SingleRound`. `Impl/Representation` and
`Impl/IndexedProjection` move under the restructured Sum-check, which uses them.
