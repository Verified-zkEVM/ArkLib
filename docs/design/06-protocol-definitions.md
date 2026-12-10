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
protocol. The proofs are modular: building blocks are proved once and composed. A
specification's security theorems are proved from them, either directly by rounds, with lemmas
proved once for each line form of the notation, or through a theorem that connects the
specification to a modular view. A specification also comes with read-back theorems, which state
in plain mathematics what its verifier checks and what its honest prover sends, so that a reader
can trust the specification without trusting the notation it is written in.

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
| `Statements.lean` | The read-back theorems ([Trusting a specification](#trusting-a-specification)) and the headline theorems: completeness, soundness, round-by-round and knowledge soundness, each with its error written out or named in `Spec.lean` | Yes |
| `Proofs/` | Everything else: building blocks used only in proofs, intermediate lemmas, certificates, the theorems that connect other views to the main specification, and the proofs themselves | No |

Three rules keep the surface small and honest:

- **`Spec.lean` imports no module from `Proofs/`.** A CI check enforces the rule. Every name in
  a headline statement is defined in `Spec.lean`, in the interaction layer, in Mathlib or in
  CompPoly.
- **Each headline proof is one line** that applies a theorem from `Proofs/`. `Statements.lean`
  may import `Proofs/`, but contains only these theorems and their docstrings. The few
  definitions that the read-back theorems name, such as the claims of Sum-check, are in
  `Spec.lean`.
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
wrong one for a main specification.

A main specification is one block of the `stages` notation (*intended, not existing*; prototyped
on a branch that is not yet a pull request). Its lines are those of the `protocol` notation,
grouped into stages from an `input` line to an `output` line, and two more line forms:

- `repeat i < n` runs the indented stage below it for `i = 0` up to `n - 1`, and passes each
  stage's output to the next, as "for each of the `n` rounds" does on paper.
- `run` calls another protocol and binds its output to names that later lines use, as "run
  Sum-check on the claim `Σ_x F(x) = 0`" does on paper.

The main Sum-check specification writes the protocol of Thaler §4.1:

```
stages
  input t, oracles f
  repeat i < n from (t, ![]) : (R × (Fin i → R))
    input (c, rs), oracles f
    prover sends g : Message R deg := honestMessage D f rs
    verifier checks "sum" : ∑ x, evaluate R deg g (D x) = c
    verifier sends uniform challenge r : R
    output (evaluate R deg g r, Fin.snoc rs r), oracles f
  input (c, rs), oracles f
  verifier queries v : R := f rs
  verifier checks "final" : v = c
  output ()
```

Here `f` is the input oracle in `n` variables, `rs` holds the challenges drawn so far, and
`honestMessage D f rs` is the honest round polynomial `gᵢ(X) = Σ_{y ∈ D^(n-i-1)} f(rs, X, y)`. The
`repeat` line starts the rounds from the claim `t` with no challenges. Spartan's first stage runs
the rounds of Sum-check on its polynomial, written out as in Setty §5.1:

```
stages
  input x, oracles o
  verifier sends uniform challenge τ : Fin pp.ℓ_m → R
  run (e, rs) ← sumcheckRounds 3 ![0, 1] pp.ℓ_m on eq τ * (Az x o * Bz x o - Cz x o) with claim 0
  prover sends a : R := (Az x o).eval rs
  prover sends b : R := (Bz x o).eval rs
  prover sends c : R := (Cz x o).eval rs
  verifier checks "row" : e = (eq τ).eval rs * (a * b - c)
  output (x, rs, a, b, c), oracles o
```

Here `o` holds the matrix tables and the witness table, `Az x o` is the multilinear extension of
the vector `A·z` for `z = (x, w)`, and `eq τ` is the equality polynomial. `sumcheckRounds` is
Sum-check without its final query, over `ℓ_m` variables with degree bound `3` on the domain
`{0, 1}`. The verifier checks the prover's values `a`, `b` and `c` instead, as the paper does,
and the stage passes the claims `Ãz(rs) = a`, `B̃z(rs) = b` and `C̃z(rs) = c` to the next stage.

`stages` is a macro. A block expands to a `Choreo.Stages` value built from a few combinators:
`Stages.cons` puts one `Choreo` script in front of a chain of stages, `Stages.append` joins two
chains, and `Stages.repeatUp` repeats a script. Neither `repeat` nor `run` adds a constructor to
`Choreo`, and a called protocol such as `sumcheckRounds` is an ordinary definition, itself a
`stages` block. A block is therefore an ordinary protocol with the usual semantics, and it is the
definition: no separate unrolled definition exists. Its security is proved in `Proofs/` from a
lemma about one round and lemmas proved once for `repeat` and `run`, which give completeness and
round-by-round soundness of a whole block with a separate error for each round. The prototype
proves completeness, round-by-round soundness and soundness of both Sum-check blocks and of
Spartan's first stage this way.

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
handles the absolute bookkeeping once. A main specification proved directly by rounds, such as
Sum-check's, handles it once too, in the claim at the boundary between two rounds.

**Security follows from composition.** A protocol proves completeness and round-by-round
soundness for each building block, and the chain theorems compose them:
`StageChain.Provers.completeness` for completeness, `StageChain.RbrSoundnessStages.composed` for
round-by-round soundness and `StageChain.RbrKnowledgeStages` for round-by-round knowledge
soundness. `OracleVerifier.soundness_of_rbrSoundness_uniform` turns a uniform round-by-round
bound into soundness. The relative Sum-check (`Sumcheck.Relative.Summand.chain_completeness`,
`chain_rbrSoundness`, `chain_soundness`) is proved this way. A main specification is proved the
same way: its stages are the blocks, and the lemmas for `repeat` and `run` compose them.

## Trusting a specification

The kernel checks every proof against the term that Lean elaborates from a block. A bug in the
notation therefore cannot make a false theorem provable. It can make a true theorem be about a
different protocol from the one the block shows. Trusting a specification means trusting that the
block means what it looks like it means.

| Layer | How it is trusted |
|---|---|
| Lean's kernel and the axioms `propext`, `Classical.choice` and `Quot.sound` | Standard |
| The security notions and how a reduction runs, with VCVio's probability semantics | Written once and reviewed against the literature; every protocol depends on them |
| A `Choreo` script and its prover and verifier | Proved once for every script (below) |
| A `stages` block and its expansion into `Choreo.Stages` | A macro, not verified; kept thin by the rules below and tested |
| A block and the paper | Read-back theorems and human review |

**The projections are proved correct.** `Choreo` is a data type of scripts with its own
semantics, `Choreo.jointRun`, which runs a whole script as one program. Endpoint projection, the
standard correctness theorem of choreographic programming, is proved for every script:
`Choreo.oracleReduction_runOutcome_eq_jointRun` says that the projected prover run against the
projected verifier gives the distribution of `jointRun`. `Choreo.oracleVerifier_verifyWith_eq_some_iff`
says that the verifier accepts exactly when every named check of the script holds.

**The notation stays thin.** Its rules (*intended, not existing*):

- Each line expands to one `protocol` line or one named combinator, and the notation computes no
  data of its own.
- Every choice of data is written in the block: the challenge sampler (`uniform` or `draw d`),
  the number of rounds, the domain and the degree bound. Elaboration may choose only what cannot
  change the meaning, namely proofs and instances of classes with at most one instance up to
  equality, such as `Decidable` and `Fintype`: any two `Decidable` instances give the same
  verdict. A choice of data by instance search can change the protocol: a review of the
  prototype found that a challenge sampler chosen by instance search could replace the uniform
  sampler and let a false Sum-check claim pass.
- A check that the notation adds only rejects a block. It never elaborates a term a second time
  or rewrites it.
- A name in a clause that cannot see a stage's variables refers to an outer variable, as in any
  Lean term. The notation's documentation lists the scope of each clause.
- A test states, by `rfl`, that each protocol block is definitionally equal to the combinators a
  reader expects.

**Read-back theorems.** For each protocol, `Statements.lean` states in plain mathematics what the
verifier checks and outputs, and what each message of the honest prover is (*intended, not
existing*). The block shows who sends what and in which order. The read-back theorems show what
the block leaves to definitions, and the security theorems show what the protocol guarantees.
For Sum-check, with `c₀ = t` and `cᵢ₊₁ = gᵢ(rᵢ)`:

> The verifier accepts the transcript `(g₀, r₀, …, gₙ₋₁, rₙ₋₁)` on the claim `t` about `f` if and
> only if `Σ_{x ∈ D} gᵢ(x) = cᵢ` for every `i < n` and `f(r₀, …, rₙ₋₁) = cₙ`. The honest prover
> sends `gᵢ(X) = Σ_{y ∈ D^(n-i-1)} f(r₀, …, rᵢ₋₁, X, y)`.

A read-back statement follows six rules:

1. It quantifies over the paper's transcript: one array per kind of message, indexed by round,
   such as `g : Fin n → Message R deg` and `r : Fin n → R`, not the dependent transcript type.
2. It is an equivalence, so that a missing check and an extra check both break it.
3. It has one conjunct per check of the paper, in the paper's order and with the paper's letters.
4. It names only what the paper names, such as the claims `cᵢ`, each defined in `Spec.lean` with
   the paper's formula as its docstring.
5. It contains no Lean encoding: no `Fin.snoc`, `decide`, check lists, projections such as
   `.1.2`, or casts.
6. It states outputs as equations, such as Spartan's output `(x, r, a, b, c)`.

A protocol that runs another states its read-back theorem through the callee's, as the paper
does: Spartan's first-stage verifier accepts exactly when the Sum-check rounds accept on the claim
`0` for `eq(τ, ·)·(Ãz·B̃z − C̃z)` and `e = eq(τ, r)·(a·b − c)`. A long protocol such as FRI states
its read-back theorem as a conjunction of named steps, each one formula of the paper.

The read-back theorems rest on generic lemmas proved once (*intended, not existing*):

- **Transcript views.** The transcript of `Stages.cons`, `Stages.append`, `Stages.repeatUp` and
  `run` is the tuple or array of its stages' transcripts, in order. These views must be generic: a
  hand-written encoding for one protocol could put a message in the wrong round, and the
  read-back theorem would still look right.
- **Acceptance.** A block accepts exactly when every check of every stage holds, with each
  stage's output passed to the next. For `repeat`, this gives the recurrence of the claims.

Each protocol's read-back proofs should then be short, mostly `simp` with these lemmas and the
lemmas that evaluate one stage. A hard read-back proof is a warning: the block differs from the
paper, or a generic lemma is missing.

**Readers who do not read Lean.** The blueprint states each read-back theorem in LaTeX next to
the protocol's description, linked to the Lean theorem with `\lean{…}`. The Lean statement
mirrors the LaTeX line by line, so that a reviewer who knows the paper compares them once. A
reviewer can also check a block blind: given only the Lean block, write the protocol out in
mathematics, then compare it with the paper.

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
- **Prove each security theorem where its proof is short.** Usually that is the modular view,
  and the theorem transfers to the other views through their connections. A main specification
  may instead be proved directly by rounds, when the lemmas for `repeat` and `run` make that
  proof short. The main Sum-check specification is proved this way, and the relative Sum-check
  has its own proofs. The theorem that connects the two views is still wanted, for what it shows
  about the protocol (*intended, not existing*): at the boundary before round `i`, the state
  `((c, rs), f)` of the main specification corresponds to the state `((c, ()), f(rs, ·))` of the
  relative Sum-check.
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
| Sum-check | `Sumcheck/Relative/` on `main`: the round as a `protocol` block, the chain built with `StageChain.Composed.iterateDownFree`, and its security. Open PRs add summand combinators, the zero-check and the checked final evaluation. A prototype branch writes the protocol of Thaler §4.1 and its rounds alone as `stages` blocks and proves both directly by rounds. | `Sumcheck/Spec.lean` with the `n`-round protocol of Thaler §4.1 as one block, proved directly by rounds, with read-back theorems; the relative Sum-check stays as the compositional view |
| Spartan | Open PRs: the first Sum-check stage with its final evaluation, and the second Sum-check stage. The prototype branch writes the first stage as one `stages` block and proves it. | `Spartan/Spec.lean` with the whole protocol as one block that runs Sum-check on the paper's polynomials, written out, with read-back theorems; the stages not yet built are written in it and marked as such |
| FRI, batched FRI | Open PRs: fold, final-fold and query rounds as `protocol` blocks, completeness and soundness | `Fri/Spec.lean` with the fold schedule as one `repeat` block, with read-back theorems |
| Interaction layer | Definitions, statements and proofs share files | A model of protocol semantics and security notions, the composition theorems as statements, and proofs apart |

The work, in order (*intended, not existing*):

1. Add the `stages` notation with `repeat` and `run`, the lemmas that prove a block's completeness
   and round-by-round soundness from its stages, and the generic lemmas for read-back theorems.
   A FRI fold schedule also needs a `repeat` whose round index is bounded, `i : Fin k`.
2. Write the main Sum-check specification, prove it by rounds, state its read-back theorems, and
   restructure Sum-check into `Spec.lean`, `Statements.lean` and `Proofs/`, with the
   statement-pinning and axiom checks.
3. Restructure Spartan the same way. Its `Spec.lean` describes the whole protocol, and the
   remaining stages are then built against that fixed target.
4. Restructure FRI and batched FRI.
5. Split the interaction layer into its model, its statements and its proofs.
6. Prove the theorem that connects the main and the relative Sum-check.

The interaction-layer Sum-check outside `Sumcheck/Relative/` was removed in
[#1752](https://github.com/Verified-zkEVM/ArkLib/pull/1752). Twelve of its
modules stay with the legacy specification until the legacy Binius, ring-switching and Spartan
developments that use it are ported or retired: `Domain`, `Impl/IndexedProjection`,
`Impl/OracleProver`, `Impl/Projection`, `Impl/Representation`, `Spec/General`,
`Spec/PolynomialInterface`, `Spec/RoundPolynomial`, `Spec/SingleRound`, `Structured`,
`Structured/RoundLemmas` and `Structured/SingleRound`. `Impl/Representation` and
`Impl/IndexedProjection` move under the restructured Sum-check, which uses them.
