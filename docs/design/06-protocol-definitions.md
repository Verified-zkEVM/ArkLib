# Protocol definitions, statements and proofs

**Status:** target design, 2026-12-10. Parts marked *intended, not existing* are not built yet.
The `stages` notation and the declarations around it, such as `Choreo.Stages`,
`Sumcheck.Choreo.sumcheckRounds` and `Spartan.firstStage`, exist only on the prototype branch
`proto/choreo-repeat-run`, which is not yet a pull request. Every other declaration this chapter
cites exists on `main`.

Each protocol in ArkLib has a main specification: a protocol description that reads like the
protocol in a paper. Its security theorems are stated about that description in a short file, and
their proofs live in a separate folder. A reviewer reads the description and the statements, and
nothing else. This chapter applies to every protocol on the interaction layer, including
Sum-check, Spartan, FRI, BaseFold and WHIR, and later to the interaction layer itself.

Specifications and proofs follow different rules. A specification is written for its reader. It
stays as close to the paper as Lean allows, and a reader should have to unfold as few definitions
as possible to understand it, even where a combinator could share a few of its lines with another
protocol. The proofs are modular: building blocks are proved once and composed. Prove a main
specification's security theorems directly by rounds, from one lemma for each round and lemmas
proved once for `repeat` and `run`. Another view of the protocol gets its theorems from its own
proofs, or by transfer from the main specification through a connection theorem, under that
theorem's premises ([Several views of one protocol](#several-views-of-one-protocol)). A
specification also comes with read-back theorems, which state in plain mathematics what
its verifier checks and outputs on a fixed transcript and what its honest prover sends. A reader
who checks them against the paper need not trust the notation for these behaviors. The sampler and
the oracle interfaces are written in the specification itself
([Trusting a specification](#trusting-a-specification)).

Three observations motivate the design. First, proofs have become cheap to produce with agents,
while definitions and theorem statements still need human review. The files a reviewer reads should
therefore contain only definitions and statements, written so that a reviewer can check them against
the paper line by line. Second, a protocol assembled from combinators, such as
`(residualSummand R pp).zeroCheckChain pp.ℓ_m`, hides its messages, challenges and checks from a
reader: reviewing that definition means reviewing the combinators. Third, seeing one protocol from
several viewpoints shows how it works. The implementation repeats one round over a generic summand.
It is a building block for other protocols and a case study in composition. Such views stay next to
the main specification, and theorems connect them to it.

## The review surface

Each protocol has this layout (*intended, not existing*):

| File | Contents | A reviewer reads it |
|---|---|---|
| `Spec.lean` | The main specification: the protocol description, its parameters, and its input and output relations | Yes |
| `Statements.lean` | The read-back theorems ([Trusting a specification](#trusting-a-specification)) and the security theorems: completeness, soundness, round-by-round and knowledge soundness, each with its error written out or named in `Spec.lean` | Yes |
| `Proofs/` | Everything else: building blocks used only in proofs, intermediate lemmas, certificates, the theorems that connect other views to the main specification, and the proofs themselves | No |

Three rules keep the surface small and honest:

- **`Spec.lean` imports no module from `Proofs/`.** A CI check enforces the rule. Every name in
  a statement of `Statements.lean` is defined in `Spec.lean`, in the public model (the
  interaction layer and VCVio's probability and sampler types, such as `ProbComp` and
  `SampleableType`), in Mathlib or in CompPoly.
- **`Statements.lean` contains only theorems and their docstrings.** It holds both the read-back
  theorems and the security theorems, and each proof is one line that applies a theorem from
  `Proofs/`. `Statements.lean` may import `Proofs/`. The few definitions that the read-back
  theorems name, such as the claims of Sum-check, are in `Spec.lean`.
- **Statements are pinned.** A check file prints every theorem of `Statements.lean`, read-back
  and security alike, with `#guard_msgs in #check @name`, and fails to build when the recorded
  printed type of a theorem changes. Printing implicit arguments can show an instance or a
  sampler at an application that the type contains, but not one that a named definition holds in
  its body: a change to the body can leave the printed type the same.
  The expansion tests, the sampling laws and the review of `Spec.lean` cover definition bodies.
  A second check restricts the axioms of every theorem of `Statements.lean` to `propext`,
  `Classical.choice` and `Quot.sound`. Both live in `ArkLibTest`.

The prototype's files do not follow this layout yet. Its Sum-check `Statements.lean` holds
definitions, stage scripts and long proofs, and the proofs about Spartan's first stage are in
`Spartan/FirstStage.lean`, next to the block.

A second view of a protocol that is meant to be read, such as the Sum-check, has the same
layout in its own folder. Its connection to the main specification is a theorem in the main
specification's `Proofs/`.

The layout follows [leanSphincs](https://github.com/ethereum/lean-sphincs) (at `1758c48`). Its
README asks reviewers to read three folders: `Model/` (the security notions, 443 lines), `Scheme/`
(the scheme written as plain algorithms, 481 lines) and `Statements/` (the headline theorems, 161
lines). The proofs take another 115,095 lines. `StatementsCheck.lean` pins every headline
theorem and model definition with `#guard_msgs`, and `AxiomsCheck.lean` restricts their axioms.

The interaction layer plays the role of leanSphincs's `Model/`: the semantics of a protocol
description (`Choreo.eval` and its projections to prover and verifier) and the security notions
(`OracleVerifier.nonAdaptiveSoundness`, `rbrSoundness`, completeness) are what a statement means. The
interaction layer will get the same split into definitions, statements and proofs after the
protocols (*intended, not existing*).

## The specification reads like the paper

A specification is written with the `protocol` notation (`Interactive/Choreo/Notation.lean`).
The notation writes a script one step per line. It is a macro: Lean expands it into a `Choreo`
term, and the notation adds no meaning of its own. A round of the Sum-check on `main`
(`Sumcheck/Round.lean`) reads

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

The main Sum-check specification (the prototype's `Sumcheck.Choreo.sumcheck`) is an
indexed-domain, passive-verifier presentation of the protocol of Thaler §4.1:

```
stages
  input t, oracles f
  repeat i < n from (t, ![]), statement (R × (Fin i → R))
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

Here `D : Fin d → R` lists the points of the domain by index, and its entries may repeat. `f` is
the input oracle, a polynomial in `n` variables with degree at most `deg` in each, whose interface
the named bundle `input R deg n` fixes. `rs` holds the challenges drawn so far, and
`honestMessage D f rs` is the honest round polynomial
`gᵢ(X) = ∑_{y ∈ [d]^{n−i−1}} f(r₀, …, rᵢ₋₁, X, D ∘ y)`, a sum over tuples `y` of indices. The
`repeat` line starts the rounds from the claim `t` with no challenges. On the Boolean domain
`![0, 1]` the honest polynomial is Thaler's, with rounds counted from zero. Thaler sums over a
subset of the field; a family with distinct entries describes such a subset.

The block's execution differs from Thaler's. The verifier takes the claim `t` as input, while
Thaler's prover sends it. The verifier draws and sends the last challenge `rₙ₋₁`, which Thaler's
verifier can keep to itself. The verifier checks the round equations after the interaction, where
Thaler's verifier checks each round when its message arrives. On a transcript whose prefix fails
a check, the block therefore runs the remaining moves before it rejects. Thaler's protocol box
bounds the degree of round `i` by the degree of `f` in variable `i`, and his Remark 4.2 allows an
upper bound instead; the block uses one declared bound `deg` for every round. The two verifiers
reach the same verdict on corresponding completed transcripts when they use the same claim,
messages and challenges (including the last challenge, when Thaler keeps it private) and the same
degree bound in each round, and when `D` lists Thaler's chosen subset once.

Spartan's first stage (the prototype's `Spartan.firstStage`) runs the rounds of Sum-check on its
polynomial, written out as in Setty §5.1:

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

Here `o` holds the matrix tables and the witness table `w`, and the named bundle
`inputOracles R pp` fixes their interface. `Az x o` is the multilinear extension `Ãz` of the
vector `A·z` for `z = (x, w)`, and `eq τ` is the equality polynomial `eq(τ, ·)`.
`sumcheckRounds` is Sum-check without its final query, over `ℓ_m` variables with degree bound
`3` in each variable on the domain `![0, 1]`. It takes the statement `(x, τ)` and the claim `0`,
and returns `((x, τ), e, rs)`: the statement unchanged, the final claim `e = cₘ` computed from its
transcript with `m = ℓ_m`, and the challenges `rs`. Its verifier never reads the polynomial of the
`on` clause; only the honest prover does. The row check compares `e` with
`eq(τ, rs)·(a·b − c)` for the prover's values `a`, `b` and `c`, as the paper does, and the stage
passes the claims `Ãz(rs) = a`, `B̃z(rs) = b` and `C̃z(rs) = c` to the next stage.

The row polynomial, its degree bound and the row check are those of Setty's first Sum-check. The
block differs from Setty §5.1 in its representation and its scheduling. Setty's prover first
commits to the witness, while this block starts with the witness table already present as an
oracle. `R1CS.𝕫` concatenates the Lean statement `x` and the witness `w`, and a caller encodes any
constant coordinate of Setty's assignment in `x`. Setty's verifier samples the challenge vector
of the Sum-check before it runs the Sum-check verifier, while the block draws each challenge in
its round. Setty's prover sends the three claimed evaluations together, while the block sends
`a`, `b` and `c` in three separate moves.

`stages` is a macro. Lean expands a block into a `Choreo.Stages` value built from a few
combinators: `Stages.cons` puts one `Choreo` script in front of a chain of stages,
`Stages.append` joins two chains, and `Stages.repeatUp` repeats a script. The expansion follows
the syntax, but it is not one combinator per line. In the prototype (`Stages/Notation.lean`):

- A stage, the lines from an `input` line to an `output` line, becomes one `protocol` script `s`
  and enters the chain as `Stages.cons d s rest`, where `d` is the stage's sampler.
- `repeat i < n from e` ends the stage above it with `output e`, keeping that stage's oracles and
  private state. Without an `oracles` clause, as in the Sum-check block, the line expands to
  `Stages.repeatUpFrom`. That combinator is by definition the setup stage consed in front of the
  repetition `Stages.repeatUp`. The rest of the block becomes the repetition's tail.
- `run pat ← c on e with claim t` inside a stage ends the stage above it with `output names`,
  where `names` is the tuple of the names that the stage has bound. The macro builds the callee as
  `c (fun names => t) (fun names o => e)` and starts a suffix stage with `input (names, pat)`,
  which binds the callee's result. The lines after the `run` line therefore see the stage's names
  and the result. The callee ends the left part of the join: `Stages.append` joins the stages up
  to the `run` line, followed by the callee, to the stages after it. Spartan's first stage is
  `(cons d₀ challengeStage callee).append (cons d₁ rowCheck nil)` (`Spartan.firstStage_eq`), where
  `challengeStage` draws `τ` and `rowCheck` holds the lines after the `run` line.
- The macro wraps the callee in `Stages.keepStmt`, and by default in `Stages.keepOracles` and
  `Stages.keepWitness`. A clause `, oracles F` on the `run` line leaves out `keepOracles`, and a
  clause `, witness w` leaves out `keepWitness`. These identity functions fix types only: the
  callee's output statement must have the type `S × T` for the type `S` of the tuple, and without
  those clauses its oracle bundle and witness type must equal its input's. They do not make it
  return the same values. A caller that treats the tuple or the oracles as unchanged
  needs a theorem about the callee; the `output` lines of `sumcheckRounds` forward its statement and
  oracles explicitly.

Neither `repeat` nor `run` adds a constructor to `Choreo`, and a called protocol such as
`sumcheckRounds` is an ordinary definition, itself a `stages` block. A block is therefore an
ordinary protocol with the usual semantics, and it is the definition: no separate unrolled
definition exists.

Prove a block's security in `Proofs/` by rounds. Prove completeness and round-by-round soundness of
each stage, and compose them with the lemmas proved once for `cons`, `append` and the repetitions
(in the prototype, `Choreo.Stages.complete_cons`, `Choreo.Stages.complete_repeatUp` and
`Choreo.Stages.RbrStages.repeatUp`). These give completeness and round-by-round soundness of a whole
block with a separate error for each round. The prototype proves completeness, round-by-round
soundness and soundness of both Sum-check blocks and of Spartan's first stage this way, under the
relations and sampling premises that its theorems state. Spartan's first stage is a reduction from
the R1CS relation to evaluation claims; the whole of Spartan needs its own statements.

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
Sum-check that the new Sum-check replaced: every split of a run needs index arithmetic and
transports along equalities such as `count + 1 + start = count + (1 + start)`; a round-by-round
state that refers to the last round limits soundness to suffixes of the run; and a full run, a
partial run and a single round each need their own completeness and soundness statements. With
relative claims, a partial run is an iteration of fewer rounds, and each block's security is
proved once, at the block. A main specification, proved directly by rounds, handles the absolute
bookkeeping once, in the claim at the boundary between two rounds. A theorem that connects it to a
modular view handles that bookkeeping once too.

**Security follows from composition.** Prove completeness and round-by-round soundness for each
building block, and compose them with the chain theorems: `StageChain.Provers.completeness` for
completeness, `StageChain.RbrSoundnessStages.composed` for round-by-round soundness and
`StageChain.RbrKnowledgeStages.composed` for round-by-round knowledge soundness.
`OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing_uniform` turns round-by-round soundness with a
stateless sampler `draw` into soundness with error `k • e` in the experiment with the same `draw`
(`.ofStateless draw`), when every challenge has error at most `e` and every path through the
protocol meets at most `k` challenges. For a `Choreo` block, `Choreo.PerfectlyComplete.bind` and
`.repeatDown`, `Choreo.rbrSoundnessUsing_bind`, `Choreo.rbrSoundness_repeatDown` and their
knowledge versions compose the blocks, and `Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le` sums the errors
along a path. A block that is complete only outside bad events at its challenges states
`Choreo.CompleteOutside`, composes it with `Choreo.CompleteOutside.bind`, and gets its error from
`Choreo.CompleteOutside.completeness`. That theorem needs the bounds of the bad events
(`BadEventTree.Bounded`) under the chosen sampler. A client proves them on every prefix with no
earlier bad event, including prefixes of probability zero. The Sum-check loop (`Sumcheck.Summand.sumcheck_completeness`,
`sumcheck_rbrSoundness`, `sumcheck_nonAdaptiveSoundness`) and its checked and zero-check forms in
`Sumcheck/Checked.lean` are proved this way. Prove a main specification the same way: its stages are the blocks, and the
lemmas for `repeat` and `run` compose them.

## Trusting a specification

The kernel checks every proof against the term that Lean elaborates from a block. A bug in the
notation therefore cannot make a false theorem provable, for any theorem whose `#print axioms`
lists no axioms beyond `propext`, `Classical.choice` and `Quot.sound` (in particular no `sorryAx`
and no `Lean.ofReduceBool`). The bug can make a true theorem be about a different protocol from
the one the block shows. Trusting a specification means trusting that the block means what it
looks like it means, and that the statements say what the paper says.

| Layer | How it is trusted |
|---|---|
| Lean's kernel and the axioms `propext`, `Classical.choice` and `Quot.sound` | Standard; a check restricts the axioms of every theorem of `Statements.lean` (*intended, not existing*) |
| The model: PolyFun's protocol trees, paths and transcripts, VCVio's oracle computations and their probability semantics, and the interaction layer's security notions and execution of reductions | Written once and reviewed against the literature; every protocol depends on them |
| Endpoint projection: a `Choreo` script and its projected prover and verifier | Proved once for every script, on `main` (below) |
| Staged composition: a `Choreo.Stages` value and the verifier and honest prover that the prototype's `Stages.cons`, `Stages.append` and `Stages.reduction` build from its scripts | Defined on the prototype branch over `StageChain.Composed`, whose chain theorems on `main` give completeness and soundness; the read-back theorem for the composed verifier and honest prover is *intended, not existing* |
| Translation: the `protocol` macro (on `main`) and the `stages` macro (prototype) | Macros, not verified; kept thin by the rules below and tested |
| The paper and the statements: whether `Spec.lean` and `Statements.lean` state the paper's protocol and claims, including what each named model and specification definition means | Human review, helped by the read-back theorems |

**Endpoint projection is proved correct.** `Choreo` is a data type of scripts with its own
semantics, `Choreo.jointRun`, which runs a whole script as one program. Endpoint projection, the
standard correctness theorem of choreographic programming, is proved for every script.
`Choreo.oracleReduction_runOutcome_eq_jointRun` says that, for a family of oracle scripts over
base input oracles, the honest run of the projected oracle reduction is the same `OracleComp`
computation as `jointRun`, before the challenge queries are answered.
`Choreo.reduction_runOutcome_eq_jointRun` says the same for plain scripts, after it moves the
joint run's queries into the plain reduction's oracles (`liftPlainSpec`) and reshapes the prover
output and the verdict to those of `Reduction`.
`Choreo.oracleVerifier_verifyWith_eq_some_iff` says that the verifier outputs `out` on a full
transcript exactly when every check of the script's `eval` holds and the output statement of
`eval` is `out`, and `Choreo.oracleVerifier_verifyWith_eq` also gives its output oracle data.
These theorems are about one script. A `stages` block is a chain of scripts, and the theorem that
states the decision of its composed verifier is *intended, not existing*.

**The notation stays thin.** Its rules for the target follow. The prototype meets them except
where a rule says otherwise.

- The notation computes no data of its own. The module documentation of `Stages/Notation.lean`
  lists the expansion of each line form, including the combinators and the identity functions
  that it inserts.
- Every choice of protocol data is written in the block or fixed by a named type: the number of
  rounds, the domain, the degree bound, the sampler of each stage, and the oracle interface of
  each oracle. A stage names its sampler with `verifier sends uniform challenge` or with a line
  `draw d`. A sent oracle names its interface with `using I`, and an input oracle has a named
  bundle that fixes it, such as `input R deg n`. The `protocol` notation on `main` lets an omitted
  `using I` find an `OracleInterface` by instance search. A main specification does not use that
  form, since the interface decides which queries the verifier may make and what they return.
- Writing `uniform` lets Lean infer the sampler of each challenge type by instance search on VCVio's
  `SampleableType`. That class stores a sampling program together with the law that its output is
  uniform (`SampleableType.evalDist_selectElem_eq_uniform`). Two instances can make different
  queries with the same output distribution, and the law, not uniqueness, is what the security
  theorems use. Every other choice that elaboration makes is a proof or an instance of a class with
  at most one instance up to equality, such as `Decidable` and `Fintype`. An earlier version of the
  prototype found a whole sampler by instance search on the protocol spec, with no law, and
  a constant sampler let a false Sum-check claim pass.
- The public security guarantee names its experiment. Its statement uses the specification's own
  draw, as the prototype's soundness theorems do with `(sumcheckRounds …).composed.chain.draw`, or
  cites a proved theorem that links its challenge oracle to that draw. A theorem proved for every
  stateless draw is allowed when it specializes to the stored draw, as the prototype's perfect
  completeness of Sum-check does. The statement also proves or cites the law that its experiment
  needs: the law of each draw, and the joint or conditional law of several draws where the result
  needs it. The rule applies to `uniform` and to an explicit `draw d` alike. The type
  `Choreo.Draw p` of `d` is a function that returns a `ProbComp` at each challenge node and carries
  no law, and a theorem can quantify over a challenge oracle apart from the stored sampler.
- A check that the notation adds only rejects a block. It never elaborates a term a second time
  or rewrites it. The prototype meets this rule since commit `541e93cee9`, which replaced a scope
  check that elaborated a term a second time by a syntactic one.
- Each term sees a fixed set of the names that the block binds. The lines of a stage see the names
  bound above them in that stage, and the lines after a `run` line inside a stage also see the
  callee's result. The other terms become arguments of combinators and see less. The callee `c` of a
  `run` line and the sampler `d` of a `draw` line see no name of the stage. The claim `t` of
  `with claim t` sees the public names, but not the oracles or the witness. The object `e` of `on e`
  sees the public names and the input oracles, but not the witness. The term `e` of `from e` has the
  scope of the line `output e` that the macro generates: it sees the names of the stage above but
  not its witness. The index of the `repeat` line is not bound there, and a stage name `i` in
  `from e` stays the stage's `i` even when the line reuses `i` as its index. The count `n` of
  `repeat i < n` sees no name of the stage and has no index binder, and the other terms of the
  `repeat` line see the index `i` only. The macro reports an error when such a term, without
  parentheses, is a stage or index name that the term may not use, or an application whose function
  or one of whose arguments is such a name. It looks no deeper into the term. This shallow check can
  reject an outer top-level name that shares a forbidden stage or index name, even though Lean could
  resolve it. Lean then elaborates the generated term normally: the macro's binders and the term's
  own binders resolve their names, and Lean looks outside the block only for the names that remain
  free, finding a variable or constant of that name or reporting an unknown identifier. To use an
  outer variable with the name of a stage variable on purpose, rename it before the block
  (`let x₀ := x`). The module documentation of `Stages/Notation.lean` has a table of the scopes.
- A test states, by `rfl`, that each protocol block is definitionally equal to its scripts
  composed by the combinators, with the right-hand side written without the `stages` notation.
  The prototype has such tests for both Sum-check blocks and for Spartan's first stage. They write
  the individual scripts with `protocol`, whose own tests compare the `eval` of its scripts with
  that of hand-written scripts
  ([D15, section 6](interaction-rebuild/D15-protocol-notation.md#6-what-lean-checks-and-what-a-reader-trusts)).

**Read-back theorems.** For each protocol, `Statements.lean` states in plain mathematics what the
verifier checks and outputs on each fixed transcript, and what each message of the honest prover
is (*intended, not existing*). The block shows who sends what and in which order. The read-back
theorems show what the block leaves to definitions, and the security theorems show what the
protocol guarantees. A read-back theorem fixes the challenges and says nothing about how they are
drawn. The security theorems cover that, with the specification's draw and the law that each
experiment needs (see the sampling rule above).

For Sum-check, let `D : Fin d → R` be the domain. The verifier starts from the claim `c₀ = t`
that it receives as input and computes each next claim as `cᵢ₊₁ = gᵢ(rᵢ)` from the prover's
message and the challenge. A dishonest message can make that claim false about `f`.

> **Decision.** The verifier accepts the transcript `(g₀, r₀, …, gₙ₋₁, rₙ₋₁)` on the claim `t`
> about `f` if and only if `∑_{j ∈ [d]} gᵢ(D(j)) = cᵢ` for every `i < n` and
> `f(r₀, …, rₙ₋₁) = cₙ`, and it then outputs `()` with no oracles. Each `gᵢ` has degree at most
> `deg`, which its type `Message R deg` enforces.
>
> **Honest messages** (a separate theorem). On every prefix `(g₀, r₀, …, gᵢ₋₁, rᵢ₋₁)`, the honest
> prover sends `gᵢ(X) = ∑_{y ∈ [d]^{n−i−1}} f(r₀, …, rᵢ₋₁, X, D ∘ y)`.

Since the sums run over indices, a point that appears twice in `D` counts twice. Over `ZMod 17`
with `D = ![0, 0]`, `n = 1`, `f = g₀ = 1` and `t = 2`, the verifier accepts for every challenge,
while the sum of `f` over the set `{0}` is `1`. With `n = 0`, the theorem says that the verifier
accepts exactly when `f() = t`.

A read-back theorem follows six rules:

1. **The transcript view keeps every move.** The theorem quantifies over a view of the
   transcript that keeps each move's position and role and covers every legal transcript. A
   bijection on transcripts is not enough, since it can swap two field elements of the same type.
   Arrays indexed by round, such as `g : Fin n → Message R deg` and `r : Fin n → R`, fit
   Sum-check. Where the paper uses dependent families or a separate transcript for each phase, the
   theorem may use them in place of a uniform array.
2. **The decision is an equivalence** that states when the verifier accepts, and on acceptance
   its output statement and its output oracle data, as equations. A change in the accepted
   input–output relation breaks it. A duplicated, reordered or deleted redundant check may leave
   that relation unchanged, and then the equivalence still holds. Where early rejection or the
   query trace matters, a further theorem states the executed checks or the trace of queries.
3. **One conjunct per check of the paper**, in the paper's order and with the paper's letters.
   A guarantee that a message type enforces is said in the docstring and not repeated as a
   conjunct. Thaler's verifier checks the degree of each `gᵢ`; here the type `Message R deg`
   enforces it.
4. **Only the paper's names.** The theorem names only what the paper names, such as the claims
   `cᵢ`, each defined in `Spec.lean` with the paper's formula as its docstring.
5. **No Lean encoding**: no `Fin.snoc`, `decide`, check lists, projections such as `.1.2`, or
   casts.
6. **The honest messages in a separate theorem.** A separate theorem states the honest prover's
   message on every legal prefix, including the data of each oracle that it sends, and the
   distribution of each message that it randomizes. For Sum-check, the theorem states the honest
   polynomial `gᵢ` itself, through its interpretation as a Mathlib polynomial, not only its
   values. Over a finite field, the values at every point determine a polynomial only under a
   degree bound.

An acceptance equivalence detects a change in which inputs and transcripts the verifier accepts
and what it outputs on them. It gives the same verdict after a check is duplicated, two
independent checks are swapped, or a check that others imply is deleted. Where the order, the
number or early rejection matters, as in a query phase, a further theorem states the ordered list
of executed checks or the trace of queries, whichever the paper specifies.
[D15, section 6](interaction-rebuild/D15-protocol-notation.md#6-what-lean-checks-and-what-a-reader-trusts)
distinguishes the ordered list of checks that `Choreo.eval` returns from the actual trace of
queries, which `eval` does not see.

A protocol that runs another states its read-back theorem through the callee's, as the paper
does. The read-back theorem of `sumcheckRounds` states that its verifier accepts on the
statement `(x, τ)` exactly when `∑_{j ∈ [d]} gᵢ(D(j)) = cᵢ` for every `i < m`, where `c₀` is the
claim of the `with claim` clause. It also states that the rounds then return `((x, τ), e, rs)`
with `e = cₘ` and the oracle data unchanged. Spartan's first-stage read-back theorem states that
its verifier accepts exactly when the rounds accept on the claim `0` and return
`((x, τ), e, rs)`, and `e = eq(τ, rs)·(a·b − c)`. The verifier then outputs `(x, rs, a, b, c)`
with the oracles `o` unchanged. A separate theorem about the honest prover states
`a = Ãz(rs)`, `b = B̃z(rs)` and `c = C̃z(rs)`, and that the honest prover of the rounds uses the
polynomial `eq(τ, ·)·(Ãz·B̃z − C̃z)` of the `on` clause. No theorem about the verifier can state
this, since only the honest prover reads that polynomial.

A long protocol such as FRI states its decision as a conjunction of named steps, each one formula
of the paper, once its query schedule is fixed. The conjunction does not identify the schedule.
Separate theorems state the sampled query paths, the folding checks at each path, the final
degree or membership check of the chosen variant, and the honest folded oracle of each round.

The read-back theorems rest on generic lemmas proved once (*intended, not existing*):

- **Transcript views.** The transcript of `Stages.cons`, `Stages.append`, `Stages.repeatUp` and
  `run` splits into its stages' transcripts, in order, and each move keeps its position and role.
  These views must be generic: a hand-written encoding for one protocol could put a message in
  the wrong round, and the read-back theorem would still look right.
- **Acceptance.** A block accepts exactly when every check of every stage holds, with each
  stage's output passed to the next, and its output statement and oracle data are those of its
  last stage. For `repeat`, this gives the recurrence of the claims.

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
Sum-check; an efficient implementation (previous section); or a verifier that matches a
specification document line by line. These views are welcome, since each one shows something
about the protocol that the others hide.

**Agreement transfers security.** `Interactive.OracleVerifier.Agrees V V'`
(`Security/Agreement.lean`) says that two oracle verifiers on the same protocol tree decide the
same way on every input statement, input oracle data and full transcript. Both reject or both
accept with the same output statement and the same output oracle data. Each agreement theorem
fixes the languages or relations, challenge source and error on both sides.

- `Agrees.oracleVerifier_nonAdaptiveSoundness_iff` compares
  `OracleVerifier.nonAdaptiveSoundnessWithOracle` for each stateful oracle.
  `OracleVerifier.nonAdaptiveSoundness` is its uniform instance. `Agrees.nonAdaptiveSoundness_iff`
  compares the non-adaptive models for a fixed verdict function.
- `Agrees.nonAdaptiveKnowledgeSoundness_iff` compares `nonAdaptiveKnowledgeSoundnessWithOracle`
  for the same output decoder.
- `Agrees.completeness_iff` fixes the honest prover family.
  `Agrees.oracleReduction_completeness_iff` compares `OracleReduction.completenessWithOracle`
  for the same honest prover.
- `Agrees.rbrSoundnessUsing_iff` and `Agrees.rbrKnowledgeSoundnessUsing_iff` transfer the
  round-by-round notions for a given draw.

`OracleVerifier.cast` transports a verifier along an equality of protocol trees and preserves
its security
(`nonAdaptiveSoundness_cast`, `rbrSoundnessUsing_cast`, `rbrKnowledgeSoundnessUsing_cast`).
`nonAdaptiveSoundness_cast` uses the verifier's own verdict in the non-adaptive model.
These theorems transport the challenge
oracle or sampler along the tree equality too, and the round-by-round forms also transport the
errors.

The rules:

- **Connect every view to the main specification**, by an agreement theorem or a data
  refinement. A view without a connection theorem is a separate protocol.
- **Prove the main specification directly by rounds.** Its security theorems come from one
  lemma for each round and the lemmas proved once for `repeat` and `run`, not by transfer from a
  modular view. Another view gets its theorems from its own proofs, or by transfer from the main
  specification through a connection theorem, under that theorem's premises: an agreement
  theorem transfers completeness, soundness, knowledge soundness and their round-by-round forms
  between verifiers on the same protocol tree in the same experiment, and a data refinement
  transfers them as the previous section describes. The prototype proves the completeness,
  round-by-round soundness and soundness of the main Sum-check specification by rounds. Its
  knowledge soundness is a planned corollary for the relation with witness `Unit`, by the existing
  lemma `OracleVerifier.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`
  ([D14, section 5](interaction-rebuild/D14-sumcheck-summands.md#5-knowledge-soundness-follows-from-soundness-for-these-relations)).
  The Sum-check already uses that lemma.
  The Sum-check has its own proofs. The theorem that connects the two views is still
  wanted, for what it shows about the protocol (*intended, not existing*): at the boundary before
  round `i`, the state `((c, rs), f)` of the main specification corresponds to the state
  `((c, ()), f(rs, ·))` of the Sum-check. Since the two views index their boundaries
  differently, the connection is not an agreement theorem.
- **State each view's purpose** in its module docstring. Two views with the same viewpoint are
  duplicates; keep one.
- **Read a hard connection proof as a warning.** If two views are costly to connect, they model
  different things, or one of them has the wrong abstraction.
- **Budget for maintenance.** Each view must be updated when the interaction layer changes. Each
  view and its connection proof should therefore stay small.

The interaction-layer Sum-check showed the cost of ignoring these rules. At `b03032ef92`,
`ArkLib/ProofSystem/Sumcheck` held seven versions of Sum-check in 11,782 lines, most of them from
the same viewpoint. Two of its verifiers, `indexedVerifier` and `intervalVerifier` on the interval
that starts at round `0` and has `n` rounds, were equal by unfolding, yet each had its own
round-by-round soundness proof. The general `intervalVerifier` takes any start and count. The
Sum-check replaces all of them.

## Status and plan

| Protocol | Today | Target |
|---|---|---|
| Sum-check | `Sumcheck/`: the round as a `protocol` block; the loop `Summand.sumcheck`, a `protocol` block with one `repeat downward` line (`Loop.lean`); the summand combinators `Summand.mul` and `Summand.eqWeighted`; the final check `FinalEval.finalCheck`; and checked Sum-check and the zero-check as protocol blocks (`Checked.lean`). The round and the final check are complete, round-by-round sound and sound. The loop, checked Sum-check and the zero-check are also round-by-round knowledge sound, by `KnowledgeOfSoundness.lean` and `Choreo/Knowledge.lean`. A prototype branch writes the protocol of Thaler §4.1 and its rounds alone as `stages` blocks and proves completeness, round-by-round soundness and soundness of both directly by rounds. | `Sumcheck/Spec.lean` with the `n`-round protocol of Thaler §4.1 as one block, proved directly by rounds, with read-back theorems and knowledge soundness as a corollary; the Sum-check stays as the compositional view |
| Spartan | `Spartan/`: the whole protocol as one `protocol` block, `Spartan.spartan`, whose seven lines run the witness step, the zero-check round, the first Sum-check, the row values, the batching challenge, the second Sum-check and the final check (`Protocol.lean`); `eval_spartan` reads back the verifier's checks in the paper's order; perfect completeness, round-by-round soundness, soundness, round-by-round knowledge soundness and knowledge soundness, composed from the stages (`Security.lean`, [D19](interaction-rebuild/D19-spartan.md)). | `Spartan/Spec.lean` with the whole protocol as one block that runs Sum-check on the paper's polynomials, written out, with read-back theorems and statements for the whole protocol; the stages not yet built are written in it and marked as such |
| FRI, batched FRI | Open PRs: fold, final-fold and query rounds as `protocol` blocks, completeness and soundness | `Fri/Spec.lean` with the fold schedule as one `repeat` block, with read-back theorems and a theorem that states the query schedule |
| Interaction layer | Definitions, statements and proofs share files | A model of protocol semantics and security notions, the composition theorems as statements, and proofs apart |

The work, in order (*intended, not existing*). This order covers how protocols are written,
stated and proved. The order in which protocols move off the legacy layer is separate, in the
[roadmap](05-roadmap.md#interaction-layer-protocol-clients).

1. Add the `stages` notation with `repeat` and `run`, the lemmas that prove a block's completeness
   and round-by-round soundness from its stages, and the generic lemmas for read-back theorems.
   The FRI fold schedule also needs a `repeat` whose round index is bounded, since the fold
   round `foldRound` of [#1737](https://github.com/Verified-zkEVM/ArkLib/pull/1737) takes
   `i : Fin k`.
2. Write the main Sum-check specification, prove it by rounds, state its read-back theorems, and
   restructure Sum-check into `Spec.lean`, `Statements.lean` and `Proofs/`, with the
   statement-pinning and axiom checks.
3. Restructure Spartan the same way. Its `Spec.lean` describes the whole protocol, and the
   remaining stages are then built against that fixed target.
4. Restructure FRI and batched FRI. The fold schedule needs the bounded `repeat` of step 1. The
   query phase needs the `verifier runs` line that
   [#1737](https://github.com/Verified-zkEVM/ArkLib/pull/1737) adds to the `protocol` notation,
   with which its `queryRound` runs the query checks as a verifier program.
5. Split the interaction layer into its model, its statements and its proofs.
6. Prove the theorem that connects the main and the Sum-check.

The interaction-layer Sum-check outside `Sumcheck/` was removed in
[#1752](https://github.com/Verified-zkEVM/ArkLib/pull/1752). Twelve of its
modules stayed with the legacy specification. The deletion of the legacy Spartan removed three of
them, `Impl/OracleProver`, `Impl/Projection` and `Spec/PolynomialInterface`, which only the legacy
Spartan used. The other nine stay for different reasons:

- The blueprint's Sum-check chapter cites `Spec/General` and `Spec/SingleRound`. No module
  imports `Spec/General` except the generated umbrella `ArkLib.lean`. `Spec/SingleRound` is also
  imported by `Spec/General`, `Spec/RoundPolynomial` and two tests.
- The Sum-check uses `Impl/IndexedProjection`, which imports `Impl/Representation`. Both
  move under the restructured Sum-check.
- The legacy Binary Basefold and ring-switching developments use `Structured`,
  `Structured/RoundLemmas` and `Structured/SingleRound`. `Structured` imports `Domain`. These four
  stay until those developments are ported or retired.
- `Spec/RoundPolynomial` proves round-polynomial lemmas about the legacy specification. Apart
  from the generated umbrella `ArkLib.lean`, only its test imports it.
