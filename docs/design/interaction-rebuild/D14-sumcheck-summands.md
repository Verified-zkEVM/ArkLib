# D14. Summands of relative Sum-check, and the boundary with commitments

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** #1731 (`Sumcheck.Relative.Summand`, the round and the
chain over a summand, and their security theorems). The prover state and the frame of section 2
(`Summand.relation`, `Summand.frame`) are on the branch `feat/summand-frame`, which builds on the
chain append of #1736. The `eq`-weighted and product summands of section 6, items 1 and 5
(`Summand.eqWeighted`, `Summand.mul`), are on the branch `feat/summand-combinators` (#1742), which
builds on `feat/summand-frame` (#1738). The zero-check reduction of section 6, item 1
(`Summand.zeroCheckChain`), is on the branch `feat/zero-check` (#1743), which builds on
`feat/summand-combinators`. Spartan's first Sum-check of section 6, item 2
(`Spartan.residualSummand`, `Spartan.firstSumcheck`), is on the branch
`feat/spartan-first-sumcheck`, which builds on `feat/zero-check`.
**Scope:** Replaces `ArkLib/ProofSystem/Sumcheck/Relative.lean` (#1719, [D13](D13-choreo.md)
section 6) with the folder `ArkLib/ProofSystem/Sumcheck/Relative/`:

- `Basic.lean`: claims, input oracles, the round protocol and the honest round message, which do
  not depend on the summand (the contents of #1719 before its round, without its round check);
- `Summand.lean`: the structure `Summand`, its language, `oracleSummand`, `recordChallenges`,
  `frame`, the completeness relations with a prover state, the product `mul` and the
  `eq`-weighted summand `eqWeighted`;
- `Round.lean`: `Summand.round` and its completeness and round-by-round soundness;
- `Chain.lean`: `Summand.chain` and its completeness, round-by-round soundness and soundness;
- `ZeroCheck.lean`: the zero-check reduction `Summand.zeroCheckChain`, a challenge round in front
  of Sum-check over `eqWeighted`, and its completeness, round-by-round soundness and soundness;
- `FinalEval.lean`: the program `Summand.FinalEval` that computes the final claim's value by
  queries, its instances, the final-check stage and the checked chains `FinalEval.checkedChain`
  and `FinalEval.checkedZeroCheckChain`, with their completeness and soundness (section 6,
  item 3).

Spartan's first Sum-check of section 6, items 2 and 3, lives in `ArkLib/ProofSystem/Spartan/Choreo/`:

- `FirstSumcheck.lean`: the residual summand `Spartan.residualSummand` and the zero-check over it,
  `Spartan.firstSumcheck`;
- `ResidualEval.lean`: the program `Spartan.residualFinalEval` of the residual and the first stage
  with the final check, `Spartan.checkedFirstSumcheck`.

The record also fixes what Sum-check leaves to functional commitments and to the compiler, and
how code-presented summands (BaseFold, FRI-Binius, WHIR, Blaze) and knowledge soundness extend
the design. Sections 1 and 2 document existing code and quote it. Sections 3 to 6 describe
intended work: their Lean blocks are intended, not existing. The exceptions are items 1, 2, 3 and 5
of section 6, which document the existing `eq`-weighted and product summands, the zero-check
reduction, Spartan's first Sum-check and the check of the final claim. Section 6 of D13 described the layout of #1719; this
record supersedes that section and leaves the rest of D13 unchanged.

## Context

Sum-check proves a claim `∑_{y ∈ D^k} F(y) = t` about a polynomial `F` in `k` variables with
degree at most `deg` in each variable. In plain Sum-check the verifier has oracle access to `F`.
In the protocols that use Sum-check, `F` is built from other data:

| Protocol | Summand `F(y)` | Public data | Oracles |
|---|---|---|---|
| Plain Sum-check | `f(y)` | none | `f` |
| Zero-check, Spartan's first Sum-check | `eq(τ, y) · G(y)`, with `G = Az · Bz − Cz` in Spartan | `τ`, and Spartan's public input | the oracles of `G`: in Spartan, the matrix tables and the witness table |
| GKR layer, HyperPlonk gate check | products of `eq`, wiring and layer polynomials | points from earlier layers | layer polynomials |
| BaseFold, FRI-Binius, WHIR, Blaze | `eq(z, y) · f(y)` | evaluation point `z` | a word close to an encoding of `f` |

Legacy ArkLib handles the second row by lifting plain Sum-check into the larger statement with
`liftContext` (`Spartan.FirstSumcheck.oracleVerifier_eq_liftContext`), and Binius keeps a separate
witness-mode Sum-check (`ArkLib/ProofSystem/Sumcheck/Structured.lean`) for the fourth row. Each
variant has its own definitions and proofs. This record gives Sum-check one presentation of the
summand, which covers the first three rows with one round, one chain and one set of security
theorems. The code instantiates the first row, and it builds the `eq`-weighted and product
summands of section 6 from CompPoly's lemmas for products. For the second row it also builds the
zero-check reduction, which draws `τ` before Sum-check starts (section 6, item 1), and Spartan's
first Sum-check over it (section 6, item 2). The third row still needs its concrete summands.
The record also names the extension that the fourth row needs (section 4).

## Decision

### 1. A summand is a polynomial computed from public data and oracle data

`ArkLib/ProofSystem/Sumcheck/Relative/Summand.lean` defines:

```lean
structure Summand (R : Type) [CommSemiring R] [DecidableEq R] (deg : ℕ) : Type 1 where
  Stmt : ℕ → Type
  Oracle : ℕ → OracleBundle
  poly {k : ℕ} : Stmt k → (Oracle k).Data → Input R deg k
  fixStmt {k : ℕ} : R → Stmt (k + 1) → Stmt k
  fixOracle {k : ℕ} : R → OracleMap (Oracle (k + 1)) (Oracle k)
  poly_fix {k : ℕ} (r : R) (x : Stmt (k + 1)) (o : (Oracle (k + 1)).Data) :
    (poly (fixStmt r x) ((fixOracle r).f o)).val = CMvPolynomial.partialEvalFirst r (poly x o).val
```

For each number `k` of variables left:

- `Stmt k` is the public statement besides the target, which the verifier reads in the clear. For
  `eq(τ, ·) · G` it holds the statement of `G`, the remaining coordinates of `τ` and a scalar
  factor.
- `Oracle k` is the oracle bundle that the verifier only queries.
- `poly x o` is the summand, a CompPoly polynomial with degree at most `deg` in each variable
  (`Input R deg k`). The verifier never computes it. The honest prover and the security statements
  use it.
- `fixStmt r` and `fixOracle r` describe the claim after the first variable is fixed to the
  challenge `r`. `fixOracle r` is an `OracleMap`, a virtual oracle that answers each query by
  queries to the oracles before the fix. It does not read the statement.
- `poly_fix` states that the summand after the fix is `F(r, ·)`, where `F` is the summand before.
  The security proofs use no other property of the summand.

A claim with `k` variables left is a target `t`, a statement `x` and oracle data `o`. It holds when
`∑_{y} (poly x o)(D ∘ y) = t` (`Summand.language`). The claims form a language, with no witness:
every claim is true or false regardless of the prover.

The module defines two summands. `oracleSummand R deg` is plain Sum-check: the oracle holds the
summand, the statement is `Unit`, and `fixOracle r` is `fixFirstVar r`, whose data is
`partialEvalFirst r f` and which answers a query `x` with the one query `Fin.cons r x`.
`S.recordChallenges` adds the list of challenges drawn so far to the statement of `S`. Starting
from the empty list, the final claim names the point `(r₁, …, r_k)`. A later stage can read the
point from the statement, for example to evaluate a public polynomial such as `eq(τ, ·)` there. A
query to the final oracles of `oracleSummand` already goes to that point through `fixOracle`,
without the list.

### 2. One round, one chain and one set of security theorems for every summand

`Summand.round` (`Round.lean`) is a `Choreo` script on the claim `(t, x)` with `k + 1` variables
left, written in the `protocol` notation of [D15](D15-protocol-notation.md):

```lean
def round (k : ℕ) (W : Type := Unit) :
    Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
      (roundProtocol R deg) W W :=
  protocol
    input (t, x), oracles o
    prover sends g : Message R deg := roundMessage deg D (S.poly x o)
    verifier checks "sum" : ∑ i, evaluate R deg g (D i) = t
    verifier sends challenge r : R
    output (evaluate R deg g r, S.fixStmt r x), oracles (S.fixOracle r).comp o
```

With `F = S.poly x o`, the prover sends the polynomial `g(X) = ∑_{y} F(X, D ∘ y)` in the clear.
The verifier draws `r`, accepts when `∑ i, g(D i) = t`, and outputs the claim
`(g(r), S.fixStmt r x)` about the oracles `S.fixOracle r` over the input oracles. It evaluates `g`
itself and queries no oracle. `eval_round` states the checks and the output of the script on each
transcript and holds by `rfl`. The prover's private state has type `W`, which defaults to `Unit`,
and the script has no `witness` clause: the prover hands the state on unchanged. The verifier does
not read it, and `oracleVerifier_round` states `Choreo.oracleVerifier (S.round D k W) =
Choreo.oracleVerifier (S.round D k)` by `rfl`. The chain stores the verifier of `S.round D k`, the
script with `W := Unit`, and its soundness theorems do not mention `W`.

**When the check runs.** The script places the check before the challenge line. This placement
means that the check reads only data fixed before `r` is drawn: the claim and `g`. It does not
mean that the verifier stops before the challenge. The projected verifier
`Choreo.oracleVerifier (S.round D k)` runs the whole interaction, including the draw of `r`, and
then evaluates its checks on the completed transcript (`OracleVerifier.run_eq`). The honest joint
run `Choreo.jointRun` also continues after a failed check and only records the failure in its
verdict. In a chain, a prover whose first check fails therefore still receives every later
challenge and can send every later message. The verifier rejects the run. Soundness uses only
that `g` is fixed before `r` is drawn: the bound `deg / |R|` is over the uniform `r` for a fixed,
degree-bounded `g`. A protocol that must withhold the challenge after a failed check needs a
different runner and its own security transfer.

The output oracle map depends only on the challenge: it reads neither the claim nor `g`
(`outputMap_round`). The output oracle data `(S.fixOracle r).f o` also depends on the input oracle
data `o`. The explicit map `roundOutputMap` sends the view `⟨g, r, ⟨⟩⟩` to
`(S.fixOracle r).comp (OracleMap.fst _ _)`, an oracle map from the path bundle
`(S.Oracle (k + 1)).sum OracleBundle.empty`: a public message adds no oracles to the path.

**Round messages in the clear.** The round sends `g` as a public message and not as an oracle
message, for four reasons:

- Deployed systems send the coefficients of the round polynomial.
- The soundness argument uses only evaluations of `g`: the sum over `D` in the check and the value
  `g(r)` in the next claim. The argument is the same whether the verifier reads `g` or queries it.
- The message type `Message R deg` (`Sumcheck.Impl.Representation.Message`) is a subtype that
  carries the degree bound, and a prover therefore cannot send a polynomial of higher degree. A
  protocol that serializes the message must have its decoder enforce the bound: the decoder
  rejects every encoding of a polynomial of degree above `deg`. For a list of coefficients, one
  way is to check that the list has at most `deg + 1` entries, after the decoder has removed
  trailing zero coefficients if the encoding allows them. That check belongs to the
  serialization, not to this round.
- A compiler that replaces oracles by commitments has no round-message oracles to commit to
  (section 3).

`Summand.chain` (`Chain.lean`) iterates the round with `StageChain.Composed.iterateDownFree`, one
`consFree` segment per round (`roundSegment`), from `k` variables left down to `0`.
`S.chain D (k + 1)` is `S.round D k` in front of `S.chain D k` by definition. Since the rounds send
their polynomials in the clear, the chain has no round-message oracles. A query to the oracles of
the final claim runs as queries of `S.fixOracle r₁`, …, `S.fixOracle r_k` to the input oracles.
The chain does not check its final claim (see section 6, item 3).

The theorems hold for every summand `S`, with no hypothesis on it:

| Theorem | Statement |
|---|---|
| `round_completeness` | perfect completeness of the reduction of `S.round D k W` from `S.relation D inv (k + 1)` to `S.relation D inv k` for every challenge oracle, stateful or stateless, every type `W` of prover state and every invariant `inv` with `S.IsFixInvariant inv` |
| `provers_complete` | the honest chain provers `S.provers D inv k` are complete with error `0` when `S.IsFixInvariant inv`; this is the completeness certificate that `StageChain.Provers.complete_append` takes for a chain appended with `StageChain.Provers.append` |
| `chain_completeness` | perfect completeness from `S.relation D inv k` to `S.relation D inv 0` for every stateless challenge implementation, when `S.IsFixInvariant inv` |
| `round_rbrSoundness` | round-by-round soundness with error `deg / \|R\|` |
| `chain_rbrSoundness`, `rbrStages_error_le` | round-by-round soundness with error at most `deg / \|R\|` at every challenge |
| `chain_soundness` | soundness with error `k * deg / \|R\|` |

The soundness theorems assume that `R` is a finite integral domain (`IsDomain R`, `Fintype R`)
and that the chain draws its challenges uniformly (`draw`, through `SampleableType R`). The proofs
are those of #1719 with one rewrite by `poly_fix`.

#### The prover's private state

A protocol that runs Sum-check after other stages has a prover that holds a witness through the
rounds, for example the witness it committed to before the rounds and opens after them. The
completeness relations therefore carry a prover state:

```lean
def relation {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) (k : ℕ) :
    Set (((R × S.Stmt k) × (S.Oracle k).Data) × W) :=
  {q | q.1 ∈ S.language D k ∧ inv k q.1.1.2 q.1.2 q.2}

def IsFixInvariant {W : Type} (inv : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → W → Prop) :
    Prop :=
  ∀ {k : ℕ} (r : R) (x : S.Stmt (k + 1)) (o : (S.Oracle (k + 1)).Data) (w : W),
    inv (k + 1) x o w → inv k (S.fixStmt r x) ((S.fixOracle r).f o) w
```

`S.relation D inv k` holds for a true claim with a prover state `w` that satisfies `inv`.
`IsFixInvariant inv` states that fixing a variable keeps `inv`. The round `S.round D k W` takes
the type `W` of the prover state, with default `Unit`. The provers `S.provers D inv k` take the
invariant, whose last argument has type `W`. The provers themselves do not depend on `inv`. The three completeness theorems take the invariant and a proof of `IsFixInvariant inv`. A
caller with no prover state passes `W := Unit` and the invariant `⊤`, which holds everywhere.
`IsFixInvariant.top` proves that fixing a variable keeps it, and `S.relation D ⊤ k` holds exactly
for the true claims.

These relations are completeness relations. They describe the honest prover and carry its state.
The language `S.language D k` of section 1 has no witness, and the soundness theorems use it.

**Decision.** `round` takes the type of the prover state, with default `Unit`. `provers` takes the
invariant, and `round_completeness`, `provers_complete` and `chain_completeness` take the invariant
and `IsFixInvariant`. No copies specialized to `Unit` remain, and no alias names the old forms.
Callers with no prover state share the invariant `⊤` and the lemma `IsFixInvariant.top`.
Soundness is unchanged.

**Reason.** The stage after the rounds needs a fact that links the prover's witness to the data
that the rounds carry, for example that a carried oracle is the witness. A generic transfer that
adds a constant witness to every stage of a chain cannot state such a fact, because the fact also
mentions the oracle data. An invariant on the statement, the oracle data and the prover state can,
and `IsFixInvariant` is the one condition the rounds need. The verifier is the same for every `W`
(`oracleVerifier_round`). The change therefore leaves the chain, its stages and its soundness
alone.

#### Sum-check inside a larger protocol

A protocol often runs Sum-check over part of its data and needs the rest after the rounds.
Spartan draws `τ` before its first Sum-check and has the witness committed before that. The stage
after the rounds reads `τ` and queries the committed witness. `S.frame P B` is `S` with public
data of type `P` and oracles `B` that the rounds carry unchanged:

```lean
def frame (P : Type) (B : OracleBundle) : Summand R deg where
  Stmt k := S.Stmt k × P
  Oracle k := (S.Oracle k).sum B
  poly x o := S.poly x.1 o.1
  fixStmt r x := (S.fixStmt r x.1, x.2)
  fixOracle r := (S.fixOracle r).par (OracleMap.id B)
  poly_fix r x o := S.poly_fix r x.1 o.1
```

The summand reads only the parts about `S`, and `poly_fix` is that of `S`. The round, the chain
and all their theorems apply to `S.frame P B` with no new proof. The module states:

| Lemma | Statement |
|---|---|
| `mem_frame_language` | `((t, (x, p)), (o, b)) ∈ (S.frame P B).language D k ↔ ((t, x), o) ∈ S.language D k`, by `Iff.rfl` |
| `frame_fixStmt`, `frame_fixOracle_f` | fixing a variable fixes it in the parts about `S` and keeps `p` and `b`, by `rfl` |
| `frame_fixOracle_impl_inr` | after a round, a query `q` to `B` runs as the same query `q` to `B` before the round |
| `frame_fixOracle_impl_inl` | after a round, a query to the oracles of `S` runs as the queries of `S.fixOracle r`, with no query to `B` |
| `IsFixInvariant.frame` | if `S.IsFixInvariant inv`, then fixing a variable keeps `inv` on the parts about `S` together with any condition `φ p b w` |

The carried oracles therefore stay virtual through the chain: a query to `B` about the final
claim runs as the same query to `B` about the first claim.

**Soundness through the frame.** The language of `S.frame P B` is that of `S`
(`mem_frame_language`): it does not read the extra data `p` or the extra oracle data `b`. Three
rules follow for a protocol that runs a framed chain.

- **Inputs that `poly` reads belong in `S`.** The frame carries only data that the summand
  ignores. A field that the summand needs but the frame carries would not enter the language, and
  the soundness of the chain would say nothing about it.
- **A check after the rounds adds soundness only when it is linked to the summand claim.** The
  stage after the chain must show that a false input claim makes its accepted output false across
  the boundary. For a zero-error step this holds for every accepted output. A step with its own
  challenge may allow a bounded exception probability instead, as the batching step in section 6
  does with probability `1 / |R|`. The check may read the statement, the oracles of `S`, or other
  data that a proof relates to them. A sound check need not query an oracle. In the
  public-summand test of `ArkLibTest/ProofSystem/Sumcheck/Relative.lean`, the summand is the polynomial in the statement
  and the oracle bundle is empty. A check that evaluates the final statement, a constant, and
  compares it with the target reads only the statement and rejects every false final claim.
- **A check that reads only framed data, with no such link, adds no soundness.** The `"opening"`
  check of the worked consumer below reads only the carried oracle and `τ`. A false claim about
  `f` does not make it fail. The consumer's soundness comes from its `"final"` check, which
  compares the summand oracle with the final claim.

Completeness is different: the invariant `inv` may link `b` to the prover state, as `φ` in
`IsFixInvariant.frame` does.

**Spartan's data.** In Spartan's first Sum-check the summand
`eq(τ, ·) · (Az · Bz − Cz)` reads `τ`, the public input, the matrix tables and the witness table.
By the first rule, all of them belong to the summand: `τ` and the public input go in `S.Stmt`, and
the matrix tables and the witness table go in `S.Oracle`. The witness table passes through every
`fixOracle` unchanged, and the matrix tables answer each query with the fixed coordinate in front
(section 6, item 2, which describes the existing `Spartan.residualSummand`; `τ` goes in the
statement of `eqWeighted`). The final check (section 6, item 3) then reads the same
witness oracle that the language reads.
A separate framed copy of the witness would need a proof that the copy equals the oracle of the
summand, which the language cannot provide. The prover state `W` is for extra honest state that
the stages after the chain need and the verifier never sees.

**A worked consumer.** `ArkLibTest/ProofSystem/Sumcheck/Relative/Frame.lean` appends three parts
with `StageChain.Composed.append` (#1736):

1. a commit stage, in the `protocol` notation, in which the prover sends its witness `w` as an
   oracle and the verifier draws `τ`;
2. the chain over `(oracleSummand F 1).frame F Bc`, which carries `τ` and the committed oracle,
   with the provers `S.provers D committed 2` for the invariant `committed k x o w := o.2 = w`;
3. a final stage, in the `protocol` notation, in which the prover sends `v = w(τ, τ)` and the
   verifier checks the final claim with one query to the summand oracle and checks `v` with one
   query to the carried oracle at `(τ, τ)`.

`framed_completeness` follows from `StageChain.Provers.completeness_append`, and
`framed_soundness` gives the error `(1 + (2 + 0)) • (1 / |F|)` by
`StageChain.RbrSoundnessStages.soundness_append`. Under `#eval` over `ZMod 7`, the honest prover
makes the verifier accept the true claim and reject a false one, and a query to the carried
oracle after the rounds makes the same query to the carried oracle before them. The runs use two
values of `τ` to test that the final stage reads the `τ` of the commit stage: with the witness
`2 + x₀x₁`, the final prover sends `4` for `τ = 4` and `6` for `τ = 2`, and with `τ = 2` the final
verifier accepts `6` and rejects `4`. The consumer uses plain Sum-check, not `eq(τ, ·) · G`, to
test the frame alone.

### 3. Oracles are ideal in Sum-check; commitments and their binding belong to the compiler

In Sum-check, the oracle data `o` is the oracle itself: the verifier's queries return answers
computed from `o`. Sum-check's soundness is information-theoretic and needs no computational
assumption. A deployed argument replaces each input oracle by a commitment. That replacement is
the compiler's job, and its obligations are the compiler's theorem:

- **Functional commitments.** PR #1609 (open) defines `FunctionalCommitment ambient Data I`:
  `setup`, a non-interactive `commit` returning `(cm, aux)`, an opening protocol `openSpec q` per
  query `q` of the interface `I`, the honest opening `prover`, and the opening `verifier` on the
  statement `(pp, cm, r)` for a claimed answer `r`. Its security file states correctness and
  `FixedClaimBinding`. PR #1612 (open, stacked on #1609) adds joint function binding over a
  chained opening protocol (`FunctionBinding`). Extraction is planned. A polynomial commitment
  scheme for multilinear evaluation is a functional commitment whose interface `I` is evaluation.
- **The compiler.** A functional BCS compiler takes an oracle reduction and a functional
  commitment for each oracle that the verifier queries. It commits to those oracles and turns
  every query of the verifier into an opening. [Doc 04](../04-oracle-elimination-compiler.md)
  describes its obligations: its `LowerAccesses` row asks for opening correctness and trace
  coherence for soundness, and for backend-specific extraction for knowledge soundness. Its
  `ComProblem` keeps commitment randomness and openings in the witness of the compiled relation,
  and requires `RealizesHandles`: the decoded data and the opening witness realize every handle
  in the statement.
- **Binding alone does not give the compiled statement.** The binding games of #1609 and #1612 bound
  the probability that accepted openings of one handle have no common data. They do not require that
  `commit` produced the handle. Take a correct, binding scheme and add a handle that `commit` never
  outputs, whose verifier accepts exactly the evaluations of the zero polynomial. Correctness and
  both binding bounds still hold. With that handle, a proof that the sum is `0` passes, although no
  commitment randomness realizes the handle and the `ComProblem` statement is false. Writing
  `RealizesHandles` into the compiled relation makes that statement false, but the verifier still
  accepts it. The compiled theorem therefore also names what establishes membership: the backend's
  security transfer must link the accepted answers to the data that realizes the handles, as
  extraction does. A promise that `commit` can produce the handle is not enough. Suppose that
  committing to the constant `1` emits, with probability `η`, a special handle whose verifier
  accepts exactly the evaluations of `0`. This costs at most `η` in the correctness game of #1609
  and keeps both binding bounds. A prover who supplies that handle still passes a proof that the sum
  is `0`, with certainty. A theorem in an honest-input experiment, where the experiment samples the
  commitments and the ideal run uses the sampled data, is a different theorem with its own transfer
  error. A theorem about a relation on coherent answers is a separate theorem with a weaker
  conclusion. The error follows from doc 04's backend-specific security transfer, with that
  transfer's query and fork obligations. In general it is not the sum of the binding errors and
  `k * deg / |R|`.
- **What Sum-check asks of the compiler.** Only the input oracles need commitments. Since
  `fixOracle` is virtual, the rounds create no new input oracles and query none. Over
  `oracleSummand`, a final check that follows the chain makes one query to the input oracle, at
  `(r₁, …, r_k)` (section 6, item 3). The compiled verifier therefore opens the input commitment
  once. The round messages are public (section 2), and the compiler commits to none of them.

Sum-check therefore has no `Wit` field, no binding hypothesis and no extractor. Its language
`S.language D k`, viewed as a relation on oracle data, has the trivial witness `Unit`, and its
knowledge soundness reduces to its soundness (section 5). The completeness relations
`S.relation D inv k` of section 2 also carry the honest prover's private state. They serve
completeness only and do not change the language.

### 4. Code-presented summands extend the design through a witness (intended)

In BaseFold, FRI-Binius (`ArkLib/ProofSystem/Binius/BinaryBasefold/`), WHIR and Blaze, the oracle
is a word `π` that the prover claims is close to an encoding of the message polynomial `f`. The
summand is built from `f`, not from `π`. A decoder can be a total function that returns a list,
an `Option` or a default value. The problem is identification: on a word far from the code, or
close to several codewords, the decoder's output need not be the polynomial that the protocol
intends. The rounds of these protocols fold the word with the same challenge `r` that fixes the
first variable of `f`. For exact encodings, the folding identity `fold_r (Enc f) = Enc (f(r, ·))`
replaces `poly_fix`.

Folding does not keep a word within the same relative Hamming distance of the code. Corrupt one
of the eight symbols of the zero word: the input is at distance `1/8`. A challenge that keeps a
nonzero contribution from that symbol leaves one error among the four folded symbols, at distance
`1/4` from the folded zero word. The protocols therefore measure closeness in a distance that
folding contracts: block distance in WHIR (`ProximityGap.folding_preserves_block_balls`) and
disagreement on fibers in Binary BaseFold (`Soundness/FoldDistance.lean`). They also separate
exact encodings, which completeness uses, from nearby words, which soundness uses, as the strict
and relaxed relations of `BinaryBasefold/Relations.lean` do.

There are two ways to state these protocols. The modular way runs functional Sum-check over the
ideal oracle `f` (an `oracleSummand` or an `eq`-weighted summand) and compiles `f` with a
polynomial commitment scheme, for example BaseFold used as a PCS through section 3. The
interleaved way runs Sum-check and folding in one protocol with shared challenges, as the papers
do. The modular way needs nothing new from Sum-check. The interleaved way needs the following
extension:

```lean
-- intended, not existing
structure CodeSummand (R : Type) [CommSemiring R] [DecidableEq R] (deg : ℕ) : Type 1 where
  Stmt : ℕ → Type
  Oracle : ℕ → OracleBundle
  /-- The witness: the message polynomial and any other data the summand is built from. -/
  Wit : ℕ → Type
  poly {k : ℕ} : Stmt k → Wit k → Input R deg k
  /-- The oracle data is an exact encoding of the witness. Completeness uses this relation. -/
  Encodes {k : ℕ} : (Oracle k).Data → Wit k → Prop
  /-- The oracle data is within the radius of stage `k` of an encoding of the witness, in the
  distance of the protocol. Soundness uses this relation. -/
  Near {k : ℕ} : (Oracle k).Data → Wit k → Prop
  near_of_encodes {k : ℕ} {o : (Oracle k).Data} {w : Wit k} : Encodes o w → Near o w
  fixStmt {k : ℕ} : R → Stmt (k + 1) → Stmt k
  fixWit {k : ℕ} : R → Wit (k + 1) → Wit k
  /-- Folding: a virtual oracle over the oracles before the fix. -/
  fixOracle {k : ℕ} : R → OracleMap (Oracle (k + 1)) (Oracle k)
  poly_fix {k : ℕ} (r : R) (x : Stmt (k + 1)) (w : Wit (k + 1)) :
    (poly (fixStmt r x) (fixWit r w)).val = CMvPolynomial.partialEvalFirst r (poly x w).val
  /-- Folding an exact encoding gives an exact encoding of the folded witness. -/
  encodes_fix {k : ℕ} (r : R) {o : (Oracle (k + 1)).Data} {w : Wit (k + 1)} :
    Encodes o w → Encodes ((fixOracle r).f o) (fixWit r w)
  /-- The witnesses near one word give at most `listSize` summands. -/
  listSize : ℕ
  card_summands_le {k : ℕ} (x : Stmt k) (o : (Oracle k).Data) :
    {p : Input R deg k | ∃ w, Near o w ∧ poly x w = p}.encard ≤ listSize
  /-- Reflection, with the error of a proximity gap: except with probability `reflectError` over
  `r`, the summand of every witness near the folded word is the restriction of the summand of a
  witness near `o`. -/
  reflectError : ℝ≥0∞
  reflects [Fintype R] [SampleableType R] {k : ℕ} (x : Stmt (k + 1))
      (o : (Oracle (k + 1)).Data) :
    Pr{let r ← $ᵗ R}[∃ w', Near ((fixOracle r).f o) w' ∧ ∀ w, Near o w →
      (poly (fixStmt r x) w').val ≠ CMvPolynomial.partialEvalFirst r (poly x w).val]
      ≤ reflectError
```

A claim `((t, x), o)` holds when some witness `w` satisfies `Near o w` and
`∑_{y} (poly x w)(D ∘ y) = t`. A claim whose word is near no witness is false. The final stages
must reject it, and must also link the final target to a nearby witness, with an error of their
own. Binary BaseFold does this in two checks. First, the final Sum-check verifier links the target
to the constant `c` that the prover sends, through a public multiplier: it checks
`s_ℓ = Â(ctx, r') · c` (`finalSumcheckVerifierGuardedForm_check`). Then the query phase tests the
folded oracles against the same constant: it samples positions, checks the folds between oracles
sent `ϑ` rounds apart, and compares the last computed fold with `c` (`checkSingleRepetition`). A
consumer composes both checks. Proximity to some constant alone would not certify the target.

The soundness argument below is for this existential language. [D10](D10-relations-on-data.md)'s
promise form `L ∪ ¬A` makes a claim whose word is far from the code true. A chain of promise
languages then needs a further obligation at each round: a promised input folds to a promised
output, or the probability that it does not is bounded and added to the error. WHIR's forward
containment `ProximityGap.folding_preserves_block_balls` bears on that obligation. The first
consumer decides which form it uses.

The round has the same script as in section 2, with the honest message computed from the
witness. Under the hypotheses of `Summand.round_rbrSoundness` (a finite integral domain `R` and a
uniform challenge), its round-by-round soundness error is `listSize * deg / |R| + reflectError`.
The structure itself needs only a commutative semiring, but the bound fails without them: over
`ZMod 4` with `D = [1]`, the zero summand, the false target `2` and the message `g = 2X`, the
check passes and the next claim is true for two of the four challenges. Take a false
claim: for every witness `w` near `o`, the honest round polynomial `h_w` of `poly x w` sums over
`D` to a value other than `t`. A prover message `g` that passes the check therefore differs from
every `h_w`. Outside the event of `reflects`, a witness that makes the next claim
`(g(r), fixStmt r x, fold_r o)` true has the summand `(poly x w)(r, ·)` for some `w` near `o`. By
`poly_fix`, the sum of that summand is `h_w(r)`. The next claim is therefore true only if
`g(r) = h_w(r)` for one of the polynomials `h_w`. They are the images under `roundMessage` of at
most `listSize` summands. Each of them agrees with `g` at no more than `deg` points, and the union
bound gives `listSize * deg / |R|`.

In the unique-decoding regime, `listSize = 1`: `Near` uses a radius below half the minimum
distance of stage `k`, and the summand depends on the witness only through the decoded message.
The error is then `deg / |R| + reflectError`.

For WHIR, ArkLib states the reflection for words, in block distance:
`ProximityGap.folding_reflects_balls` is Lemma 4.21 of WHIR (Arnon, Chiesa, Fenzi and Yogev).
Under a mutual correlated agreement hypothesis and for `δ < 1 − rate`, except with probability
`ε_mca δ` over the challenge, the block list of the folded word is the image of the block list of
the input word under folding. To obtain `reflects` from it, an instance needs a map from the
codewords of each stage to summands with two properties. The image of the block list of a word is
the set of summands of the witnesses near that word. The summand of a folded codeword is the
restriction of the summand of the codeword before the fold. For the message polynomial, the
encoding identity `ProximityGap.foldWord_eq_evalOnPoints_powAlgHom` gives the second property.
The bad event of `reflects` is then contained in the event of `folding_reflects_balls`, and a
bound on the size of the block list gives `card_summands_le`. Witnesses that carry more than the
codeword need care: if two witnesses near a word give one folded codeword two summands, equality
of the word lists says nothing about the second summand.

A functional `Summand` is the case
`Wit k = (Oracle k).Data`, `Encodes o w ↔ o = w`, `Near o w ↔ o = w`, `listSize = 1` and
`reflectError = 0`.

This record does not add `CodeSummand` yet, for three reasons:

- The first consumers (plain Sum-check, zero-checks, Spartan, GKR) are functional.
- The distance, the radius at each stage, the list bound and the form of the reflection theorem
  differ between WHIR and Binary BaseFold. The interface should be fixed against the first such
  consumer. Doc 04 states that proximity testing establishes closeness, not consistency with an
  exact codeword.
- In the virtual-fold protocol above, the next word is the computed fold by construction. Each
  binary fold reads two positions of the word before it. A query to the word after `k` folds
  therefore expands to `2^k` queries to `π`. BaseFold, FRI-Binius and WHIR instead have the prover
  send folded words as new oracles (Binary BaseFold sends one every `ϑ` rounds). A malicious prover
  can then send a word other than the fold. A commitment to the new word does not link it to its
  predecessor, even if the commitment is perfectly binding. These protocols add a consistency test:
  Binary BaseFold's query phase checks sampled positions of each oracle against the fold of the
  previous one (`OracleFoldingConsistent` in `BinaryBasefold/Relations.lean`), and its error and
  query cost enter the soundness bound. The protocol with prover-sent words is a different reduction
  from the virtual-fold protocol, and a compiler does not obtain it by materializing the folds. Doc
  04's seal-and-link mode, which requires a malicious link proof at a materialized boundary,
  describes its compiled form.

### 5. Knowledge soundness follows from soundness for these relations (intended)

The Sum-check language `S.language D k`, viewed as a relation on oracle data, has the witness
`Unit`: the claim `((t, x), o)` determines whether it holds. The completeness relation
`S.relation D inv k` of section 2 pairs a claim with the honest prover's state `w : W`, but it
serves completeness only. Knowledge soundness concerns the language. For such
statement-determined relations, round-by-round knowledge soundness follows from round-by-round
soundness with the same error, with the extractor that returns `()`.
The interaction layer does not yet have this lemma. The intended additions are:

```lean
-- intended, not existing
theorem OracleVerifier.rbrKnowledgeSoundnessOfNodes_of_rbrSoundness
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    {L : Set (StmtIn × inputOracles.Data)} {L' : Set (OracleVerifier.Output StmtOut outputOracles)}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞} (h : V.rbrSoundness L L' draw ε) :
    V.rbrKnowledgeSoundnessOfNodes (WitIn := fun _ => Unit) (W := fun _ _ => Unit)
      (fun stmt _ => stmt ∈ L) (fun _ _ out _ => out ∈ L') draw ε
```

The constant extractor alone does not prove it. Round-by-round soundness bounds the challenges
only for inputs outside `L`, and knowledge soundness bounds them for every input. Given the state
function `F` of the soundness proof, the proof uses the knowledge state "`stmt ∈ L`, or `F` holds
at this prefix", with `Unit` witnesses and the root extractor that returns `()`. For a true input
the state is always true and no challenge makes it false. For a false input the state is `F`, and
the soundness bound applies.

Applied to `chain_rbrSoundness`, the lemma gives round-by-round knowledge soundness of the chain
with the per-challenge errors that `rbrStages_error_le` bounds. A knowledge-stage iterator such
as `StageChain.RbrKnowledgeStages.iterateDown` becomes useful only for a client with nontrivial
witnesses: `CodeSummand` (section 4) or a compiled argument (section 3).

### 6. Instances and follow-ups

Items 1, 2, 3 and 5 describe existing code, except where they say otherwise. Item 4 is intended
work.

1. **The `eq`-weighted summand.** Zero-checks and Spartan weight a summand `G` of degree `degG` by
   `eq(τ, ·)`. `Summand.eqWeighted` (`Summand.lean`) builds the weighted summand over a
   commutative ring, since the factor `1 − τ₀` needs subtraction. For `G : Summand R degG` it is
   a `Summand R (degG + 1)` with the statement `G.Stmt k × R × (Fin k → R)` (`G`'s statement, a
   scalar `c` and the remaining coordinates of `τ`) and the oracles and `fixOracle` of `G`. Its
   summand is `c · eq(τ, ·) · G.poly g o`, and
   `fixStmt r (g, c, τ) = (G.fixStmt r g, c · (τ₀ r + (1 − τ₀)(1 − r)), Fin.tail τ)`
   (`eqWeighted_fixStmt`). After `k` rounds the scalar is `c · eq(τ, (r₁, …, r_k))`.
   The weight is the computable polynomial `CPoly.CMvPolynomial.eqPolynomial τ`
   (`ArkLib/ToCompPoly/Multivariate/Eq.lean`), the product over `i` of
   `(1 − τ i) + (2 τ i − 1) X i`. `fromCMvPolynomial_eqPolynomial` states that the move to Mathlib
   polynomials sends it to ArkLib's `MvPolynomial.eqPolynomial τ`. Its other lemmas give its value
   `∏ i, (τ i y i + (1 − τ i)(1 − y i))` (`eval_eqPolynomial`), its degree at most `1` in each
   variable (`degreeOf_eqPolynomial_le`, from `MvPolynomial.eqPolynomial_degreeOf` through that
   correspondence) and its first variable fixed to `r`, the scalar `τ₀ r + (1 − τ₀)(1 − r)` times
   `eqPolynomial (Fin.tail τ)` (`partialEvalFirst_eqPolynomial`). The proof of `poly_fix`
   rewrites with CompPoly's `CMvPolynomial.partialEvalFirst_mul`, `partialEvalFirst_C`,
   `partialEvalFirst_add`, `partialEvalFirst_X_zero` and `partialEvalFirst_X_succ`
   ([CompPoly#461](https://github.com/Verified-zkEVM/CompPoly/pull/461), pinned by #1739) and with
   `G.poly_fix`. The degree bound of the weighted summand uses `CPoly.degreeOf_mul_le`. The
   construction needs a commutative ring with decidable equality and no nontriviality.
   `mem_eqWeighted_language` states that a
   claim `((t, (g, c, τ)), o)` holds exactly when `c · ∑ y, eq(τ, D ∘ y) · G(D ∘ y) = t`, and
   `IsFixInvariant.eqWeighted` carries an invariant of `G` through the rounds. ArkLib's
   computable Spartan virtual polynomials (`ArkLib/ProofSystem/Spartan/Algebra/Computable.lean`,
   degree bounds `3` and `2`) write the same weight inline. They can later use
   `CMvPolynomial.eqPolynomial` and its correspondence instead. The tests
   (`ArkLibTest/ProofSystem/Sumcheck/Relative/Combinators.lean`) run the chain over
   `(oracleSummand F 1).eqWeighted` with `D = ![0, 1]`.
   The weighted summand does not draw `τ`. The zero-check reduction (`ZeroCheck.lean`) draws it
   before Sum-check starts. The reduction turns the claim that `G` vanishes on the cube
   `{0, 1}^k` into a claim about a weighted evaluation, and leaves the final check to the
   consumer, as `Summand.chain` does. Its input language `Summand.zeroCheckLanguage` holds the
   claims `(g, o)` such that `G.poly g o` is zero at `![0, 1] ∘ y` for every
   `y : Fin k → Fin 2`. In its one round,
   `Summand.zeroCheckRound`, the verifier sends a uniform `τ : Fin k → R` (`zeroCheckDraw`), and
   the round outputs the claim `((0, (g, 1, τ)), o)` about `G.eqWeighted`, which states
   `∑_{y} eq(τ, y) · G(y) = 0`. The oracles pass through unchanged, the round makes no query and
   the prover sends nothing. `Summand.zeroCheckChain` puts the round in front of
   `G.eqWeighted.chain ![0, 1] k` with `StageChain.Composed.cons`, as batched FRI puts its
   batching round in front of FRI. Its output language is the chain's final language
   `G.eqWeighted.language ![0, 1] 0`.

   - **Completeness.** When `G` vanishes on the cube, every term of the sum is zero, and the
     target `0` is correct for every `τ` (`zeroCheckRound_completeness`).
     `zeroCheckProvers_complete` and `zeroCheckChain_completeness` compose the round with the
     chain's `provers_complete` through `IsFixInvariant.eqWeighted`, for every invariant of `G`
     that fixing a variable keeps.
   - **Soundness.** The sum is the multilinear extension `MvPolynomial.MLE` of the values of `G`
     on the cube, evaluated at `τ` (`MLE_eval`). If `G` is nonzero somewhere on the cube, the
     extension is a nonzero polynomial (`MLE_eq_zero_iff`) with degree at most `1` in each
     variable (`MLE_degreeOf`). For a finite integral domain `R`, the Schwartz–Zippel bound
     `Probability.prob_polynomial_identity_le` then makes the sum zero with probability at most
     `k / |R|` (`prob_mem_eqWeighted_language_le`). This is the error of
     `zeroCheckRound_rbrSoundness`. `zeroCheckRbrStages` puts this certificate in front of the
     chain's `rbrStages`, which gives `zeroCheckChain_rbrSoundness`. Along each path the errors
     sum to `k / |R|` plus at most `k` errors of the chain, each at most `(degG + 1) / |R|`
     (`sum_challengeNodesOn_combineDraw` in
     `ArkLib/Interactive/Security/Implications/RoundByRound.lean`).
     `zeroCheckChain_soundness` therefore has the error `k / |R| + k · (degG + 1) / |R|`.

   The tests (`ArkLibTest/ProofSystem/Sumcheck/Relative/ZeroCheck.lean`) run the reduction over
   `oracleSummand F 2` on `ZMod 17`. They accept `x₀ (1 − x₀) + x₁ (x₁ − 1)`, which vanishes on
   the cube, reject `x₀ x₁` for a point `τ` that is not a root, and accept `x₀ x₁` at a root,
   where the bad event occurs.

   The zero-check reduction needs a grid whose entries are exactly `0` and `1`, and the code uses
   `D = ![0, 1]`. The rest of this item is intended, not existing. On another domain the
   Boolean weight fails: with one variable, `R = 𝔽₃` and `D = [0, 1, 2]`, the sum of
   `τ y + (1 − τ)(1 − y)` over `D` is `0` for every `τ`. There the weight is a product of the
   Lagrange basis polynomials of `D`, with degree `d − 1` in each variable. This construction
   needs the points `D 0, …, D (d − 1)` to be distinct when `R` is a field, and more generally
   their pairwise differences to be units of `R`. The code allows `D : Fin d → R` to list a point
   twice. Two equal points have no Lagrange basis polynomials that are `1` at one index and `0` at
   the other. A weighted summand over such a `D` therefore needs another weight or a deduplicated
   domain.
2. **Spartan's first Sum-check.** Here `G = Az · Bz − Cz`. `Spartan.residualSummand R pp`
   (`ArkLib/ProofSystem/Spartan/Choreo/FirstSumcheck.lean`) is `G` as a `Summand R 2` over the
   `ℓ_m` row variables. Its oracles are the tables that the legacy `Spartan.FirstSumcheck` keeps
   (`Spartan.Realization.OracleStatement`): the three matrix tables and the witness table. `Az`, `Bz` and `Cz`
   are not oracles.

   - **The oracles.** With `k` row variables left, the data of the matrix tables
     (`Spartan.MatrixTables`) holds, for each matrix `i` and column `j`, a polynomial in `k` row
     variables with degree at most `1` in each. The type admits any such family at any `k`. The
     honest data arise from the tables `Spartan.encodeMatrices M` of matrices `M` by fixing row
     variables: column slice `j` of matrix `i` is then the multilinear extension of column `j` of
     `M i`, with the first `ℓ_m − k` row variables fixed to the challenges drawn so far. A query
     `(i, r_x, y)` to `Spartan.matrixOracle` evaluates the column slices of matrix `i` at `r_x` and
     interpolates the values at the column point `y`. For `encodeMatrices M`, with all row
     variables left, the answer is the value of the multilinear extension of `M i` at `(r_x, y)`
     (`matrixOracle_answer_encodeMatrices`), the answer of the legacy matrix oracle. The witness
     table `Spartan.witnessOracle` answers a query `p` with the value of the multilinear extension
     of the witness at `p` (`witnessOracle_answer`).
   - **The statement, the summand and the fix.** `G.Stmt k` is the public input `x`, which
     `fixStmt` keeps. `G.poly x (P, w)` is `Spartan.residualPoly P z`: the polynomial
     `mulVecPoly A z · mulVecPoly B z − mulVecPoly C z`, where `mulVecPoly M z = ∑ j, z j · M(·, j)`
     contracts the column slices with the assignment `z = R1CS.𝕫 x w`. `G.fixOracle r` is
     `Spartan.fixMatrixOracle r` on the matrix tables, in parallel with `OracleMap.id` on the
     witness table. `fixMatrixOracle r` applies `CMvPolynomial.partialEvalFirst r` to each slice and
     answers a query `(i, r_x, y)` with the query `(i, Fin.cons r r_x, y)`. `poly_fix`
     (`residualPoly_fixMatrixOracle`) follows from CompPoly's `partialEvalFirst_sub`,
     `partialEvalFirst_mul` and `partialEvalFirst_C` and from `map_sum` for
     `partialEvalFirstHom`. The degree bound `2` (`degreeOf_residualPoly_le`) follows from
     `degreeOf_add_le`, `degreeOf_mul_le` and `degreeOf_C` and the bound `1` of the slices, which
     is part of their type. A table of values on the row cube, folded by each challenge, would also
     work. CompPoly already computes with such tables: `CompPoly.CMlPolynomialEval` stores a
     multilinear polynomial by its values on the cube, `evalMleLayer` folds the table at the first
     variable, and `CMlPolynomialEval.eval` evaluates by this recursion. The summand, however, is a
     `CMvPolynomial`, and with folded tables `poly_fix` would need the identity in that
     representation: `CMvPolynomial.partialEvalFirst r` of the multilinear extension of a table
     (`CMvPolynomial.MLE`) is the extension of the folded table. That identity does not exist.
   - **The bridge to R1CS.** `Spartan.decodeMatrices P` reads the matrices that the tables `P`
     present at the points of the row cube, and `decodeMatrices_encodeMatrices` recovers `M` from
     its tables. `zeroCheckLanguage_residualSummand` states that the zero-check's input language at
     `k = ℓ_m` is `Spartan.r1csLanguage`, the claims `(x, (P, w))` with
     `R1CS.relation x (decodeMatrices P) w`. `mem_zeroCheckLanguage_encodeMatrices` states the
     equivalence for the tables of given matrices. Neither needs a padding condition: the language
     reads the oracle data only on the row cube, and the relation reads only the matrix entries.
   - **The input obligation.** The stage reduces the R1CS claim for a fixed indexed instance and
     witness table to a claim at one row point. It receives the matrix oracles of the index `M`:
     the tables `P = encodeMatrices M`, or, for a
     commitment backend, authenticated answers to the multilinear extensions of the same `M`. It
     also receives a witness oracle that is fixed before `τ` is drawn, and the whole chain reads
     that witness. A caller that lets the prover choose the matrix tables breaks soundness: the
     tables of zero matrices satisfy `r1csLanguage` for every public input and witness, also when
     the indexed instance has no satisfying witness. `firstSumcheck_soundness_encodeMatrices`
     states soundness for the index `M`, with the input language
     `{q | q.2.1 = encodeMatrices M → R1CS.relation q.1 M q.2.2}`.
   - **The first stage.** `Spartan.firstSumcheck R pp` is `G.zeroCheckChain ℓ_m`, and
     `Spartan.firstSumcheckProvers` are its honest provers with the invariant `⊤`. The witness is an
     oracle of `G`, and the honest prover needs no private state. `firstSumcheck_completeness`
     gives perfect completeness from `r1csLanguage`. Over a finite integral domain with uniform
     challenges, `firstSumcheck_rbrSoundness` gives round-by-round soundness with the error of
     `zeroCheckRbrStages`, and `firstSumcheck_soundness` gives soundness with error
     `ℓ_m / |R| + ℓ_m · 3 / |R|`. The error bounds the probability that the verifier accepts with
     a true final claim. A false final claim is for the later stages to reject.
   - **The handoff.** `Spartan.restrictOracle R pp r` composes the maps `G.fixOracle (r 0)`, …,
     `G.fixOracle (r (k − 1))` that the rounds apply, with the challenges in draw order. Fixing a
     row variable moves it to the front of the row point of a query
     (`matrixOracle_answer_fixMatrixOracle`), and by induction a query `(i, e, y)` to the final
     tables, where `e` is the empty row point, has the answer of the query `(i, r, y)` to the
     input tables (`matrixOracle_answer_restrictOracle`). For `encodeMatrices M` and the row
     challenges `r_x`, the answer is `M̃_i(r_x, y)`
     (`matrixOracle_answer_restrictOracle_encodeMatrices`), and the witness table answers as before
     (`witnessOracle_answer_restrictOracle`). Items 3 and 4 read the matrices through these
     answers.

   The tests (`ArkLibTest/ProofSystem/Spartan/Choreo/FirstSumcheck.lean`) run the stage over
   `ZMod 17` on four constraints, with `ℓ_m = ℓ_n = 2`. They accept a satisfying witness, reject a
   witness that fails three rows for a point `τ` that is not a root, and compare the summand with
   `Az · Bz − Cz` computed from the matrices, on the row cube and at a point outside it. They also
   query the final oracles of the accepting run, after the row challenges `(2, 7)`, at the column
   point `(4, 7)`, and compare the answers for the three matrices and the witness with values
   computed by hand. Item 3 builds the check of the final claim for this summand. The second
   Sum-check (item 4) is intended, not existing.
3. **The final check.** This item describes existing code. `S.chain` outputs its final claim and
   does not check it. A summand need not allow a check by queries. For example, take a bundle whose
   data is a scalar `b` and which has no queries, let `poly x b` be the constant `b` at every
   arity, and let `fixOracle r` be the identity. This summand satisfies `poly_fix`, and two values
   of `b` give different true targets while every query program sees the same answers. Openings
   for this query interface cannot tell them apart either. A final check is therefore a capability
   in addition to `Summand`, `Summand.FinalEval`
   (`ArkLib/ProofSystem/Sumcheck/Relative/FinalEval.lean`):

   ```lean
   structure Summand.FinalEval (S : Summand R deg) : Type 1 where
     eval (x : S.Stmt 0) : Choreo.VerifierComp (.base (S.Oracle 0)) R
     eval_eq (x : S.Stmt 0) (o : (S.Oracle 0).Data) :
       (eval x).eval (c := .base (S.Oracle 0)) o = ([], (S.poly x o).val.eval Fin.elim0)
   ```

   The earlier sketch typed `eval x` as an `OracleComp (S.Oracle 0).spec R` and stated `eval_eq`
   through `simulateQ`. The program is a `Choreo.VerifierComp` over the scope of the final claim
   instead. That is the type of the verifier's last step in a `Choreo` script (`Choreo.finish`), so
   the final stage runs the program as it is. Its pure interpreter `VerifierComp.eval` states
   correctness without oracle simulation and runs under `#eval`, and `VerifierComp.simulate_run`
   relates it to the queries that the projections make. `eval_eq` also asks that the program make
   no checks: the final stage adds exactly one check.

   A program `eval` exists only if the constant `S.poly x o` depends on `o` only through the
   answers of the bundle. This is D10's extensionality criterion, applied to the final claim. The
   programs of the summands that exist are these:
   - `FinalEval.oracleSummand deg`: the one query to the oracle at the empty point.
   - `FinalEval.recordChallenges` and `FinalEval.frame`: the program of `S`, on the statement of
     `S` and, for `frame`, through `OracleMap.fst` to the oracles of `S`.
   - `FinalEval.mul`: the programs of the two factors, through `OracleMap.fst` and
     `OracleMap.snd`, and the product of the results.
   - `FinalEval.eqWeighted`: the program of `G` times the scalar `c` of the final claim. With no
     coordinates of `τ` left, the weight `eq(τ, ·)` is the constant `1`.

   **The final stage.** `E.finalCheck` is a `Choreo` script with no moves. On the final claim
   `(t, x)` it runs `E.eval x`, compares the result with `t` under the check `"final"`, and outputs
   `()` with no oracles. It accepts exactly the claims of `S.language D 0`
   (`decisionOn_finalCheck`). It is perfectly complete from `S.relation D inv 0` to `Set.univ`
   (`finalCheck_completeness`), and round-by-round sound and sound from `S.language D 0` with
   error `0` (`finalCheck_rbrSoundness`, `finalCheck_soundness`). The output language `Set.univ`
   means that soundness bounds the probability that the verifier accepts at all. `E.stage` is the
   script as a chain of one stage, with the prover `E.provers D inv` (`provers_complete`) and the
   certificate `E.rbrStages D`. `StageChain.Composed.append` appends it to a chain without
   changing the chain's definitions:
   - `E.checkedChain D k` is `(S.chain D k).append E.stage`. It is perfectly complete
     (`checkedChain_completeness`). When `R` is a finite integral domain (`IsDomain R`,
     `Fintype R`) and the chain draws its challenges uniformly (`draw`, through
     `SampleableType R`), it is round-by-round sound with error at most `deg / |R|` at every
     challenge (`checkedChain_rbrSoundness`, `checkedRbrStages_error_le`), and sound with error
     `k · deg / |R|` (`checkedChain_soundness`). Both bounds combine the uniform bound
     `rbrStages_errorsLE` of the rounds with error `0` for the final check.
   - For every chain `c` that ends with a final claim about `S` and has round-by-round soundness
     stages `T` whose output language is `S.language D 0`, the final check adds no error. The
     supremum over the paths of the appended chain of the summed errors of
     `T.append (E.rbrStages D)` is at most the supremum over the paths of `c` of the summed errors
     of `T` (`iSup_sum_error_append_le`). If that supremum over the
     paths of `c` is at most `ε`, the appended chain is sound from the input language of `T` to
     acceptance with error `ε` (`soundness_append`). These two theorems assume neither an integral
     domain nor uniform draws: they bound the soundness for the chain's own draws by the errors of
     `T`.
   - `E.checkedZeroCheckChain k` is `(G.zeroCheckChain k).append E.eqWeighted.stage`. It is
     perfectly complete from `G.zeroCheckRelation inv k` (`checkedZeroCheckChain_completeness`).
     When `R` is a finite integral domain (`IsDomain R`, `Fintype R`) and the chain draws `τ` and
     the challenges uniformly (through `SampleableType R`), it is round-by-round sound
     (`checkedZeroCheckChain_rbrSoundness`) and sound with error
     `k / |R| + k · (degG + 1) / |R|` (`checkedZeroCheckChain_soundness`).

   **Spartan's residual** (`ArkLib/ProofSystem/Spartan/Choreo/ResidualEval.lean`). With no row
   variables left, the residual of item 2 is `(∑ j, z j · a j) · (∑ j, z j · b j) − ∑ j, z j · c j`,
   where `a j`, `b j` and `c j` are the column slices of the matrix tables at the row point and
   `z = R1CS.𝕫 x w`. `Spartan.residualFinalEval R pp` reads every entry of them. `matrixColumns`
   queries each matrix table at the empty row point and at every point of the column cube, and
   `witnessEntries` queries the witness table at every point of the cube `{0, 1}^ℓ_w`. The point
   with index `j` is the vertex `CompPoly.CMlPolynomialEval.vertex j`, whose coordinates are the
   bits of `j` from the lowest, and the multilinear extension of a table takes entry `j` of the
   table there (`CompPoly.CMlPolynomialEval.eval_vertex`). The program makes `2^{ℓ_n}` queries to
   each matrix table and `2^{ℓ_w}` to the witness table.
   The legacy `Spartan.VirtualOracle.first x τ r`
   (`ArkLib/ProofSystem/Spartan/Sumcheck/VirtualOracle.lean`) returns `eq(τ, r) · G(r)`, which
   includes the weight `eq(τ, r)`. It corresponds to `(residualFinalEval R pp).eqWeighted`, not to
   `residualFinalEval R pp`: the final claim of the zero-check carries the scalar `c = eq(τ, r)`, and
   on it the program `eqWeighted.eval` returns `c · G(r)`, the same value. The legacy
   program computes it from the original `τ`, the full row point `r` and the original matrix
   tables, and it queries the witness once for each column term instead of reading the witness
   table once.

   `Spartan.checkedFirstSumcheck R pp` is the zero-check over the residual followed by the final
   check of `(residualFinalEval R pp).eqWeighted`, with the honest provers
   `checkedFirstSumcheckProvers`. It is a complete interactive oracle proof for the indexed R1CS
   relation, Spartan without the second Sum-check. It is perfectly complete from
   `r1csLanguage R pp` (`checkedFirstSumcheck_completeness`). When `R` is a finite integral domain
   (`IsDomain R`, `Fintype R`) and the chain draws `τ` and the row challenges uniformly (`draw`,
   through `SampleableType R`), it is round-by-round sound (`checkedFirstSumcheck_rbrSoundness`)
   and sound with error `ℓ_m / |R| + ℓ_m · 3 / |R|` (`checkedFirstSumcheck_soundness`).
   `checkedFirstSumcheck_soundness_encodeMatrices M` states soundness for the index `M` through
   the R1CS relation for `M`, with the input obligation of
   `firstSumcheck_soundness_encodeMatrices`: the matrix tables are `encodeMatrices M`, fixed by the
   index, and the witness table is fixed before `τ` is drawn. Spartan instead has the prover send
   `Az(r)`, `Bz(r)` and `Cz(r)`, and checks them with its second Sum-check (item 4).

   The tests (`ArkLibTest/ProofSystem/Sumcheck/Relative/FinalEval.lean`) run the checked chain
   over `ZMod 17` for plain Sum-check, the product summand and a framed summand, and the checked
   zero-check reduction. They run the verifier on a transcript in which the prover lies in both
   rounds: the round checks pass, the chain without the final check outputs the false final claim
   `2` about the value `6`, and the checked chain rejects. A logged run of the verifier over the
   framed summand shows one query, to the summand's oracle, and no query to the frame oracle. The
   Spartan tests (`ArkLibTest/ProofSystem/Spartan/Choreo/ResidualEval.lean`) use the instance of
   item 2. The checked stage accepts the satisfying witness, rejects the failing witness for a
   point `τ` that is not a root, and accepts it for a root of the zero-check round. A logged run
   of the verifier checks the exact list of its `14` queries to the input tables. On a forged
   transcript for the failing witness, with zero messages in both rounds, the round checks pass
   and leave the final claim `0`: the stage without the final check accepts, and the checked stage
   rejects, since the weighted residual is `16`. The tests also compare the values that the
   programs read and return with values computed by hand.
4. **Spartan's handoff and second Sum-check.** This item sketches how the first chain hands its
   final claim to Spartan's second Sum-check. It is intended work, not existing code. The legacy files it cites (`ArkLib/ProofSystem/Spartan/`) fix the
   mathematics. Write `ℓ_m` and `ℓ_n` for the numbers of row and column variables, `M_A`, `M_B`
   and `M_C` for the multilinear extensions of the matrices, `Z` for the multilinear extension of
   the assignment built from the public input `x` and the witness, and `ρ_A`, `ρ_B`, `ρ_C` for the
   batching coefficients. The domain is `D = ![0, 1]`.

   - **The first chain's final claim.** The first chain runs the `eq`-weighted summand of item 1
     with `G` of item 2 and degree `3` over the `ℓ_m` row variables, from the claim with target
     `0`, scalar `c = 1` and point `τ`. Its final claim has a target `t`, the public input, and
     the scalar `c = eq(τ, r_x)`, where `r_x` lists the row challenges in draw order. Its oracles
     are the row-restricted matrix tables, which answer a column query `y` with the query
     `(r_x, y)` to the original tables, and the original witness table. The point `r_x` itself is
     needed only by a stage that queries the original matrix tables. `recordChallenges` adds it
     to the statement.
   - **The evaluation step.** The prover sends the three row values `v_A`, `v_B`, `v_C` in the
     clear, and the verifier checks `eq(τ, r_x) · (v_A v_B − v_C) = t`
     (`Spartan.Evaluation.check`). The check keeps the factor `eq(τ, r_x)` also when it is zero.
     The output claim states that each `v_i` is the value of the `i`-th row product at `r_x`
     (`Spartan.Evaluation.outputRelation`). The check alone does not establish this claim, and
     the step draws no challenge. If the input claim is false and the check passes, some `v_i` is
     wrong, which makes the output claim false.
   - **Batching.** After the prover has sent the three values, the verifier draws `ρ_A`, `ρ_B`,
     `ρ_C` independently and uniformly, and the new target is `∑ᵢ ρᵢ vᵢ`
     (`Spartan.Batching.batch`). If some `v_i` is wrong, the vector of errors is nonzero, and over
     a finite field the new claim is true with probability exactly `1 / |R|`
     (`Spartan.Batching.independent_batch_collision_eq_inv_card`, for a fixed false vector and
     uniform coefficients; `Spartan.Batching.batch_rbrKnowledgeSoundness` gives the matching
     security bound). This loss is separate from the Sum-check errors.
   - **The second summand.** Over the `ℓ_n` column variables, the second chain proves
     `∑_{y} (∑ᵢ ρᵢ M_i(r_x, y)) · Z(y) = ∑ᵢ ρᵢ vᵢ` (`Spartan.Algebra.secondVirtual`,
     `Spartan.Batching.outputRelation`). For the true row values the left side equals the right
     side (`Spartan.Batching.cubeSum_eq_batchedClaim`). The summand is a product of two multilinear
     polynomials and has individual degree at most two (`Spartan.Algebra` proves
     `degreeOf i ≤ 2`). One workable choice keeps the row-restricted
     matrix tables and the original witness table as oracles throughout the chain. The statement
     holds the public input, the coefficients `ρ` and the prefix of column challenges drawn so
     far, from which `poly` computes `Z` with its first variables fixed. `fixStmt r` appends `r`
     to the prefix. `fixOracle r` answers a matrix query at the remaining column point `y` with
     the query `Fin.cons r y` and forwards witness queries unchanged. The present `Summand`
     structure expresses this choice without a new field.
   - **The terminal check.** The final claim of the second chain has a target `e` and the column
     point `r_y`. The verifier queries each restricted matrix table once, which queries the
     original table at `(r_x, r_y)`, and queries the witness table once at the first coordinates
     of `r_y` (`Spartan.Realization.witnessPoint`). It computes
     `(∑ᵢ ρᵢ M_i(r_x, r_y)) · Z(r_y)` from these four answers, `ρ`, `r_y` and the public input,
     and compares the result with `e` (`Spartan.Terminal.queryValue`,
     `Spartan.Realization.terminalValue`).
     This is a `Summand.FinalEval` program for the second summand (item 3).

   The two chains add `3 ℓ_m / |R|` and `2 ℓ_n / |R|`. With the zero-check's `ℓ_m / |R|` and
   batching's `1 / |R|`, the total is the legacy ledger `(4 ℓ_m + 2 ℓ_n + 1) / |R|`
   (`Spartan.totalError`, `Spartan.error_ledger`). The first summand and the first stage exist
   (item 2). Open: the second summand, with its degree bound and `poly_fix`, and the handoff
   proofs between the stages. The degree bounds use the CompPoly lemmas of item 1. `StageChain.Composed.append` (#1736) appends the
   stages, and `Summand.frame` (section 2) carries data that a summand ignores through a chain. The tests
   compose a three-part protocol of this shape over plain Sum-check. Of the Spartan stages, the
   zero-check and the first Sum-check exist (item 2). The evaluation step, batching, the second
   Sum-check and the terminal check are not written yet.
5. **The product summand.** GKR and HyperPlonk multiply summands, and so does the `m · t` summand
   of `Structured.lean`, whose committed factor `t` also needs section 4. `Summand.mul`
   (`Summand.lean`) is the product of summands `S₁` and `S₂` with degrees `deg₁` and `deg₂` and
   independent oracles. Its degree bound is `deg₁ + deg₂` in each variable, an upper bound on the
   degree of the product. It has the statement `S₁.Stmt k × S₂.Stmt k` and
   the bundle `(S₁.Oracle k).sum (S₂.Oracle k)`, which `fixOracle r` fixes with `OracleMap.par`.
   Its `poly_fix` is those of `S₁` and `S₂` combined by `CMvPolynomial.partialEvalFirst_mul`, and
   its degree bound is `CPoly.degreeOf_mul_le`. `mem_mul_language` states its claims. The tests
   run the chain over the product of two `oracleSummand`s. Intended, not existing: if the factors
   share oracles, as the wiring and layer polynomials of GKR do, the product uses one bundle and
   fixes that agree on it.
6. **Out of scope.** Hachi's Sum-check (`ArkLib/Commitments/Functional/Hachi/Sumcheck/`) proves
   vector claims with special soundness. LogUp and other lookup arguments sum fractions. Neither
   fits a scalar summand, and neither is planned here.

## Alternatives considered

1. **Plain Sum-check lifted by `liftContext`.** Each consumer would map its statement to a plain
   claim about one oracle and lift plain Sum-check through a context lens, as
   `Spartan.FirstSumcheck` does in the legacy layer. Since the summand of Spartan is not an input
   oracle, the lens has to present it as a virtual oracle that depends on the statement, and each
   consumer proves the lens laws again. A `Summand` keeps the statement-dependent data in `Stmt`,
   which the verifier reads in the clear, and states how the summand depends on it in `poly` and
   `fixStmt`. Its one law is `poly_fix`.
   The open design PR [#1713](https://github.com/Verified-zkEVM/ArkLib/pull/1713) (protocol
   definitions and their roles) moves the data of absolute claims into virtual oracles or into
   a context that `liftContext` supplies. For Sum-check, `Stmt` and `fixStmt` are that context,
   and `Summand.round` with `iterateDownFree` takes the place of lifting.
2. **A witness in `Summand` now.** Adding `Wit`, `Consistent`, `binding` and `reflects` to
   `Summand` would make every functional summand prove trivial instances of them, and fix an
   interface for code-presented summands before a consumer uses it. Section 4 keeps the two
   apart and embeds `Summand` into `CodeSummand`.
3. **`fixOracle` depending on the statement.** With `fixOracle : R → Stmt (k + 1) → OracleMap …`
   the output oracles of a round would depend on the claim. Every later statement is computable
   from the first statement and the public challenges by `fixStmt`, without queries. A specialized
   output-compatibility proof could therefore thread the statement through the challenges and keep
   the query behavior of the input oracles. The cost is implementation work: `consFree` requires
   output oracles that do not depend on the claim, and the generic `cons` reruns the
   accepted-statement program of every earlier round. The present instances need no
   statement-dependent restriction, because factors such as `eq(τ, ·)` belong in `poly`. The
   record keeps the simpler field. A consumer that needs a statement-dependent restriction can add
   the threaded version.
4. **One summand type per protocol, with its own proofs.** This is the current state of
   `Structured.lean` and of the legacy Spartan Sum-checks. It repeats the security proofs, which
   `poly_fix` makes generic.
5. **The round message as an oracle.** #1719 sent `g` as an oracle message (`sendOracle`), and
   its verifier queried `g` at the `d` points of `D` and at `r`. The soundness argument is the
   same, but a compiler would have to commit to every round message and prove its degree bound and
   its answers. Section 2 gives the reasons for the public message.

## Consequences

- **API change from #1719.** `Sumcheck.Relative.round deg D k t` becomes
  `(oracleSummand R deg).round D k Unit (t, ())`, `chain D k` becomes
  `(oracleSummand R deg).chain D k`, and claims carry their public statement: the input
  `((t, ()), f)` replaces `(t, f)`. The summand-independent definitions keep their names in
  `Basic.lean`.
- **API change for the prover state.** `S.round D k` gains the argument `W`, the type of the
  prover state, with default `Unit`. `S.provers D k` becomes `S.provers D inv k`, and the
  completeness theorems take `inv` and `hinv : S.IsFixInvariant inv`. Their relations are
  `S.relation D inv k` in place of `{q | q.1 ∈ S.language D k}`. A caller with no prover state
  passes `inv := ⊤` and `hinv := IsFixInvariant.top`.
- **Security for every summand.** A new summand proves `poly_fix` and gets completeness,
  round-by-round soundness and soundness from section 2.
- **Tests.** `ArkLibTest/ProofSystem/Sumcheck/Relative.lean` runs the two-round chain over
  `oracleSummand`, over its `recordChallenges`, over a public summand whose statement is the
  polynomial, and over a mixed summand `s · f` with a public scale `s` and the oracle `f`. It
  checks that the final statement lists the challenges `[3, 5]` in the second case and is the
  constant `2` in the third. In the fourth case it checks the final claim `4`, and that the same
  target is rejected when either the scale or the oracle polynomial changes.
  `ArkLibTest/ProofSystem/Sumcheck/Relative/Frame.lean` runs the three-part protocol of section 2
  over a framed summand, with `τ = 4` and `τ = 2`.
  `ArkLibTest/ProofSystem/Sumcheck/Relative/Combinators.lean` runs the two-round chain over
  `(oracleSummand F 1).eqWeighted` with `D = ![0, 1]`, `c = 1` and `τ = (3, 5)` over `ZMod 17`.
  It accepts the target `∑ y, eq(τ, y) f(y) = f(τ)` and rejects a wrong one, checks that the
  honest messages have degree `2`, and checks that the final scalar is `eq(τ, r)` for the drawn
  challenges `r`. It runs the same accept and reject pair over the product of two
  `oracleSummand`s.
- **Commitments stay outside Sum-check.** The functional commitment PRs #1609 and #1612 and a
  later BCS compiler need no change to `Summand`, its round or its chain. The compiled statement
  needs what section 3 lists: the compiled relation with its handle-validity condition and doc
  04's security transfer.

## Open points

1. **Relation to `indexedVerifier`** (carried over from D13, tracked on the
   [roadmap](../05-roadmap.md)). Relate `(oracleSummand R deg).chain` to `indexedVerifier`.
2. **The interface of `CodeSummand`** (section 4), to be fixed against Binary BaseFold or WHIR:
   the distance and radius of `Near` at each stage, the list bound, the form of the reflection
   theorem, and whether the language is existential or a promise.
3. **The second Spartan summand and the handoff proofs** (section 6, item 4). The first Sum-check
   exists: it is `Summand.eqWeighted` of Spartan's `G`, after the zero-check reduction (section 6,
   items 1 and 2).
4. **The compiled statement.** Once a functional BCS compiler exists, state the compiled
   Sum-check argument over a summand: its relation (doc 04's `ComProblem` with
   `RealizesHandles`, or a relation about coherent answers) and the error that doc 04's security
   transfer gives.
