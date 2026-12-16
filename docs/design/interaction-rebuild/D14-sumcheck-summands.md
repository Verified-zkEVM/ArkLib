# D14. Summands of Sum-check, and the boundary with commitments

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** #1731 (`Sumcheck.Summand`, the round and the
chain over a summand, and their security theorems). A later branch replaced the stage chain by the
Choreo loop `Summand.sumcheck` and added `checkedSumcheck`, `zeroCheckReduction` and
`zeroCheck`.
**Scope:** Replaces `ArkLib/ProofSystem/Sumcheck/Relative.lean` (#1719, [D13](D13-choreo.md)
section 6) with the folder `ArkLib/ProofSystem/Sumcheck/`:

- `Basic.lean`: claims, input oracles, the round protocol and the honest round message, which do
  not depend on the summand (the contents of #1719 before its round, without its round check);
- `Summand.lean`: the structure `Summand`, its language, `oracleSummand`, `recordChallenges`,
  the product `mul` and the `eq`-weighted summand `eqWeighted`;
- `Round.lean`: `Summand.round` and its completeness and round-by-round soundness;
- `Loop.lean`: the loop `Summand.sumcheck`, a `protocol` block with one `repeat downward` line
  over the round, its output claim, and its completeness, round-by-round soundness, soundness and
  round-by-round knowledge soundness;
- `Checked.lean`: `Summand.checkedSumcheck` (the loop, then the final check) and
  `Summand.zeroCheck` (the zero-check reduction, then the final check), with the same four
  security theorems;
- `ZeroCheck.lean`: `Summand.drawEqPoint`, the verifier move that draws the point `τ` of the `eq`
  weight, and `Summand.zeroCheckReduction` (`drawEqPoint`, then the loop over `eqWeighted`), with
  their completeness and round-by-round soundness (section 6, item 1);
- `FinalEval.lean`: the program `Summand.FinalEval` and the final check `FinalEval.finalCheck`
  (section 6, item 3).

The record also fixes what Sum-check leaves to functional commitments and to the compiler, and
how code-presented summands (BaseFold, FRI-Binius, WHIR, Blaze) and knowledge soundness extend
the design. Sections 1, 2 and 5 document existing code and quote it. Sections 3, 4 and 6 describe
intended work: their Lean blocks are intended, not existing. The exceptions are the parts of
section 6, items 1, 3 and 5, that name existing declarations. Section 6 of D13 described the
layout of #1719; this record supersedes that section and leaves the rest of D13 unchanged.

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

The legacy Spartan, now deleted, handled the second row by lifting plain Sum-check into the larger
statement with `liftContext`, and Binius keeps a separate
witness-mode Sum-check (`ArkLib/ProofSystem/Sumcheck/Structured.lean`) for the fourth row. Each
variant has its own definitions and proofs. This record gives Sum-check one presentation of the
summand, which covers the first three rows with one round, one loop and one set of security
theorems. The code instantiates the first row. It also has the `eq`-weighted and product
summands of section 6 and the step `drawEqPoint` that draws `τ` before Sum-check starts.
`Summand.zeroCheckReduction` (`ZeroCheck.lean`) composes that step with the Sum-check loop, and
`Summand.zeroCheck` (`Checked.lean`) runs the final check after the reduction. The record also names the extension that the fourth row needs (section 4).

## Decision

### 1. A summand is a polynomial computed from public data and oracle data

`ArkLib/ProofSystem/Sumcheck/Summand.lean` defines:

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

### 2. One round, one loop and one set of security theorems for every summand

`Summand.round` (`Round.lean`) is a `Choreo` script on the claim `(t, x)` with `k + 1` variables
left, written in the `protocol` notation of [D15](D15-protocol-notation.md):

```lean
def round (k : ℕ) :
    Choreo.OracleScript (R × S.Stmt (k + 1)) (S.Oracle (k + 1)) (R × S.Stmt k) (S.Oracle k)
      (roundProtocolSpec R deg) :=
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
transcript and holds by `rfl`.

**When the check runs.** The script places the check before the challenge line. This placement
means that the check reads only data fixed before `r` is drawn: the claim and `g`. It does not
mean that the verifier stops before the challenge. The projected verifier
`Choreo.oracleVerifier (S.round D k)` runs the whole interaction, including the draw of `r`, and
then evaluates its checks on the completed transcript (`OracleVerifier.run_eq`). The honest joint
run `Choreo.jointRun` also continues after a failed check and only records the failure in its
verdict. In the loop, a prover whose first check fails therefore still receives every later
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

`Summand.sumcheck` (`Loop.lean`) iterates the round with a `repeat downward` line, from `k`
variables left down to `0`. `S.sumcheck D (k + 1)` is `S.round D k` bound to `S.sumcheck D k` by
definition (`sumcheck_succ`). Since the rounds send their polynomials in the clear, the loop has no
round-message oracles. A query to the oracles of the final claim runs as queries of
`S.fixOracle r₁`, …, `S.fixOracle r_k` to the input oracles. The loop does not check its final
claim; `checkedSumcheck` does (see section 6, item 3). #1731 built the same rounds as a
`StageChain.Composed`, `Summand.chain`, with the theorems `provers_complete`, `chain_completeness`,
`chain_rbrSoundness`, `rbrStages_error_le` and `chain_soundness`. The loop replaced it; the test
`ArkLibTest/Interactive/Oracle/StageChainAppend.lean` keeps a stage-chain copy as a fixture.

The theorems hold for every summand `S`, with no hypothesis on it:

| Theorem | Statement |
|---|---|
| `round_completeness` | perfect completeness for every challenge oracle, stateful or stateless |
| `sumcheck_perfectlyComplete`, `sumcheck_completeness` | perfect completeness for every challenge oracle, stateful or stateless (`StatefulOracle`), every type `W` of prover state, and every invariant `inv` of the statement, oracle data and prover state that fixing a variable keeps (`IsFixInvariant`) |
| `sumcheck_completeness_top` | the case `W = Unit` and `inv = ⊤`: from a true claim the verifier accepts and the final claim is true |
| `round_rbrSoundnessUsing` | round-by-round soundness with error `deg / \|R\|` |
| `sumcheck_rbrSoundness`, `sumcheckRbrError_le` | round-by-round soundness with error at most `deg / \|R\|` at every challenge |
| `sumcheck_nonAdaptiveSoundness` | soundness with error `k * deg / \|R\|` |
| `sumcheck_rbrKnowledgeSoundness` | round-by-round knowledge soundness with `Unit` witnesses and the same errors |
| `oracleVerifier_sumcheck` | the verifier is the same for every type of prover state, and the soundness theorems above therefore hold for each |
| `eval_sumcheck_target`, `eval_sumcheck_succ_target`, `output_sumcheck_eq_of_verifyWith_eq_some` | the output claim: the target is `sumcheckTarget`, the last message at the last challenge after at least one round, and the accepted statement is `(sumcheckTarget R deg k t tr, S.fixStmts r x)` |
| `eval_sumcheck_checks`, `eval_sumcheck_checks_boolean` | the checks of the loop on every transcript: one `"sum"` check per round, in order. Round `i` checks its message `gᵢ` summed over `D` (for `D = ![0, 1]`, `gᵢ(0) + gᵢ(1)`) against the target of round `i`, which is `sumcheckRoundTargets`: the input target for the first round and `gᵢ₋₁(rᵢ₋₁)` after it (`sumcheckRoundTargets_zero`, `sumcheckRoundTargets_succ`) |

The soundness theorems assume that `R` is a finite integral domain (`IsDomain R`, `Fintype R`)
and that the loop draws its challenges uniformly (`Choreo.uniformDraw`, through
`SampleableType R`). The completeness theorems assume neither. The proofs are those of #1719 with
one rewrite by `poly_fix`.

### 3. Oracles are ideal in Sum-check; commitments and their binding belong to the compiler

In Sum-check, the oracle data `o` is the oracle itself: the verifier's queries return answers
computed from `o`. Sum-check's soundness is information-theoretic and needs no computational
assumption. A deployed argument replaces each input oracle by a commitment. That replacement is
the compiler's job, and its obligations are the compiler's theorem:

- **Functional commitments.** PR #1609 (open) defines `FunctionalCommitment ambient Data I`:
  `setup`, a non-interactive `commit` returning `(cm, aux)`, the protocol spec `openProtocolSpec q`
  of the opening protocol for each query `q` of the interface `I`, the honest opening `prover`, and
  the opening `verifier` on the statement `(pp, cm, r)` for a claimed answer `r`. Its security file
  states correctness and `FixedClaimBinding`. PR #1612 (open, stacked on #1609) adds joint function
  binding over a chained opening protocol (`FunctionBinding`). Extraction is planned. A polynomial
  commitment scheme for multilinear evaluation is a functional commitment whose interface `I` is
  evaluation.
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
  `oracleSummand`, a final check that follows the loop makes one query to the input oracle, at
  `(r₁, …, r_k)` (section 6, item 3). The compiled verifier therefore opens the input commitment
  once. The round messages are public (section 2), and the compiler commits to none of them.

Sum-check therefore has no `Wit` field, no binding hypothesis and no extractor. Its relations on
oracle data have the trivial witness `Unit`, and its knowledge soundness reduces to its soundness
(section 5).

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
witness. Under the hypotheses of `Summand.round_rbrSoundnessUsing` (a finite integral domain `R` and a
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

### 5. Knowledge soundness follows from soundness for these relations

A Sum-check relation on oracle data has the witness `Unit`: the claim `((t, x), o)` determines
whether it holds. For such statement-determined relations, round-by-round knowledge soundness
follows from round-by-round soundness with the same error, with the extractor that returns `()`.
`ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean` proves this lemma, and
`Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing` (`ArkLib/Interactive/Choreo/Knowledge.lean`) states
it for the verifier of a script:

```lean
theorem OracleVerifier.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing
    {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
    {inputLanguage : Set (StmtIn × inputOracles.Data)}
    {outputLanguage : Set (OracleVerifier.Output StmtOut outputOracles)}
    {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
    {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}
    (h : V.rbrSoundnessUsing inputLanguage outputLanguage draw ε) :
    V.rbrKnowledgeSoundnessUsing (WitIn := fun _ => Unit) (W := fun _ _ => Unit)
      (fun stmt _ => stmt ∈ inputLanguage) (fun _ _ out _ => out ∈ outputLanguage) draw ε
```

The constant extractor alone does not prove it. Round-by-round soundness bounds the challenges
only for inputs outside `L`, and knowledge soundness bounds them for every input. Given the state
function `F` of the soundness proof, the proof uses the knowledge state "`stmt ∈ L`, or `F` holds
at this prefix", with `Unit` witnesses and the root extractor that returns `()`. For a true input
the state is always true and no challenge makes it false. For a false input the state is `F`, and
the soundness bound applies.

Applied to `round_rbrSoundnessUsing` and composed with
`Choreo.rbrKnowledgeSoundness_repeatDown`, the lemma gives round-by-round knowledge
soundness of the loop (`sumcheck_rbrKnowledgeSoundness`) with the per-challenge errors that
`sumcheckRbrError_le` bounds. A knowledge-stage iterator such
as `StageChain.RbrKnowledgeStages.iterateDown` becomes useful only for a client with nontrivial
witnesses: `CodeSummand` (section 4) or a compiled argument (section 3).

### 6. Instances and follow-ups

Items 1, 3 and 5 describe existing code where they name declarations in
`ArkLib/ProofSystem/Sumcheck/`. The rest of this section is intended work.

1. **The `eq`-weighted summand.** Zero-checks and Spartan weight a summand `G` of degree `degG` by
   `eq(τ, ·)`. Since the factor `1 − τ₀` needs subtraction, the weighted summand is defined over a
   commutative ring. It has degree `degG + 1`, the statement `G.Stmt k × R × (Fin k → R)` with
   `G`'s statement, a scalar `c` and the remaining coordinates of `τ`, and the oracles and
   `fixOracle` of `G`. Its summand is `c · eq(τ, ·) · G.poly g o`, and
   `fixStmt r (g, c, τ) = (G.fixStmt r g, c · (τ₀ r + (1 − τ₀)(1 − r)), Fin.tail τ)`. This is
   `Summand.eqWeighted` with `eqWeighted_fixStmt` and `mem_eqWeighted_language`. Its weight is
   `CPoly.CMvPolynomial.eqPolynomial τ` (`ArkLib/ToCompPoly/Multivariate/Eq.lean`). Its
   `poly_fix` uses CompPoly's `CMvPolynomial.partialEvalFirst_mul`, and its degree bound uses
   `CPoly.degreeOf_mul_le`.
   The random choice of `τ` stays in the step before Sum-check, `Summand.drawEqPoint`
   (`ZeroCheck.lean`). It is one verifier move with a single challenge, a point `τ` of `R^k`. That
   step needs the Boolean domain `D = ![0, 1]`: it turns the claim that `G` vanishes on
   `{0, 1}^k` (`zeroCheckLanguage`) into the Sum-check claim `∑_{y} eq(τ, y) · G(y) = 0` with
   `c = 1` (`drawEqPoint_completeness`). The sum is the multilinear extension of `G` on the cube,
   evaluated at `τ`. If `G` is nonzero somewhere on the cube, a uniform `τ` makes the sum zero
   with probability at most `k / |R|`, for a finite integral domain `R` (Spartan, Lemma 4.3;
   `prob_mem_eqWeighted_language_le`). The step is a generator batch for the eq generator
   (`isGeneratorBatch_drawEqPoint`), and the eq generator's Schwartz–Zippel bound is the error of
   `τ` (`drawEqPoint_rbrSoundnessUsing`). Composing the step
   with the loop `G.eqWeighted.sumcheck ![0, 1] k` is `Summand.zeroCheckReduction`
   (`ZeroCheck.lean`), which outputs the final claim about `G.eqWeighted`. Running the final
   check after it is
   `G.zeroCheck E k` (`Checked.lean`), with soundness error `k / |R| + k * (deg + 1) / |R|`
   (`zeroCheckReduction_nonAdaptiveSoundness`, `zeroCheck_nonAdaptiveSoundness`). The rest of this item is intended, not existing. On
   another domain the Boolean weight fails: with one variable, `R = 𝔽₃` and `D = [0, 1, 2]`, the
   sum of `τ y + (1 − τ)(1 − y)` over `D` is `0` for every `τ`. There the weight is a product of
   the Lagrange basis polynomials of `D`, with degree `d − 1` in each variable. This construction
   needs the points `D 0, …, D (d − 1)` to be distinct when `R` is a field, and more generally
   their pairwise differences to be units of `R`. The code allows `D : Fin d → R` to list a point
   twice. Two equal points have no Lagrange basis polynomials that are `1` at one index and `0` at
   the other. A weighted summand over such a `D` therefore needs another weight or a deduplicated
   domain.
2. **Spartan's first Sum-check.** Here `G = Az · Bz − Cz`, which the port defines as
   `Spartan.residualSummand` in `ArkLib/ProofSystem/Spartan/FirstSumcheck.lean`
   ([D19](D19-spartan.md)). The oracles of `G` are the three matrix tables and the witness table
   (`Spartan.matrixOracle` and `Spartan.witnessOracle`). `Az`, `Bz` and `Cz` are not oracles. `G.poly` computes them by
   contracting the matrix tables with the assignment built from the public input and the witness,
   and `G.Stmt k` holds the public input. `G.fixOracle r` answers a query `(r_x, r_y)` to a matrix
   table with the query `(Fin.cons r r_x, r_y)` and passes witness queries through. This summand
   changes when its public statement changes, like the public summand in the tests.
3. **The final check.** The loop `S.sumcheck` outputs its final claim and does not check it. A
   summand need not allow a check by queries. For example, take a bundle whose data is a scalar
   `b` and which has no queries, let `poly x b` be the constant `b` at every arity, and let `fixOracle r` be the
   identity. This summand satisfies `poly_fix`, and two values of `b` give different true targets
   while every query program sees the same answers. Openings for this query interface cannot tell
   them apart either. A final check is therefore a capability in addition to `Summand`,
   `Summand.FinalEval` (`FinalEval.lean`):

   ```lean
   structure Summand.FinalEval (S : Summand R deg) : Type 1 where
     eval (x : S.Stmt 0) : Choreo.VerifierComp (.base (S.Oracle 0)) R
     eval_eq (x : S.Stmt 0) (o : (S.Oracle 0).Data) :
       (eval x).eval (c := .base (S.Oracle 0)) o = ([], (S.poly x o).val.eval Fin.elim0)
   ```

   An earlier sketch typed `eval x` as an `OracleComp (S.Oracle 0).spec R` and stated `eval_eq`
   through `simulateQ`. A `Choreo.VerifierComp` is the type of a `verifier runs` line, and its
   interpreter `VerifierComp.eval` runs under `#eval`. The programs `FinalEval.oracleSummand`
   (`eval ()` is the one query at the empty point), `FinalEval.recordChallenges`, `FinalEval.mul`
   and `FinalEval.eqWeighted` exist. The protocol block `E.finalCheck` runs `E.eval x` and checks
   the result against the target. It accepts exactly the claims of `S.language D 0`
   (`decisionOn_finalCheck`), and it is perfectly complete and sound with error `0`
   (`finalCheck_completeness`, `finalCheck_rbrSoundnessUsing`, `finalCheck_nonAdaptiveSoundness`).
   `Summand.checkedSumcheck` (`Checked.lean`) runs it after the loop. A program `eval` exists
   only if the constant `S.poly x o` depends on `o` only through the answers of the bundle. This is D10's extensionality criterion,
   applied to the final claim. Spartan's first Sum-check meets the criterion. A program for it is
   therefore possible, but ArkLib defines none. The deleted legacy function
   `Spartan.VirtualOracle.first` computed the final value from the original `τ`, the full row point
   and the original matrix tables. A program at arity zero would query each restricted matrix table
   at the empty row point and every Boolean column, query the witness table, and multiply the result
   by the accumulated scalar. It would make `2^{ℓ_n}` queries to each matrix table. Spartan instead has the prover send `Az(r)`, `Bz(r)` and `Cz(r)`, and
   checks them with its second Sum-check.
4. **Spartan's handoff and second Sum-check.** This item describes how the first Sum-check hands
   its final claim to Spartan's second Sum-check. The blocks `Spartan.rowValues` and
   `Spartan.batch`, the summand `Spartan.batchedSummand` and the final check
   `Spartan.batchedFinalEval` in `ArkLib/ProofSystem/Spartan/` implement it, and
   [D19](D19-spartan.md) records them. The background files under `ArkLib/ProofSystem/Spartan/`
   that the item cites fix the mathematics. The new blocks import the retained ones:
   `Algebra/Realization`, `Batching/Relation`, and `Evaluation/Relation` through
   `Batching/Relation`. They import nothing from the deleted legacy reductions. Write
   `ℓ_m` and `ℓ_n` for the
   numbers of row and column variables, `M_A`, `M_B` and `M_C` for the multilinear extensions of the
   matrices, `Z` for the multilinear extension of the assignment built from the public input `x` and
   the witness, and `ρ_A`, `ρ_B`, `ρ_C` for the batching coefficients. The domain is `D = ![0, 1]`.

   - **The first chain's final claim.** The first chain runs the `eq`-weighted summand of item 1
     with `G` of item 2 (`Spartan.residualSummand`) and degree `3` over the `ℓ_m` row variables,
     from the claim with target `0`, scalar `c = 1` and point `τ`. Its final claim has a target
     `t`, the public input, and the scalar `c = eq(τ, r_x)`, where `r_x` lists the row challenges
     in draw order (`Spartan.fixStmts_eqWeighted_residualSummand`). Its oracles are the
     row-restricted matrix tables, which answer a column query `y` with the query `(r_x, y)` to
     the original tables (`Spartan.matrixOracle_answer_restrictOracle`), and the original
     witness table (`Spartan.restrictOracle_snd`). No later stage needs `r_x` itself: the
     restricted tables route each query to it. Spartan therefore does not use
     `recordChallenges`.
   - **The evaluation step** (`Spartan.rowValues`). The prover sends the three row values `v_A`,
     `v_B`, `v_C` in the clear, and the verifier checks `eq(τ, r_x) · (v_A v_B − v_C) = t`
     (`Spartan.eval_rowValues`; background: `Spartan.Evaluation.check`). The check
     keeps the factor `eq(τ, r_x)` also when it is zero. The output claim states that each `v_i`
     is the value of the `i`-th row product at `r_x` (`Spartan.rowValuesLanguage`). The check
     alone does not establish this claim, and the step draws no challenge. If the input claim is
     false and the check passes, some `v_i` is wrong, which makes the output claim false
     (`Spartan.rowValues_rbrSoundness`, with error `0`).
   - **Batching** (`Spartan.batch`). After the prover has sent the three values, the verifier
     draws `ρ_A`, `ρ_B`, `ρ_C` independently and uniformly, and the new target is
     `Spartan.batchedValue ρ v`, the left-associated sum `ρ_A v_A + ρ_B v_B + ρ_C v_C`
     (`Spartan.batchedValue_eq_sum` writes it as `∑ᵢ ρᵢ vᵢ`). If some `v_i` is wrong, the two
     vectors differ, and over a finite field their batched values agree with probability
     exactly `1 / |R|` (`Spartan.prob_batchedValue_eq`, a sharpening of the upper bound in Spartan,
     Lemma 5.1). The step is a generator batch for the independent generator, with error vector the
     difference between the claimed and the true row values (`Spartan.isGeneratorBatch_batch`).
     `Spartan.batch_rbrSoundnessUsing` charges the error `1 / |R|` to the challenge `ρ`. This loss is
     separate from the Sum-check errors. Background: `Spartan.Batching.outputRelation_iff_collision`
     states the same collision event for the relations in
     `ArkLib/ProofSystem/Spartan/Batching/Relation.lean`.
   - **The second summand** (`Spartan.batchedSummand`). Over the `ℓ_n` column variables, the
     second chain proves `∑_{y} (∑ᵢ ρᵢ M_i(r_x, y)) · Z(y) = ∑ᵢ ρᵢ vᵢ`
     (`Spartan.mem_language_batchedSummand_iff`). For the true row values the left side equals
     the right side (`Spartan.mem_language_batchedSummand_rowValues`). The summand is a product
     of two multilinear polynomials and has individual degree at most two
     (`Spartan.degreeOf_batchedPoly_le`). The fields are as follows.
     - The oracles at every arity are the row-restricted matrix tables and the original witness
       table, the final oracles of the first chain (`Spartan.batchedSummand_oracle`).
     - The statement holds the public input, the coefficients `ρ` and the list of column
       challenges drawn so far, with the invariant that its length plus the number of variables
       left is `ℓ_n`.
     - `poly` restricts the batched column table and the assignment table to that list
       (`Spartan.batchedPoly`, `Spartan.restrictTable`).
     - `fixStmt r` appends `r` to the list (`Spartan.batchedSummand_fixStmt`). After the whole
       chain the list is the column challenges in draw order
       (`Spartan.fixStmts_batchedSummand`).
     - `fixOracle r` is `OracleMap.id`: fixing a column variable leaves the oracles as they are
       (`Spartan.fixOracles_batchedSummand_f`).

     The present `Summand` structure expresses this choice without a new field.
   - **The terminal check** (`Spartan.batchedFinalEval`). The final claim of the second chain has
     a target `e` and the list of the `ℓ_n` column challenges. The verifier forms the full column
     point `r_y = columnPoint pre Fin.elim0` from the list (`Spartan.columnPoint`). It queries
     each restricted matrix table once at `(Fin.elim0, r_y)`, which queries the original table at
     `(r_x, r_y)`, and queries the witness table once at
     `Spartan.Realization.witnessPoint pp r_y`, the witness coordinates of `r_y`. It computes
     `(∑ᵢ ρᵢ M_i(r_x, r_y)) · Z(r_y)` from these four answers, `ρ`, `r_y` and the public input
     (`Spartan.terminalValue`, with `Spartan.Realization.assignmentEval`), and compares the result
     with `e` (`Spartan.mem_language_zero_batchedSummand_iff`). This is a `Summand.FinalEval`
     program for the second summand (item 3). Background: `Spartan.Realization.terminalValue`
     computes the same value.

   The two chains add `3 ℓ_m / |R|` and `2 ℓ_n / |R|`. With the zero-check's `ℓ_m / |R|` and
   batching's `1 / |R|`, the total is the ledger `(4 ℓ_m + 2 ℓ_n + 1) / |R|`
   (`Spartan.totalError`, `Spartan.error_ledger`). The summands `Spartan.residualSummand` and
   `Spartan.batchedSummand` prove their degree bounds and `poly_fix`. The block `Spartan.spartan`
   composes the stages into one protocol, and its errors sum to this ledger along every path
   (`Spartan.sum_spartanError_le`, [D19](D19-spartan.md)).
5. **The product summand.** GKR and HyperPlonk multiply summands, and so does the `m · t` summand
   of `Structured.lean`, whose committed factor `t` also needs section 4. The product of summands
   `S₁` and `S₂` with degrees `deg₁` and `deg₂` has degree `deg₁ + deg₂` and the statement
   `S₁.Stmt k × S₂.Stmt k`. If the factors have independent oracles, the product uses the bundle
   `(S₁.Oracle k).sum (S₂.Oracle k)` and fixes it with `OracleMap.par`. This is `Summand.mul`,
   with `mem_mul_language`. It uses the same two CompPoly lemmas as item 1. Intended, not
   existing: if the factors share oracles, as the wiring and layer polynomials of GKR do, the
   product uses one bundle and fixes that agree on it.
6. **Out of scope.** Hachi's Sum-check (`ArkLib/Commitments/Functional/Hachi/Sumcheck/`) proves
   vector claims with special soundness. LogUp and other lookup arguments sum fractions. Neither
   fits a scalar summand, and neither is planned here.

## Alternatives considered

1. **Plain Sum-check lifted by `liftContext`.** Each consumer would map its statement to a plain
   claim about one oracle and lift plain Sum-check through a context lens, as the
   deleted legacy Spartan did. Since the summand of Spartan is not an input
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
   `Structured.lean`, and was the state of the deleted legacy Spartan Sum-checks. It repeats the security proofs, which
   `poly_fix` makes generic.
5. **The round message as an oracle.** #1719 sent `g` as an oracle message (`sendOracle`), and
   its verifier queried `g` at the `d` points of `D` and at `r`. The soundness argument is the
   same, but a compiler would have to commit to every round message and prove its degree bound and
   its answers. Section 2 gives the reasons for the public message.

## Consequences

- **API change from #1719.** `Sumcheck.Relative.round deg D k t` becomes
  `(oracleSummand R deg).round D k (t, ())`, `chain D k` becomes `(oracleSummand R deg).chain D k`,
  and claims carry their public statement: the input `((t, ()), f)` replaces `(t, f)`. The
  summand-independent definitions keep their names in `Basic.lean`.
- **Security for every summand.** A new summand proves `poly_fix` and gets completeness,
  round-by-round soundness and soundness from section 2.
- **Tests.** `ArkLibTest/ProofSystem/Sumcheck/Summand.lean` runs the two-round loop over
  `oracleSummand`, over its `recordChallenges`, over a public summand whose statement is the
  polynomial, and over a mixed summand `s · f` with a public scale `s` and the oracle `f`. It
  checks that the final statement lists the challenges `[3, 5]` in the second case and is the
  constant `2` in the third. In the fourth case it checks the final claim `4`, and that the same
  target is rejected when either the scale or the oracle polynomial changes.
- **Commitments stay outside Sum-check.** The functional commitment PRs #1609 and #1612 and a
  later BCS compiler need no change to `Summand`, its round or its chain. The compiled statement
  needs what section 3 lists: the compiled relation with its handle-validity condition and doc
  04's security transfer.

## Open points

1. **Relation to `indexedVerifier`** (carried over from D13; closed). A PR of 2026-12-10 removed
   `indexedVerifier` with the rest of the old interaction-layer Sumcheck, so
   the Sum-check needs no relation to it.
2. **The interface of `CodeSummand`** (section 4), to be fixed against Binary BaseFold or WHIR:
   the distance and radius of `Near` at each stage, the list bound, the form of the reflection
   theorem, and whether the language is existential or a promise.
3. **The CompPoly lemmas** `partialEvalFirst_mul` and `degreeOf_mul_le` (section 6, items 1
   and 5).
4. **The compiled statement.** Once a functional BCS compiler exists, state the compiled
   Sum-check argument over a summand: its relation (doc 04's `ComProblem` with
   `RealizesHandles`, or a relation about coherent answers) and the error that doc 04's security
   transfer gives.
