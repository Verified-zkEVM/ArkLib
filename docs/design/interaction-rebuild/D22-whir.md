# D22. The WHIR family: evaluable codes, stages and compositions

**Status:** Decided: the design choices of section 9 are settled. PRs 1, 2, 4 and 8 of section 8
are merged (#1802, #1817, #1816 and #1818). A stack of open pull requests adds the stage library of
section 4 (#1824), the candidate-list invariant and the stage lemmas of section 5 (#1826 and
#1828), the generic level protocol and its security (#1831), and the ACFY24 and binary-affine
instances (#1832 and #1833).
**Implemented by:** PR 1 of section 8 for section 3; PRs 2 to 11 of section 8 for the rest.
**Scope:** One formalization of WHIR (ACFY24, Construction 5.1) on the interaction layer that also
states the variants deployed in practice: prime-field WHIR over a plain monomial basis, binary-field
WHIR over the novel basis, affine folds with overflow, and Ligerito. The record fixes the data
layer (evaluable codes, weights, linear claims), the transcript layer (a library of stage
scripts) and the security layer (one invariant, one lemma per stage, one theorem per
composition).

The names of section 3 exist in `ArkLib/ProofSystem/Whir/` as of PR 1. Every other Lean block
and name in this record is intended, not existing, except names on `main` (`9863da872b`), which
are cited with their files. Facts about systems outside ArkLib come from a survey
written for this record that is not in the repository. Its research subagents read the pinned
sources of the systems named below; their file and line citations were not all reopened.

## 1. Goal

ArkLib should state each deployed WHIR verifier as it runs, with its messages, challenges and
checks in the order the code sends them, and prove its round-by-round knowledge soundness natively
on the interaction layer. One proof per stage should cover every system that uses the stage.
The main theorem of each instance should read like the instance's own security statement.

## 2. What varies across systems

The survey read the reference WHIR crate (`worldfnd/whir`), Plonky3's `p3-whir` (prime and
Boolean), OpenVM v2 (SWIRL), Pico 3, Ziren 2, SP1, LambdaVM, Airbender's release candidate,
ProveKit, leanVM, Flock, Ligerito and its implementations, and the BitZ papers and prototypes.
All of them fold `2 ^ k` rows of an interleaved word by `k` Sum-check rounds, commit the folded
message on a new domain, and turn reads of the old word into linear claims on the new message.
They differ in these parameters.

| Axis | Options seen |
|---|---|
| Evaluable code | multilinear on the power curve; monomial; novel basis; other linear codes |
| Out-of-domain sample basis | the basis of the column reads, or a different one |
| First word | one table; base-to-extension embedding; stacked, jagged or concatenated |
| Round message | the scalar WHIR pair `(a, b)` or a D21 Sum-check codec (section 9, decision 10) |
| Fold | scalar; affine with a degree overflow; levels with `k = 0` |
| Out-of-domain samples | none; one block of samples, then the answers; alternating |
| Query positions | i.i.d. with repeats; deduplicated; uniform subset; stratified; all |
| Prover reply before batching | none; expected symbols; an introductory quadratic |
| Batching | powers of one challenge; independent coefficients; an equality tensor |
| Final queries | each checked, or one random combination checked |
| Final residual | direct sum; a tail Sum-check; a deferred weight returned to the caller |

ACFY24, OpenVM and Pico encode by the multilinear extension on the power curve. The reference
crate, Plonky3, SP1, Ziren and ProveKit use plain monomial coefficients. leanVM, Flock and
Plonky3's Boolean variant use the novel basis over a binary field, and Ligerito admits other
linear codes. Plonky3 samples out of domain with the multilinear extension on the power curve
while its column reads use coefficients. Stacked and jagged first words, and concatenated roots,
are read at one index.
The affine folds with overflow come from binary-field consumers. Ligerito has no out-of-domain
samples (unique decoding) and replies with the expected symbols; Flock replies with an
introductory quadratic. Small domains are queried by full enumeration. An equality tensor batches
over query ordinals, and the batching seed is drawn before, with, or after the positions.

The main difference is transcript order, not algebra. A single code-switch script with a choice of
seed layout cannot express OpenVM, Ziren, Flock, LambdaVM or Plonky3.

## 3. Data layer (PR 1)

A level has `k` row bits and `c` message bits. Its message is `m : Fin (2 ^ (k + c)) → F`, and
the row bits are the lowest `k` bits of the index. Bits are little-endian, as in Spartan's
`Realization.tableEval`, and fixing the lowest variable to `a` sends `T` to
`j ↦ (1 - a) T(2j) + a T(2j+1)`, as `foldStep` in BinaryBasefold.

The core keeps the row bits lowest. A system with another row layout (contiguous coefficient
blocks, prefix or suffix layouts) is stated through a reindexing of the message and the weight
table together, with a proved invariance of the inner product, applied per level outside the core
definitions. Changing only a weight evaluator cannot do this: for `[a, b, c, d]` with one row
bit, contiguous blocks give the rows `[a, b]` and `[c, d]`, while `rows` gives `[a, c]` and
`[b, d]`, so the committed words differ.

- **`EvaluableWeight F n`**: a table with an executable evaluator equal to its multilinear
  extension. Constructors: equality weights `eq z`, power-point weights `powEq ζ`, dense tables,
  sums, scalar multiples and partial evaluation of the lowest variable (`partialEvalLow`).
  When a level widens a row, `zeroExtend` multiplies the original evaluator by the equality
  kernel at zero on the added bits. To recover the low part, `restrictLow` sets the higher
  bits to zero. Each operation calls the original evaluator once per point.
  The verifier computes `evalInner` by calling `eval` at the Boolean points of the remaining
  message. `LinearClaim.evalHolds_iff` proves that this check agrees with the table sum in
  `LinearClaim.Holds`. The cost of each call depends on the weight constructor.
- **`EvaluableCode F c ι`**: a column weight per position. Its encoder is
  `enc m x = ⟪colWeight x, m⟫`, so the verifier evaluates every column functional it needs.
- **`ProductEncoding`**: `enc m x = ∑ w, m w ∏ l, b (w_l) l (dom x)` with
  `b e l = coeff l e 0 + coeff l e 1 · P_l`, `P_l` of degree exactly `2 ^ l` and `coeff l`
  invertible. Its range is `ReedSolomon.code dom (2 ^ c)`, so every Reed–Solomon, Johnson and
  proximity-gap result on `main` applies to its codewords. Given the bit factors `b e l y`, the
  weight at a point `y` evaluates in `O(c)` further field operations; the bit factors cost what
  the evaluators of `P_l` cost. Three instances:

  | Instance | `P_l` | `b 0`, `b 1` | Encoding |
  |---|---|---|---|
  | `powMultilinear` | `X ^ 2 ^ l` | `1 - P_l`, `P_l` | multilinear extension at `(x, x², x⁴, …)` |
  | `monomial` | `X ^ 2 ^ l` | `1`, `P_l` | `∑ w, m w · x ^ w` |
  | `novelBasis` | subspace polynomial `Ŵ_l` | `1`, `P_l` | novel-basis evaluation of `m` |

  The `novelBasis` statement is novel-basis evaluation at each point, on any domain over any
  field in which the basis is independent. On the subspace domains of a binary field, CompPoly's
  additive NTT (`network_ntt`, with `novelEval_pad` for extra rows) computes these values.
  Linking that algorithm to the encoder is a later step.
- **Out-of-domain values**: `ProductEncoding.evalAt E m y` is the value at `y` of the message
  polynomial of `m`. In general it is not a function of the codeword: on a domain of fewer than
  `2 ^ c` points two messages can have the same codeword and different values at `y`. The
  candidate list of section 5 is a list of messages, so it needs an injective encoder. A product
  encoding is injective when `2 ^ c ≤ Fintype.card ι` (`ProductEncoding.enc_injective`, from
  `range_enc` and rank-nullity).
- **Interleaved words**: `interleavedWord C k m x u = enc (row u of m) x`. Reading the folded
  column at `x` gives the encoding of the folded message at `x`
  (`foldColumn_interleavedWord`). This is the identity that turns column reads into linear
  claims.
- **`LinearClaim`**: a weight and a value, with combination and its error identity.
- **Read-back to ACFY24**: on a smooth domain of size `2 ^ n` with `c ≤ n`, for a linear
  weight, ACFY24's constrained Reed–Solomon code (`ReedSolomon.constrainedCode`,
  `ArkLib/Data/CodingTheory/ReedSolomon/Constrained.lean`) is the set of `powMultilinear` encodings
  whose message satisfies the claim. Without `c ≤ n` the domain can be too small to determine the
  message, and the equivalence fails.

ACFY24's Construction 5.1 commits one Reed–Solomon word and folds it on fibers. It enters through a
fiber chart, an `OracleMap` from a word on `L` to the interleaved word on `L ^ (2 ^ k)` (PR 6). On
the fiber over `z = x ^ (2 ^ k)` the chart interpolates the polynomial of degree below `2 ^ k` and
returns the Boolean table of its multilinear form, so folding the chart's column is the paper's
fold. For `k = 0` the chart is the identity.

General weights with a degree in the claimed value (ACFY24's `ŵ`) and masked claims for zero
knowledge are later extensions.

## 4. Transcript layer

Each stage is an `OracleScript` in D15's `protocol` notation. Its statement type records the
public data needed at that point. The oracle bundle and prover witness are separate arguments.
A completeness invariant can depend on the input statement, the oracle data and the witness.

| Stage | Moves | Statement change |
|---|---|---|
| `foldRound` | Pre-challenge, message, challenge | Update the claim and history in `FoldStmt`. |
| `foldLoop` | Repeat with `repeatDown` | Remove one row bit per round. |
| `commit` | Oracle message | Keep the statement and add the word to the oracles. |
| `commitOverflow` | Oracle and clear messages | Commit the low part and publish the high part. |
| `oodStep`, `oodBlock`, `oodSeq` | One draw, a block or a loop | Append the answer claims. |
| `positions` | Challenge | Pair the input with the ordered list of positions. |
| `reply` | Message | Pair the positions with the announced symbols. |
| `readColumns` | Queries and checks | Append one claim per position to `ReadStmt.claims`. |
| `batchSeed` | Challenge | Combine the indexed claims into one. |
| `finalMessage` | Message | Pair the input statement with the public message. |
| `finalCheck`, `finalCheckBatched*` | Check, optionally with a seed | Return the checked message. |
| `tail` | Sum-check rounds | Reduce the target and summand to the zero-variable case. |
| `terminal` | Local check in direct mode | Return the claim and message. |

Two statement maps let callers pass a list to `batchSeed`. For a schedule of arity `t`,
`batchSeedOfList B` logs `"batch arity"` before running `batchSeed B`. The verifier rejects
lists longer than `t`. For shorter lists, `LinearClaim.nth` supplies zero claims at the unused
indices. For a fixed list `cls`, `batchSeedFor B cls` passes `cls.get` to `batchSeed (B cls.length)`
without padding. Neither map adds a transcript move.

The batched closing stage passes the full list to `finalCheckBatchedOfList B`, which logs
`"final arity"` before `"combined claim"`. Both list stages use the original list in the input
relation. A bad seed requires a passing arity check, since an oversized list cannot be accepted.

Every `foldRound` has a pre-challenge node because `FoldingRound` (#1817) gives every round
one. Only the equal-degree affine fold draws a nontrivial pre-challenge. For the scalar and
affine folds `PreChal = PUnit`. This adds one verifier move per round to Construction 5.1 and
leanVM, with zero error under the fixed-pre-challenge bound. Making the node optional requires
a change to `FoldingRound`. The reply stage covers expected symbols. The introductory quadratic
belongs to the planned Flock instance in PR 9.

In an ordinary level, `levelStep` folds, commits, samples out of domain, draws positions,
optionally receives a reply, reads columns and finally draws the batching seed. Three adapters
connect the different statements.

* `oodStage` starts a `ReadStmt` with the fold history and the folded claim. Each sample adds
  one claim per answer index. The sequential variant uses `repeatUp`.
* `replyStage` keeps the history and pending claims and sets the positions and optional expected
  symbols. The read checks the history length and any announced symbols.
  `readColumns_perfectlyComplete` preserves all three fields and gives the exact new claim count.
* `batchStage` checks the fixed arity or chooses a schedule at the actual count. It returns the
  combined claim with the new word as the sole oracle.

Ordinary and overflow levels select a `BatchMode`. In `.exact B` the verifier checks that the
number of claims equals the arity of `B`. In `.ofList B` the level passes the full list to
`batchSeedOfList B`. In `.count schedules` it selects the schedule at the actual count. All three
modes map the claims into the indexed input of `batchSeed`. The old folding history stays with
the working row when an overflow level commits its low part.

Both the overflow and closing stages use `LinearClaim.correct` to subtract the high coefficients'
contribution. The overflow stage uses the transmitted high entries. The closing stage restores
the implicit zeros before correction. `CloseSpec.correct_rejoin` proves that the two calculations
agree for every transmitted row.

A direct closing check evaluates each claim through `eval`. A batched check carries its own seed
type, arity and schedule and evaluates one combined claim. The optional Sum-check uses the field's
equality decision and requires a field sampler only in the Sum-check branch. In deferred terminal
mode the verifier returns the remaining claim and message for the caller to check.

Construction 5.1 draws positions and the seed together and reads columns in the decision phase.
The ordinary level separates the draws and reads between them. `levelStepDeferredRead_decision`
compares the two orders for an ordinary level, and `ACFY24.deferredWhir_decision` covers the
ACFY24 instance. Neither theorem covers the generic split or closing transition. The position
draw uses the folded domain of the old word, which can differ from the next commitment domain.

## 5. Security layer

At a level boundary, `wordRel` requires the extracted message to satisfy the running claim and
to agree with the committed word on enough whole columns. The candidate list contains messages.
For a product encoding, `ListBoundCert.card_candidates_le` bounds its size by unique decoding
or by the Johnson bound. Each backward fold can lose `R.loss` agreeing columns.

The stage interface includes the input and output relations, a knowledge state function with
an executable extractor, a read-back lemma and a local error bound. A bad-event tree specifies
which challenges can invalidate a backward step. The standalone round-by-round theorems expose
the resulting bounds. The level proofs compose the state functions with
`bindKnowledgeStateFunction`, retaining the extractors.

* `levelStepKnowledgeStateFunction` joins `levelFoldKnowledgeStateFunction`,
  `commitKnowledgeStateFunction` and the ordinary read phase. The fold uses
  `foldLoopKnowledgeStateFunction`. Each round bounds exceptional challenges and the chance
  that a false claim passes for any candidate.
* `readPhaseKnowledgeStateFunction` joins `oodStageKnowledgeStateFunction`,
  `positionsKnowledgeStateFunction`, `replyStageKnowledgeStateFunction`, the column proof
  and `batchStageKnowledgeStateFunction`. Only the sample output and position input allow
  `MultiCandidate`. Two candidates satisfying all sample claims imply a collision. With no
  samples the list bound must be at most one. The position output requires an actual candidate
  agreeing at the sampled positions. A unique far candidate incurs the sampler's miss bound.
  The ordinary column proof uses `readColumnsKnowledgeStateFunction`. By
  `readOutRel_eq_batchInRel`, the candidate must satisfy all pending claims before batching.
  The batching bound sums the zero-evasion error over candidates with reachable error vectors.
* `overflowStepKnowledgeStateFunction` composes padding, supported folds and the buffer
  restriction with `commitOverflowKnowledgeStateFunction` and
  `overflowSuffixKnowledgeStateFunction`. The suffix uses the same read phase with
  `overflowReadKnowledgeStateFunction` to subtract the public high part from each column.
* `closeStageKnowledgeStateFunction` composes padding, supported folds, publication of the
  supported coefficients and `closeSuffixKnowledgeStateFunction`. The suffix checks sampled
  columns against the public message. `closeEndKnowledgeStateFunction` handles the optional
  Sum-check tail and the direct or deferred terminal claim.

`whirLevelsKnowledgeStateFunction` joins the ordinary and split transitions.
`whirKnowledgeStateFunction` attaches the close. The local bounds combine with `combineDraw`
and the loop error functions in `whir_rbrKnowledgeSoundness`. The extractor works backwards
from the published coefficients through the folds.
`whirKnowledgeStateFunction_extractAlong` identifies it with `whirExtract`. The proximity-gap
bounds are hypotheses or per-instance certificates. No instance assumes the general capacity
conjecture.

## 6. Outside the opening

- **Ring switching** is one parametrized reduction before WHIR. Diamond–Posen, Binius, binius64,
  leanVM, Flock and Plonky3's bit openings differ only in the random map the verifier draws, and
  the error follows from that map. Its output is a weighted claim on the already committed table,
  which is WHIR's input. ArkLib has ring switching on the legacy layer
  (`ArkLib/ProofSystem/RingSwitching/`); the algebra ports and the security is proved natively.
- **BitZ** reduces a ring claim to a binary-field claim on the same packed oracle and composes
  before the opening the same way.
- **Prime fields** need no ring switch: extension challenges over base-field data are an embedding
  of the first word.

## 7. Siblings

STIR (quotient transition), FRI and BaseFold (linked query paths, already on `main`), zero-knowledge
WHIR (persistent mask claims) and interleaved column tests (Ligero, Vortex) are separate protocols.
They can share the data layer of section 3.

## 8. PR plan

| PR | Content | Depends on |
|---|---|---|
| 1 | Data layer of section 3 with runtime tests (#1802) | `main` |
| 2 | Folding rounds with their security properties: scalar and two affine forms with overflow | 1 |
| 3 | Stage library of section 4 with `eval_*` lemmas and completeness | 2 |
| 4 | Out-of-domain collision bounds, sampler miss bounds, batching zero evasion | 1 |
| 5 | Candidate-list invariant and stage lemmas | 3, 4 |
| 6 | Instances: ACFY24 with the fiber chart, and a generic binary-affine instance | 5 |
| 7 | Ring switching on the interaction layer | 1 |
| 8 | Affine mutual-correlated-agreement bound with a free threshold | `main` |
| 9 | Further instances: Plonky3, the reference crate, OpenVM and Pico, Ligerito and Flock | 5 |
| 10 | Current leanVM: plain WHIR over the novel basis, at leanVM `c2ca69cb` | 5 |
| 11 | Plonky3's Boolean `p3-whir`, at Plonky3 `2aa7885e` | 5 |

**ACFY24 follow-up to PR 6 (#1832).** The current round-by-round knowledge soundness theorem
covers the eager interleaved verifier. Two extensions remain.

- Prove round-by-round knowledge soundness for `ACFY24.deferredWhir`, the script in paper order.
  At each level the verifier draws the positions and batching seed in one challenge. Bound
  its error by the sum of the miss and batching errors.
- Define a public oracle verifier that takes smooth input and commitment words and runs the
  paper-order script. Route its queries through the fiber chart, prove perfect completeness
  and transfer knowledge soundness through the chart bijection.

The binary-affine instance of PR 6 (#1833) is WHIR over a binary field with the affine folds of
CWYZ26 and the novel basis of LCH14. It is not a model of a deployed system. The closest
deployed system is the earlier affine leanVM at commit `c2212e53be`. The instance matches it in
the fold (four scalars, then `(α, β)`), the interleaved lanes, the rate per level, the absence
of an initial Sum-check and the batching powers. It differs from it in seven points:

- the instance commits the whole folded message, while leanVM sends its high part in the clear;
- the instance samples out of domain at one field point in the novel basis by default, while
  leanVM samples the multilinear extension at a point of `E ^ μ` (a level of the instance can
  choose that multilinear sample);
- the instance has no Sum-check tail;
- the instance draws the positions and the batching seed `λ` as two moves and reads the
  columns between them, while leanVM draws both before the reads;
- the instance uses one field, while leanVM uses a base field `K` and an extension `E`;
- the instance does not reindex the bit order (section 9, decision 9);
- every affine round of the instance has the extra `PUnit` pre-challenge node (section 4).

The two binary-field deliverables that model deployed systems are separate items, each pinned to
the commit it targets:

- **Current leanVM (PR 10).** leanVM #1160 (commit
  `c2ca69cbaea2166008c0d869fe8e6061153d3adb`, 13 December 2026) replaced the affine fold by plain
  WHIR: each fold is a degree-two Sum-check round, the field is a cubic extension with
  `|E| = 2 ^ 192`, no high part is sent, and only the query grind remains. Its instance is the
  scalar fold over the novel basis.
- **Plonky3's Boolean `p3-whir` (PR 11).** The second binary-field system of #1753 is the
  Boolean variant of `p3-whir` at Plonky3 commit `2aa7885e496e43658acfec9f448113e923a7c394`
  (26 October 2026), the latest commit that changes `whir/` as of 15 December 2026.

A claim about a deployed system names the commit it targets.

In PR 6 the index-based fold of #1669 (`foldAtPointRec`, by Julian Sutherland, František Silváši
and Dom Henderson) becomes the query algorithm of the fiber chart: `ProximityGap.butterfly`, next
to `ProximityGap.iteratedFoldWord`. The ACFY24 instance also follows the Construction 5.1 schedule
of #1669. `ProximityGap/Folding.lean` and the three ACFY24 instance files credit the three
authors on their `Authors:` lines, and the squash commit of the ACFY24 pull request lists them as
`Co-authored-by:`. Each instance in PRs 6, 9, 10 and 11 proves that its rescheduled reads, if
any, give the same transcript and decision as the specified order (section 4), and keeps its
folded query domain separate from its next commitment domain.

Issue #1753 maps onto this plan: its foldable-code items become evaluable codes and folding
rounds, its linear constraint items PR 1, its out-of-domain and batching items PR 4, its
protocol items PRs 3 to 6, and its binary-field deployments PRs 10 and 11. The deployment
description in #1753 predates the switch of leanVM to plain WHIR.

## 9. Design decisions

1. **Levels.** A level is a row-interleaved word over an `EvaluableCode`. The three Reed–Solomon
   product encodings of section 3 are the instances. Construction 5.1 enters through the fiber
   chart. Other linear codes fit the interface, and no instance of one is planned here.
2. **Folds.** A folding round is a parameter with security properties (completeness identity,
   `ClaimSoundness`, `RowDegreeBound`, `NonExceptionalWitnessLift`, mutual-correlated-agreement
   bound). Instances: the scalar fold and two affine folds with overflow. A fold with overflow
   drops no coefficient while the rows satisfy `RowsSupportLT`; the monomial basis uses the shift
   `MulX.monomial`.

   **Overflow padding.** `OverflowSpec.padding` defaults to `.randomized`. The affine folds
   can fail the partial-width `SupportedLift` premise of `.direct`. Only `.randomized` asks
   for the full-width lift that these folds satisfy. Before folding, the verifier draws a seed
   to batch the input claim with one zero constraint for each of the `N` padding coordinates.
   The powers schedule gives error `N / |F|` per candidate. The level charges
   `batchError L.padBatch P.padList` once. No current instance uses an overflow transition.
3. **Claims.** Claims are linear, with executable weights, and a final weight can be returned to
   the caller instead of evaluated. For linear weights, ACFY24's constrained code is read back
   exactly on smooth domains of size `2 ^ n` with `c ≤ n` (section 3). No surveyed system uses a weight that is nonlinear in the claimed value,
   so this plan does not formalize one.
4. **Decoding regime.** Security proofs use Johnson-bound list decoding from the first security
   PR. Unique decoding is the case of list size 1.
5. **Transcripts.** A library of stage scripts with one invariant. Each system is a composition
   of stages, not a choice of options in one script.
6. **Batching.** Each batching schedule is an explicit parameter (which power or coefficient
   multiplies which claim, and when the seed is drawn) with its own zero-evasion proof over the
   errors a prover can reach.
7. **Boundary.** WHIR starts from one weighted claim on one first word, which may be virtual (an
   `OracleMap` of committed oracles, as in batched FRI). Ring switching, BitZ, base-to-extension
   embeddings, stacking and claim batching are reductions before it.
8. **Exactness.** Each instance models its verifier's transcript as the code runs it: stage
   order, samplers and coefficients. One exception is the pre-challenge node of every folding
   round (section 4): it is a `PUnit` move for the scalar and affine folds, with error zero, until
   `FoldingRound` makes the pre-challenge optional. Where a stage reads columns at a different
   point than the paper or the code, the instance states it as a rescheduling and proves that the
   transcript and the decision agree. The folded query domain stays separate from the next
   commitment domain. Hashing, nonce placement and grinding stay in the Fiat–Shamir compiler.
9. **Bit order.** Row bits are the lowest bits and are folded first. A system with another
   row layout (contiguous coefficient blocks, prefix or suffix layouts) is stated through a
   reindexing of the message and the weight table together, with a proved invariance of the
   inner product, applied per level outside the core definitions (section 3).
10. **Sum-check rounds.** The scalar WHIR round keeps its own wire pair `(a, b)`. For each claim
    `σ`, `Whir.scalarMsgEquivOmitCoeffOne` maps these pairs bijectively to D21's `omitCoeff 1`
    messages `(a, σ - b)`. `Whir.scalarFoldValue_eq_omitCoeff_one` proves that the Boolean
    decoder's polynomial evaluates to the WHIR fold value at every challenge. The tail
    stage uses `Sumcheck.Summand.sumcheckWith` with the D21 codec chosen by each instance.
