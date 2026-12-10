# D17. FRI as `Choreo` scripts

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** #1737 (scripts and completeness), the soundness PR that follows it, and
batched FRI (section 8) on the branch `feat/batched-fri`, which has no PR yet.
**Scope:** FRI written in the `protocol` notation (D15), its composition as a `StageChain` (D13),
its completeness and its soundness, in the folder `ArkLib/ProofSystem/Fri/Choreo/`:

- `Rounds.lean`: the committed words, the query program and the three scripts.
- `Chain.lean`: the acceptance certificate of the query round, the uniform challenge samplers and
  the chain.
- `Completeness.lean`: completeness of each stage and of the chain.
- `Soundness.lean`: the bad events, their bounds, and round-by-round soundness and soundness of the
  chain.
- `Batched/Chain.lean`, `Batched/Completeness.lean` and `Batched/Soundness.lean`: batched FRI, the
  batching round in front of the chain, with its completeness and soundness (section 8).

The executable tests are `ArkLibTest/ProofSystem/Fri/Choreo.lean` and
`ArkLibTest/ProofSystem/Fri/BatchedChoreo.lean`. Section 7 describes the soundness proof. It
builds on the bad-event API of [D16](D16-security-alongside-scripts.md).

## 1. Goal

FRI should read in ArkLib as it reads in a paper, and its security should be proved in the
interaction layer from framework-free mathematics. No module in `ArkLib/ProofSystem/Fri/Choreo/`
imports the legacy layer (`ArkLib.OracleReduction`, `ArkLib.Interactive.Legacy`,
`ArkLib.ProofSystem.Fri.Spec`, `ArkLib.ProofSystem.BatchedFri` or another legacy protocol
specification), and no result transfers from it. The import rule is checked by
`no_legacy_imports.py`, an external lane check of the development workflow. It is not a script
in this repository and does not run in CI.

The paper is BBHR18 (`BBHR18FRI` in `blueprint/src/references.bib`, ICALP 2018). Its formal
presentation uses additive subspaces of binary fields and describes the multiplicative variant,
which ArkLib follows: a smooth multiplicative coset, where a fold squares points. Its introductory
protocol ends with a constant. As the legacy specification does, the scripts end with a polynomial
of degree less than `d` sent in the clear, and `d = 1` recovers the constant.

## 2. Parameters

The parameters follow the legacy specification `Fri.Spec`:

| Parameter | Meaning |
|---|---|
| `ω : SmoothCosetFftDomain n F` | the initial evaluation domain, a coset of size `2 ^ n` |
| `s : Fin (k + 1) → ℕ+` | folding exponents: round `i` folds by the factor `2 ^ s i` |
| `hs : ∑ j, s j ≤ n` | the folds fit in the domain |
| `d : ℕ+` | the degree bound of the final polynomial |
| `l : ℕ` | the number of queries |

There are `k` fold rounds that commit an oracle and one final fold that sends a polynomial in the
clear, `k + 1` folds in total. The prover starts from a polynomial of degree less than
`2 ^ (∑ j, s j) * d` (`Fri.foldingDegree s d 0`).

**The schedule precondition.** `queryRound ω s hs l` and `chain ω s hs d l` take the proof
`hs : ∑ j, s j ≤ n` as an argument. Neither can be built for a schedule that does not fit, and
the proof is erased at runtime. Both stay computable. The proof enters the query program
through `fiberIndex`, whose indices need `s i ≤ n - foldingPrefix s i` to stay below the size of
the domain of word `i` (`le_sub_foldingPrefix`). Without it the points that a query reads would
repeat. For example, on an eight-point domain with one fold of exponent `4`, the sixteen points
of a fiber are only eight distinct points. The interpolation nodes then repeat, the Lagrange
bases vanish, and the verifier accepts the constant word `1` against the final polynomial `0` at
every position. The legacy query verifier takes the same hypothesis (`k_le_n` in
`Fri.Spec.QueryRound.queryVerifier`). The fold rounds and the final fold do not need it.

Completeness uses `hs` and nothing more about the domain. The legacy theorem assumes
`2 ^ (∑ j, s j) * d ≤ 2 ^ n`, which implies it.

## 3. The scripts

### 3.1 As they read

```lean
-- Fold round i < k (foldRound s i)
protocol
  input α, oracles f, witness p
  verifier sends challenge β : F
  prover sends oracle g : F → F := fun x => (fold s i.castSucc p β).eval x
  output Fin.snoc α β, oracles appendWord f g, witness fold s i.castSucc p β

-- The final fold (finalFold s d)
protocol
  input α, oracles f, witness p
  verifier sends challenge β : F
  prover sends q : CPolynomial F := fold s (Fin.last k) p β
  verifier checks "degree" : q.natDegree < d
  output (Fin.snoc α β, q), oracles f, witness q

-- The query round (queryRound ω s hs l)
protocol
  input (α, q), oracles f
  verifier sends challenge zs : Fin l → Fin (2 ^ n)
  verifier runs _ := checkQueries ω s hs f α q zs
  output (α, q), oracles f
```

The statement is the list of challenges so far, `α : Fin i → F`. The final fold adds the final
polynomial `q`. The witness is the prover's current polynomial. `fold s j p β` is
`cpolyFold p (2 ^ s j) β`. Its degree is at most the degree of `p` divided by `2 ^ s j`, rounded
down (`cpolyFold_natDegree_le`); leading terms can cancel at `β`. If `y` has `2 ^ s j` distinct
`2 ^ s j`-th roots in `F`, the value of `fold s j p β` at `y` is the interpolant of `p` on these
roots, evaluated at `β`. The points of a query fiber are such roots when `hs` holds
(`fiberPoint_injective`, `fiberPoint_pow`).

### 3.2 The query program

`checkQueries ω s hs f α q zs` is a `VerifierComp` program written as two `for` loops in `do`
notation. For each query position `z` in `zs` and each level `i ≤ k`, the loop body does the
following:

1. It reads word `i` at the `2 ^ s i` distinct points `S = fiberPoint ω s hs z i` of the domain
   of word `i`, `ω.subdomain (foldingPrefix s i)`, with one query per point (`readWord`). These
   are the points whose `2 ^ s i`-th power is
   `foldPoint ω s z i = ω z ^ 2 ^ foldingPrefix s (i + 1)` (`fiberPoint_pow`). Their indices are
   `fiberIndex hr u t`, where `u` is the index of `z` in that domain and `hr` is
   `le_sub_foldingPrefix s hs i`.
2. It reads the next value at `foldPoint ω s z i`: word `i + 1` if `i < k`, and the final
   polynomial `q` if `i = k` (`nextValue`).
3. It checks `(interpolant S ys).eval (α i) == next`: the interpolant of the values `ys` read in
   step 1, evaluated at `α i`, equals the next value. This is
   `RoundConsistency.roundConsistencyCheck` written out.

`eval_queryRound` states the result: one check named `"fold"` per query and level, in order,
each equal to `foldConsistent ω s hs w α q (zs m) i`. On acceptance the decision makes
`l * (∑ i, 2 ^ s i + k)` reads. Like the legacy verifier, it rereads the point that two adjacent
levels share; BBHR18 reads it once.

## 4. Decisions

### 4.1 Word history

Every committed word has type `F → F`. After `i` folds the verifier holds the history
`Fin (i + 1) → F → F` in one oracle, `historySlot F i`, whose interface answers the query `(j, x)`
with `w j x` (`historyInterface`). A fold round extends the history with `appendWord f g`, whose
data is `Fin.snoc` of the old history and the new word.

The alternatives were words on their own domains, `Fin (2 ^ (n - foldingPrefix s j)) → F`, or the
legacy `FinalOracleStatement`, indexed by subtypes of the domain. Both give each word a different
type that depends on `foldingPrefix s j`, which needs casts whenever an index is rewritten. With
`F → F` there are none: the history is a plain `Fin.snoc`, and the relations and proofs in
`Completeness.lean` use `Fin.snoc_castSucc` and `Fin.snoc_last` only. The soundness mathematics
fits this form. `Fri.exists_polynomial_agree_on_schedule` takes `w : Fin (k + 2) → F → F`, and a
word on its own domain is `fun z => w j (ω.subdomain (foldingPrefix s j) z)`.

The choice exposes more than the legacy interface. The verifier's decision and the distance
events of section 7 read word `j` only on its domain. The exported history, however, answers a
query at every point of `F`, and the relations `foldRel` and `finalRel` state that each later
word equals the evaluation map of its polynomial on all of `F`. Two histories that agree at every
legacy location can therefore differ in their exported answers and in membership in these
relations. Section 5 lists what this changes in the comparison with legacy FRI.

### 4.2 Query positions in the initial domain

The verifier samples each query as a position `z : Fin (2 ^ n)` of the initial domain, as the
legacy specification does. The points read at level `i` are domain points at the indices
`fiberIndex`, which is the form `RoundConsistency.roundConsistencyCheck_eq_foldValue` uses for
soundness. All `l` positions come in one challenge, `Fin l → Fin (2 ^ n)`, drawn by `queryDraw` as
`$ᵗ (Fin l → Fin (2 ^ n))`, a vector of independent uniform positions. The bad event of the query
round is then one event of one challenge (section 7).

### 4.3 The `verifier runs` line

The query round needs a loop over queries and levels with checks inside. The `protocol` notation
had no line for that. This PR adds `verifier runs v := prog` to D15. It expands to
`Choreo.verifierRun prog fun v => k` and follows the rules of query lines (D15 §5): the bound name
is public, the program receives oracle handles only, and a program after the last move becomes
part of the decision. The program is a `VerifierComp` term, which a reader trusts as far as its
definition (`checkQueries`).

### 4.4 Composition

`chain ω s hs d l` is `StageChain.Composed.iterate k (foldSegment s) (tail ω s hs d l)`. Segment
`i` is the fold round `i` as one `cons` stage, and `tail` is two `cons` stages, the final fold and
the query round. The statement and oracle types are indexed by the boundary `i : Fin (k + 1)`
(`Fin i → F` and `historySlot F i`), which is the form `Composed.iterate` takes. FRI needs no
`Composed.append`. The honest provers are `StageChain.Provers.iterate` over the same segments
(`provers`).

**Output oracles.** `StageChain.Composed.cons` gives every boundary an output map that first
recomputes the accepted statement of the stage before it, with the query program `outQ` of the
stage's acceptance certificate, and then answers the query with the output map of the rest. Each
query to the exported history runs these programs. The fold rounds and the final fold use
`Choreo.oracleAccepts`, whose program is the stage's decision with the checks skipped. Their
decisions make no oracle queries, and neither do these programs. For the query round,
`Choreo.oracleAccepts` would rerun `checkQueries`, with its reads at every query position, on
every query to the exported history. The query round instead uses `queryAccepts`, built with
`OracleVerifier.Accepts.ofStatement` from the fact that the query round accepts its input
statement (`oracleAccepts_out_queryRound`). Its program is `pure stmt` and makes no query.
A query to an exported word therefore makes exactly one read: `appendWord` sends it to the old
history or to the new word, and the final fold and the query round forward their oracles.

The test pins this down with a read-count canary. On the fixture with two binary folds and one
query, the composed decision makes five reads, and one query to either exported word makes one
read. With `Choreo.oracleAccepts` for the query round, the same query makes six reads.

### 4.5 Computability

The scripts, the samplers, the certificate `queryAccepts`, the chain and the provers are
computable. Since #1736, `StageChain.Provers` stores no completeness errors: `provers_complete`
states the error. The test runs every stage and the whole composed reduction under `#eval`.

## 5. Completeness

`Completeness.lean` proves perfect completeness on codewords.

| Theorem | Statement |
|---|---|
| `foldRound_completeness` | fold round `i` takes `foldRel ω s d i` to `foldRel ω s d (i + 1)` with error `0` |
| `finalFold_completeness` | the final fold takes `foldRel ω s d k` to `finalRel ω s d` with error `0` |
| `queryRound_completeness` | the query round keeps `finalRel ω s d` with error `0` |
| `provers_complete` | the honest provers `provers ω s hs d l` are complete with error `0` |
| `chain_completeness` | the chain takes `foldRel ω s d 0` to `finalRel ω s d` with error `0` |

Each holds for every stateless challenge implementation. `foldRel ω s d i` says that there are
polynomials `Q 0, …, Q i` that fold into each other with the challenges, the input word agrees
with `Q 0` on `ω`, every later word is the evaluation map of its polynomial, the prover holds
`Q i`, and `Q i` has degree less than `foldingDegree s d i`. At `i = 0` this is the codeword
condition (`mem_foldRel_zero`): the input word is the evaluation of `p` on `ω` and `p` has degree
less than `2 ^ (∑ j, s j) * d`. `finalRel` also fixes the final polynomial, bounds its degree by
`d`, and states that the prover's final witness is that polynomial.

The query round is the only stage with real work. `foldConsistent_eq_true` shows that honest
words pass every check: the values read at level `i` are values of `Q i` on a fiber, the next
value is `Q (i + 1)` at the fiber's image, and `roundConsistencyCheck_eq_true_of_pow_eq` applies
with `fiberPoint_injective` and `fiberPoint_pow`. `provers_complete` composes the stages with
`StageChain.Provers.iterate_induction` and `complete_cons`, as `Sumcheck.Relative.Summand`
does, and `chain_completeness` is `StageChain.Provers.completeness` applied to it.

**Relation to the legacy theorem.** `chain_completeness` is the codeword completeness
counterpart of the legacy `Fri.Spec.perfect_completeness`, not the same statement. The two
compare after restricting each word to its scheduled domain and moving the final polynomial from
the legacy oracle slot to the public statement. They differ in four ways:

1. **Output relation.** The legacy conclusion relates the terminal evaluations at radius zero.
   `finalRel` relates the whole word history to a chain of folded polynomials and identifies the
   prover's final witness with the public final polynomial.
2. **Words off their domains.** `finalRel` constrains each later word on all of `F`, and the
   exported history answers there (section 4.1).
3. **Experiment.** The theorem quantifies over every stateless challenge implementation
   `QueryImpl … ProbComp`, which may be biased or deterministic. The chain stores uniform draws,
   which section 7 uses.
4. **Domain size.** The theorem assumes `∑ j, s j ≤ n`, weaker than the legacy
   `2 ^ (∑ j, s j) * d ≤ 2 ^ n`.

No theorem relates the two presentations in either direction. The roadmap
(`docs/design/05-roadmap.md`) requires a two-way correspondence before legacy FRI is deleted.

## 6. Reused mathematics

This PR moves two framework-free files out of `Fri/Spec/`, next to `Fri/FoldingSoundness.lean`.
Both the module paths and the namespaces change. The statements and the short names do not.

| Old module and namespace | New module and namespace | Content |
|---|---|---|
| `ArkLib.ProofSystem.Fri.Spec.Agreement`, `Fri.Spec` | `ArkLib.ProofSystem.Fri.Agreement`, `Fri` | `foldingPrefix`, `foldingDegree` and their lemmas, and `exists_polynomial_agree_on_schedule` |
| `ArkLib.ProofSystem.Fri.Spec.QueryCompleteness`, `Fri.Spec` | `ArkLib.ProofSystem.Fri.QueryCompleteness`, `Fri` | `cleanFirstQueries`, `completenessError` and the counting lemmas for clean first blocks |

For example, `Fri.Spec.foldingPrefix` is now `Fri.foldingPrefix`. The moved `Agreement` imports
`ArkLib.ToMathlib.Finset.Basic` instead of the legacy `ArkLib.ProofSystem.Fri.Spec.SingleRound`.
The legacy files `Fri/Spec/Execution.lean` and `Fri/Spec/LocalCompleteness.lean` import the new
modules. Inside `namespace Fri.Spec` the short names still resolve.

The scripts and proofs also use these existing modules:

- `ArkLib/ProofSystem/Fri/RoundConsistency.lean`: `roundConsistencyCheck`,
  `roundConsistencyCheck_eq_true_of_pow_eq` (completeness) and
  `roundConsistencyCheck_eq_foldValue` (soundness).
- CompPoly's `cpolyFold` and `cpolyFold_natDegree_le`.
- `ArkLib/Data/Domain/CosetFftDomain/`: `subdomain`, `sqFoldMapGen`,
  `pow_eq_subdomain_sqFoldMapGen` and `injective`.

## 7. Soundness

`ArkLib/ProofSystem/Fri/Choreo/Soundness.lean` proves round-by-round soundness and soundness of
the composed verifier `(chain ω s hs d l).verifier` with the challenge oracle
`⟨(chain ω s hs d l).chain.draw⟩`, a `QueryImpl` of the challenges only.
`(chain ω s hs d l).chain.challengeImpl` has a different type: it also covers the prover's
private coins. The proof uses the generic bad-event API of [D16](D16-security-alongside-scripts.md):

- `Interactive.BadEventTree` with its constructors `BadEventTree.oracleChallenge`,
  `BadEventTree.oracle` and `BadEventTree.message`, and the predicates `BadEventTree.Occurs` and
  `BadEventTree.Bounded` (`ArkLib/Interactive/Security/RoundByRound/BadEvents.lean`);
- `Interactive.OracleVerifier.rbrSoundness_of_badEvents` in the same module;
- `Interactive.OracleVerifier.soundness_of_badEvents`
  (`ArkLib/Interactive/Security/Implications/BadEvents.lean`);
- the composition lemmas of `ArkLib/Interactive/Security/Composition/BadEvents.lean`, added with
  this proof and described below.

The main statements are:

```lean
theorem Fri.Choreo.chain_rbrSoundness :
    (chain ω s hs d l).verifier.rbrSoundness (proximityLanguage ω s d δ) Set.univ
      ⟨(chain ω s hs d l).chain.draw⟩ (rbrError ω s hs d l θ δ)

theorem Fri.Choreo.chain_soundness :
    (chain ω s hs d l).verifier.soundness (.ofStateless ⟨(chain ω s hs d l).chain.draw⟩)
      (proximityLanguage ω s d δ) Set.univ
      (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) + ENNReal.ofReal (1 - min θ δ) ^ l)
```

They hold for every `θ` and `δ`, with no hypothesis beyond the schedule fit `hs`. The paragraph
"Numerical use" below explains what a useful numerical instance needs.

**Languages.** The input language `proximityLanguage ω s d δ` is the strict `δ`-neighborhood of
the initial code: the inputs whose word, restricted to `ω`, has relative distance less than `δ`
from some evaluation on `ω` of a polynomial of degree less than `2 ^ (∑ j, s j) * d`. Every input
outside it has relative distance at least `δ` from every codeword, which is what the query bound
needs. FRI tests proximity, and the output language is `Set.univ`.

**The tree.** `badEvents` follows the protocol of the chain. `foldBadEvents` puts one
`oracleChallenge` on each fold round, followed by `oracle` with the committed word.
`tailBadEvents` puts one `oracleChallenge` on the final fold, followed by `message` with the final
polynomial, and one `oracleChallenge` on the query vector. `badEvents` joins them with
`BadEventTree.ofFinThen`, the same recursion as `StageChain.Composed.ofFinThen`, and
`chain_eq_ofFinThen` states that `chain` is that recursion over the uniform stages `foldStage s`.

**Fold events.** The event `FoldBad ω s d θ i f β` at fold `i` is `FoldingAgreementFailure`
(`ArkLib/ProofSystem/Fri/FoldingSoundness.lean`) of the word `f` that is already fixed when the
challenge is drawn: the input word at `i = 0`, and the word committed in round `i - 1` otherwise,
read on its domain `ω.subdomain (foldingPrefix s i)`. The exponent is `s i` and the degree bound
is `foldingDegree s d (i + 1)`. A challenge `β` is bad when some set `T` of at least a `1 - θ`
fraction of the next domain has the following two properties. The fold of the fixed word with
`β`, restricted to `T`, agrees with a codeword of the next code. That agreement does not lift: no
codeword of the current code agrees with the fixed word on the whole preimage of `T`. The event
depends on the fixed word and `β` only, not on the word the prover commits next. `prob_foldBad_le`
bounds it by `foldingError i` through `foldingAgreementFailure_prob_le_powers`.

`foldingError` now lives in the framework-free module `ArkLib/ProofSystem/Fri/ErrorBounds.lean`,
in namespace `Fri`. The legacy `Fri/Spec/RoundSoundness.lean` imports it from there, and inside
`namespace Fri.Spec` the short name still resolves. The legacy `soundnessError` stays where it is,
since the new proof does not use it.

**Query event.** The event `QueryChecksPass` at the query vector is the conjunction of the degree
check of the final fold, `q.natDegree < d`, and every sampled consistency check,
`foldConsistent ω s hs w α q (zs m) i` for every query `m` and level `i`. The event contains the
degree check because locally consistent values can come from a polynomial above the degree bound.
The absence of bad folds is not part of the event. It is a premise of the bound, which
`BadEventTree.Bounded` supplies, since it recurses only through challenges that are not bad. The
predicate `SafeBoundary` carries that premise, together with the distance of the input word, from
one stage boundary to the next (`safeBoundary_foldRound`).

**Query bound.** `prob_queryChecksPass_le` bounds the query event by
`ENNReal.ofReal (1 - min θ δ) ^ l` for every adversarial history with no bad fold and an input word
at relative distance at least `δ` from the initial code. The error is in `ℝ≥0∞`, as D16's costs
are, with `θ` and `δ` real. If the revealed polynomial passes the degree check,
`exists_codeword_agree_of_foldConsistent` uses the local check bridge
(`roundConsistencyCheck_eq_foldValue`, with `fiberIndex_injective` and `fiberPoint_pow`) to turn
each passing check into a fold equation. Backward lifting (`exists_polynomial_agree_on_schedule`)
on the accepting positions then gives a codeword of the initial code that agrees with the input
word on them, provided they are at least a `1 - θ` fraction. `card_filter_foldConsistent_div_le`
combines this with `accepting_density_le_of_agreement`: the accepting positions have density at
most `1 - min θ δ`. The `l` independent uniform positions all accept with probability at most
`(1 - min θ δ) ^ l` (`Probability.prob_uniform_pi_mem_finset_eq`).

**Composed acceptance bridge.** D16's terminal hypothesis is stated through
`OracleVerifier.validAcceptance` of the composed verifier. The proof splits an accepting
transcript of the chain stage by stage with three lemmas of
`ArkLib/Interactive/Security/Composition/BadEvents.lean`:

- `OracleVerifier.validAcceptance_append_transcript`: an accepting transcript of an appended
  verifier gives an output `mid` of the first verifier on the first part of the transcript, and an
  accepting transcript of the second verifier, started from `mid`, on the second part.
- `BadEventTree.occurs_cons_of_validAcceptance`: for `StageChain.Composed.cons`, suppose that
  whenever the first verifier accepts a first part with output `mid` and the rest accepts a second
  part from `mid`, the first tree occurs on the first part or the rest tree occurs on the second.
  Then the appended tree occurs on every transcript that the composed verifier accepts.
- `BadEventTree.occurs_ofFinThen_of_validAcceptance`: along `ofFinThen`, the appended tree occurs
  on every accepting transcript if each accepting stage outputs the boundary state that the
  tree's step function computes, and every accepting transcript of the tail makes an event of the
  tail's tree occur.

On each script the lemmas `Choreo.oracleVerifier_verifyWith_eq_some_iff`, `eval_foldRound`,
`eval_finalFold` and `eval_queryRound` read the verifier output and the checks off the script's
`eval`. `tailBadEvents_occurs` and `badEvents_occurs` assemble the bridge: an accepting transcript
makes the degree check of the final fold and every check of the query round hold, or a fold
before was bad.

**Bounds of the tree.** `BadEventTree.bounded_append`, `bounded_cons` and `bounded_ofFinThen`
compose `Bounded` along an appended protocol, a `cons` and an `ofFinThen` chain, with per-challenge
errors combined by `combineDraw`. `foldBadEvents_bounded`, `tailBadEvents_bounded` and
`badEvents_bounded` instantiate them, starting from any input outside the input language.

**Error.** `rbrError` assigns `foldingError i` to the challenge of fold `i` and
`ENNReal.ofReal (1 - min θ δ) ^ l` to the query vector, combined along the chain by
`StageChain.Composed.ofFinThenError`. `soundness_of_badEvents` gives the supremum over paths of the
sum of the costs on the path. Every path meets each fold and the query vector once.
`StageChain.Composed.iSup_sum_ofFinThenError_le` bounds the supremum stage by stage, and
`iSup_sum_rbrError_le` evaluates it to `∑ i, foldingError i + ENNReal.ofReal (1 - min θ δ) ^ l`.
This replaces the plan of an earlier draft, which used `iSup_sum_challengeNodesOn_le_rank_sum`
with one node per final polynomial: the per-stage lemma needs no ranking of the nodes.

**Numerical use.** The theorems are symbolic, and a numerical instance needs more work.
`foldingError i` is the worst-case MCA probability of fold `i`: the supremum, over all tuples of
`2 ^ s i` coefficient words on the next domain, of the probability that a uniform challenge breaks mutual correlated agreement of the powers
generator with the next code at radius `θ`. The proof does not compute it, and the total
`∑ i, foldingError i + ENNReal.ofReal (1 - min θ δ) ^ l` can reach one. It is at least one when
`l = 0` or `min θ δ ≤ 0`, for example. `foldingAgreementFailure_prob_le_generalizedJohnson` in
`ArkLib/ProofSystem/Fri/ErrorBounds.lean` bounds the failure probability for one fixed word, which
does not bound the supremum. The theorem that does is `linear_mcaError_powers_le`
(`ArkLib/Data/CodingTheory/ProximityGap/CapacityBounds/Powers.lean`). It applies to the exact
generator `univariatePowersGenerator F (2 ^ s i - 1)` and the next code of fold `i`, under four
premises, besides `1 ≤ 2 ^ s i - 1`, which holds since `s i` is positive:

- field size: `2 ^ s i ≤ |F|`;
- minimum distance: `δ_min` is the exact relative minimum distance of the next code;
- positive slack: `0 < η < δ_min`;
- radius: `0 ≤ θ ≤ 1 - (1 - δ_min + η) ^ (1 / (2 ^ s i + 1))`. The theorem takes its radius in
  `ℝ≥0`, while the soundness theorems accept any real `θ`.

A useful instance also needs a far word, an input at relative distance at least `δ` from the
initial code, and a total below one. Every word agrees with a codeword on at least
`min (2 ^ (∑ j, s j) * d) (2 ^ n)` positions. Far words therefore exist only when `δ` is at most
one minus that number divided by `2 ^ n`. For example, take two binary folds on eight points,
`d = 1`, `θ = 1 / 8`, `δ = 1 / 2`, `l = 8`, a field of size `65537` and slack `η = 1 / 4` at each
fold. The next codes have relative minimum distances `3 / 4` and `1`. The bound of
`linear_mcaError_powers_le` then gives a total below `0.347`. The reviewer of the soundness PR
computed this number outside Lean, and no Lean theorem certifies it.

**Later work (intended, not existing).** Knowledge soundness needs an extractor that decodes the
input word.

## 8. Batched FRI

Batched FRI tests `m + 1` words at once. The verifier sends a uniform seed `x : S`, and FRI runs
on the combined word `∑ i, G x i • f i`, where `G : CoreDefinitions.Generator S (Fin (m + 1)) F`
is a parameter. No combined word is committed: the combined word is a virtual oracle over the
input words. The modules are in `ArkLib/ProofSystem/Fri/Choreo/Batched/`. They are not under
`ArkLib/ProofSystem/BatchedFri/`, because the import checker treats every module under that prefix
as legacy batched FRI. No module imports legacy batched FRI, and no result is transferred from it.

### 8.1 The batching round

```lean
def batchRound (G : CoreDefinitions.Generator S (Fin (m + 1)) F) :
    OracleScript Unit (batchInput F m).bundle (Fin 0 → F) (historySlot F 0).bundle
      (batchProtocol S) (Fin (m + 1) → CPolynomial F) (CPolynomial F) :=
  protocol
    input (), oracles f, witness ps
    verifier sends challenge x : S
    output Fin.elim0, oracles (combineWords (G x)).comp f, witness ∑ i, G x i • ps i
```

`batchProtocol S` is `OracleProtocol.challenge S OracleProtocol.done`. The input oracle is
`batchInput F m`, the `m + 1` input words queried pointwise. It is the slot of FRI's word history
`historySlot F m`, read here as the batch of input words rather than as the words of `m` folds.
The output is FRI's input: the empty list of challenges and the history slot of one word. The
round makes no checks, since FRI tests the combined word. `batchDraw S` draws the seed with
`$ᵗ S`. The whole protocol is

```lean
def batchedChain :
    StageChain.Composed Unit (batchInput F m).bundle (FinalStatement F k)
      (historySlot F k).bundle :=
  .cons (batchProtocol S) (Choreo.oracleVerifier (batchRound G)) (batchDraw S)
    (Choreo.oracleAccepts (batchRound G)) fun _ => chain ω s hs d l
```

The verifier, the prover, the sampler and the composed reduction are computable, and the test
runs them with `#eval`. The FRI scripts are unchanged.

**The virtual combined oracle.** `combineWords a` is an `OracleMap` from `batchInput F m` to the
history slot of one word. Its function is `fun w _ y => ∑ i, a i * w i y`.
Its implementation answers the query `(0, y)` with the verifier program `combineQuery a y`, which
queries every input word at `y` through `VerifierComp.sumFin` and sums the answers weighted by
`a`. The implementation is `(combineQuery a y).value (OracleMap.id _)`, and its law follows from
`VerifierComp.simulate_value` and `eval_combineQuery`. The output oracle of the round is
`(combineWords (G x)).comp f`, the composition with the input handle, as in the Sumcheck round
with a virtual output oracle. One query to the combined word at `y` queries `(i, y)` once for each
input word `i`, also when the coefficient `a i` is `0`. The test logs every query of the composed
verifier, tagged by its source, on the fixture with two input words and with the seeds `3` and
`0`. A query to word `0` of the exported history reads input word `0` and input word `1`, both at
the requested point. A query to word `1` reads the word that the prover sent, once, and no input
word. The framework needed no new piece.

### 8.2 Completeness

The input relation states that every input word is the evaluation on `ω` of its polynomial, of
degree less than `foldingDegree s d 0`, the hypothesis of FRI's relation at boundary `0`:

```lean
def batchRel :
    Set ((Unit × (Fin (m + 1) → F → F)) × (Fin (m + 1) → CPolynomial F)) :=
  {x | ∀ i, (∀ z, x.1.2 i (ω z) = (x.2 i).eval (ω z)) ∧
    (x.2 i).natDegree < foldingDegree s d 0}

theorem batchedChain_completeness
    (challenges : QueryImpl (challengeSpec oracleRoles (batchedChain ω s hs d l G).chain.protocol)
      ProbComp) :
    ((batchedProvers ω s hs d l G).reduction (batchedChain ω s hs d l G).compatibility).completeness
      (.ofStateless challenges) (batchRel ω s d) (finalRel ω s d) 0
```

`batchRound_completeness` proves that the batching round maps `batchRel` into `foldRel ω s d 0`
for every seed, by linearity of evaluation (`Polynomial.generatorBatch_eval`) and of the degree
bound (`Polynomial.natDegree_generatorBatch_lt`), both from
`ArkLib/Data/Polynomial/GeneratorBatch.lean` and applied through `CPolynomial.toPoly`.
`StageChain.Provers.complete_cons` composes it with `provers_complete`. The hypotheses match FRI's: FRI's input relation `foldRel ω s d 0` asks the
same of one word.

### 8.3 Soundness

The initial code is `C = code ω (2 ^ (∑ j, s j) * d)`, the Reed–Solomon code on `ω` that FRI
tests at boundary `0`. `batchStack ω w` is the word stack whose row `i` is `w i` on `ω`. The
input language is the tuples jointly `δ`-close to `C`, the `jointProximity` convention:

```lean
def batchedProximityLanguage (δ : ℝ≥0) : Set (Unit × (batchInput F m).bundle.Data) :=
  {x | jointProximity C (batchStack ω x.2) δ}
```

The seed `x` is bad for the words `w` when `δᵣ(∑ i, G x i • batchStack ω w i, C) ≤ δ`
(`BatchBad`). This is the event in `caError G C δ δ`, and `prob_batchBad_le` bounds it by
`prob_le_caError` for every tuple outside the language. The radius `δ` is in `ℝ≥0`, as in
`caError` and `jointProximity`.

**Strict and closed inequalities.** Joint proximity and `BatchBad` use the closed inequality
`≤ δ`. FRI's language `proximityLanguage ω s d δ` uses the strict inequality `< δ`. The two
compose at the same radius: when the seed is not bad, the combined word has distance greater
than `δ` from `C`, and in particular it is not within distance `< δ`.
`combineWords_not_mem_proximityLanguage` states this step. FRI's soundness then applies to the
combined word at the same `δ`. The batched language is the closed one because `caError` is stated
for it. A tuple at joint distance exactly `δ` is in the language and needs no bound.

The composition at the same radius is conservative at equality. `BatchBad` charges the seed when
the combination is at distance exactly `δ` from `C`, although such a combination is already
outside FRI's strict language and FRI's bound would apply to it. Such seeds exist for inputs
outside the language. On the test fixture, the corruption of each of two honest words at a
different point gives joint distance `2 / 8`, and the seed `0` gives a combination at distance
`1 / 8`. The test proves the boundary case at one corruption: at `δ = 1 / 8` the changed words
are in the closed language, the seed `3` is bad for them, and the combined word is outside FRI's
strict language.

**The tree.** `batchedBadEvents` is `BadEventTree.oracleChallenge BatchBad` at the seed, appended
with FRI's tree `badEvents ω s hs d l θ` on the output of the batching round.
`batchedRbrError` assigns `caError G C δ δ` to the seed and FRI's `rbrError` to the challenges
after it, through `combineDraw`. `batchedBadEvents_bounded` uses `BadEventTree.bounded_cons`, and
`batchedBadEvents_occurs` uses `BadEventTree.occurs_cons_of_validAcceptance` with
`badEvents_occurs`. `iSup_sum_batchedRbrError_le` bounds the error of a whole run by
`caError G C δ δ + (∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l)`.

The theorems, with `C` as above:

```lean
theorem batchedChain_rbrSoundness :
    (batchedChain ω s hs d l G).verifier.rbrSoundness (batchedProximityLanguage ω s d δ) Set.univ
      ⟨(batchedChain ω s hs d l G).chain.draw⟩ (batchedRbrError ω s hs d l G θ δ)

theorem batchedChain_soundness :
    (batchedChain ω s hs d l G).verifier.soundness
      (.ofStateless ⟨(batchedChain ω s hs d l G).chain.draw⟩)
      (batchedProximityLanguage ω s d δ) Set.univ
      (caError G C δ δ + ∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ (δ : ℝ)) ^ l)
```

In Lean, `C` is written

```lean
((code ω (2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) : Submodule F (Fin (2 ^ n) → F)) :
  Set (Fin (2 ^ n) → F))
```

Both theorems hold for every generator `G`, every real `θ` and every `δ : ℝ≥0`. Their only
hypothesis is the schedule fit `hs`, which the chain needs. The test instantiates
`batchedChain_soundness` on the `ZMod 17` fixture with two words, the generator `x ↦ ![1, x]`,
radii `θ = δ = 1 / 16` and eight queries. It proves that the honest words are in
`batchedProximityLanguage` at `1 / 16` and that the words with one point changed are not, so the
instance applies to an input outside the language.

**Numerical use.** As in section 7, the theorems are symbolic. `caError G C δ δ` is a supremum
over all word stacks. ArkLib bounds it for two generator families on Reed–Solomon codes, below
the Johnson radius `1 - ReedSolomon.sqrtRate deg domain`:
[`caError_powers_le`](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/GeneratorBounds.lean)
for the powers generator `univariatePowersGenerator F m`, and
[`caError_affineSpace_le`](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/GeneratorBounds.lean)
for the affine-space generator `AffineSpaceGenerator F m`. No theorem in the batched folder
specializes `batchedChain_soundness` to these generators, and no theorem certifies a numerical
instance.

## 9. Open items

- The fold rounds make no checks. All consistency checks are in the query round, as in the paper.
- No theorem relates `chain` to legacy FRI. The roadmap requires a two-way correspondence before
  legacy FRI is deleted (section 5).
- The query program rereads the point shared by adjacent levels (section 3.2).
- Batched FRI has no knowledge soundness (intended, not existing).
- Batched FRI has no specialization of `batchedChain_soundness` to the generators of
  `caError_powers_le` and `caError_affineSpace_le`, and no certified numerical instance (intended,
  not existing).
