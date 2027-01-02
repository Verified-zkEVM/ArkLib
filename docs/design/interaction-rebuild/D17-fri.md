# D17. FRI as `Choreo` scripts

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** #1737 (scripts, the whole protocol as one block, completeness, soundness and
batched FRI), the round-by-round knowledge soundness PR (section 8), and the batched FRI
knowledge soundness PR (section 9.4).
**Legacy deletion:** On 2027-01-01 ArkLib deleted the legacy specifications
`ArkLib/ProofSystem/Fri/Spec/` and `ArkLib/ProofSystem/BatchedFri/`. References to them below
describe that deleted code. The same change added completeness on close inputs (section 5) and
the generator instances of batched FRI soundness (section 9.3).
**Scope:** FRI written in the `protocol` notation (D15), with its completeness, its soundness and
its round-by-round knowledge soundness.
The whole protocol is one `protocol` block that calls its rounds. The files are in the folder
`ArkLib/ProofSystem/Fri/`:

- `Rounds.lean`: the committed words, the query program and the three round scripts.
- `Protocol.lean`: the whole protocol `fri`, one block that repeats the fold rounds and then runs
  the final fold and the query round.
- `Completeness.lean`: perfect completeness of each round and of `fri`.
- `Soundness.lean`: the languages between the rounds, the bad event of each round, round-by-round
  soundness of each round, and round-by-round soundness and soundness of `fri`.
- `Extraction.lean`: the extractor, which interpolates the input word on the positions where the
  fold checks pass, and its recovery lemma.
- `ExtractionCost.lean`: the extractor as a measured program over the arithmetic instruction set,
  with a bound on its instructions for each kind (section 8.6).
- `Knowledge.lean`: the relations between the rounds, round-by-round knowledge soundness of each
  round, and round-by-round knowledge soundness of `fri` (section 8).
- `MeasuredKnowledge.lean`: a named knowledge state function for `fri` with a guarded leaf, and
  its stage programs over the arithmetic instruction set within the budget
  `extractCostBound n s d d` (section 8.7).
- `MeasuredKnowledgeSoundness.lean`: straight-line knowledge soundness of `fri` with the
  extractor of that state function, its program and its budget (section 8.7).
- `Batched/Protocol.lean`, `Batched/Completeness.lean`, `Batched/Soundness.lean` and
  `Batched/Knowledge.lean`: batched FRI, one block that runs the batching round and then `fri`,
  with its completeness, soundness and round-by-round knowledge soundness (section 9).

The executable tests are `ArkLibTest/ProofSystem/Fri/Protocol.lean`,
`ArkLibTest/ProofSystem/Fri/Knowledge.lean` and
`ArkLibTest/ProofSystem/Fri/Batched.lean`. Section 7 describes the soundness proof. It
builds on the bad-event API of [D16](D16-security-alongside-scripts.md). Section 8 describes the
knowledge soundness proof.

## 1. Goal

FRI should read in ArkLib as it reads in a paper, and its security should be proved in the
interaction layer from framework-free mathematics. No module in `ArkLib/ProofSystem/Fri/`
imports the legacy layer (`ArkLib.OracleReduction`, `ArkLib.Interactive.Legacy`,
`ArkLib.ProofSystem.Fri.Spec`, `ArkLib.ProofSystem.BatchedFri` or another legacy protocol
specification), and no result transfers from it. The import rule is checked by
`no_legacy_imports.py`, an external lane check of the development workflow. It is not a script
in this repository and does not run in CI.

The paper is BBHR18 (`BBHR18FRI` in `blueprint/src/references.bib`, ICALP 2018). Its formal
presentation uses additive subspaces of binary fields. It also describes the multiplicative
variant, which ArkLib follows: a smooth multiplicative coset, where a fold squares points. Its
introductory protocol ends with a constant. As the legacy specification does, the scripts end with
a polynomial of degree less than `d` sent in the clear, and `d = 1` recovers the constant.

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

**The schedule precondition.** `queryRound ω s hs l` and `fri ω s hs d l` take the proof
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
down (`cpolyFold_natDegree_le`); leading terms can cancel at `β`. Suppose `y` has `2 ^ s j`
distinct `2 ^ s j`-th roots in `F`. Then the value of `fold s j p β` at `y` is the interpolant of
`p` on these roots, evaluated at `β`. The points of a query fiber are such roots when `hs` holds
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
query at every point of `F`. The relations `foldRel` and `finalRel` also state that each later
word equals the evaluation map of its polynomial on all of `F`. Two histories that agree at every
legacy location can therefore differ in their exported answers and in membership in these
relations. Section 5 lists what this changes in the comparison with legacy FRI.

### 4.2 Query positions in the initial domain

The verifier samples each query as a position `z : Fin (2 ^ n)` of the initial domain, as the
legacy specification does. The points read at level `i` are domain points at the indices
`fiberIndex`, which is the form `RoundConsistency.roundConsistencyCheck_eq_foldValue` uses for
soundness. All `l` positions come in one challenge, `Fin l → Fin (2 ^ n)`, which the uniform
sampler `Choreo.uniformDraw` draws as `$ᵗ (Fin l → Fin (2 ^ n))`, a vector of independent uniform
positions. The bad event of the query
round is then one event of one challenge (section 7).

### 4.3 The `verifier runs` line

The query round needs a loop over queries and levels with checks inside. The `protocol` notation
had no line for that. This PR adds `verifier runs v := prog` to D15. It expands to
`Choreo.verifierRun prog fun v => k`. It follows the rules of query lines (D15 §5): the bound name
is public, the program receives oracle handles only, and a program after the last move becomes
part of the decision. The program is a `VerifierComp` term, which a reader trusts as far as its
definition (`checkQueries`).

### 4.4 The whole protocol

`fri ω s hs d l` is one `protocol` block, in `Protocol.lean`:

```lean
def fri : OracleScript (Fin 0 → F) (historySlot F 0).bundle (FinalStatement F k)
    (historySlot F k).bundle (friProtocolSpec F n k l) (CPolynomial F) (CPolynomial F) :=
  protocol
    input α, witness p
    repeat i < k from α, statement (Fin i → F), oracles (historySlot F i).bundle
      run foldRound s i
    run finalFold s d
    run queryRound ω s hs l
```

The `repeat` line runs the fold rounds `0, …, k - 1`, starting from the input statement `α`.
Before round `i`, the statement has type `Fin i → F` and the oracles are the history slot of
`i + 1` words. The line names both types as functions of the counter. The two `run` lines after the
loop are its tail: the final fold, bound to the query round. The input line names no oracles,
since the first fold round reads them and the block never does. The output is
`FinalStatement F k`, the `k + 1` challenges and the final polynomial, with the history of `k + 1`
words.

The block expands to `Choreo.repeatUp` and `Choreo.bind`, and `fri_eq_repeatUp` states the
expansion by `rfl`. Its protocol is

```lean
abbrev friProtocolSpec (l : ℕ) : OracleProtocolSpec :=
  repeatProtocolSpec (fun _ => foldProtocolSpec F) k
    (FreeM.append (finalProtocolSpec F) fun _ => queryProtocolSpec n l)
```

`Choreo.repeatUp` recurses from the back: `repeatUp (n + 1)` is `repeatUp n` with round `n` placed
in front of the tail. Its boundary types are indexed by `ℕ`. Therefore the statement and oracle
types of the loop are functions of `i : ℕ`. For the same reason, the composition theorems of
sections 5 and 7 take their relations and languages indexed by `ℕ`.

**Output oracles.** A query to an exported word makes exactly one read. `appendWord` sends it to
the old history or to the new word, and the final fold and the query round forward their oracles.
The test pins this down with a read-count canary. Its fixture has two binary folds and one query.
On it, the decision of `fri` makes at most five reads, and one query to either exported word makes
one read. The earlier version of this record used a stage chain instead. That chain recomputed
the accepted statement of each stage on every query to an exported word. It needed a special
certificate for the query round to keep the count at one. The block needs no certificate.

### 4.5 Computability

The round scripts, the block `fri`, its prover and its verifier are computable, and so is the
uniform sampler `Choreo.uniformDraw (friProtocolSpec F n k l)`. The test runs every round, and the
oracle reduction of `fri` with uniform challenges, under `#eval`.

## 5. Completeness

`Completeness.lean` proves perfect completeness on codewords. Each round is proved perfectly
complete on its own, and the proof of `fri` composes them as the block composes the rounds.

| Theorem | Statement |
|---|---|
| `foldRound_perfectlyComplete` | fold round `i` takes `foldRel ω s d i` to `foldRel ω s d (i + 1)` |
| `finalFold_perfectlyComplete` | the final fold takes `foldRel ω s d k` to `finalRel ω s d` |
| `queryRound_perfectlyComplete` | the query round keeps `finalRel ω s d` |
| `fri_perfectlyComplete` | `fri` takes `foldRel ω s d 0` to `finalRel ω s d` |
| `fri_completeness` | the oracle reduction of `fri` takes `foldRel ω s d 0` to `finalRel ω s d` with error `0`, for every challenge oracle |

`Choreo.PerfectlyComplete s relIn relOut` states that every run in the support of the honest
joint run of `s`, from an input in `relIn`, accepts and ends in `relOut`. It names no challenge
oracle, and `PerfectlyComplete.completeness` turns it into completeness with error `0` for every
challenge oracle. The main theorem reads

```lean
theorem fri_completeness (l : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (friProtocolSpec F n k l))) :
    (Choreo.oracleReduction (fri ω s hs d l)).completeness oracle (foldRel ω s d 0)
      (finalRel ω s d) 0
```

`foldRel ω s d i` says that there are polynomials `Q 0, …, Q i` with these properties:

- they fold into each other with the challenges;
- the input word agrees with `Q 0` on `ω`;
- every later word is the evaluation map of its polynomial;
- the prover holds `Q i`, and `Q i` has degree less than `foldingDegree s d i`.

At `i = 0` this is the codeword condition (`mem_foldRel_zero`): the input word is the evaluation of
`p` on `ω` and `p` has degree less than `2 ^ (∑ j, s j) * d`. `finalRel` also fixes the final
polynomial, bounds its degree by `d`, and states that the prover's final witness is that
polynomial.

The query round is the only round with real work. `foldConsistent_eq_true` shows that honest
words pass every check. The values read at level `i` are values of `Q i` on a fiber, and the next
value is `Q (i + 1)` at the fiber's image. Then `roundConsistencyCheck_eq_true_of_pow_eq` applies
with `fiberPoint_injective` and `fiberPoint_pow`.

`fri_perfectlyComplete` applies `PerfectlyComplete.repeatUp` to the fold rounds and
`PerfectlyComplete.bind` to the final fold and the query round. `repeatUp` takes its boundary
relations indexed by `ℕ`. The wrapper `foldRelNat ω s d i` is `foldRel ω s d i` for `i ≤ k` and the
empty relation after it, and `foldRelNat_of_lt` rewrites it back at every boundary that FRI meets.
The statement of `fri_completeness` has no cast. The theorems `foldRound_completeness`,
`finalFold_completeness` and `queryRound_completeness` state the completeness of each round alone.

**Relation to the legacy theorem.** `fri_completeness` is the codeword completeness
counterpart of the legacy `Fri.Spec.perfect_completeness`, not the same statement. The two
compare after restricting each word to its scheduled domain and moving the final polynomial from
the legacy oracle slot to the public statement. They differ in four ways:

1. **Output relation.** The legacy conclusion relates the terminal evaluations at radius zero.
   `finalRel` relates the whole word history to a list of folded polynomials and identifies the
   prover's final witness with the public final polynomial.
2. **Words off their domains.** `finalRel` constrains each later word on all of `F`, and the
   exported history answers there (section 4.1).
3. **Experiment.** The theorem quantifies over every challenge oracle, stateful or not, which may
   be biased or deterministic. Section 7 uses uniform challenges.
4. **Domain size.** The theorem assumes `∑ j, s j ≤ n`, weaker than the legacy
   `2 ^ (∑ j, s j) * d ≤ 2 ^ n`.

No theorem related the two presentations in either direction. ArkLib deleted legacy FRI
without one, since the [roadmap](../../../ROADMAP.md) requires no proof of correspondence for a
deletion.

**Completeness on close inputs.** `fri_closeCompleteness` (`CloseCompleteness.lean`) replaces the
legacy noisy-input completeness. Its input relation `closeFoldRel ω s d δ 0` holds when the input
word is `δ`-close to the evaluation of a polynomial of degree less than `2 ^ (∑ j, s j) * d`, and
its error is `completenessError s δ l = 1 - (1 - min 1 (2 ^ s 0 * δ)) ^ l`. The honest prover folds
the polynomial, not the word, so every later word is a codeword and only the first fold can fail
a check. A query position fails only if its first-fold block contains a corrupted position, and
`QueryCompleteness.lean` bounds the fraction of such positions by `min 1 (2 ^ s 0 * δ)`. The proof
reuses the bad-event composition of section 7: the fold rounds have no bad event. The query
round's bad event (`closeQueryBadEvents`) is that the statement is in the close final relation
`closeFinalRel` and some fold check fails at some query. A failed check needs an unclean query
position, so the event has probability at most that of an unclean query. At radius zero the relations and the
error reduce to those of `fri_completeness`.

## 6. Reused mathematics

This PR moves two framework-free files out of `Fri/Spec/`, next to `Fri/FoldingSoundness.lean`.
Both the module paths and the namespaces change. The statements and the short names do not.

| Old module and namespace | New module and namespace | Content |
|---|---|---|
| `ArkLib.ProofSystem.Fri.Spec.Agreement`, `Fri.Spec` | `ArkLib.ProofSystem.Fri.Agreement`, `Fri` | `foldingPrefix`, `foldingDegree` and their lemmas, and `exists_polynomial_agree_on_schedule` |
| `ArkLib.ProofSystem.Fri.Spec.QueryCompleteness`, `Fri.Spec` | `ArkLib.ProofSystem.Fri.QueryCompleteness`, `Fri` | `cleanFirstQueries`, `completenessError` and the counting lemmas for clean first blocks |

For example, `Fri.Spec.foldingPrefix` is now `Fri.foldingPrefix`. The moved `Agreement` imports
`ArkLib.ToMathlib.Finset.Basic` instead of the legacy `ArkLib.ProofSystem.Fri.Spec.SingleRound`.
The legacy files `Fri/Spec/Execution.lean` and `Fri/Spec/LocalCompleteness.lean` imported the
new modules until their deletion.

The scripts and proofs also use these existing modules:

- `ArkLib/ProofSystem/Fri/RoundConsistency.lean`: `roundConsistencyCheck`,
  `roundConsistencyCheck_eq_true_of_pow_eq` (completeness) and
  `roundConsistencyCheck_eq_foldValue` (soundness).
- CompPoly's `cpolyFold` and `cpolyFold_natDegree_le`.
- `ArkLib/Data/Domain/CosetFftDomain/`: `subdomain`, `sqFoldMapGen`,
  `pow_eq_subdomain_sqFoldMapGen` and `injective`.

## 7. Soundness

`ArkLib/ProofSystem/Fri/Soundness.lean` proves round-by-round soundness and soundness of
the verifier of `fri` with every challenge drawn uniformly, by the sampler
`Choreo.uniformDraw (friProtocolSpec F n k l)`. The proof follows the block. Each round is
round-by-round sound between two languages, and the composition theorems of
`ArkLib/Interactive/Choreo/Soundness.lean` put the rounds together as the block does. The main
statements are:

```lean
theorem Fri.fri_rbrSoundness :
    (oracleVerifier (fri ω s hs d l)).rbrSoundness (proximityLanguage ω s d δ) Set.univ
      (friRbrError ω s d l θ δ)

theorem Fri.fri_nonAdaptiveSoundness :
    (oracleVerifier (fri ω s hs d l)).nonAdaptiveSoundness (.ofStateless ⟨uniformDraw (friProtocolSpec F n k l)⟩)
      (proximityLanguage ω s d δ) Set.univ
      (∑ j, (foldingError (ω := ω) s d θ j : ℝ≥0∞) + ENNReal.ofReal (1 - min θ δ) ^ l)
```

They hold for every `θ` and `δ`, with no hypothesis beyond the schedule fit `hs`. The paragraph
"Numerical use" below explains what a useful numerical instance needs.

**Languages.** The input language `proximityLanguage ω s d δ` is the strict `δ`-neighborhood of
the initial code. It contains the inputs whose word, restricted to `ω`, has relative distance less
than `δ` from some evaluation on `ω` of a polynomial of degree less than `2 ^ (∑ j, s j) * d`.
Every input outside it has relative distance at least `δ` from every codeword, which is what the
query bound needs. FRI tests proximity, and the output language is `Set.univ`.

Between the rounds the proof uses two more languages. Each is the complement of a safety
predicate, which says that the input word is far and nothing bad has happened so far:

| Boundary | Language | The safety predicate |
|---|---|---|
| before fold round `i`, for `i ≤ k` | `boundaryLanguage ω s d θ δ i` | `SafeBoundary i`: the input word has relative distance at least `δ` from the initial code, and no fold `j < i` was bad |
| after the final fold | `finalLanguage ω s d θ δ` | `SafeFinal`: as `SafeBoundary` for all `k + 1` folds, and the final polynomial has degree less than `d` |
| after the query round | `Set.univ` | none |

At boundary `0` no fold has happened, and `boundaryLanguage_zero` states that the language is
`proximityLanguage`.

**One bad event per round.** Each round has one challenge, and its soundness comes from one bad
event at that challenge through `Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents`
(`ArkLib/Interactive/Security/Implications/BadEvents.lean`, D16). The lemma asks for two facts
about every input outside the round's input language. First, the event has probability at most
the round's error. Second, the event occurs on every transcript that the round accepts with an
output in the output language.

| Theorem | From | To | Bad event | Error |
|---|---|---|---|---|
| `foldRound_rbrSoundness` | `boundaryLanguage i` | `boundaryLanguage (i + 1)` | `foldBadEvents`: `FoldBad` at `β` for the last word | `foldingError i` |
| `finalFold_rbrSoundness` | `boundaryLanguage k` | `finalLanguage` | `finalBadEvents`: `FoldBad` at `β` for the last word | `foldingError k` |
| `queryRound_rbrSoundness` | `finalLanguage` | `Set.univ` | `queryBadEvents`: `QueryChecksPass` at `zs` | `ENNReal.ofReal (1 - min θ δ) ^ l` |

The occurrence facts read the round's output and checks off the script's `eval`
(`eval_foldRound`, `eval_finalFold`, `eval_queryRound`). A fold round with no bad event takes a
safe boundary to a safe boundary (`safeBoundary_foldRound`). The final fold with no bad event, from
a safe boundary, ends in `SafeFinal` once its degree check passes. The query round from a safe
statement accepts only if every fold check passes, which is the event `QueryChecksPass`.

**Fold events.** The event `FoldBad ω s d θ i f β` at fold `i` is `FoldingAgreementFailure`
(`ArkLib/ProofSystem/Fri/FoldingSoundness.lean`) of the word `f`, read on its domain
`ω.subdomain (foldingPrefix s i)`. The word `f` is already fixed when the challenge is drawn. It
is the input word at `i = 0` and the word committed in round `i - 1` otherwise. The exponent is
`s i` and the degree bound is `foldingDegree s d (i + 1)`. A challenge `β` is bad when some set
`T` of at least a `1 - θ` fraction of the next domain has the following two properties. The fold
of the fixed word with `β`, restricted to `T`, agrees with a codeword of the next code. That
agreement does not lift: no codeword of the current code agrees with the fixed word on the whole
preimage of `T`. The event depends on the fixed word and `β` only, not on the word the prover
commits next. `prob_foldBad_le` bounds it by `foldingError i` through
`foldingAgreementFailure_prob_le_powers`.

`foldingError` is now in the framework-free module `ArkLib/ProofSystem/Fri/ErrorBounds.lean`,
in namespace `Fri`. The legacy `Fri/Spec/RoundSoundness.lean` imported it from there until its
deletion.

**Query event.** The event `QueryChecksPass` at the query vector is a conjunction. Its conjuncts
are the degree check of the final fold, `q.natDegree < d`, and every sampled consistency check,
`foldConsistent ω s hs w α q (zs m) i` for every query `m` and level `i`. The event contains the
degree check because locally consistent values can come from a polynomial above the degree bound.
The absence of bad folds is not part of the event. It is a premise of the bound, which the
language `finalLanguage` supplies: outside it, no fold was bad.

**Query bound.** `prob_queryChecksPass_le` bounds the query event by
`ENNReal.ofReal (1 - min θ δ) ^ l`. The bound holds for every adversarial history that has no bad
fold and has an input word at relative distance at least `δ` from the initial code. The error is
in `ℝ≥0∞`, as D16's costs are, with `θ` and `δ` real. If the revealed polynomial passes the
degree check, `exists_codeword_agree_of_foldConsistent` uses the local check bridge
(`roundConsistencyCheck_eq_foldValue`, with `fiberIndex_injective` and `fiberPoint_pow`) to turn
each passing check into a fold equation. Suppose the accepting positions are at least a `1 - θ`
fraction. Then backward lifting (`exists_polynomial_agree_on_schedule`) on them gives a codeword
of the initial code that agrees with the input word on them. `card_filter_foldConsistent_div_le`
combines this with `accepting_density_le_of_agreement`: the accepting positions have density at
most `1 - min θ δ`. The `l` independent uniform positions all accept with probability at most
`(1 - min θ δ) ^ l` (`Probability.prob_uniform_pi_mem_finset_eq`).

**Composition.** `fri_rbrSoundness` composes the rounds as the block composes them:

1. `Choreo.rbrSoundnessUsing_bind` composes `finalFold_rbrSoundness` and `queryRound_rbrSoundness`,
   from `boundaryLanguage k` to `Set.univ`. `uniformDraw_append` splits the uniform sampler of the
   tail into the samplers of the two rounds.
2. `Choreo.rbrSoundness_repeatUp` puts the fold rounds in front of the tail. It takes the
   languages of the loop indexed by `ℕ`. `boundaryLanguageNat ω s d θ δ i` is
   `boundaryLanguage ω s d θ δ i` for `i ≤ k` and the set of all inputs for `i > k`.
   `boundaryLanguageNat_of_lt` rewrites it back at every boundary that FRI meets.
3. `boundaryLanguage_zero` turns the language at boundary `0` into `proximityLanguage`.

**Error.** `friRbrError` places the errors of the rounds as `fri` places the rounds. It is
`Choreo.repeatNodes` with `foldingError i` at the challenge of fold round `i`, in front of
`finalQueryError`. `finalQueryError` is the `combineDraw` of `foldingError k` at the final
challenge and `ENNReal.ofReal (1 - min θ δ) ^ l` at the query vector. Every path meets each fold
and the query vector once. `sum_challengeNodesOn_friRbrError_le` bounds the sum along a path by
`∑ i, foldingError i + ENNReal.ofReal (1 - min θ δ) ^ l`, with
`Choreo.sum_challengeNodesOn_repeatNodes_le` and `sum_challengeNodesOn_combineDraw`. Then
`Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le` turns `fri_rbrSoundness` into `fri_nonAdaptiveSoundness`.

**Numerical use.** The theorems are symbolic, and a numerical instance needs more work.
`foldingError i` is the worst-case MCA probability of fold `i`. It is a supremum over all tuples
of `2 ^ s i` coefficient words on the next domain. The quantity under the supremum is the
probability that a uniform challenge breaks mutual correlated agreement of the powers generator
with the next code at radius `θ`. The proof does not compute it, and the total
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

**Knowledge soundness.** Section 8 proves round-by-round knowledge soundness with the same
errors.

## 8. Round-by-round knowledge soundness

`ArkLib/ProofSystem/Fri/Knowledge.lean` proves round-by-round knowledge soundness of the
verifier of `fri`, with the same sampler and the same errors as `fri_rbrSoundness`. The extractor
is computable and is in `ArkLib/ProofSystem/Fri/Extraction.lean`. The main statement is

```lean
theorem Fri.fri_rbrKnowledgeSoundness {WitOut : Type}
    (relOut : OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle → WitOut → Prop) :
    (oracleVerifier (fri ω s hs d l)).rbrKnowledgeSoundness (proximityRelation ω s d δ)
      (fun _ _ => relOut) (friRbrError ω s d l θ δ)
```

It holds for every `θ`, every `δ` and every output relation, with no hypothesis beyond the
schedule fit `hs`. The extractor ignores the output witness, and the output relation `True` is
the case to compare with the paper, where FRI has no output relation.

This section proves the round-by-round form. The legacy development proves the straight-line form
(`Fri/Spec/KnowledgeSoundness.lean`). The proof here imports none of it and transfers no theorem
from it. The extraction algorithm follows the legacy extractor. The recovery argument follows
GMW25, Corollary 5.6, and the recovery lemma proved here is weaker than that corollary (section
8.3). Section 8.4 maps the theorem to BCFW25, Definitions 4.1 and 4.2, and states where ArkLib's
definition differs from them.

### 8.1 Relations and witnesses

**The input relation.** `ProximityWitness ω s d δ f p` says that the polynomial `p` has degree
less than `2 ^ (∑ j, s j) * d` and that its evaluation on `ω` has relative distance less than
`δ` from the word `f` on `ω`. The input relation `proximityRelation ω s d δ x p` is
`ProximityWitness` of the input word `x.2 0`. Its language is `proximityLanguage ω s d δ`
(`proximityLanguage_eq`). The distance is strict: a polynomial at relative distance exactly `δ` is
not a witness. The witness is a `CPolynomial F`, the type of the honest prover's witness, and not
a `Polynomial F`, since the extractor computes it.

**The relations between the rounds.** Before the query round, each relation is the soundness
language of the same boundary (section 7) with "the input word is `δ`-close to the code" replaced
by "`p` is a close witness". After the query round the relation is the caller's output relation
`relOut`. The last column lists, for comparison, the languages of the separate soundness theorem
`fri_rbrSoundness`:

| Boundary | Relation at `(x, p)` | Language of `fri_rbrSoundness` (separate theorem) |
|---|---|---|
| before fold round `i`, `i ≤ k` | `boundaryRelation i`: `ProximityWitness (x.2 0) p`, or some fold `j < i` was bad | `boundaryLanguage i` |
| after the final fold | `finalRelation`: `ProximityWitness (x.2 0) p`, or some fold was bad, or the final polynomial has degree at least `d` | `finalLanguage` |
| after the query round | `relOut`, any relation | `Set.univ` |

At boundary `0` no fold has happened, and `boundaryRelation_zero` states that the relation is
`proximityRelation`. The witness type is `CPolynomial F` at every boundary before the query round.
After it the witness type is `WitOut`, the type of the output relation.

The output language of the knowledge theorem is `{out | ∃ w, relOut out w}`, not `Set.univ` in
general. For `WitOut := Unit` and `relOut := True` it is every output. For `relOut := False` it is
empty: no transcript then has a valid output witness, and the full-transcript condition holds
vacuously.

At every boundary before the query round, the witness `p` is a candidate polynomial for the
original input word `x.2 0`. It is not the honest prover's witness. The honest prover's witness
changes at each fold (`foldRound` outputs the folded polynomial `fold s i p β`), while the
knowledge witness stays a candidate for the input word. On the backward run it is the polynomial
that the query round's leaf map extracts.

### 8.2 The knowledge state function and the extractor

Each round proves its knowledge soundness from one bad event at its challenge through
`Choreo.oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents`
(`ArkLib/Interactive/Choreo/KnowledgeBadEvents.lean`). That lemma builds the knowledge state
function `Choreo.badEventsKnowledgeStateFunction`, an instance of
`KnowledgeStateFunction.ofBadEvents`
(`ArkLib/Interactive/Security/RoundByRound/KnowledgeBadEvents.lean`):

- the witness type is `CPolynomial F` at every partial transcript of the round;
- the state of a witness `p` is "the round's input relation holds at `p`, or the round's bad event
  has happened";
- every step map, at a prover move and at a challenge, returns its witness unchanged;
- on a valid output, the leaf map gives a witness of the round's leaf state: the round's input
  relation holds at it, or the round's bad event has happened on the transcript.

The fold rounds and the final fold use the leaf map `fun _ _ p => p`: they return the candidate
polynomial after the round unchanged. That polynomial comes from the extraction at the end of the
query round, not from the honest prover. The query round is the one step that does real work. Its
leaf map ignores the output witness and runs the extractor on the round's input, the challenges
`α`, the final polynomial `q` and the words `w`:

```lean
def Fri.extractPolynomial (w : Fin (k + 1) → F → F) (α : Fin (k + 1) → F)
    (q : CPolynomial F) : CPolynomial F
```

(with `ω s hs d` explicit before `w`). The extractor scans the positions `0, …, 2 ^ n - 1` of the
initial domain in order and keeps the first `D = 2 ^ (∑ j, s j) * d` positions at which every
fold check `foldConsistent ω s hs w α q z i` holds. It stops as soon as it has `D` of them
(`takeFilterFin`). The scan produces each position when it tests it and holds only the kept
positions, at most `D` of them. It never builds the list of all `2 ^ n` positions.
`takeFilterFin_eq` identifies the scan with `((List.finRange (2 ^ n)).filter _).take D`, the form
that the recovery proof uses. The extractor then interpolates the input word `w 0` on the points
`ω z` of the kept positions, with the quadratic nodal interpolation
`CompPoly.Arithmetic.interpolateNodal`. If fewer than `D` positions pass, it interpolates on all
of them.

The composition theorems glue the round state functions (`KnowledgeStateFunction.append` in
`ArkLib/Interactive/Security/Composition/KnowledgeStateFunction.lean`, used by
`OracleVerifier.rbrKnowledgeSoundnessUsing_append`). The composite state differs from the round
states in two ways:

- **Acceptance gate.** Inside a later round, the composite state is that round's state at the
  round's input statement, conjoined with a gate: the verifier of the earlier rounds accepts their
  transcript with that statement as output (`KnowledgeStateFunction.condition`). A true state
  inside a later round therefore implies that the verifier accepts the earlier part of the
  transcript.
- **`Option` prefix witnesses.** Inside an earlier round, the composite witness is an `Option` of
  that round's witness. A failed extraction in a later round propagates back as `none`, and the
  composite state there asks for `some` witness with true state.

The extractor of `fri` therefore does real work only at the end of the transcript, where it runs
`extractPolynomial`. Every other step returns its witness unchanged, wrapped in `some` across the
seams, and `extractRoot` returns the witness at the root.

### 8.3 Errors

The fold rounds and the final fold share their bad events with the soundness proof
(`foldBadEvents`, `finalBadEvents`). The query round has its own event,
`queryKnowledgeBadEvents`, which differs from the soundness event `QueryChecksPass`. The errors
are those of `fri_rbrSoundness`:

| Round | Bad event at the challenge | Bound | Error |
|---|---|---|---|
| fold round `i` | `foldBadEvents`: `FoldBad` at `β` for the last word | `prob_foldBad_le` | `foldingError i` |
| final fold | `finalBadEvents`: `FoldBad` at `β` for the last word | `prob_foldBad_le` | `foldingError k` |
| query round | `queryKnowledgeBadEvents`: every fold check holds at every query, and `finalRelation` fails at the extracted polynomial | `prob_queryKnowledgeBad_le` | `ENNReal.ofReal (1 - min θ δ) ^ l` |

The fold bound holds for every word, and the fold rounds need nothing more. The query event
differs from the soundness event `QueryChecksPass`, because knowledge soundness bounds every input,
including inputs whose word is close to the code. The soundness bound `prob_queryChecksPass_le`
assumes a far input word, and the knowledge bound cannot. The query event instead contains the
failure of `finalRelation` at the extracted polynomial. That failure does not depend on the query
vector. If `finalRelation` holds there, the event is empty. If it fails, no fold was bad, the
final polynomial has degree less than `d`, and the extracted polynomial is not a close witness.
Let `S` be the set of positions at which every fold check holds (`acceptingSet`). Suppose
`|S| / 2 ^ n > 1 - min θ δ`. Then `|S| ≥ 2 ^ n (1 - θ)`, and the recovery lemma below shows that
the extracted polynomial has degree less than `D` and agrees with the input word on `S`. Its
relative distance from the input word is then at most `1 - |S| / 2 ^ n < min θ δ ≤ δ`, and it is
a close witness, a contradiction. Hence `|S| / 2 ^ n ≤ 1 - min θ δ` (`card_acceptingSet_div_le`),
and `l` uniform positions all land in `S` with probability at most
`ENNReal.ofReal (1 - min θ δ) ^ l`. The argument has no case split on the input word, and the
error matches the soundness error.

**The recovery lemma** (`extractPolynomial_spec`). The argument follows GMW25, Corollary 5.6.
Suppose no fold is bad, the final polynomial has degree less than `d`, and `|S| ≥ 2 ^ n (1 - θ)`.
Then `extractPolynomial` has degree less than `D` and agrees with `w 0` on `ω z` for every
`z ∈ S`. `exists_codeword_agree_of_foldConsistent` (the soundness proof's lemma) gives a
polynomial `u` of degree less than `D` that agrees with the input word on `S`. If at least `D` positions pass, the
extractor interpolates on `D` distinct points of `S`, and the interpolant is `u`
(`Lagrange.eq_interpolate_of_eval_eq`). Otherwise it interpolates on all of `S`, and the
interpolant has degree less than `|S| < D` and agrees with the word on `S` by construction.

The lemma states interpolation and agreement on `S`, and nothing more. The corollary also states
binding. From a safe prefix, with at least one query, its lower bound on the probability that the
query round's state becomes true gives a passing density of at least `1 - δ`. The radius
conditions `δ ≤ θ` and `δ ≤ 1 - ρ` then give enough passing positions to determine a unique
codeword, and interpolating any `D` of them recovers it. `extractPolynomial_spec` states no
uniqueness. For large `θ` its hypothesis allows fewer than `D` passing positions, even none. For
example, take the honest committed words, `d = 1` and `θ = 1`, and change the final constant by
one. Every fold challenge is safe, the final polynomial still has degree less than `d`, and no
position passes. Every polynomial agrees with the word on the empty set, and the extractor returns
`0`. When `0 < |S| < D`, several polynomials of degree less than `D` agree with the word on `S`,
and the extractor returns one of them. The density argument above needs only degree and
agreement.

The legacy extractor fails when fewer than `D` positions pass. Its theorem therefore assumes
`min θ δ ≤ 1 - D / 2 ^ n`. Interpolating on all passing positions removes that hypothesis.

### 8.4 Relation to BCFW25 Definitions 4.1 and 4.2

`fri_rbrKnowledgeSoundness` is an instance of ArkLib's round-by-round knowledge soundness
(`rbrKnowledgeSoundness`), an unmeasured variant of BCFW25, Definitions 4.1 and 4.2. The
module docstring of `ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean` maps the
paper's conditions to the fields of `KnowledgeStateFunction` and lists, under "Differences from
the papers", how the definition differs in general. This section shows how the FRI proof meets
each field and states the three differences that matter for FRI.

The fields, as the FRI proof meets them:

- **Empty transcript** (the "only if" half of condition 1). At the root no challenge has been
  drawn, and the state of `p` is `proximityRelation x p`. The root map of
  `KnowledgeStateFunction.ofBadEvents` returns `p` itself.
- **Prover moves** (condition 2, read forwards). The committed word and the final polynomial keep
  the state and the witness (`KnowledgeStateFunction.ofBadEvents`, prover-move case).
- **Full transcript** (the "if" half of condition 3, through the leaf map). Each round's
  `hterminal` reads its output off the script's `eval` (`eval_foldRound`, `eval_finalFold`,
  `eval_queryRound`). A fold round with output relation `boundaryRelation (i + 1)` gives
  `boundaryRelation i` or `FoldBad` at its challenge, by the `Fin.lastCases` split of
  `safeBoundary_foldRound`. The final fold gives `boundaryRelation k` or `FoldBad` once its degree
  check passes. The query round gives `finalRelation` at the extracted polynomial, or its bad
  event, by a case split on that relation and the checks of `eval_queryRound`.
- **The challenge bound** (Definition 4.2). A bad step at a challenge implies the round's bad
  event (`KnowledgeStateFunction.locallyBounded_ofBadEvents`), and the table of section
  8.3 bounds it.

The differences:

- **Endpoints.** BCFW25 states conditions 1 and 3 as equivalences on one witness. ArkLib asks for
  one direction of each, through the typed maps `extractRoot` and `extractLeaf`. In the state
  function that the proof builds, the root state is exactly the input relation, with the identity
  on polynomials (up to the `Option` wrapper of section 8.2). The theorem is an existential and
  does not export this. At the leaf only the
  forward direction holds: a valid output witness makes the leaf state true at the extracted
  polynomial. The converse fails. The query round's leaf state can be true on a rejected
  transcript, for example when the extracted polynomial is close to the input word but some
  sampled fold check fails.
- **The radius.** Definition 4.2 asks for one state function and one extractor for every radius
  in its range `0 < δ < δ⋆`, with a closed proximity bound. `fri_rbrKnowledgeSoundness` is stated for one `δ` (and one `θ`),
  and each instance asserts its own state function. The leaf algorithm `extractPolynomial` reads
  neither `θ` nor `δ`, but no theorem states that one state function serves every radius. The
  input relation uses strict distance, `< δ`, where the paper's bound is closed.
- **Timing.** Definition 4.2 bounds the extractor's running time at each round. The theorem is an
  existential over a state function whose maps carry no time bound. The query round's leaf
  algorithm has an operation bound as a measured program: `extractProgram` returns
  `extractPolynomial`, and `profileArithmetic_extractProgram_le` bounds its arithmetic
  instructions, scan and interpolation together, for each kind of instruction (section 8.6). The
  state function of `fri_rbrKnowledgeSoundness` does not carry this budget. The measured state
  function `friMeasuredKnowledgeStateFunction` of section 8.7 carries it. It pairs the named state
  function `friKnowledgeStateFunction`, which has a guarded leaf, with the stage programs
  `friMeasuredStages`. The stage programs compute its extraction, and along every transcript they
  cost at most `extractCostBound n s d d` for each kind of instruction.
  `fri_nonAdaptiveKnowledgeSoundnessWithResources` states straight-line knowledge soundness of `fri`
  with an extractor that is realized by a program built from these stage programs: the program's
  run returns what the extractor returns, and its declared instructions fit that budget
  (section 8.7). No theorem
  states round-by-round knowledge soundness with a time bound in the sense of Definition 4.2.

The trick of `KnowledgeOfSoundness.lean` ("the input is in the language, or the soundness state
holds") gives knowledge soundness only for `Unit` witnesses, and the proof does not use it.

### 8.5 Composition

`fri_rbrKnowledgeSoundness` composes the rounds as `fri_rbrSoundness` does, with the knowledge
theorems of `ArkLib/Interactive/Choreo/Knowledge.lean`:

1. `Choreo.rbrKnowledgeSoundnessUsing_bind` composes `finalFold_rbrKnowledgeSoundness` and
   `queryRound_rbrKnowledgeSoundness`, from `boundaryRelation k` to `relOut`.
2. `Choreo.rbrKnowledgeSoundness_repeatUp` puts the fold rounds
   (`foldRound_rbrKnowledgeSoundness`) in front, with the relations `boundaryRelationNat`,
   indexed by `ℕ` as `boundaryLanguageNat` is.
3. `boundaryRelation_zero` turns the relation at boundary `0` into `proximityRelation`.

The state function decomposes by round, and no knowledge certificate on the whole script is
needed. Each composition theorem is proved from a named state function, which has the same
samplers and errors: `Choreo.bindKnowledgeStateFunction`, `Choreo.repeatUpKnowledgeStateFunction`
and `OracleVerifier.appendKnowledgeStateFunction`, each with a local boundedness lemma. Section
8.7 composes them for `fri`.

### 8.6 What is not proved

- **Knowledge soundness and its transforms.** The interaction layer derives state-restoration and
  Fiat–Shamir knowledge soundness from round-by-round knowledge soundness of a plain verifier
  (`Verifier.srKnowledgeSoundness_of_rbrKnowledgeSoundness`,
  `Verifier.fiatShamir_knowledgeSoundness_of_rbrKnowledgeSoundness`). Both take the sampler
  `challengeQueryImpl` of the plain protocol. `fri_rbrKnowledgeSoundness` is stated for the oracle
  verifier with the sampler `uniformDraw` of the oracle protocol. No lemma relates the two
  samplers for `toPlain`, and no corollary is stated (intended, not existing).
- **Extraction cost.** The extractor runs at most `2 ^ n` position checks, each of `k + 1` fold
  checks, and one interpolation on at most `D` nodes. The scan holds at most `D` positions at a
  time (`takeFilterFin`). `ExtractionCost.lean` gives the extractor, scan and interpolation
  together, as a program over `CompPoly.ArithmeticSpec F` (`extractProgram`). Each fold check
  interpolates the word at the `2 ^ s i` fiber points with `interpolateNodal`, evaluates the
  interpolant at `α i` by Horner's method and makes one equality test. The program returns
  `extractPolynomial` (`profileArithmetic_extractProgram_fst`).
  - *Budget.* For a final polynomial of at most `e` coefficients, the program's instructions on
    every execution path are at most `extractCostBound n s d e` for each kind
    (`profileArithmetic_extractProgram_le`). This budget charges every position all `k + 1` fold
    checks. It charges the final interpolation `nodalInterpolationProfileBoundUpTo D`, the
    componentwise maximum of `nodalInterpolationProfileBound` over at most `D` nodes, because that
    bound is not monotone in the number of nodes. No single node count need maximize every
    coordinate: at `D = 4` the maximum of `add` comes from four nodes and the maximum of `eq` from
    three. The additions, subtractions, multiplications, inversions and equality tests of the
    budget are each at most `2 ^ n * ((k + 1) * (8 * M ^ 2 + M + 1) + e) + 8 * D ^ 2`, where `M`
    is a common upper bound on the fiber sizes `2 ^ s j` (`extractCostBound_le`). The term
    `8 * D ^ 2` budgets the final interpolation through the cap `D` on the number of kept
    positions.
  - *The cap on `q` and the leaf stage.* The fold check at the last level evaluates `q`, and no
    other part of the input bounds the number of coefficients of `q`. The budget therefore takes
    the cap `e`. `extractBudgetedProgram` packages the program as a `BudgetedProgram` on the
    inputs `(w, α, q)` with at most `e` coefficients in `q`. The query round's leaf map receives
    every final statement, including one whose final polynomial fails the degree check. A leaf
    stage of `MeasuredStages` is indexed by the statement and the transcript prefix, which fix
    `q`, and it can choose `e := q.val.size`. The program with the uniform cap `e = d` takes
    exactly the inputs with `q.val.size ≤ d`. The degree check `q.natDegree < d` implies this
    (`profileArithmetic_extractProgram_le_of_natDegree_lt`), and the guard of section 8.7 tests
    it directly.
  - *Accounting.* The program charges field operations, the reads of the interpolation and
    Horner programs, and their metadata ticks. It does not charge computing fiber, fold and domain points, reading `w` and
    `α`, or index and list bookkeeping. Direct access to the supplied `q` and to the length of
    its coefficient array has no separate instruction charge. The legacy extractor charges more:
    reads of the retained words, domain points, challenges and final polynomial, a request for the
    degree of the final polynomial, setup and cache operations, and point arithmetic such as the
    squarings that compute projected query points. The count of `ExtractionCost.lean` is narrower
    in those respects. The legacy extractor also rejects a final polynomial of degree at least `d`
    before its scan, and its budget needs no cap on `q`. The legacy cost bounds
    (`Fri/Spec/Extraction/*Cost.lean`) are for the legacy program.
  - *The measured state function.* Section 8.7 gives `extractBudgetedProgram` as the program of
    the query round's leaf stage, behind a guard on the size of `q`.
- **State-restoration knowledge with a measured extractor.** The straight-line form is proved
  (`fri_nonAdaptiveKnowledgeSoundnessWithResources`, section 8.7). A state-restoration knowledge
  theorem for `fri` whose extractor is the composed program of section 8.7, with its budget, is
  intended, not existing. The Choreo state-restoration theorem (#1765) has no measured form yet.
- **Batched FRI.** Knowledge soundness of `batchedFri` is proved (section 9.4). Its extractor
  decodes the input words with `Classical.epsilon` and is not computable. A computable decoder for
  joint proximity is intended, not existing.

### 8.7 The measured state function

`ArkLib/ProofSystem/Fri/MeasuredKnowledge.lean` names a state function for the verifier of
`fri` and gives it stage programs (`KnowledgeStateFunction.MeasuredStages`) over the arithmetic
instruction set, with costs in `CompPoly.ArithmeticCost`.

- **The state function.** `friKnowledgeStateFunction relOut` composes the bad-event state
  functions of the fold rounds, of the final fold and of the query round with
  `Choreo.bindKnowledgeStateFunction` and `Choreo.repeatUpKnowledgeStateFunction`, and weakens
  the input relation `boundaryRelationNat 0` to `proximityRelation`
  (`KnowledgeStateFunction.weakenInput`). It is locally bounded with the uniform sampler and the
  errors `friRbrError` (`locallyBounded_friKnowledgeStateFunction`), as in
  `fri_rbrKnowledgeSoundness`.
- **The guarded leaf.** The leaf of the query round is `guardedExtract`: `extractPolynomial` if
  the final polynomial `q` has at most `d` coefficients, and `0` otherwise. The guard does not
  change the knowledge relation. A polynomial with more than `d` coefficients has degree at least
  `d`, and `finalRelation` then holds at every polynomial through its disjunct
  `¬ q.natDegree < d` (`finalRelation_guardedExtract_iff`). Without the guard, the leaf stage
  would have no uniform budget (section 8.6).
- **What is charged.** Only the leaf of the query round: `extractBudgetedProgram ω s hs d d` on
  `(w, α, q)` when the guard passes, and nothing otherwise (`guardedExtractProgram`). The root
  and step maps of every round carry the witness back unchanged, the leaves of the fold rounds
  and of the final fold return the polynomial witness, and these stages are free programs
  (`BudgetedProgram.ofFun`). The seams of `bind` and `repeatUp` charge the prefix step, the prefix
  leaf and the suffix root, which are all free here (`Choreo.appendSeamAtMost_zero`). The guard
  reads the length of the coefficient array of `q` when the leaf stage is chosen from the
  statement. As in section 8.6, that read is not charged.
- **The budget.** The stages have zero root and step budgets and the leaf budget
  `extractCostBound n s d d` (`budgetAtMost_friMeasuredStages`). The composed program computes
  the extraction along the transcript (`run_friMeasuredStages`) and its budget is at most
  `extractCostBound n s d d` (`programAlong_budget_friMeasuredStages_le`). Its additions,
  subtractions, multiplications, inversions and equality tests are each at most
  `2 ^ n * ((k + 1) * (8 * M ^ 2 + M + 1) + d) + 8 * (2 ^ (∑ j, s j) * d) ^ 2`, where `M` is a
  common upper bound on the fiber sizes `2 ^ s j`, as in section 8.6
  (`programAlong_budget_friMeasuredStages_le_closedForm`).
- **Measured composition.** `ArkLib/Interactive/Security/Composition/MeasuredStages.lean` composes
  stage programs along `KnowledgeStateFunction.append`, and
  `ArkLib/Interactive/Choreo/MeasuredKnowledge.lean` does so for `bindPath`, `bind`, `repeatUp`
  and bad events. A step program has one budget for all moves at its node, and the step at every
  move of `tr₁` reserves a bound on the seam. Along `tr₁ ++ tr₂` the composed stage programs
  therefore have a budget of at most the budgets along `tr₁` and along `tr₂` plus `|tr₁|` times
  that bound (`programAlong_budget_append_le`). The named program
  `MeasuredStages.appendProgramAlong` runs the suffix program along `tr₂` and, when it returns a
  witness, the prefix program along `tr₁`. It computes the same extraction, and its budget is the sum of the two
  budgets (`appendProgramAlong_budget`; `Choreo.bindPathProgramAlong_budget` and
  `Choreo.bindProgramAlong_budget` for scripts). The measured form of `repeatUp` asks for zero
  root and leaf budgets in the rounds and a zero root budget in the tail, which makes every seam
  free. The seams of `fri` are free, and its budget is the same in both forms.
- **Knowledge soundness.** `ArkLib/ProofSystem/Fri/MeasuredKnowledgeSoundness.lean` applies
  `OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources_of_rbrKnowledgeSoundnessUsing` to the
  measured state function with the output witness `Unit` and the output relation `True`
  (`friStraightLineMeasured`). The verifier of `fri`, with every challenge drawn uniformly, is
  non-adaptively knowledge sound from `proximityRelation` to every output relation, for every output
  decoder, with the straight-line extractor `friStraightLineExtractor`
  (`fri_nonAdaptiveKnowledgeSoundnessWithResources`). The error is the largest sum of `friRbrError`
  along a path, and `fri_nonAdaptiveKnowledgeSoundnessWithResources_le` bounds it by
  `∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l`, the error of `fri_nonAdaptiveSoundness`. The
  extractor returns the run of `friStraightLineProgram`, which decodes the output witness to `()`
  for free and runs the stage programs (`run_friStraightLineProgram`). Every execution path of that
  program costs at most `extractCostBound n s d d`, independent of the input and the transcript,
  because the root and step budgets are `0`.
- **The tests.** `ArkLibTest/ProofSystem/Fri/Knowledge.lean` runs the composed program on
  the `ZMod 17` fixture. On the honest words, and with the input word changed at one point, it
  returns the extraction `p₀`, charges exactly the instructions of `extractProgram`, and fits the
  budget. With a final polynomial of two coefficients the guard fails, and it returns `0` with no
  instruction. The program of the straight-line extractor gives the same results, and
  `fri_nonAdaptiveKnowledgeSoundnessWithResources_le` instantiates on the fixture.

## 9. Batched FRI

Batched FRI tests `m + 1` words at once. The verifier sends a uniform seed `x : S`, and FRI runs
on the combined word `∑ i, G x i • f i`, where `G : CoreDefinitions.Generator S (Fin (m + 1)) F`
is a parameter. No combined word is committed: the combined word is a virtual oracle over the
input words. The modules are in `ArkLib/ProofSystem/Fri/Batched/`. They are not under
`ArkLib/ProofSystem/BatchedFri/`, because the import checker treats every module under that prefix
as legacy batched FRI. No module imports legacy batched FRI, and no result is transferred from it.

### 9.1 The batching round

```lean
def batchRound (G : CoreDefinitions.Generator S (Fin (m + 1)) F) :
    OracleScript Unit (batchInput F m).bundle (Fin 0 → F) (historySlot F 0).bundle
      (batchProtocolSpec S) (Fin (m + 1) → CPolynomial F) (CPolynomial F) :=
  protocol
    input (), oracles f, witness ps
    verifier sends challenge x : S
    output Fin.elim0, oracles (combineWords (G x)).comp f, witness ∑ i, G x i • ps i
```

`batchProtocolSpec S` is `OracleProtocolSpec.challenge S OracleProtocolSpec.done`. The input oracle is
`batchInput F m`, the `m + 1` input words queried pointwise. It is the slot of FRI's word history
`historySlot F m`, read here as the batch of input words rather than as the words of `m` folds.
The output is FRI's input: the empty list of challenges and the history slot of one word. The
round makes no checks, since FRI tests the combined word. The whole protocol is one block:

```lean
def batchedFri :
    OracleScript Unit (batchInput F m).bundle (FinalStatement F k) (historySlot F k).bundle
      (batchedFriProtocolSpec F S n k l) (Fin (m + 1) → CPolynomial F) (CPolynomial F) :=
  protocol
    input x, witness ps
    run batchRound G
    run fri ω s hs d l
```

The first `run` is `Choreo.bind`: FRI starts from the statement and oracles that the batching
round outputs (`batchedFri_eq_bind`, by `rfl`). The protocol `batchedFriProtocolSpec F S n k l` is
`FreeM.append (batchProtocolSpec S) fun _ => friProtocolSpec F n k l`. The verifier, the prover, the
uniform sampler and the oracle reduction are computable, and the test runs them with `#eval`. The
FRI scripts are unchanged.

**The virtual combined oracle.** `combineWords a` is an `OracleMap` from `batchInput F m` to the
history slot of one word. Its function is `fun w _ y => ∑ i, a i * w i y`. Its implementation
answers the query `(0, y)` with the verifier program `combineQuery a y`. That program queries
every input word at `y` through `VerifierComp.sumFin` and sums the answers weighted by `a`. The
implementation is `(combineQuery a y).value (OracleMap.id _)`, and its law follows from
`VerifierComp.simulate_value` and `eval_combineQuery`. The output oracle of the round is
`(combineWords (G x)).comp f`, the composition with the input handle, as in the Sumcheck round
with a virtual output oracle. One query to the combined word at `y` queries `(i, y)` once for each
input word `i`, also when the coefficient `a i` is `0`. The test uses the fixture with two input
words and the seeds `3` and `0`. It logs every query of the verifier of `batchedFri`, tagged by its
source. A query to word `0` of the exported history reads input word `0` and input word `1`, both at
the requested point. A query to word `1` reads the word that the prover sent, once, and no input
word. The framework needed no new piece.

### 9.2 Completeness

The input relation states that every input word is the evaluation on `ω` of its polynomial, of
degree less than `foldingDegree s d 0`. This is the hypothesis of FRI's relation at boundary `0`:

```lean
def batchRel :
    Set ((Unit × (Fin (m + 1) → F → F)) × (Fin (m + 1) → CPolynomial F)) :=
  {x | ∀ i, (∀ z, x.1.2 i (ω z) = (x.2 i).eval (ω z)) ∧
    (x.2 i).natDegree < foldingDegree s d 0}

theorem batchedFri_completeness
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (batchedFriProtocolSpec F S n k l))) :
    (Choreo.oracleReduction (batchedFri ω s hs d l G)).completeness oracle (batchRel ω s d)
      (finalRel ω s d) 0
```

`batchRound_perfectlyComplete` proves that the batching round maps `batchRel` into
`foldRel ω s d 0` for every seed. The proof uses linearity of evaluation
(`Polynomial.generatorBatch_eval`) and of the degree bound
(`Polynomial.natDegree_generatorBatch_lt`). Both lemmas are in
`ArkLib/Data/Polynomial/GeneratorBatch.lean`, and the proof applies them through
`CPolynomial.toPoly`.
`Choreo.PerfectlyComplete.bind` composes it with `fri_perfectlyComplete`, and the theorem holds for
every challenge oracle. The hypotheses match FRI's: FRI's input relation `foldRel ω s d 0` asks
the same of one word.

### 9.3 Soundness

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
compose at the same radius. When the seed is not bad, the combined word has distance greater
than `δ` from `C`. In particular, it is not within distance `< δ`.
`combineWords_not_mem_proximityLanguage` states this step. FRI's soundness then applies to the
combined word at the same `δ`. The batched language is the closed one because `caError` is stated
for it. A tuple at joint distance exactly `δ` is in the language and needs no bound.

The composition at the same radius is conservative at equality. `BatchBad` charges the seed when
the combination is at distance exactly `δ` from `C`. Such a combination is already outside FRI's
strict language, and FRI's bound would apply to it. Such seeds exist for inputs outside the
language. On the test fixture, changing each of two honest words at a different point gives
joint distance `2 / 8`. The seed `0` then gives a combination at distance `1 / 8`. The test
proves the boundary case with one corruption. At `δ = 1 / 8`, the changed words are in the closed
language, the seed `3` is bad for them, and the combined word is outside FRI's strict language.

**The batching round.** `batchRound_rbrSoundness` proves that the batching round is
round-by-round sound from `batchedProximityLanguage ω s d δ` to FRI's input language
`proximityLanguage ω s d δ`, with the uniform sampler and error `caError G C δ δ`. Its bad event
`batchBadEvents` is `BatchBad` at the seed, bounded by `prob_batchBad_le`. A seed that is not bad
leaves FRI a word outside its language (`combineWords_not_mem_proximityLanguage`).
`Choreo.rbrSoundnessUsing_bind` composes it with `fri_rbrSoundness`. `batchedFriRbrError` assigns
`caError G C δ δ` to the seed and FRI's `friRbrError` to the challenges after it, through
`combineDraw`. `sum_challengeNodesOn_batchedFriRbrError_le` bounds the error of a whole run by
`caError G C δ δ + (∑ j, foldingError j + ENNReal.ofReal (1 - min θ δ) ^ l)`.

The theorems, with `C` as above:

```lean
theorem batchedFri_rbrSoundness :
    (oracleVerifier (batchedFri ω s hs d l G)).rbrSoundness (batchedProximityLanguage ω s d δ)
      Set.univ (batchedFriRbrError ω s d l G θ δ)

theorem batchedFri_nonAdaptiveSoundness :
    (oracleVerifier (batchedFri ω s hs d l G)).nonAdaptiveSoundness
      (.ofStateless ⟨uniformDraw (batchedFriProtocolSpec F S n k l)⟩)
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
hypothesis is the schedule fit `hs`, which FRI needs. The test instantiates
`batchedFri_nonAdaptiveSoundness` on the `ZMod 17` fixture with two words, the generator `x ↦ ![1, x]`,
radii `θ = δ = 1 / 16` and eight queries. It proves that the honest words are in
`batchedProximityLanguage` at `1 / 16` and that the words with one point changed are not. The
instance therefore applies to an input outside the language.

**Numerical use.** As in section 7, the theorems are symbolic. `caError G C δ δ` is a supremum
over all word stacks. ArkLib bounds it for two generator families on Reed–Solomon codes. Both
bounds hold below the Johnson radius `1 - ReedSolomon.sqrtRate deg domain`:
[`caError_powers_le`](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/GeneratorBounds.lean)
for the powers generator `univariatePowersGenerator F m`, and
[`caError_affineSpace_le`](../../../ArkLib/Data/CodingTheory/ProximityGap/BCIKS20/GeneratorBounds.lean)
for the affine-space generator `AffineSpaceGenerator F m`.
[`Generators.lean`](../../../ArkLib/ProofSystem/Fri/Batched/Generators.lean) restates the batching
round and whole-protocol soundness theorems for any `ε ≥ caError G C δ δ`
(`batchedFri_nonAdaptiveSoundness_of_caError_le`) and specializes them to these two generators
and to the multilinear generator `multilinearBatchGenerator F t`. The multilinear instances use
`caError_multilinearBatch_le`, with error `t * 2 ^ n / |F|` up to the relative unique-decoding
radius, and `caError_multilinearBatch_le_johnson`, with error
`t * affineLineMcaJohnsonError (2 ^ n) |F| δ_min η` below the 1.5-Johnson radius. No theorem
certifies a numerical instance.

### 9.4 Knowledge soundness

`ArkLib/ProofSystem/Fri/Batched/Knowledge.lean` proves round-by-round knowledge soundness of
the verifier of `batchedFri`, with the same sampler and the same errors as
`batchedFri_rbrSoundness`:

```lean
theorem batchedFri_rbrKnowledgeSoundness {WitOut : Type}
    (relOut : OracleVerifier.Output (FinalStatement F k) (historySlot F k).bundle → WitOut → Prop) :
    (oracleVerifier (batchedFri ω s hs d l G)).rbrKnowledgeSoundness
      (batchedProximityRelation ω s d δ) (fun _ _ => relOut) (batchedFriRbrError ω s d l G θ δ)
```

It holds for every generator `G`, every real `θ`, every `δ : ℝ≥0` and every output relation, with
no hypothesis beyond the schedule fit `hs`. `Choreo.rbrKnowledgeSoundnessUsing_bind` composes the
batching round (`batchRound_rbrKnowledgeSoundness`) with `fri_rbrKnowledgeSoundness`, after
`uniformDraw_append` splits the sampler. The errors are those of soundness, `batchedFriRbrError`:
`caError G C δ δ` at the seed and `friRbrError` after it.

**The input relation.** The witness is the honest prover's witness, a family
`ps : Fin (m + 1) → CPolynomial F`:

```lean
def batchedProximityRelation (δ : ℝ≥0) (x : Unit × (batchInput F m).bundle.Data)
    (ps : Fin (m + 1) → CPolynomial F) : Prop :=
  (∀ i, (ps i).natDegree < 2 ^ (∑ j, (s j : ℕ)) * (d : ℕ)) ∧
    δᵣ(⋈|batchStack ω x.2, ⋈|batchStack ω fun i y => (ps i).eval y) ≤ δ
```

Every `ps i` has degree less than `2 ^ (∑ j, s j) * d`, and the interleaved stack of the input
words on `ω` has relative distance at most `δ` from the interleaved stack of the evaluations of
`ps`. This is the convention of `jointProximity`: the distance is that of the interleaved words,
and the inequality is closed. Its language is `batchedProximityLanguage ω s d δ`
(`batchedProximityLanguage_eq`). FRI's input relation `proximityRelation ω s d δ` uses the strict
inequality (section 8.1). The two relations have different radii conventions because their
languages do.

**The batching round.** `batchRound_rbrKnowledgeSoundness` proves that the batching round is
round-by-round knowledge sound from `batchedProximityRelation ω s d δ` to
`proximityRelation ω s d δ`, with the uniform sampler and error `caError G C δ δ`. The proof uses
`Choreo.oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents` with one bad event at the seed:

| Round | Bad event at the seed | Bound | Error |
|---|---|---|---|
| batching round | `batchKnowledgeBadEvents`: the input is outside `batchedProximityLanguage` and `BatchBad` holds | `prob_batchKnowledgeBad_le` | `caError G C δ δ` |

Knowledge soundness bounds the event for every input. Inside the language the event is empty.
Outside it, `prob_batchBad_le` bounds `BatchBad` by `caError G C δ δ`.

**The extractor.** The leaf map ignores the seed and FRI's witness for the combined word. It
returns `Classical.epsilon (batchedProximityRelation ω s d δ x)`, a witness of the input relation
whenever one exists. The full-transcript condition splits on the input `x`:

- Inside the language, `batchedProximityLanguage_eq` gives a witness, and the epsilon term
  satisfies the input relation.
- Outside the language, a strict FRI witness implies that the seed is bad. FRI's relation at the
  combined word gives a polynomial `p` of degree less than `2 ^ (∑ j, s j) * d` at relative
  distance less than `δ` from the combined word. The evaluation of `p` is a codeword, the combined
  word has relative distance at most `δ` from `C`, and `BatchBad` holds
  (`batchBad_of_proximityRelation`).

**Strict and closed radii.** FRI's relation is strict, and `BatchBad` is closed. A strict bound
implies the closed one at the same `δ`, and the round composes at one radius with no loss. This is
the same step as in soundness (section 9.3), read the other way: soundness needs a good seed to
leave FRI outside its strict language, and knowledge needs FRI's strict witness to make the seed
bad.

**Computability.** The extractor decodes with `Classical.epsilon` and is not computable. It is an
object of the proof, inside the existential of `rbrKnowledgeSoundnessUsing`, and no definition
in the module is `noncomputable`. The scripts, the verifier, the prover and the sampler are
unchanged and stay computable. ArkLib has no computable decoder for joint proximity to a
Reed–Solomon code over an arbitrary field. FRI's extractor recovers one polynomial from the fold
checks, and the polynomials of the individual input words cannot be recovered from the combined
word alone. A computable decoder, for example a list decoder for the interleaved code, is
intended, not existing.

The test (`ArkLibTest/ProofSystem/Fri/Batched.lean`) checks the axioms of the new theorems.
It proves that the honest words of the `ZMod 17` fixture satisfy `batchedProximityRelation` with
the honest polynomials, and it instantiates `batchedFri_rbrKnowledgeSoundness` on the fixture.

## 10. Open items

- The fold rounds make no checks. All consistency checks are in the query round, as in the paper.
- The query program rereads the point shared by adjacent levels (section 3.2).
- Batched FRI's knowledge extractor decodes the input words with `Classical.epsilon`. A
  computable decoder is intended, not existing (section 9.4).
- Batched FRI has no certified numerical instance at production parameters (intended, not
  existing). Section 9.3 gives the generator instances, whose errors stay symbolic.
