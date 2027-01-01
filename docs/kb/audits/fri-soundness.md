# FRI soundness and specification audit

Source: [GMW25](../papers/GMW25.md), March 27, 2026 revision. The earlier
`zksecurity/simple-rbr-fri` development informs the proof strategy. Source provenance and
author credit are recorded on the paper page.

## Proof map

| Source obligation | ArkLib declaration | Scope |
| --- | --- | --- |
| Agreement of coefficient words lifts before folding | `Fri.exists_codeword_agree_of_coefficients` | Entire preimage of the agreement set |
| Folding failure implies MCA failure | `Fri.isMCA_of_foldingAgreementFailure` | One fixed input word, all witness sets |
| Folding-round probability | `Fri.foldingAgreementFailure_prob_le_powers` | Existing powers-MCA error value |
| Numerical folding bound | `Fri.foldingAgreementFailure_prob_le_generalizedJohnson` | Existing powers-MCA theorem with all hypotheses retained |
| Density cannot decrease under folding | `Fri.card_le_mul_card_sqFoldMapGen_image` | Existing index projection |
| Agreement propagates through a safe trace | `Fri.FoldTrace.exists_codeword_agree_on` | Any sufficiently large subset of accepting queries |
| Query-round probability | `Fri.FoldTrace.query_soundness_distance` | Fixed safe commitment trace; independent uniform queries |
| Corollary 5.6, algebraic conclusions | `Fri.FoldTrace.exists_codeword_of_query_probability` | Separate distance and tradeoff parameters; proximity, binding, interpolation, and erasure detection |
| Binding from probability | `Fri.FoldTrace.exists_unique_codeword_agree_of_query_probability` | Positive query count; `δ ≤ θ` and `δ ≤ 1 - d / 2^n` |
| Interpolation | `Fri.FoldTrace.interpolate_accepting_agrees` | Every cardinality-`d` subset of accepting positions |
| Erasure detection | `Fri.FoldTrace.not_accepts_of_disagreement` | A disagreement query forces rejection |
| Executable local-check bridge | `RoundConsistency.roundConsistencyCheck_eq_foldValue` | Arbitrary word; an injective enumeration of a complete block |

## Protocol theorems

These theorems concern the protocol block `Fri.fri ω s hs d l`
([`Fri/Protocol.lean`](../../../ArkLib/ProofSystem/Fri/Protocol.lean)) with every challenge
drawn uniformly.

| Source obligation | ArkLib declaration | Scope |
| --- | --- | --- |
| Folding-round probability, as a bad event | `Fri.prob_foldBad_le` | One fixed last word; error `foldingError i` |
| Query-round probability, as a bad event | `Fri.prob_queryChecksPass_le` | No bad fold and a `δ`-far input word; `l` uniform positions |
| Density of passing positions | `Fri.card_filter_foldConsistent_div_le` | Fraction at most `1 - min θ δ` |
| Round-by-round soundness | `Fri.fri_rbrSoundness` | Errors `friRbrError`: `foldingError i` at fold `i`, `ENNReal.ofReal (1 - min θ δ) ^ l` at the queries |
| Non-adaptive soundness | `Fri.fri_nonAdaptiveSoundness` | Inputs outside the strict `δ`-neighborhood (`proximityLanguage`); output language `Set.univ` |
| Extractor recovery | `Fri.extractPolynomial_spec` | No bad fold, final degree below `d`, passing density at least `1 - θ`; agreement on passing positions, no uniqueness |
| Query-round probability for knowledge | `Fri.prob_queryKnowledgeBad_le` | Every input; the event includes failure of `finalRelation` at the extracted polynomial |
| Round-by-round knowledge soundness | `Fri.fri_rbrKnowledgeSoundness` | Input relation `proximityRelation`; every output relation; errors `friRbrError`; no rate hypothesis |
| Extractor as a measured program | `Fri.profileArithmetic_extractProgram_fst` and `Fri.profileArithmetic_extractProgram_le` | Returns `extractPolynomial`; fits `extractCostBound n s d e` for a final polynomial with at most `e` coefficients |
| Straight-line knowledge soundness with a budget | `Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources` and `Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources_le` | Budget `extractCostBound n s d d`; closed-form error equal to the soundness error |
| Perfect completeness | `Fri.fri_completeness` | Codeword inputs; every challenge oracle |
| Completeness on close inputs | `Fri.fri_closeCompleteness` | Input word `δ`-close to the code; error `completenessError s δ l` |

## Parameters and conclusions

For folding exponents `s i`, final degree bound `d`, and `l` queries, the soundness error of
`Fri.fri_nonAdaptiveSoundness` is `∑ i, foldingError i + ENNReal.ofReal (1 - min θ δ) ^ l`.
`Fri.foldingError i` is the powers-MCA error of fold `i` at radius `θ`, taken in `ℝ≥0`. The
tradeoff parameter `θ` is independent of `δ`. The input language `Fri.proximityLanguage` holds
when the input word has relative distance less than `δ` from the initial code, so the theorem
bounds acceptance for every input at distance at least `δ`. The output language is `Set.univ`:
the game counts every accepting run.

The total bound is parametric in the worst-case MCA error value; it does not assert that
this value is small for every parameter choice. Each value is finite because it is at most
one, so conversion to `NNReal` loses no mass. Useful numerical bounds require the explicit
field-size, distance, slack, and radius hypotheses in `Fri/ErrorBounds.lean`.

The algebraic consequences of Corollary 5.6 assume a safe trace, positive initial degree
bound `d`, positive query count `t`, `δ ≤ θ`, `δ ≤ 1 - d / 2^n`, and acceptance probability
at least `(1 - δ)^t`. These imply positive acceptance probability and hence a valid final
word. The accepting positions have density at least `1 - δ`; they determine a unique
codeword within relative distance `δ` of the input. Interpolation on any `d` accepting
positions recovers that codeword, and any query at a disagreement position is rejected.
The theorem permits real parameters outside the paper's unit intervals whenever its
hypotheses hold, and in particular covers the paper's full parameter range.

## Specification properties

- Fold round `i` sends a challenge and commits the fold of the prover's polynomial as a new
  word. After `i` folds the verifier has oracle access to the words `w 0, …, w i`, including the
  original input word.
- The final fold sends a last challenge; the prover sends the final polynomial in the clear, and
  the verifier checks that its degree is less than `d`.
- The query round sends a whole `Fin l` vector of initial-domain positions and checks every fold
  along the path of each position. Uniform sampling gives independent queries with replacement.
- A folding exponent `s i` denotes the folding factor `2 ^ (s i)`. The block takes a proof that
  `∑ j, s j ≤ n`. Without it, the fiber indices of a fold could repeat and the fold check could
  accept words far from every codeword.

## Security architecture

The soundness proof follows the protocol block round by round
([`Fri/Soundness.lean`](../../../ArkLib/ProofSystem/Fri/Soundness.lean)). Each round is
round-by-round sound between two languages, with one bad event at its challenge
(`Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents`).

The intermediate languages are the complements of safety invariants. `SafeBoundary i` says that
the input word has relative distance at least `δ` from every codeword and that no fold before
boundary `i` was bad. `SafeFinal` adds that no fold was bad and that the final polynomial has
degree less than `d`. `boundaryLanguage i` and `finalLanguage` are the statements where these
invariants fail, so a soundness argument tracks a statement **outside** them. At boundary `0`,
`boundaryLanguage 0` is `proximityLanguage` (`boundaryLanguage_zero`).

1. Fold round `i` goes from `boundaryLanguage i` to `boundaryLanguage (i + 1)`: outside the input
   language the statement stays safe unless the challenge is bad, which happens when
   `FoldingAgreementFailure` holds for the last word (`FoldBad`).
2. The final fold goes from `boundaryLanguage k` to `finalLanguage`. Outside the input language
   the statement stays safe unless the final challenge is bad or the final polynomial fails the
   degree check.
3. The query round goes from `finalLanguage` to `Set.univ`. Outside `finalLanguage` the statement
   is safe, and the query vector is bad when every fold check holds at every query
   (`QueryChecksPass`).

`Choreo.rbrSoundnessUsing_bind` composes the final fold and the query round, and
`Choreo.rbrSoundness_repeatUp` puts the fold rounds in front of them. Ordinary soundness follows
by `Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le`: every path meets each fold and the query
vector once, and the errors along it sum to the total error
(`sum_challengeNodesOn_friRbrError_le`).

The knowledge proof ([`Fri/Knowledge.lean`](../../../ArkLib/ProofSystem/Fri/Knowledge.lean))
composes the rounds in the same way, with relations in place of languages: "the input word is
`δ`-close to the code" becomes "`p` is a close witness". The extractor carries the witness back
unchanged through every move except the end of the query round, where it runs
`extractPolynomial` on the committed words. The query event includes the failure of
`finalRelation` at the extracted polynomial, which does not depend on the queries. When that
failure holds, `extractPolynomial_spec` shows that few positions pass
(`card_acceptingSet_div_le`), and the bound has the soundness value.

The proof uses ArkLib's Reed–Solomon codes, distances, folding, and consolidated MCA API.
`Fri/ErrorBounds.lean` retains the field-size, minimum-distance, slack, and radius hypotheses
of the powers-MCA bound. Probability statements use native `Pr{...}[...]` semantics. Pure
agreement lemmas do not require a field sampler.

## Extraction correctness and operation counts

`Fri.extractPolynomial` ([`Fri/Extraction.lean`](../../../ArkLib/ProofSystem/Fri/Extraction.lean))
reads the history of committed words, the fold challenges and the final polynomial. It scans the
positions of the initial domain in index order, keeps the first `D = 2 ^ (∑ j, s j) * d`
positions at which every fold check passes, and interpolates the input word there with the
nodal interpolation `CompPoly.Arithmetic.interpolateNodal`. If fewer than `D` positions pass, it
interpolates at all of them. The extractor has no failure case, so the knowledge theorem needs no
hypothesis relating `θ`, `δ` and the rate. Its recovery lemma `Fri.extractPolynomial_spec`
states degree and agreement only. It states no binding: with few passing positions, several
polynomials agree with the input word there, and the extractor returns one of them.

`Fri.extractProgram`
([`Fri/ExtractionCost.lean`](../../../ArkLib/ProofSystem/Fri/ExtractionCost.lean)) is the same
extractor, scan and interpolation together, as a named program over the arithmetic instruction
set `CompPoly.ArithmeticSpec F`. `Fri.profileArithmetic_extractProgram_fst` proves that it returns
`extractPolynomial`, and `Fri.profileArithmetic_extractProgram_le` bounds its instructions of
each kind by the vector `extractCostBound n s d e`, where `e` bounds the number of coefficients
of the final polynomial. Each program has one completed path, so a profile bound bounds every
execution path. `Fri.extractCostBound_le` gives the closed form of the field-operation
coordinates: for `M` with `2 ^ s j ≤ M` for every `j`, at most
`2 ^ n * ((k + 1) * (8 * M ^ 2 + M + 1) + e) + 8 * D ^ 2` additions, and as many subtractions,
multiplications, inversions and equality tests. The closed form charges every position all
`k + 1` fold checks, although the scan stops at a position's first failing check and after `D`
kept positions.

The program charges field additions, subtractions, multiplications, inversions and equality
tests, the node, value and coefficient reads of interpolation and Horner evaluation, and the
metadata ticks of these programs. It does not charge computing domain points, reading the words
and challenges, building the interpolation arrays, index arithmetic, or the bit complexity of
field elements. The [accounting-boundary table](../../design/03a-extractor-efficiency.md#proof-and-accounting-boundary)
states the common exclusions. The bounds are operation counts for the stated instruction set,
not running time.

`Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources`
([`Fri/MeasuredKnowledgeSoundness.lean`](../../../ArkLib/ProofSystem/Fri/MeasuredKnowledgeSoundness.lean))
proves straight-line knowledge soundness with the extractor of the measured knowledge state
function `Fri.friMeasuredKnowledgeStateFunction` and the budget `extractCostBound n s d d`. Its
leaf runs `extractProgram` only when the final polynomial has at most `d` coefficients and returns
`0` otherwise, which does not change the knowledge relation. The error is the largest sum of
`friRbrError` along a path, and `Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources_le` bounds it
by the error of `Fri.fri_nonAdaptiveSoundness`. The budget does not charge the selection of the
stage programs from the input and the transcript, or the degree guard of the leaf.

## Scope and trust boundary

The development establishes information-theoretic ordinary soundness, round-by-round soundness,
round-by-round knowledge soundness, and straight-line knowledge soundness with a measured
extractor, for powers-of-two folding domains. Complete execution bounds, Fiat–Shamir and
commitment security remain separate obligations. A state-restoration knowledge theorem for FRI
with this extractor and budget does not exist yet. Numerical MCA estimates retain their own
hypotheses.

With zero query repetitions, the query-error term is one, so the total soundness bound is
vacuous. The probability-to-binding and proximity consequences of `Fri.FoldTrace` require a
positive query count; the knowledge theorems cover zero queries.

`ArkLibTest/ProofSystem/Fri/` contains guarded kernel-axiom checks for the security and
extraction theorems. `scripts/FriExtractorRuntime.lean` runs `extractProgram` and the measured
straight-line program on small fixtures and prints their exact instruction counts.
