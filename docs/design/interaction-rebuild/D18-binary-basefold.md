# D18. Binary Basefold as a `protocol` block

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** the branch `feat/binary-basefold-protocol` (the protocol, its completeness,
round-by-round soundness of a block, and the tests). Round-by-round knowledge soundness
(section 7) is done: `basefold_rbrKnowledgeSoundness` in `Knowledge.lean`.
**Scope:** the evaluation IOP of Binary Basefold ([DP24], Construction 4.12) written in the
`protocol` notation (D15), its perfect completeness, and its round-by-round knowledge
soundness. The files are in the folder `ArkLib/ProofSystem/Binius/BinaryBasefold/`:

- `Algebra.lean`: the computable algebra: the subspace polynomials `Wᵢ` and `Ŵᵢ`, the maps
  `q⁽ⁱ⁾`, the domains `S⁽ⁱ⁾` by coordinates, the fold, the novel basis, the encoding, the honest
  words and the honest Sum-check messages.
- `Domain.lean`: the facts about that algebra that need `L` of characteristic `2` and
  `Wᵢ(βᵢ) ≠ 0`: the fibers of `q⁽ⁱ⁾`, and the fold of an honest word (Lemma 4.14 on the domain).
- `Protocol.lean`: the rounds, the blocks, the query phase and the whole protocol `basefold`.
- `Completeness.lean`: perfect completeness of each round, each block and `basefold`.
- `BlockSoundness.lean`: round-by-round soundness of a Sum-check round and of a block (section 7.0).
- `Knowledge/` and `Knowledge.lean`: round-by-round knowledge soundness of the pieces and of
  `basefold` (section 7).

The executable test is `ArkLibTest/ProofSystem/Binius/BinaryBasefold/Protocol.lean`. It runs the
protocol over `GF(2^8)`. Numbered references are to the May 2026 revision of [DP24] (ePrint
2024/504).

## 1. Goal

Binary Basefold should read in ArkLib as it reads in [DP24], and its security should be proved in
the interaction layer from framework-free mathematics, as FRI is in [D17](D17-fri.md). No
interaction-layer Basefold module imports `ArkLib.OracleReduction`, `ArkLib.Interactive.Legacy` or
a legacy protocol specification (`Spec.lean`, `Steps/*`, `CoreInteractionPhase/*`,
`QueryPhase/*`), and no result transfers from them.

The legacy development (about 20,000 lines in `ArkLib/ProofSystem/Binius/BinaryBasefold/`) proves
completeness and round-by-round knowledge soundness of a sequential composition of fold, commit,
relay and final Sum-check steps. Much of its mathematics does not depend on the legacy layer.
Section 6 lists the mathematics that the knowledge soundness proof of section 7 reuses. The
bridge (7.3) and the knowledge relations (7.2) import it. The completeness theorems and the
soundness of a block (7.0) do not depend on it.

The first commit of the branch removes the legacy imports from that mathematics. After it, `Basic`,
`Code`, `Compliance`, `Prelude`, `Relations`, `Soundness.FoldDistance`, `Soundness.Incremental`,
`Soundness.Lift` and `Steps.FinalSumcheck.Extraction` depend on neither `ArkLib.OracleReduction` nor
`ArkLib.Interactive.Legacy`. Step 1 of 7.6 then moved the rest of the mathematics that section 7
needs out of the legacy modules. `Steps.FinalSumcheck.Extraction` is now `Extraction`, outside the
`Steps/` prefix that the interaction-layer Basefold modules may not import. `Extraction`,
`Soundness.FoldBadEvent`, `Soundness.QueryPhasePrelims`, `Soundness.BadBlocks`,
`Soundness.QueryRejection` and `Soundness.QueryPhaseSoundness` import neither the legacy layer nor a
legacy protocol specification.

## 2. Parameters

| Parameter | Meaning |
|---|---|
| `L` | the field, with `[Field L] [DecidableEq L]`, and `[CharP L 2]` in the query-side lemmas |
| `β : ℕ → L` | the basis `β₀, β₁, …` of the domains |
| `ϑ` | the folding factor: rounds per block |
| `k` | the number of blocks that end in a commitment; there are `k + 1` blocks |
| `R` | the rate parameter: `S⁽⁰⁾` has `2 ^ (ℓ + R)` points |
| `γ` | the number of query repetitions |

The number of variables is `ℓ = ϑ * (k + 1)`. The definitions are total. The completeness theorems
assume `L` of characteristic `2` and `Wⱼ(βⱼ) ≠ 0` for `j < ℓ`. Over a binary field these hold when
`β₀, …, β_{ℓ-1}` are linearly independent over `F₂`. [DP24] also asks `β₀ = 1` and `ℓ + R` at most
the degree of `L`. Completeness and the soundness of a block (7.0) do not need them. The knowledge
theorem `basefold_rbrKnowledgeSoundness` needs both, in the strict form: it takes `β` from a
family `β' : Fin d → L`, linearly independent over the field with two elements, with `β' 0 = 1`
and `ℓ + R < d` (7.1 to 7.3). [DP24], section 4.1, assumes `β₀ = 1` for the whole paper. Relative to
the paper, for `ℓ > 0` and `ϑ` dividing `ℓ`, the only restriction on the parameters is therefore
the omitted endpoint `ℓ + R = d`.

## 3. The scripts

`Protocol.lean` gives the scripts. The module documentation quotes them, and the whole protocol
reads

```lean
def basefold (R γ : ℕ) :
    OracleScript (L × (Fin (ϑ * (k + 1)) → L)) (historySlot L 0).bundle Unit OracleBundle.empty
      (basefoldProtocolSpec L ϑ k R γ) (Input L 1 (ϑ * (k + 1))) (Input L 1 (ϑ * (k + 1))) :=
  protocol
    input (s, r)
    repeat b < k from (s, ![]), statement (L × (Fin (ϑ * b) → L)), oracles (historySlot L b).bundle
      run commitBlock β r b
    run (s', r', c), oracles w ← finalBlock β r
    verifier checks "claim" : s' = eqTilde r r' * c
    verifier sends challenge v : Fin γ → Fin (ϑ * (k + 1) + R) → Fin 2
    verifier runs _ := queryPhase β w r' c v
    output ()
```

The input is the claim `s` and the point `r`, with the word `f⁽⁰⁾` as the oracle, and the witness
is the multilinear `t`. The pieces are:

- `sumcheckRound r i`: round `i` of Sum-check on `h(X) = eq̃(r, X) · t(X)`. The prover sends the
  round polynomial `hᵢ`, the verifier checks `"sum"`: `hᵢ(0) + hᵢ(1) = sᵢ`, and sends `r'ᵢ`.
- `commitBlock β r b`: `ϑ` rounds, then the prover sends the folded word `f⁽ϑ⁽ᵇ⁺¹⁾⁾` as an oracle.
- `finalBlock β r`: `ϑ` rounds, then the prover sends `c = f⁽ℓ⁾(0, …, 0)` in the clear.
- `queryPhase β w r' c v`: for each of the `γ` points, the verifier reads each committed word on a
  fiber of `2 ^ ϑ` points, checks `"consistency"` between consecutive words and checks `"final"`:
  the last fold equals `c`.

`commitBlock_eq_repeatUp`, `finalBlock_eq_repeatUp` and `basefold_eq_repeatUp` expand the blocks
into `Choreo.repeatUp` and `Choreo.bind`, by `rfl`. Section 7 composes the security proofs along
these expansions.

## 4. Departures from [DP24]

1. **Blocks instead of a divisibility hypothesis.** [DP24] fixes `ℓ` and assumes `ϑ ∣ ℓ`. The
   scripts take `ϑ` and `k` and set `ℓ = ϑ * (k + 1)`. Block `b` starts at round `ϑ * b`. The
   types at block boundaries agree by definition, and no cast appears.
2. **Nested loops instead of commit and relay rounds.** The legacy specification marks each round
   as a commitment round or a relay round. Here the outer `repeat` runs the blocks and the inner
   `repeat` runs the rounds of a block. A commitment is the last step of a block. The relay steps
   disappear.
3. **The round polynomial comes from tables.** The prover keeps the values of `eq̃(r, ·)` and of
   `t` on the cube and folds both with each challenge. The round polynomial `hᵢ` is the sum of the
   products of two lines, and its message is CompPoly's coefficient form of degree at most `2`.
   The legacy multiplier polynomial `eqPoly` is not used.
4. **One witness.** The prover's witness is `t` throughout. It recomputes the messages and the
   words from `t` and the challenges (`honestMessage`, `honestWord`).
5. **The honest word folds coefficients.** The prover's word `f⁽ⁱ⁾` is `fold(f⁽ⁱ⁻¹⁾, r'ᵢ₋₁)` in
   the paper. Here it is the novel-basis evaluation of the coefficients folded by Lemma 4.14
   (`honestWord`). On `S⁽ⁱ⁾` the two agree (`iteratedFoldFiber_novelEval`,
   `blockFold_honestHistory`). Off the domain the folded word of the paper is not defined.
6. **Words are functions `L → L`.** The committed words are those of FRI (`Fri.historySlot`,
   `appendWord`, `readWord`), imported and not duplicated. The paper commits vectors indexed by
   `B_{ℓ+R-i}`. The verifier computes the point of `S⁽ⁱ⁾` from its coordinates (`fiberPoint`) and
   queries the word there.
7. **Query points are coordinates.** The challenge is `v : Fin γ → Fin (ℓ + R) → Fin 2`, the
   coordinates of `γ` points of `S⁽⁰⁾`. A uniform `v` gives uniform points of `S⁽⁰⁾` because the
   coordinate map is a bijection when `β₀, …, β_{ℓ+R-1}` are linearly independent.
8. **The query phase has no branches.** The paper skips the consistency check at `i = 0`. The
   program reads word `0` before its loop, and every step of the loop makes the same check.
9. **The subspace polynomials come from CompPoly's coset transform.** CompPoly's
   `AdditiveNTT.Coset` defines computable `vanishing` and `normalized` and proves their recursion
   and additivity. `Domain.lean` proves that `subspaceVanishing` and `normalizedVanishing` agree
   with them (`subspaceVanishing_eq_vanishing`, `normalizedVanishing_eq_normalized`) and takes
   those facts from CompPoly. `subspaceVanishing` keeps its own enumeration of `Uᵢ`, which is
   cheaper to run (the implementation notes of `Algebra.lean`). `Domain.lean` proves the fiber
   structure of `q⁽ⁱ⁾` and the fold of honest words from `[CharP L 2]` and `Wᵢ(βᵢ) ≠ 0`. It does
   not go through the additive NTT's `sDomain` and `qMap`, whose definitions are noncomputable and
   indexed by `Fin r`. CompPoly's `CosetBridge.lean` connects `AdditiveNTT.Coset` to the
   polynomials behind `sDomain`, and the bridge of 7.3 starts from it.
10. **The verifier decides on the completed transcript.** [DP24] has the verifier abort at the
    first failed check: a failed `"sum"` check in round `i` ends the protocol before `r'ᵢ` is
    drawn. Here the checks are steps of the script, but they do not stop the run. The runner
    draws every challenge and runs every prover move first, and only then runs the decision of
    `Choreo.oracleVerifier` on the transcript (`OracleVerifier.runWithLog_eq`). The decision
    rejects at the first failed check and makes no oracle query after it (`VerifierComp.run`).
    Acceptance is unaffected: a run accepts exactly when every check passes, in both versions,
    and the moves before a failed check have the same distribution. Completeness and soundness
    concern acceptance and are unaffected too. What differs is a run after a failed check. Its
    transcript contains the later challenges, messages and words, the run pays for them, and a
    stateful prover or challenge oracle composed with the protocol is still called. A claim about
    transcripts, cost or stateful composition must account for these moves. Changing the
    interaction runner to stop early is not needed for the theorems of this design.
11. **No whole-transcript evaluation lemma.** `Choreo.eval` of a whole `repeat` loop needs a
    decomposition of the transcripts of `repeatProtocolSpec`, which `ArkLib.Interactive.Choreo.Repeat`
    does not provide. The evaluation lemmas cover the pieces: `eval_sumcheckRound`,
    `eval_queryPhase` and `eval_basefold_closing`. The expansion lemmas connect them.

## 5. Completeness

`Completeness.lean` proves perfect completeness with the composers of
`ArkLib/Interactive/Choreo/Completeness.lean`: `PerfectlyComplete.bind`, `.repeatUp` and
`.completeness`. The main statements are

```lean
theorem basefold_perfectlyComplete (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0)
    (R γ : ℕ) :
    PerfectlyComplete (basefold β (ϑ := ϑ) (k := k) R γ) (inputRel β) Set.univ

theorem basefold_completeness (hβ : ∀ j < ϑ * (k + 1), subspaceVanishing β j (β j) ≠ 0)
    (R γ : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (basefoldProtocolSpec L ϑ k R γ))) :
    (Choreo.oracleReduction (basefold β (ϑ := ϑ) (k := k) R γ)).completeness oracle
      (inputRel β) Set.univ 0
```

under `[CharP L 2]`. The input relation `inputRel β` holds when `s = t(r)` and `f⁽⁰⁾ = encode β t`.
The output is `Unit` with no oracles, and the output relation is `Set.univ`.

The relations between the pieces are:

- Before round `i` of block `b`, `claimRel β ϑ r i b`: the claim is `honestClaim r t r'`, and
  the history is the honest words `honestHistory β ϑ t r' b`.
- After the last block, `finalRel β ϑ r k`: the claim is `eq̃(r, r') · c`, `c` is the last folded
  coefficient, and the history is honest.
- After the query phase, `Set.univ`.

The proof has one lemma per piece: `sumcheckRound_perfectlyComplete`,
`commitBlock_perfectlyComplete`, `finalBlock_perfectlyComplete` and `closing_perfectlyComplete`.
The query side rests on `blockFold_honestHistory`: folding the honest word of block `b` on the
fiber of `v` gives the honest word of block `b + 1` at the point of `v`. `padChallenges` extends a
prefix of challenges by zeros. With it, `honestHistory` indexes every word by the same challenge
vector, without index proofs.

The tests run the protocol over `GF(2^8)` (`CompPoly.Fields.Binary.Tower.Fast`) with
`(ϑ, k, R, γ) = (1, 2, 1, 2)` and `(2, 1, 1, 2)`. The honest prover passes, a false claim fails,
a corrupted committed word fails, and a prover that sends a wrong `c` fails. The tests also check
Lemmas 4.2 and 4.14 numerically and evaluate the query phase on a corrupted second word.

## 6. Mathematics planned for reuse

The legacy modules fall into three groups. None of them is imported by the interaction-layer
Basefold modules today. The first two groups are what section 7 plans to reuse.

**Free of the legacy layer, planned for reuse.**

- `Prelude/Fibers`, `Prelude/Folding`: fibers, fold matrices and `iteratedFold` on `sDomain`. The
  new proofs reach them through the bridge (7.3).
- `Code`: the codes `C⁽ⁱ⁾`, disagreement sets and unique decoding. They enter the relations.
- `Compliance`: `IsCompliant`, `FoldingBadEvent` and `IncrementalFoldingBadEvent`, the bad events.
- `Relations`: `KnowledgeInvariant`, `HasIncrementalBadEvent` and `FinalSumcheckOracleConsistent`.
  They give the shape of the new relations.
- `Soundness/Lift`, `Soundness/FoldDistance`: lifting and distance of folds, used by
  `Incremental`.
- `Soundness/Incremental`: `prob_incrementalFoldingBadEvent_fresh_le`, the folding term of the
  error of a round.
- `Extraction`: `exists_extractMlp_eq_some_of_finalSumcheckOracleConsistent` and
  `eval_eq_final_constant_of_extractMlp_eq_some`, for the extraction at `c`. Step 1 of 7.6 moved the
  module from `Steps/FinalSumcheck/Extraction`, under the `Steps/` prefix that the interaction-layer
  Basefold modules may not import. The decoder `extractMlp` itself (`Basic`) calls the noncomputable
  `BerlekampWelch.decoder`, and the new extractor does not use it (7.4, item 3).

**Split from the legacy layer by step 1 of 7.6, planned for reuse.**

- `Soundness/QueryPhasePrelims` states the query check as a logical predicate. It used to import
  `Spec` for the legacy oracle computation of the same check, which step 1 moved to
  `QueryPhase/Protocol`.
- `Soundness/BadBlocks`, `Soundness/QueryRejection` and `Soundness/QueryPhaseSoundness` imported
  the legacy layer only through `QueryPhasePrelims`, and now import neither the legacy layer nor
  `Spec`. They
  give `prob_logicalCheckSingleRepetition_le`, the query bound.
- `Soundness/FoldBadEvent`: `FoldStepFreshBadEvent`, the fresh folding bad event of a fold step,
  and `hasIncrementalBadEvent_of_not_foldStepFreshBadEvent`. Step 1 moved them from `Steps/Fold`,
  which imports the legacy layer. It moved the uniqueness of the decoded witness,
  `firstOracleWitnessConsistency_unique`, from `Steps/Fold` to `Extraction`.

**Rewritten.** `Steps/Commit`, `Steps/Relay`, `Steps/FinalSumcheck`, `CoreInteractionPhase/*`,
`QueryPhase/*` and `General`: the legacy steps, their knowledge state functions and their
composition.

The rewritten parts are those tied to legacy protocol specifications: knowledge state functions
over `pSpecFold`, `pSpecCommit` and `pSpecQuery`, guarded verifier forms, and `seqCompose`
bookkeeping. Their mathematical content is in the modules planned for reuse.

## 7. Round-by-round knowledge soundness

Section 7.0 describes the soundness that existed before this plan. The rest of this section is
the plan, with notes on where the code departs from it. Section 7.6 records which steps are done
and where their code is. In this version, steps 1 to 7 are done, and the main theorem
`basefold_rbrKnowledgeSoundness` is in `Knowledge.lean` (7.1). Most of the bridge of 7.3
is done, and 7.3 says what is left of it.

### 7.0 What exists: soundness of a block

`BlockSoundness.lean` proves plain round-by-round soundness of the Sum-check part. Its languages fix
a predicate `G w t` that ties the first word `w = f⁽⁰⁾` to a multilinear `t`, with at most one `t`
for each word (`hG`). The intended `G` is `Close` of 7.2. A statement `(s, r')` is in
`blockLanguage r G i b` when some `t` with `G (w 0) t` has `s = honestClaim r t r'`. The main
statement is

```lean
theorem commitBlock_rbrSoundness (r : Fin (ϑ * (k + 1)) → L)
    (G : (L → L) → Input L 1 (ϑ * (k + 1)) → Prop) (hG : ∀ f t t', G f t → G f t' → t = t')
    {b : ℕ} (hb : b ≤ k) :
    (oracleVerifier (commitBlock β r b)).rbrSoundness (blockLanguage r G (ϑ * b) b)
      (blockLanguage r G (ϑ * (b + 1)) (b + 1)) (blockError L ϑ)
```

under `[Fintype L] [SampleableType L]`, where `blockError L ϑ` is `2 / |L|` at each of the `ϑ`
challenges. It composes `sumcheckRound_rbrSoundness` (one bad event per round, through
`Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents`) and `commitTail_rbrSoundness` (no challenge)
with `Choreo.rbrSoundness_repeatUp`. The proof of a round is the Sum-check argument of
item 1 of 7.4 without the folding bad event, and uniqueness of `t` reduces the union over
witnesses to one event, as 7.4 plans for the knowledge tree. The languages say nothing about the
words after `f⁽⁰⁾`. Their consistency is the business of the folding bad events and of the query
phase, which this file does not cover.

### 7.1 The statement

**Done**, in `Knowledge.lean` (step 7 of 7.6):

```lean
theorem basefold_rbrKnowledgeSoundness (hbasis : ∀ j : Fin d, β j = β' j) (γ : ℕ) :
    (oracleVerifier (basefold β (ϑ := ϑ) (k := k) R γ)).rbrKnowledgeSoundness
      (knowledgeRel 𝔽q β' hrate β) (fun _ _ _ (_ : Unit) => True)
      (basefoldKnowledgeError L ϑ k R γ)
```

Its section variables are those of 7.2 with `[SampleableType L]`, `[NeZero ϑ]` and `[NeZero R]`.
The plan had the hypotheses `[CharP L 2]` and `hβ`, and the error `basefoldError`. The theorem
takes the legacy domain data of 7.2 and `hbasis` instead, as the stage theorems of 7.4 do, and
names the error `basefoldKnowledgeError`.

The output witness is `Unit`, and the output predicate is `fun _ _ _ _ => True`.
`OracleVerifier.rbrKnowledgeSoundness`
(`ArkLib/Interactive/Security/RoundByRound/KnowledgeSoundness.lean`) takes an output predicate of
four arguments: the input, the transcript, the output and the output witness. The composition
lemmas of 7.5 take it in the form `fun _ _ => relOut`, here with `relOut := fun _ _ => True`.
`basefold` outputs `()` with no oracles, and the output predicate has nothing to constrain.

The sampler `uniformDraw` needs `HasUniformChallenges` of the protocol, an executable uniform draw
of each challenge type. For the Sum-check challenges this comes from `[SampleableType L]`, as in
7.0. `[Fintype L]` alone does not give an executable draw. The theorem may instead take an
explicit executable draw with the uniform distribution.

The input relation `knowledgeRel 𝔽q β' hrate β` holds for `((s, r), f⁽⁰⁾)` and `t` when
`s = t(r)` and `f⁽⁰⁾`, restricted to `S⁽⁰⁾`, is within the unique-decoding radius of
`encode β t`. This is the legacy `FirstOracleWitnessConsistent` with the claim. It is weaker than
`inputRel β`, which asks `f⁽⁰⁾ = encode β t`. The error at each challenge node is

- At round `ϑb + j`: `2 / #L + 2 ^ (ℓ + R - ϑ(b + 1)) / #L`. The first term is Schwartz–Zippel
  for `hᵢ`, the second the fresh folding bad event of block `b`.
- At the query points `v`: `(1/2 + 1/(2 · 2^R)) ^ γ`, from `prob_logicalCheckSingleRepetition_le`
  once per repetition.

These are the errors of the legacy theorems `foldOracleVerifier_rbrKnowledgeSoundness` and
`queryOracleVerifier_rbrKnowledgeSoundness`. Here `#L` is the size of `L`, and the term
`2 ^ (ℓ + R - ϑ(b + 1))` is the size of `S⁽ϑ⁽ᵇ⁺¹⁾⁾`.

`basefoldKnowledgeError` places these errors at the nodes with `Choreo.repeatNodes` and
`combineDraw`, as FRI's `friRbrError` does. `sum_challengeNodesOn_basefoldKnowledgeError_le`
bounds their sum along every path, with `ℓ = ϑ(k + 1)`, by

    ℓ · 2 / #L + ∑_{b ≤ k} ϑ · 2 ^ (ℓ + R - ϑ(b + 1)) / #L + (1/2 + 1/(2 · 2^R)) ^ γ.

The three terms come from different results of [DP24]. The Sum-check term `ℓ · 2 / #L` is the
Sum-check bound at the end of the proof of Theorem 4.17. The folding sum is Proposition 4.21 for
each block, summed over the blocks as in the first step of the proof of Proposition 4.23. The
query term comes from Proposition 4.24, whose proof bounds each repetition by
`1/2 + 1/(2 · 2^R)`. The legacy `concreteBinaryBasefoldKnowledgeError` bounds the folding sum by
the closed form `ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / #L`, the geometric series in the proof of
Proposition 4.23. `sum_challengeNodesOn_basefoldKnowledgeError_le` keeps the sum.
`sum_challengeNodesOn_basefoldKnowledgeError_le_closedForm` (in `KnowledgeSoundness.lean`) bounds
it by the closed form `closedFormKnowledgeError`,

    2ℓ / #L + ϑ / (2^ϑ - 1) · 2 ^ (ℓ + R) / #L + (1/2 + 1/(2 · 2^R)) ^ γ,

the legacy bound at `ℓ = ϑ(k + 1)`. `basefold_nonAdaptiveKnowledgeSoundness` proves knowledge
soundness of `basefold` with this error, for every output decoder, from
`basefold_rbrKnowledgeSoundness` through
`OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le`.

### 7.2 The relations between the pieces

**Done** for the relations before the rounds, the input relation and the relation after the `c`
message, in `Knowledge/Relations.lean` (step 3 of 7.6).

The knowledge witness is `t` from the input to the end of the last block. It is `Unit` afterwards.
The relations follow the legacy `KnowledgeInvariant`: a bad event has happened, or the claim and
the words are those of `t`.

- Before round `j` of block `b`, with witness `t`: `roundKnowledgeRel 𝔽q β' hrate β r b j`, which
  is `Bad ∨ (s = honestClaim r t r' ∧ Close f⁽⁰⁾ t ∧ Consistent)`.
- After the `c` message, with witness `Unit`: `finalKnowledgeRel 𝔽q β' hrate r`, which is
  `Bad ∨ (s' = eq̃(r, r') · c ∧ ConsistentThrough c)`.
- After the query phase, with witness `Unit`: `Set.univ`. The file does not define it.

The input relation of 7.1 is `knowledgeRel 𝔽q β' hrate β`. The predicates are

- `Bad` is `HasFoldingBadEvent b j r' w`: some completed block `c < b` has the legacy
  `IncrementalFoldingBadEvent` with its `ϑ` challenges, or block `b` has it with its first `j`
  challenges (`BlockBadEvent`).
- `Close f⁽⁰⁾ t` is `CloseToCommitment β f⁽⁰⁾ t`: restricted to `S⁽⁰⁾`, `f⁽⁰⁾` is within the
  unique-decoding radius of `encode β t` (the legacy `PairUniqueDecodingClose`).
  `closeToCommitment_iff_firstOracleWitnessConsistent` shows that it is the legacy
  `FirstOracleWitnessConsistent`, and `closeToCommitment_unique` that it holds for at most one
  `t`.
- `Consistent` is `FoldingConsistent b j r' w`: every completed block `c < b` satisfies the legacy
  `IsCompliant` from word `c` to word `c + 1` (`BlockCompliant`).
- `ConsistentThrough c` is `Consistent` after all `ϑ(k + 1)` challenges, with `BlockCompliant` of
  block `k` from word `k` to the constant word `c`. Together they are the legacy
  `FinalSumcheckOracleConsistent`.

The relations are stated on the new statement and oracle types. They apply the legacy predicates
to the restrictions `fun y => w c y` of the new words to `sDomain 𝔽q β' hrate i`. The section
variables are the legacy domain data of 7.3: `𝔽q` with two elements, `β' : Fin d → L` linearly
independent with `β' 0 = 1`, `[NeZero R]`, and `hrate : ϑ * (k + 1) + R < d`. The definitions of
the relations refer to the protocol's basis `β` without assuming anything about it. The
correspondence with the legacy commitment (`closeToCommitment_iff_firstOracleWitnessConsistent`,
`closeToCommitment_unique`) and the stage theorems that use it need
`hbasis : ∀ j : Fin d, β j = β' j`.

`roundKnowledgeRel_zero_iff` proves that the relation before round `0` of block `0` is
`knowledgeRel`: no
challenge has been drawn, `Bad` is false (`not_blockBadEvent_zero`), no block is completed, and
`honestClaim r t ![]` is `t(r)` (`honestClaim_zero`).

Deviations from the plan:

1. **Per-block predicates.** The plan named the legacy aggregate predicates
   `HasIncrementalBadEvent` and `OracleFoldingConsistent`. They quantify over the oracle positions
   of the legacy `OracleStatement` and need `[NeZero ℓ]` and `Fact (ϑ ∣ ℓ)`. The relations apply
   the block-local predicates they are built from, `IncrementalFoldingBadEvent` and `IsCompliant`,
   to each block of the history `Fin (b + 1) → L → L` instead. The content is the same, and no
   packaging of the words as legacy `OracleStatement`s is needed before the query phase. In
   particular, the relations need no restriction of the words to a nonfinal legacy frontier.
   The query phase needs one link at the final frontier: `prob_all_queryChecks_le` takes
   `¬ FinalSumcheckOracleConsistent` and `¬ HasBlockBadEvent` on `legacyOracles`. Step 6 proves
   that `HasFoldingBadEvent k ϑ` and the consistency side of `finalKnowledgeRel` agree with
   these aggregates on `legacyOracles`, block by block. The consistency side is the conjunction of
   the compliance of every earlier block (`FoldingConsistent k ϑ`) and the compliance of the last
   block with the constant word `c`. Step 6 uses `finalSumcheckOracleConsistent_iff` (7.4, item 3)
   for the consistency side and `blockBadEventExists_iff_incrementalBadEventExists_last` for the
   bad events.
2. **`Close` through the commitment.** `CloseToCommitment` compares `f⁽⁰⁾` with `encode β t`
   directly, which reads like 7.1. The legacy `FirstOracleWitnessConsistent` is equal to it by a
   lemma rather than by definition.
3. **Out-of-range blocks.** `BlockBadEvent c` and `BlockCompliant c` assert `c ≤ k`, from which they
   build the legacy indices in `Fin d`. For `c > k` they are false. The relations are therefore
   total in `b`, as the composition along `repeatUp` needs, and every use has `b ≤ k`.

### 7.3 The bridge

The existing completeness and soundness theorems (sections 5 and 7.0) do not depend on this
bridge. It is needed only to read the legacy predicates of 7.2.

The legacy predicates live on CompPoly's `sDomain 𝔽q β' h i` with `β' : Fin d → L`, the
two-element ground field `𝔽q` with `Algebra 𝔽q L`, `Fact (LinearIndependent 𝔽q β')` and
`β' 0 = 1`. The domain
takes the hypothesis `h : ℓ + R < d`
(`CompPoly/Fields/Binary/AdditiveNTT/Domain.lean`), strictly. When `β'` is a basis of `L`, `d` is
the degree of `L` over `F₂`, and [DP24] allows `ℓ + R ≤ d`. A direct bridge to `sDomain`
therefore covers the strict range `ℓ + R < d` only. The endpoint `ℓ + R = d` (for example `ℓ = 7`,
`R = 1` and `L = GF(2^8)`) is a separate obligation: either generalize `sDomain` and the legacy
results to `ℓ + R ≤ d`, or prove the needed results on the new domain. The plan claims the strict
range first.

The new words are functions `L → L` read at `domainPoint β i v`. The module
`ArkLib/ProofSystem/Binius/BinaryBasefold/Bridge.lean` (about 550 lines) connects them to
the legacy predicates in the strict range, for `β j = β' j` when `j < d`. It imports neither the
legacy specification nor the legacy steps and phases. The module `BridgeQuery.lean` (about
300 lines) adds the query phase against the legacy logical check. It imports the legacy
query-phase soundness (`Soundness/QueryPhaseSoundness`) and, like `Bridge.lean`, none of the
legacy specification, steps and phases. All six items are done.

1. **Done.** `subspaceVanishing_self_ne_zero`: `Wⱼ(βⱼ) ≠ 0` for `j < d`, from linear independence
   over `F₂` through `AdditiveNTT.Coset.independent_of_linearIndependent`,
   `vanishing_basis_ne_zero` and `subspaceVanishing_eq_vanishing`.
2. **Done.** `subspaceVanishing_eq_eval_W`, `normalizedVanishing_eq_eval_normalizedW` and
   `quotientMap_eq_eval_qMap`: `Wᵢ`, `Ŵᵢ` and `q⁽ⁱ⁾` are the evaluations of CompPoly's `W`,
   `normalizedW` and `qMap`. The statement about `qMap` takes `i + 1 < d`, the hypothesis of
   `qMap`.
3. **Done.** `domainPoint β i` reads only the coordinates `i, …, ℓ + R - 1` of a vector
   `v : Fin (ℓ + R) → Fin 2`. For `i > 0` it is therefore not injective on full vectors, and the
   bijection is on suffix vectors. The padding `padᵢ` is `prependZeros i`, and the point of `v` as
   an element of `sDomain 𝔽q β' h i` is the new definition `sDomainPoint` (computable).
   `repr_sDomainPoint` gives the coordinates of `sDomainPoint` in `sDomain_basis`: coordinate `j`
   is `v (i + j)`. `sDomainPoint_prependZeros_bijective` proves the bijection from
   `Fin (ℓ + R - i) → Fin 2` onto `sDomain 𝔽q β' h i` for `i < ℓ + R`.
   `sDomainFinEquiv_sDomainPoint_prependZeros` proves that `sDomainFinEquiv` sends the point of `u`
   to `finFunctionFinEquiv u`. Deviation: the plan expected agreement up to the order of
   coordinates. The orders agree exactly, since bit `j` of CompPoly's index is coordinate `j` of
   `u`.
4. **Done.** `novelEval_zero_eq_coset` identifies the level-`0` `novelEval` with
   `AdditiveNTT.Coset.novelEval`. `encode_eq_eval_polynomialFromNovelCoeffs` states `encode β t`
   as the evaluation of `polynomialFromNovelCoeffsF₂` on the values of `t`, and
   `encode_eq_polyToOracleFunc` states its restriction to `S⁽⁰⁾` as `polyToOracleFunc` of that
   polynomial. The values of `t` are `MvPolynomial.eval (bitsOfIndex ω) (fromCMvPolynomial t)`,
   the form the legacy relations use (`lagrangeCoeffs_eq_eval_bitsOfIndex`). Added hypothesis:
   `β 0 = 1` (`[Fact (β' 0 = 1)]` in the legacy form). The new `novelEval` multiplies by `x` at
   level `0`, where the novel basis multiplies by `Ŵ₀(x) = x / β₀`. `polyToOracleFunc` needs
   neither `[NeZero R]` nor `[DecidableEq 𝔽q]`, and the statement about it takes neither.
5. **Done.** `quotientFiber_sDomainPoint`, `fold_sDomainPoint` and
   `iteratedFoldFiber_sDomainPoint` identify the legacy `quotientFiber`, `fold` and `iteratedFold` at
   a domain point with `setBlock`, `foldFiber` and the new `iteratedFoldFiber`.
   `blockFold_eq_iteratedFold` states `blockFold` as the legacy `iteratedFold`.
   `all_queryChecks_iff`, in `Protocol.lean` since it uses only the new protocol, unfolds
   the checks into `blockFold` equations, and `all_queryChecks_iff_iteratedFold` states that every
   check of `queryChecks` passes iff the legacy iterated folds match the next words and `c`. The
   statements about the legacy fold take `[NeZero R]`, which that fold needs. In
   `BridgeQuery.lean`, `logicalCheckSingleRepetition_iff_all_queryChecks` states that
   `LogicalCheckSingleRepetition` accepts at `sDomainPoint 𝔽q hb h 0 v` iff every check of
   `queryChecks β w r' c v` passes, for `ℓ = ϑ · (k + 1)`. The legacy side takes the words as
   the oracles `legacyOracles 𝔽q h w` (oracle `j` is `w j` on `S⁽ʲᶿ⁾`) and the challenges and `c`
   as the statement `legacyFinalStatement r' s c`. The Sum-check target `s` is free, since the check
   does not read it. `iteratedQuotientMap_sDomainPoint` identifies the legacy suffix of a query
   point with `sDomainPoint`. Added hypotheses: `[Fact (β' 0 = 1)]`, `[DecidableEq 𝔽q]` and
   `[NeZero ϑ]`, which the legacy check takes. `instFactDvdMulSucc` supplies its `Fact (ϑ ∣ ℓ)`.
6. **Done.** `sDomainPoint_zero_bijective`: when `ℓ + R > 0`, `v ↦ domainPoint β 0 v` is a
   bijection onto `S⁽⁰⁾`. `prob_sDomainPoint_zero` is the statement about distributions: for a
   uniform `v : Fin (ℓ + R) → Fin 2`, the probability of an event of `sDomainPoint 𝔽q hb h 0 v` is
   its probability for a uniform point of `S⁽⁰⁾`. Step 6 of 7.6 needs it, since the new verifier
   draws `v` and `prob_logicalCheckSingleRepetition_le` draws a point of `S⁽⁰⁾`.
   `prob_all_queryChecks_le` combines the two: if `w` is noncompliant (its legacy oracles are not
   consistent with `legacyFinalStatement r' s c`) and no folding bad event occurs, all checks of
   one repetition pass at a uniform `v` with probability at most `1/2 + 1/(2 · 2^R)`.

The endpoint `ℓ + R = d` is not covered, and the module doc records it as an open obligation.

### 7.4 The stage theorems

Each stage theorem proves `rbrKnowledgeSoundnessUsing` of one piece between two relations of
7.2. It goes through an `RBRKnowledgeTree` and
`RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing`
(`ArkLib/Interactive/Security/RoundByRound/KnowledgeTree.lean`), or through round-by-round
soundness and `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`
(`ArkLib/Interactive/Choreo/Knowledge.lean`). The latter applies
`OracleVerifier.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`
(`ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean`) for witness `Unit`. The
new theorems replace the legacy ones as follows. Section 7.6 records which of them exist.

- `sumcheckRound_rbrKnowledgeSoundness` replaces `foldOracleVerifier_rbrKnowledgeSoundness`
  (`Steps/Fold`). Its tree is `messageKeep`, `oracleChallenge`, `done`.
- `commitTail_rbrKnowledgeSoundness` replaces `commitOracleVerifier_rbrKnowledgeSoundness`
  (`Steps/Commit`). Its tree is `oracle`, `done`, with no challenge.
- `relayOracleVerifier_rbrKnowledgeSoundness` (`Steps/Relay`) has no counterpart: relay steps do
  not exist (section 4, item 2).
- `commitBlock_rbrKnowledgeSoundness` replaces
  `nonLastSingleBlockOracleVerifier_rbrKnowledgeSoundness` (`CoreInteractionPhase/Security`), by
  `rbrKnowledgeSoundness_repeatUp`.
- `finalBlock_rbrKnowledgeSoundness` replaces `lastBlockOracleVerifier_rbrKnowledgeSoundness` and
  `finalSumcheckOracleVerifier_rbrKnowledgeSoundness`, by `rbrKnowledgeSoundness_repeatUp`
  with the `c` message as the tail.
- `closingSteps_rbrSoundness` and `closingSteps_rbrKnowledgeSoundness` replace
  `queryOracleVerifier_rbrKnowledgeSoundness` (`QueryPhase/Soundness`), by D16 bad events and
  `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`.
- `basefold_rbrKnowledgeSoundness` replaces `nonLastBlocksOracleVerifier_rbrKnowledgeSoundness`,
  `sumcheckFoldOracleVerifier_rbrKnowledgeSoundness`,
  `coreInteractionOracleVerifier_rbrKnowledgeSoundness` and
  `fullOracleVerifier_rbrKnowledgeSoundness` (`General`). It is done, in `Knowledge.lean`,
  along `basefold_eq_repeatUp_closingSteps`: `rbrKnowledgeSoundnessUsing_bind` puts the closing steps
  after the last block, `repeatUp_commitBlock_rbrKnowledgeSoundness` puts the commitment blocks in
  front, and `Choreo.rbrKnowledgeSoundnessUsing_comap` and `Choreo.rbrKnowledgeSoundnessUsing_param` read
  the evaluation point `r` from the input (step 7 of 7.6).

The trees:

1. **A Sum-check round. Done:** `sumcheckRound_rbrKnowledgeSoundness` in
   `Knowledge/SumcheckRound.lean`. For `b ≤ k` and `j < ϑ`, round `j` of block `b` is
   round-by-round knowledge sound from `roundKnowledgeRel 𝔽q β' hrate β r b j` to
   `roundKnowledgeRel 𝔽q β' hrate β r b (j + 1)`, with the sampler `uniformDraw (roundProtocolSpec L)`
   and the error `roundKnowledgeError L ℓ R ϑ b`, which is
   `2 / #L + 2 ^ (ℓ + R - ϑ(b + 1)) / #L`. It takes `hbasis` besides the section variables of 7.2.
   The tree is `message`, `oracleChallenge`, `done`, and the extraction is the identity at both
   nodes. After the message `h`, the state is
   `Bad ∨ (h(0) + h(1) = s ∧ h = honestMessage r t r' ∧ Close ∧ Consistent)`
   (`roundStateAfterMessage`), and `evaluate_honestMessage_zero_add_one` gives `hmove`. After the
   challenge `r'ᵢ`, the state is the `"sum"` check together with the relation after the round on
   the output (`roundStateAfterChallenge`). The check enters the state after the challenge, as in
   the legacy `FoldKnowledgeState`, because a check is not a node of the tree. The bound `hbound`
   asks for the probability that *some* `t` is good after the challenge and not before.
   `closeToCommitment_of_badChallenge` shows that outside the fresh folding bad event of block `b`
   (`FreshBlockBadEvent`), such a `t` satisfies `Close f⁽⁰⁾ t`, `h ≠ hᵢ` and `h(r'ᵢ) = hᵢ(r'ᵢ)`.
   Its proof reads `Bad'` through `hasFoldingBadEvent_snoc_iff` and `Consistent` through
   `foldingConsistent_snoc_iff`. By `closeToCommitment_unique`, at most one `t` is close to
   `f⁽⁰⁾`, and `f⁽⁰⁾` fixes it before `r'ᵢ` is drawn. Two VCVio lemmas (7.5) then bound
   the event by the fresh folding bad event, at most `2 ^ (ℓ + R - ϑ(b + 1)) / #L`
   (`prob_freshBlockBadEvent_le`, from `prob_incrementalFoldingBadEvent_fresh_le` and
   `sDomain_card`), plus Schwartz–Zippel for the one `t`, at most `2 / #L`
   (`prob_evaluate_eq_le`). Uniqueness of the good witnesses at each challenge separately would
   not suffice, since each challenge could have a different good witness (7.5).

   Deviations from the plan:
   - The state after the challenge is `h(0) + h(1) = s ∧ roundKnowledgeRel … (j + 1)`, not
     `Bad' ∨ (h(0) + h(1) = s ∧ …)`. The check is required in both cases. This is the validity of
     an accepted output, and `done` needs no further argument.
   - The proof does not use `hasIncrementalBadEvent_of_not_foldStepFreshBadEvent`
     (`Soundness/FoldBadEvent`) or `firstOracleWitnessConsistency_unique` (`Extraction`). Both
     are stated on the legacy `OracleStatement`. The per-block relations of 7.2 need only
     `hasFoldingBadEvent_snoc_iff`, and uniqueness comes from
     `extractMlp_eq_some_iff_pairUniqueDecodingClose` (`Basic`) through
     `closeToCommitment_iff_firstOracleWitnessConsistent`.
2. **A commitment. Done:** `commitTail_rbrKnowledgeSoundness` in `Knowledge/Commit.lean`.
   The commitment at the end of block `b` (`commitTail`) is round-by-round knowledge sound from
   `roundKnowledgeRel 𝔽q β' hrate β r b ϑ` to `roundKnowledgeRel 𝔽q β' hrate β r (b + 1) 0`, on
   the history with the new word `g` appended, with the sampler `uniformDraw _` and the error `0`.
   The tree is one prover node and the end, and the extraction is the identity on `t`.
   `roundKnowledgeRel_succ_zero_snoc_iff` shows that the relation after the move is the relation
   before it with one more conjunct in `Consistent`: word `b` is compliant with `g` for the
   challenges of block `b` (`foldingConsistent_succ_zero_snoc_iff`). Compliance means that word
   `b` is fiberwise close to the code, `g` is within unique-decoding distance of the code, and
   folding the decoded codeword of word `b` by the challenges gives the decoded codeword of `g`.
   `Bad` does not change, since block `b + 1` has no challenge yet
   (`hasFoldingBadEvent_succ_zero_snoc_iff`). A cheating `g` needs no separate case. If `g` is not
   compliant, the relation after the move holds only through `Bad`, which holds before it too.
   The theorem needs neither `hbasis` nor `b ≤ k`.
3. **The `c` message. Done:** `finalTail_rbrKnowledgeSoundness` in
   `Knowledge/FinalValue.lean`. The final value (`finalTail`, the tail of `finalBlock`, with
   `finalBlock_eq_repeatUp_finalTail`) is round-by-round knowledge sound from
   `roundKnowledgeRel 𝔽q β' hrate β r k ϑ` to `finalKnowledgeRel 𝔽q β' hrate r`, with the error
   `0`. It takes `hbasis` and `[NeZero ϑ]`. The witness after the move is `Unit`, and the prover
   node maps it to the decoded witness `decodeCommitment β (w 0)`: a `t` whose encoding is within
   the unique-decoding radius of `f⁽⁰⁾` on `S⁽⁰⁾`, chosen when one exists, and zero if there is
   none. The definition takes an arbitrary `β`. Under `hbasis` and `0 < ϑ` the close `t` is unique
   (`closeToCommitment_unique`). When `Bad`
   holds, every witness satisfies the relation before the move. Otherwise the relation after the
   move gives `ConsistentThrough c` and `s = eq̃(r, r') · c`.
   `finalSumcheckOracleConsistent_iff` turns `ConsistentThrough c` into the legacy
   `FinalSumcheckOracleConsistent` of oracles whose oracle `j` is the word `w j`. Then
   `exists_extractMlp_eq_some_of_finalSumcheckOracleConsistent` and
   `eval_eq_final_constant_of_extractMlp_eq_some` give a `t` close to `f⁽⁰⁾` with `t(r') = c`
   (`exists_closeToCommitment_of_finalConsistent`), which is the decoded witness by uniqueness.
   `honestClaim_last` and `foldCoeffs_lagrangeCoeffs` give `honestClaim r t r' = eq̃(r, r') · c`.
   This is `hmove` (`roundKnowledgeRel_decodeCommitment_of_finalKnowledgeRel`).

   Deviations from the plan:
   - **The extractor is noncomputable.** The plan asked for a computable search over the tables
     `Fin (2 ^ ℓ) → L`, because it took extractors to be protocol objects. They are not here:
     `rbrKnowledgeSoundnessUsing` asserts that a knowledge state function exists, and the
     extractor lives inside that proof. `decodeCommitment` therefore chooses the close witness
     classically. No executable object depends on it. Round-by-round knowledge soundness of the
     IOP puts no bound on the extractor's running time. A polynomial commitment scheme built on
     Basefold does need an efficient extractor at commitment time, and its security needs a
     separate decoder. This plan does not provide it.
   - **A named tail.** `finalBlock_eq_repeatUp` writes the tail of `finalBlock` inline.
     `Protocol.lean` names it `finalTail`, next to `commitTail`, and
     `finalBlock_eq_repeatUp_finalTail` holds by `rfl`.
   - **The legacy packaging.** `finalSumcheckOracleConsistent_iff` takes any legacy oracle
     statements `oStmt` with `oStmt j y = w j y`. The proof packages the words inline, and the
     bridge's `legacyOracles` satisfies the hypothesis by `fun _ _ => rfl`. `isCompliant_congr`
     transports `IsCompliant` between the legacy indices `j · ϑ` and the indices `ϑ · j` of the
     relations.
4. **The closing steps. Done:** `closingSteps_rbrKnowledgeSoundness` in
   `Knowledge/Query.lean`. `closingSteps β r R γ` names the tail of `basefold` after
   `finalBlock`: the claim check `s' = eq̃(r, r') · c`, the query challenge `v` and the query
   phase. `basefold_eq_repeatUp_closingSteps` restates `basefold_eq_repeatUp` with the name, by
   `rfl`. The closing steps are round-by-round knowledge sound from `finalKnowledgeRel 𝔽q β' hrate
   r` to the output relation that holds everywhere, with the sampler `uniformDraw _` and the error
   `closingError R γ = (1/2 + 1/(2 · 2^R))^γ` at `v`. The theorem takes `hbasis` and
   `[NeZero ϑ]`. The witness is `Unit` on both sides. The proof therefore shows round-by-round
   soundness (`closingSteps_rbrSoundness`) with one bad event at `v`
   (D16, `Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents`) and lifts it with
   `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`. The bad event `ClosingBadEvent` is that the
   claim check passes and every check of the query phase passes at every point. An accepted run
   makes it occur (`eval_closingSteps`). Outside `finalKnowledgeRel r`, either the claim check
   fails, and the event is empty, or no block has a folding bad event and `FoldingConsistent` or
   the compliance of word `k` with `c` fails. In the second case the bridge's
   `prob_all_queryChecks_le` bounds one point by `1/2 + 1/(2 · 2^R)`, and
   `Probability.prob_uniform_pi_mem_finset_eq` gives the `γ`th power
   (`prob_closingBadEvent_le`).

   Deviations from the plan:
   - **The output relation.** The output relation is `fun _ _ _ () => True`, and the output
     language of `closingSteps_rbrSoundness` is `Set.univ`. FRI's `queryRound_rbrSoundness` makes
     the same choice. FRI has no round-by-round knowledge soundness on the new layer. The lift to
     knowledge therefore uses `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing` directly.
   - **The bad event includes the claim.** The claim conjunct makes the event empty when the
     claim check fails. The bound therefore handles that case by a probability of `0`.
   - **The bound goes through the bridge.** The plan named
     `prob_logicalCheckSingleRepetition_le`. The proof uses the bridge's
     `prob_all_queryChecks_le`, which states that bound on `queryChecks`. Its two hypotheses are
     stated on `legacyOracles w` and `legacyFinalStatement r' s c`.
     `finalSumcheckOracleConsistent_iff` translates the consistency hypothesis.
     `hasIncrementalBadEvent_legacyOracles_iff`, with the legacy
     `blockBadEventExists_iff_incrementalBadEventExists_last`, translates the bad events.
     A private adapter of the legacy `incrementalFoldingBadEvent_congr` transports the legacy
     incremental bad event between the legacy indices `j · ϑ` and the indices `ϑ · j` of the
     relations.
   - **A named tail.** `closingSteps`, `basefold_eq_repeatUp_closingSteps` and
     `eval_closingSteps` are in `Protocol.lean`, with `finalTail`.

### 7.5 Choreo knowledge lemmas

These exist in `ArkLib/Interactive/Choreo/Knowledge.lean` and
`ArkLib/Interactive/Security/RoundByRound/`:

- `rbrKnowledgeSoundnessUsing_bind`, `rbrKnowledgeSoundnessUsing_bindPath`,
  `rbrKnowledgeSoundnessUsing_repeatUp` and `rbrKnowledgeSoundness_repeatUp`, for the
  composition along `basefold_eq_repeatUp`, `commitBlock_eq_repeatUp` and
  `finalBlock_eq_repeatUp`;
- `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`, the Choreo form of
  `OracleVerifier.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`, for the closing steps with
  witness `Unit`;
- `RBRKnowledgeTree` with `messageKeep`, `oracle`, `oracleChallenge` and `done`, and
  `RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing`, for the stage trees;
- `Choreo.oracleVerifier_rbrSoundnessUsing_of_badEvents` (D16), for the query bad event.

The bound `hbound` at a challenge asks for the probability that *some* witness is good after the
challenge and not before it. Two lemmas of VCVio (`VCVio/EvalDist/ProbabilityBounds.lean`) collapse
this union over witnesses. Suppose that, outside an event `E` over the challenge, every such
witness satisfies a predicate `U` that holds for at most one witness and does not depend on the
challenge. `prEvent_le_prEvent_add_prEvent_of_imp` splits off `E`, and
`prEvent_exists_and_le_of_subsingleton` bounds the rest by the bound `Pr[¬ E ∧ P · w] ≤ ε` for the
one witness `w` with `U w`. The total is `Pr[E] + ε`. Item 1 of 7.4 uses them with `E` the fresh
folding bad event and `U` the predicate `Close f⁽⁰⁾`. Uniqueness of `good` and of `goodNext y` at
each challenge `y` separately would not suffice. For example, `good` can be false for every witness
while `goodNext y t` means `t = y`: each challenge then has its own good witness, and the union
covers every challenge.

The repeat lemmas give the error `repeatNodes n q ε εTail`. FRI defines `friRbrError` with
`repeatNodes` and proves the sum along a path separately (`sum_challengeNodesOn_friRbrError_le`).
`basefoldKnowledgeError` follows it, with `sum_challengeNodesOn_basefoldKnowledgeError_le` (7.1).

These do not exist:

1. **A closed form of the error at a node.** A lemma that reads the error at a node as a closed
   form of its round index would make the statement easier to read, and is not needed.
2. **Bad events for knowledge trees.** `RBRKnowledgeTree.ofBadEvents` (D16, section 7, item 2)
   would build the trees of 7.4 from one bad event per challenge. The plan does not need it.
   Without it each tree is written by hand, as the legacy knowledge state functions are.

Knowledge soundness of an oracle verifier follows from round-by-round knowledge soundness by
`OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_le`, and
`basefold_nonAdaptiveKnowledgeSoundness` applies it (7.1).

### 7.6 Order and sizes

The sizes are estimates of new Lean lines.

1. **Split the legacy-dependent mathematics** (done, no new lemmas). `QueryPhasePrelims` keeps
   the logical query check and no longer imports `Spec`. The oracle computations of the check
   (`queryCodeword`, `queryFiberPoints`, `checkSingleFoldingStep`, `checkSingleRepetition`) and the
   error `queryRbrKnowledgeError`, which are stated over `pSpecQuery`, moved to
   `QueryPhase/Protocol`. `BadBlocks`, `QueryRejection` and `QueryPhaseSoundness` therefore import
   neither the legacy layer nor `Spec`. `FoldStepFreshBadEvent`, the helpers it uses and
   `hasIncrementalBadEvent_of_not_foldStepFreshBadEvent` moved from `Steps/Fold` to the new module
   `Soundness/FoldBadEvent`. `Steps/FinalSumcheck/Extraction`, with
   `exists_extractMlp_eq_some_of_finalSumcheckOracleConsistent` and
   `eval_eq_final_constant_of_extractMlp_eq_some`, became the module `Extraction` at the top of
   `BinaryBasefold/`, and `firstOracleWitnessConsistency_unique` moved there from `Steps/Fold`. No
   declaration changed its name or statement. The legacy modules import the new homes. The import
   closures of `QueryPhasePrelims`, `BadBlocks`, `QueryRejection`, `QueryPhaseSoundness`,
   `FoldBadEvent` and `Extraction` contain no module under the prefixes that the interaction-layer
   Basefold modules may not import. `QueryPhase/Protocol`, which received the oracle computations,
   is a legacy module and stays outside what they import.
2. **The bridge**, `Bridge.lean` (done, about 550 lines) and `BridgeQuery.lean`
   (done, about 310 lines). Section 7.3. Left: the endpoint `ℓ + R = d`.
3. **The relations** (done, about 340 lines), `Knowledge/Relations.lean`. Section 7.2,
   with the lemma that the relation before round `0` of block `0` is `knowledgeRel`
   (`roundKnowledgeRel_zero_iff`) and the relation after the `c` message
   (`finalKnowledgeRel`).
4. **A Sum-check round** (done, about 250 lines), `Knowledge/SumcheckRound.lean`:
   `sumcheckRound_rbrKnowledgeSoundness`, the first stage theorem and the template for the others
   (7.4, item 1). It collapses the union over witnesses with two VCVio lemmas (7.5).
5. **The commitment and the `c` message** (done, about 450 lines), `Knowledge/Commit.lean`
   and `Knowledge/FinalValue.lean`: `commitTail_rbrKnowledgeSoundness` and
   `finalTail_rbrKnowledgeSoundness` (7.4, items 2 and 3). `finalSumcheckOracleConsistent_iff`
   connects the final relation to the legacy `FinalSumcheckOracleConsistent`, which the query
   phase also needs. It consumes the two consistency conjuncts of `finalKnowledgeRel`:
   `FoldingConsistent k ϑ r' w`, that the completed blocks are compliant, and
   `BlockCompliant k (w k) (fun _ => c)`, that word `k` is compliant with the constant word `c`
   for the challenges of block `k`.
6. **The closing steps** (done, about 340 lines), `Knowledge/Query.lean`:
   `closingSteps_rbrKnowledgeSoundness` (7.4, item 4). The closing steps `closingSteps` and
   `basefold_eq_repeatUp_closingSteps` are in `Protocol.lean`. The bound reuses the
   bridge's `prob_all_queryChecks_le`. Its two hypotheses hold when `finalKnowledgeRel` fails and
   the claim check `s' = eq̃(r, r') · c` passes, through
   `finalSumcheckOracleConsistent_iff` and `hasIncrementalBadEvent_legacyOracles_iff`. They do not
   follow from `finalKnowledgeRel` itself, which admits histories with a folding bad event.
7. **Composition** (done, old estimate: about 150 lines). `commitBlock`, `finalBlock` and
   `basefold`. The blocks are done (about 260 lines), in `Knowledge/Blocks.lean`, and the
   whole protocol (about 220 lines, with the documentation) in `Knowledge.lean`.
   `commitBlock_rbrKnowledgeSoundness` takes block `b ≤ k` from
   `roundKnowledgeRel 𝔽q β' hrate β r b 0` to `roundKnowledgeRel 𝔽q β' hrate β r (b + 1) 0`, and
   `finalBlock_rbrKnowledgeSoundness` takes the last block from
   `roundKnowledgeRel 𝔽q β' hrate β r k 0` to `finalKnowledgeRel 𝔽q β' hrate r`. Both compose the
   stage theorems of 7.4 with `rbrKnowledgeSoundness_repeatUp`, and both use the uniform
   sampler of the block's protocol. Their errors, `blockKnowledgeError` and
   `finalBlockKnowledgeError`, are the round error of the block at each of its `ϑ` challenges.
   `blockKnowledgeError_le` and `finalBlockKnowledgeError_le` bound them at every node, and the
   `sum_challengeNodesOn_…_le` lemmas bound their sum along a path by `ϑ` times the round error.
   `repeatUp_commitBlock_rbrKnowledgeSoundness` composes the `k` commitment blocks of
   `basefold_eq_repeatUp`, for a fixed `r`, in front of any tail that is knowledge sound from
   `roundKnowledgeRel 𝔽q β' hrate β r k 0`. `basefold_rbrKnowledgeSoundness` (7.1) uses it with
   the tail `finalBlock` followed by `closingSteps`. `rbrKnowledgeSoundnessUsing_bind` composes
   `finalBlock_rbrKnowledgeSoundness` with `closingSteps_rbrKnowledgeSoundness` of step 6, which
   goes from `finalKnowledgeRel 𝔽q β' hrate r` to the output relation that holds everywhere.
   `basefold` also reads `r` from its input, and its blocks depend on it.
   `Choreo.rbrKnowledgeSoundnessUsing_comap` and `Choreo.rbrKnowledgeSoundnessUsing_param`
   (`ArkLib/Interactive/Choreo/Knowledge.lean`) pass round-by-round knowledge soundness from each
   fixed `r` to the script `fun (s, r) => … (s, ![])` of `basefold_eq_repeatUp_closingSteps`.
   `roundKnowledgeRel_zero_iff` turns the relation before block `0` into `knowledgeRel`. The error
   is `basefoldKnowledgeError` (7.1).

The total is about 1,800 to 2,300 new lines. The legacy steps, phases and their composition that
these replace come to about 3,700 lines (`Steps/Fold`, `Commit`, `Relay`, `FinalSumcheck`,
`CoreInteractionPhase`, `QueryPhase/Soundness`). Steps 1 and 2 can run in parallel. Steps 4 to 6
depend on 2 and 3 and are independent of each other.

## 8. Open items

1. **The bridge or a port.** Section 7.3 prefers the bridge. A maintainer may prefer porting the
   coding-theory lemmas to the computable domain.
2. **The knowledge relation.** Section 7.1 uses unique-decoding closeness of `f⁽⁰⁾`, as the legacy
   development does. A list-decoding regime would change the relation and the extraction.
3. **A whole-transcript evaluation lemma.** It needs transcript decomposition for
   `repeatProtocolSpec` in `ArkLib.Interactive.Choreo.Repeat`.
4. **Fast provers.** The honest prover recomputes `Wᵢ(βᵢ)`, coefficients and tables at each use.
   An implementation would tabulate them and use CompPoly's additive NTT. A refinement theorem
   would connect it to `basefold`.
5. **Efficient verifier coordinates.** The verifier's query count matches [DP24], but its field
   work does not. Before it reads a fiber, the verifier computes the fiber's points with
   `fiberPoint`, and `domainPoint` evaluates `Ŵᵢ` through `subspaceVanishing`, a product of
   `2 ^ i` factors. A single query therefore costs field work exponential in `i`. For `ϑ = 1`, the
   last block starts at `i = ℓ - 1`. [DP24] counts `O(2 ^ ϑ · ℓ / ϑ)` field operations per query
   repetition for its verifier, which is `O(ℓ)` for fixed `ϑ` (§4.4). An optimized
   verifier would evaluate `Wᵢ` by the recurrence `W_{k+1}(x) = W_k(x) · (W_k(x) + W_k(β_k))`
   with the constants `W_k(β_k)` cached, as CompPoly's `AdditiveNTT/Executable.lean` does
   (`subspacePolynomialConstantsArray`, `evalWAtCachedConstants`), or would tabulate
   `Ŵᵢ(β_k)` for all `i ≤ k < ℓ + R`. A refinement theorem would connect it to `basefold`. Until
   then the executable verifier is a specification for small instances, and the development
   makes no claim of a succinct executable verifier.
6. **Ring switching.** The legacy `ProductClaim`, `Opening` and `Commitment` modules build on the
   legacy Basefold. They are out of scope here.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
