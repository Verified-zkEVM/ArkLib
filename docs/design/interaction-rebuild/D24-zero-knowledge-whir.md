# D24. Zero-knowledge WHIR: hiding levels, masked claims and zero knowledge for oracle reductions

**Status:** Proposed: awaiting maintainer approval. Two data-layer facts of section 3 are proved:
query hiding of the monomial encoding (3.2) and the mask weight (3.3). Everything else is later
work.
**Implemented by:** `Hiding.lean`, `MaskWeight.lean` and `EntryWeight.lean` under
`ArkLib/ProofSystem/Whir/` for section 3. The PRs of section 9 implement the rest.
**Scope:** Zero-knowledge WHIR as in [CFW26] (ePrint 2026/391, called ZOOK in issue #1753), stated
on the data layer, stages and security properties of [D22](D22-whir.md). The target is the
Reed–Solomon instantiation over a field ([CFW26], Section 10.1 and Corollary 2). The record fixes
how hiding encodings enter the data layer, how the masked Sum-check, the zero-knowledge code switch
and the masked final step read as D22 stages, what changes in the candidate-list invariant, and
what honest-verifier zero knowledge for oracle reductions needs from the interaction layer.

Every Lean block in this record is intended, not existing, unless it is marked as a quotation.
Quotations are of `Hiding.lean`, `MaskWeight.lean` and `EntryWeight.lean` under
`ArkLib/ProofSystem/Whir/`. Names of other existing declarations refer to ArkLib `main` at
`deda46959`. The stage names (`foldRound`, `commit`, `oodBlock`, `positions`, `reply`, `batchSeed`,
`readColumns`, `finalMessage`, `finalCheck`, `terminal`) are those of D22, section 4. On `main`
they are names in that record and not Lean declarations. This record adds one stage name,
`combineWords` (4.3). Numbered definitions, lemmas and constructions without another citation are
those of [CFW26]. Codes over rings and modules, which [CFW26] also covers, are out of scope here,
as in issue #1753.

## 1. Goal

ArkLib should state zero-knowledge WHIR as a composition of D22's stages, and prove it once for
every system that uses the same stages. The record answers the four questions of issue #1753:

1. Do hiding encodings enter as codes or as a randomness argument to `enc`? As codes. A hiding
   level is a D22 level whose rows reserve some coordinates for randomness (section 3).
2. Is the masked Sum-check a `foldRound` variant or a new stage? Neither. It is a `reply` and a
   `batchSeed` in front of the unchanged `foldRound scalar` (section 4.1).
3. How do the zero-knowledge code switch and the masked final step read in the stage library? The
   code switch is a list of D22's stages with other parameters. The final step needs one new
   stage that combines two words, and a close that sends only the lanes below the support bound
   (section 4). Section 4.5 states what the three interfaces of issue #1843 must provide.
4. What does honest-verifier zero knowledge for oracle reductions need? An extended view, a
   simulator with oracle access, input distributions, a routing law and a composition theorem
   (section 6).

The first three answers hold at masking degree 3 over a field. This is the setting of
Corollary 2 (Section 10.1 sets `ds = 3`).

## 2. What ZOOK adds to WHIR

One stage of [CFW26] (Theorem 9.12) is a Sum-check reduction followed by a code switch. The
protocol of Theorem 10.2 runs `L - 1` stages and ends with a base case. The table lists each
ingredient and where this record puts it.

| Ingredient of [CFW26] | Source | Here |
|---|---|---|
| Encoding `Enc(f, r)`, linear in message and randomness | Definition 3.21 | A D22 evaluable code and a seed lane (3.1, 3.2) |
| Spare coordinates: the mask is randomness that later counts as message | Definition 3.25 | A mask lane. Relabelling it changes no code (3.1) |
| Reed–Solomon hiding encoding | Lemma 3.29 | `monomial` with a window of seed coefficients (3.2) |
| Mask polynomial `U^σ` | Definition 6.1 | A linear claim on the mask lane (3.3) |
| Masked Sum-check | Construction 6.4 | `reply`, `batchSeed`, then `foldRound scalar` (4.1) |
| Re-encoding of message, old randomness and a pad | Construction 9.9, step 1 | `commit` after a lane map (3.4, 4.2) |
| Private out-of-domain sample | Definition 9.2, Lemma 9.4 | An out-of-domain sample with a weight on the pad lane (3.5) |
| Masked base case | Construction 7.2 | `commit`, `reply`, `combineWords`, then a close on a virtual word (4.3) |
| Zero knowledge for reductions, with composition | Definitions 4.1 to 4.10, Theorem 4.7 | Section 6 |

## 3. Data layer: hiding levels

### 3.1 Decision: lanes of an unchanged evaluable code

An encoding of [CFW26] is an injective linear map `Enc : F^ℓ × F^r → Σ^m` (Definition 3.21). A map
that is linear in the pair is a linear code on `ℓ + r` coordinates. D22's `EvaluableCode F c ι` is
such a code, with encoder `enc m x = ⟪colWeight x, m⟫`. This record therefore adds no randomness
argument to `enc`. A *hiding level* is a D22 level together with a *lane layout*, which splits the
entries `Fin (2 ^ c)` of a row into lanes:

| Lane | Entries of a row | Content | [CFW26] |
|---|---|---|---|
| payload | `0 ≤ j < 2 ^ c₀` | the table that the caller's claim constrains | main block, `ℓ_i` |
| auxiliary | the next `a` entries | folded auxiliary block, mask and seed of the previous level, and its pad | auxiliary block, `a_i` |
| mask | the next `p` entries, with `p = 2` | the mask of the next Sum-check | mask, `p_i` |
| seed | the next `t` entries | uniform values that hide the queried columns | seed, `r_i` |
| unused | `n ≤ j < 2 ^ c` | zero | none |

Here `n = 2 ^ c₀ + a + p + t`, and `c` is the least number of message bits with `n ≤ 2 ^ c`. The
mask length `p` is 2 at a level that a masked Sum-check follows, and 0 otherwise. In Theorem 10.2
the last level has no mask, and the variant of Section 11 keeps one because it folds once more.

In this record `t` is the seed length of the level, which [CFW26] writes `r_i`. It is at least the
number of queries to the level. Section 10.1 takes the two equal after the first level, and this
record does the same where it writes `(1 - δ)^t` for the reads of a level. The symbol `t₁` in
sections 6.6 and 7 is the number of queries to the first word.

The honest prover fills the unused lane with zeros, so its rows satisfy `RowsSupportLT k n`
(`ArkLib/ProofSystem/Whir/FoldingRound.lean`), the predicate that D22 already uses for the
overflow coefficients of affine folds. For the `monomial` encoding the rows supported below `n`
encode to the Reed–Solomon code of degree below `n`. The rate of a hiding level is therefore
`n / |ι|`, as in Section 10.1, and not `2 ^ c / |ι|`.

D22's properties of a folding round already cover this bound. `Whir.FoldingRound.McaBound` and
`Whir.FoldingRound.NonExceptionalWitnessLift` take the degree `d` of the output code, and
`Whir.FoldingRound.Complete` holds for every support bound `D` with `D + growth ≤ 2 ^ c`. A
hiding level uses them at `d = n - 1` and `D = n`, with growth 0 for the scalar fold. So the
errors of a hiding level are those of the code of rate `n / |ι|`. Section 5.1 fixes the
relations that make this consistent across the protocol.

Four reasons support lanes over a randomness argument:

1. The code switch reads the old word, and each read is a linear claim on the old message and the
   old randomness together (`⟨(f, r), G_C[x]⟩` in Construction 2.14). With lanes this claim is
   `foldColumn_interleavedWord`, unchanged.
2. Definition 3.25 moves the mask from the randomness to the message (the code `C^{+p}`). With
   lanes, the code and the message stay the same, and only the lane's name changes.
3. D22's candidate list holds messages and needs an injective encoder. [CFW26] requires `Enc` to
   be injective on pairs, which is injectivity of the code on all lanes.
4. D22's data layer stays as it is, which issue #1753 asks for.

The payload is the low subcube of a row, so a caller's `EvaluableWeight F (k + c₀)` extends to the
level by zero on the other lanes. Its evaluator gains the factor `∏ i, (1 - r i)` over the high
message bits. The constructor for this extension is intended, not existing.

### 3.2 Query hiding

A code hides `t` queries through a seed lane when the seed coordinates alone reach every view of
`t` positions. The definition is in `ArkLib/ProofSystem/Whir/Hiding.lean`.

```lean
-- quotation: ArkLib/ProofSystem/Whir/Hiding.lean
def QueryHiding (C : EvaluableCode F c ι) (seed : Finset (Fin (2 ^ c))) (t : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ t → ∀ v : ι → F,
    ∃ r : Fin (2 ^ c) → F, (∀ j, j ∉ seed → r j = 0) ∧ ∀ x ∈ S, C.enc r x = v x
```

`QueryHiding.exists_translation` gives, for two messages `m` and `m'` and a set `S` of at most `t`
positions, one seed-supported vector `r₀` such that `enc (m + r)` and `enc (m' + (r + r₀))` agree
on `S` for every `r`. Translation by `r₀` is a bijection of the seed values. So under a uniform
seed the view of `S` has the same distribution for `m` and `m'`. This implies the hiding condition
of the strong form of Definition 3.21 with error 0, for every fixed query list, repeated positions
included. The converse holds when the code restricted to `S` is onto, as for Reed–Solomon codes.
The file proves the linear algebra. The statement about distributions is intended, not existing.

The Reed–Solomon instance is
`Whir.ProductEncoding.monomial_queryHiding dom c s t`: the `monomial` encoding hides `t` queries
through the coefficients `s ≤ j < s + t`, if `s + t ≤ 2 ^ c` and either `s = 0` or the domain
avoids `0`. The case `s = 0` is Lemma 3.29. The layout of 3.1 uses `s = n - t`, which keeps the
payload a subcube. In that layout a domain point `0` would read payload entry `0` in the clear, so
the hypothesis is needed. Smooth multiplicative cosets satisfy it. The proof interpolates: a
polynomial of degree below `t` takes any values at `t` distinct points, and the factor `x ^ s` is
invertible.

Three remarks fix the reach of this property.

- Mask and auxiliary lanes count as message here. So `QueryHiding` through the seed lane is
  Definition 3.25, hiding with `p` spare coordinates.
- A column of the interleaved word holds one symbol of each of the `2 ^ k` rows. Each row has its
  own seed, so the column view is hidden row by row (Claim 3.24). The interleaved statement is
  intended, not existing.
- [CFW26], Section 11, orders the coefficients as seed, mask, message. That order is the case
  `s = 0` with the payload shifted by `t + p`. D22 states another row layout through a reindexing
  of the message and the weights together (D22, decision 9). An instance that models a deployed
  prover uses that route. A binary-field level over a linear subspace contains the point `0` and
  needs the order of Section 11 for the same reason. An affine coset that avoids `0` does not.
  `monomial_queryHiding` covers the `monomial` encoding only. The statement for `novelBasis` is
  not proved.

### 3.3 The mask claim is a linear claim

Let a level have `k` row bits, and let `j₀` and `j₁` be the two entries of the mask lane. Over a
field with masking degree 3, the mask polynomial of Definition 6.1 is

```text
U^σ(X₁, …, X_k) = ŝ₀(X₁, …, X_k) + ŝ₁(X₁, …, X_k) · (X₁ + ⋯ + X_k)
```

where `ŝ₀` and `ŝ₁` are the multilinear extensions, across the rows, of the two mask coordinates.
Both factors of each product are multilinear. The constant `1` extends the table that is `1` on
every row. The sum `X₁ + ⋯ + X_k` extends the table that sends a row index to its number of one
bits. Hence the sum of `U^σ` over the cube is an inner product of the level message with one
evaluable weight:

```lean
-- quotation: ArkLib/ProofSystem/Whir/MaskWeight.lean
def maskWeight (F : Type*) [CommRing F] (k : ℕ) {c : ℕ} (j₀ j₁ : Fin (2 ^ c)) :
    EvaluableWeight F (k + c) :=
  (EvaluableWeight.ones F k).atEntry j₀ + (EvaluableWeight.bitSum F k).atEntry j₁
```

`EvaluableWeight.ones` and `EvaluableWeight.bitSum` carry the evaluators `1` and `∑ i, r i`, and
`inner_maskWeight` reads the inner product as `∑ u, (rows k m u j₀ + (∑ i, bitsOf u i) * rows k m u
j₁)`. After `k` folds the weight on the mask lane is `(1, γ₁ + ⋯ + γ_k)`, which is the linear form
`sl_U(γ)` of Definition 6.1. This follows from D22's `inner_partialEvalLow` and the two evaluators,
`tableEval_one` and `tableEval_bitSum`, which `MaskWeight.lean` proves. The part of Lemma 6.2, item
1, that describes the folded mask in terms of `σ` is not needed in this reading.

At masking degree above 3 the factors `X₁^e + ⋯ + X_k^e` are not multilinear, and the claim is not
a D22 linear claim. D22 has only multilinear evaluable weights, and this record needs no others.

The honest prover does not draw one mask per row. It draws `σ = (σ₀, …, σ_k)` with two
coordinates each, and sets the mask of row `u` from the polynomials
`ŝ_e = ∑ i, σ_{i,e} · X_{i+1} ⋯ X_k` (Definition 6.1). In D22's bit order, where row bit `0` is
folded first, the monomial `X_{i+1} ⋯ X_k` is `1` on the rows whose bits `i, …, k - 1` are all one.

### 3.4 The lane map of the code switch

The code switch commits a new message `(f, r, r_ood)`: the folded message, the old randomness and
a fresh pad (Construction 9.9, step 1). In lanes, `(f, r)` is the folded row of the old level
below its support bound, and the new level stores it as follows.

- The old payload, a table of `2 ^ c₀` entries, becomes the payloads of the `2 ^ k'` new rows,
  with D22's `rows`. So `c₀' = c₀ - k'`.
- The old auxiliary, mask and seed entries and the pad, `a + p + t + r_ood` values, fill the
  auxiliary lanes of the new rows in equal blocks. So `2 ^ k' · a' = a + p + t + r_ood`, which is
  the equation `2 ^ k_{i+1} · a_{i+1} = a_i + p_i + r_i + r_ood,i` of Theorem 10.2.
- The new mask and seed lanes hold fresh randomness.

The lane map is linear and injective. A read of the old word at `x`, after the virtual fold, is
the claim `⟪colWeight x, folded row⟫`. Its weight on the new message is `colWeight x` on the
payload part, and `a + p + t` explicit coefficients on the auxiliary lanes. The unused lane of
the old row has no place in the new message. Section 5 states why this is sound.

### 3.5 Private out-of-domain samples

An out-of-domain answer `ze(ρ) · f` is a linear function of the message, so it leaks. [CFW26]
appends a pad `r_ood` to the message and extends the sample to the pad (Definition 9.2,
Lemma 9.4). For Reed–Solomon codes with one sample, the challenge is a point `z` and a nonzero
vector `β`, and the answer is the evaluation at `z` plus `⟨β, r_ood⟩` (Section 11). The
evaluation at `z` does not involve the pad.

The pad entries are a marked subset of the auxiliary lanes of the new rows, with `r_ood ≥ 1`. On
D22's data layer the sample is an `OutOfDomainSample` whose challenge is `(z, β)`. Its weight is
the point weight of `z` on the payload lanes and on the auxiliary entries outside the pad, `β` on
the pad entries, and zero on the mask, seed and unused lanes. The point weight and the pad weight
have disjoint supports. If the point weight also covered the pad, the pad coefficient `z ^ w + β_w`
could vanish, and privacy would hold only up to an error. `E.pointWeight` covers all `2 ^ c`
coefficients, so the restricted weight and its evaluator are a constructor to add. This record
covers one sample. Two laws are needed:

- Privacy: for a fixed challenge, the answer is uniform when the pad is uniform. This holds
  because `β ≠ 0`.
- Collisions: the weights are zero on the new mask and seed lanes. D22's `CollisionBound` asks
  that every two distinct messages agree on few challenges. Two messages that differ only on the
  new mask and seed lanes agree on every challenge. The bound must therefore be stated for
  messages that differ outside a given set of lanes (section 5). For this sample the bound is
  the larger of two: the bound of the point evaluation, and the bound `1 / (|F| - 1)` of
  Lemma 9.5 for pairs that differ on the pad (Lemma 9.4).

The point weight here follows the row order of the new level. Section 11 evaluates in the order of
the old message. The two samples have the same laws and different transcripts. An instance that
must match a deployed transcript uses the reindexing of D22, decision 9.

## 4. Transcript layer

### 4.1 The masked Sum-check

Construction 6.4 has three parts. The prover sends `μ̃`, the claimed sum of the mask polynomial.
The verifier sends `ε`. Then `k` Sum-check rounds run on `U^σ + ε · G` with claimed sum
`μ̃ + ε · μ`, where `G` is the polynomial of the running claim. The output claim keeps the mask
term and constrains the folded mask.

By 3.3 the pair `(maskWeight, μ̃)` is a `LinearClaim` on the level message. The three parts are
then stages of D22:

| Construction 6.4 | Stage | Effect on the round state |
|---|---|---|
| The prover sends `μ̃` | `reply` | A pending claim `(maskWeight, μ̃)`, outside the knowledge state |
| The verifier sends `ε` | `batchSeed` | The running claim becomes `LinearClaim.combine ![1, ε] ![mask, running]` |
| `k` rounds, polynomials of degree at most 2 | `repeat k (foldRound scalar)` | As in D22 |

The round polynomials are those of the ordinary Sum-check for the combined claim, because the
combined weight is multilinear. The prover computes them from its message, which contains the
masks. So no round codec, rule or fold of D21 and D22 changes. D22, section 7, describes
zero-knowledge WHIR by "persistent mask claims". In this reading the mask claim persists as a
term of the running claim, and no stage opens it.

Two details matter. First, the challenge multiplies the running claim, and the mask claim has
coefficient 1. This is D22's `BatchSchedule.power F 2`, with coefficients `(1, ρ)`, applied to the
claims in the order mask, running. The order matters. In the other order the mask term vanishes
at `ρ = 0`, and zero knowledge would hold only up to `1 / |F|`. Second, the
pending claim `(maskWeight, μ̃)` is a value that the prover chose, and the batch absorbs it. The
knowledge state does not ask that it holds.

Zero knowledge of this stage is a statement about its prover. The mask weight adds a uniform
consistent transcript to the transcript of `ε · G` (Lemma 6.2, item 2). That item is the new
probability fact about the transcript. The proof of Lemma 6.5 also needs a counting argument for
the queried positions and the bound of Claim 3.26 on the encoding.

### 4.2 The zero-knowledge code switch

Construction 9.9 sends the new oracle, receives the out-of-domain challenge, sends the answers,
and receives the positions and the batching challenge together. The verifier then reads the old
word. This is the stage list of D22's ACFY24 level after its folds:

```text
commit ; oodBlock 1 ; positions+seed ; readColumns
```

The differences are in the parameters, not in the stages:

- `commit` sends the encoding of the lane-mapped message of 3.4. The prover draws the pad, the
  new seeds and the new `σ` with `prover runs` (D15) before it sends the oracle.
- The sample of `oodBlock` is the private out-of-domain sample of 3.5.
- The batching schedule multiplies the running claim, the out-of-domain claims and the read
  claims by independent coefficients or by powers of one challenge (Construction 9.9 and
  Section 11). Both are schedules of D22.

### 4.3 The masked final step

Construction 7.2 proves the last claim `(W, μ)` on the last word `u`, whose message is `(f, r)`:

1. The prover sends a mask word `v`, the encoding of a uniform message `g` with a uniform seed
   `r'`, and the value `μ̃ = ⟪W, g⟫`.
2. The verifier sends `γ`.
3. The prover sends `f* = g + γ · f` and `r* = r' + γ · r` in the clear.
4. The verifier draws positions, checks `⟪W, f*⟫ = μ̃ + γ · μ`, and checks that the encoding of
   `(f*, r*)` equals `v(x) + γ · u(x)` at each position `x`.

Step 2 is not D22's `batchSeed`. That stage combines claims about one word. Here `γ` combines two
words, `v` and `u`, as batched FRI does. This record names the stage `combineWords`. Its output
word is the virtual word `v + γ · u`, an `OracleMap` of two committed oracles, and its output
claim is `(W, μ̃ + γ · μ)`. Section 5.3 states its lemma.

Steps 3 and 4 are D22's close on the virtual word, with one change. [CFW26] sends `f*` and `r*`
with exactly the `n` coordinates of the code. A `finalMessage` that carries a full row would send
`2 ^ c` entries. The close of a hiding level therefore sends only the lanes below the support
bound `n`, or the verifier rejects a message with a nonzero unused lane. Without this check the
close is unsound for the support-bounded code. Take a word that encodes a message which satisfies
the claim and has a nonzero unused entry. Its prover passes every check, although the word can be
far from every codeword of the support-bounded code. The stage list is:

```text
commit ; reply ; combineWords ; finalMessage ; positions ; readColumns ; finalCheck ; terminal
```

The folded message is never sent. Only the message of the virtual word is.

### 4.4 Levels

```text
ZOOK level  = reply mask ; batchSeed ; repeat k (foldRound scalar) ;
              commit ; oodBlock 1 ; positions+seed ; readColumns
ZOOK close  = commit ; reply ; combineWords ; finalMessage ; positions ; readColumns ;
              finalCheck ; terminal
ZOOK        = (L - 1) levels ; close
```

A ZOOK level is D22's ACFY24 level with two nodes in front, over hiding levels. Hiding levels
commit interleaved words. A level that enters through the fiber chart of D22, section 3, is out of
scope, because one query to its folded word reads `2 ^ k` points of the committed word. Theorem
10.2 ends with an uninterleaved last word. The implementation of Section 11 folds the last word
once more before the close (Theorem 8.1). The second form is a level without a code switch,
followed by the close.

### 4.5 What the stage library must expose

Issue #1843 tracks three interfaces. This record states what it needs from each.

1. The virtual fold as an `OracleMap` with a law in three parts. A query to the folded word at
   `x` reads the old column at `x` and nothing else. Its answer is the fold of that column
   (`foldColumn_interleavedWord`). The trace of several queries keeps their order and their
   repetitions. Section 6.5 uses the first and third parts.
2. The code switch as a reduction with its own input and output relations. Section 5.1 gives the
   relations, and section 6.4 the fresh-output property on that boundary.
3. A closing stage that another close can replace before any message is sent in the clear.
   Section 4.3 is that replacement, with `combineWords` and the support check.

## 5. Soundness: what changes in D22, section 5

Zero knowledge changes the honest prover. It adds one challenge per level, the mask batch `ε`, and
one challenge `γ` in the final step. The candidate-list invariant stays, with four changes. The
errors below are those of Theorem 10.2 for one level.

### 5.1 Boundary relations

Write `C_n` for the code of the rows supported below `n` (Reed–Solomon of degree below `n` for
`monomial`). At every boundary of the protocol the relaxed relation is the same kind of statement:
the committed word is `δ`-close to a codeword of the interleaved `C_n` whose message satisfies the
running claim. The witness is the level message with its lanes. The boundaries are caller to
fold, fold to code switch, code switch to fold, and fold to close, each with the `n`, `δ` and
claim of its level. The exact relation is the same with distance 0.

This record takes `C_n` at every boundary. Two reductions compose when the input relation of
the second is contained in the output relation of the first. If the fold rounds were proved for
the code of all `2 ^ c` coefficients, the code switch would have to deliver that larger relation.
Its candidates could then differ on the new unused lane, which no out-of-domain weight sees, and
every error would be that of a code of rate up to `2n / |ι|`. With `C_n` throughout, the fold
rounds use D22's properties at `d = n - 1` (3.1), and the close needs the support check of 4.3.
Stages proved apart from each other also need two monotonicity lemmas: a reduction stays sound
when its input relation grows or its output relation shrinks.

### 5.2 Changes to the invariant

1. **The list holds messages of the support-bounded code.** Candidates are messages with
   `RowsSupportLT k n`. They need an injective encoder on that support, which holds when
   `n ≤ |ι|`. `ProductEncoding.enc_injective` assumes `2 ^ c ≤ |ι|`, which can fail when the
   container `2 ^ c` is larger than the domain. The statement on the support is a lemma to add.
2. **The mask batch is one more challenge.** If a candidate violates the running claim, at most one
   `ε` makes it satisfy the combined claim. This is `BatchSchedule.power F 2` on the claims mask,
   running, with evasion bound 1, and its lemma has error `Λ · 1 / |F|`, where `Λ` is the list size
   of the interleaved code. This is the first error term of Theorem 6.3.
3. **Out-of-domain samples separate projections.** After the sample, the surviving candidates
   agree on the payload, auxiliary and pad lanes. They may differ on the new mask and seed lanes
   (Lemma 9.1 and Lemma 2.13). The collision bound is therefore stated for pairs that differ
   outside the fresh lanes, and the invariant after the sample is "one projection", not "one
   candidate". The later terms survive, because the old row, the read claims and the batched
   error depend only on the projection. This places a requirement on D22's PR 5: the lemmas of
   the later stages must take a union bound over the list and must not use a unique candidate
   after an out-of-domain sample.
4. **The code switch keeps the support bound.** A candidate of the new word determines an old row
   with zeros on the unused lane (3.4), so a codeword of the old `C_n`. Suppose the old word is
   far from every codeword of `C_n` whose message satisfies the old claim. Then this codeword is
   far from the old word or its message violates the claim. The reads catch the first case with
   probability at least `1 - (1 - δ)^t`, and the batching step catches the second (Lemma 9.11).
   The input relation of the code switch is thus the relation over `C_n` of 5.1, the output
   relation of the fold rounds.

The fold rounds themselves are D22's, with round polynomials of degree at most 2.

### 5.3 The final step

`combineWords` forms `v + γ · u` before the close (4.3). Its lemma needs the
mutual-correlated-agreement bound for this line, with the threshold as a hypothesis as in D22. It
also needs a claim bound of `Λ / |F|`, where `Λ` is the list size of `C_n` interleaved twice. The
close adds the spot-check term `(1 - δ)^t` (Theorem 7.1). A candidate source for the first bound is
the `McaBound` of the scalar fold for one round: for `γ ≠ -1` the word `v + γ · u` is a nonzero
multiple of `(1 - γ') · v + γ' · u` with `γ' = γ / (1 + γ)`, and a nonzero multiple has the same
agreement with a linear code. The value `γ = -1` costs `1 / |F|`. PR Z7 settles whether this route
or a direct statement is used.

## 6. Honest-verifier zero knowledge for oracle reductions

### 6.1 Why the plain notion does not apply

`Interactive.Reduction.hvzk` (`ArkLib/Interactive/Security/ZeroKnowledge.lean`) is stated for
plain reductions. Its view is the path, the full transcript and the log of the verifier's world
queries. `OracleVerifier.toPlain` sends each oracle message as a public message. A view through
`toPlain` therefore contains every committed word in full. A hiding encoding is injective, so
such a view determines the witness, and no simulator exists.

A second gap is specific to reductions. [CFW26], Section 2.3, gives two reductions that are each
zero knowledge for the view of their own verifier, while their composition reveals the witness.
The first sends the witness as an oracle and reads nothing. The second reads its input oracle in
full. A notion that composes must account for later queries to the output oracle.

### 6.2 The extended view

The view of an oracle reduction has three parts (Definition 4.1): the view transcript, the logged
queries to the input oracles and the oracle messages, and the output of a distinguisher.

```lean
-- intended, not existing
/-- What the honest oracle verifier and a later distinguisher see. -/
structure OracleView (protocol : OracleProtocolSpec) (inputOracles : OracleBundle)
    (Out : Type) where
  transcript : ViewTranscript protocol
  queries : OracleSpec.QueryLog (pathBundle inputOracles protocol transcript.path).spec
  out : Option Out

/-- A distinguisher stands for the rest of a protocol. It reads the output statement and
queries the output oracles. -/
abbrev OutputDistinguisher (StmtOut : Type) (outputOracles : OracleBundle) (Out : Type) :=
  StmtOut → OracleComp (unifSpec + outputOracles.spec) Out
```

`ViewTranscript` exists (`ArkLib/Interactive/Oracle/ProtocolSpec.lean`): it keeps challenges and
plain messages and drops oracle payloads. `OracleVerifier.runWithLog`
(`ArkLib/Interactive/Security/Extractor.lean`) already returns the verifier's query log on the
path bundle. The new part is the distinguisher: the experiment runs it on the output statement and
answers its queries through `outputMap.impl`, with logging. Each query to the output oracle is thus
recorded as the queries it induces on the input oracles and oracle messages, in order and with
repetitions. The field `out` is `none` when the verifier rejects, since there is then no output
statement to run the distinguisher on.

Two points differ from Definition 4.1. That definition keeps one list of queries per oracle. The
log here is one list over the sum of the oracles, so it also records the order across oracles.
This view is at least as fine, and a simulator for it is a simulator for the view of [CFW26].
Second, under `append` the queries of the second verifier to its input oracles pass through the
output map of the first reduction. The composition theorem therefore needs a law that transports
logs through `outputMap.impl` for every output map, and not only for the virtual fold.

### 6.3 The simulator

```lean
-- intended, not existing
/-- A simulator reads the input statement, queries the input oracles, and runs the
distinguisher. It does not receive the witness. -/
abbrev OracleSimulator (protocol : OracleProtocolSpec) (StmtIn : Type)
    (inputOracles : OracleBundle) (StmtOut : Type) (outputOracles : OracleBundle)
    (Out : Type) :=
  OutputDistinguisher StmtOut outputOracles Out → StmtIn →
    OracleComp (unifSpec + inputOracles.spec) (Option (OracleView protocol inputOracles Out))
```

Three conditions make a simulator valid for a distinguisher `D` (Definition 4.3):

- The total variation distance between the honest view and the simulated view is at most `ζ D`.
- The simulator makes at most `b D` queries to the input oracles.
- The input-oracle part of `queries` in its output is the log of its own queries. Without this
  condition a simulator could report answers that it did not read. In Lean this is a statement
  about the support of the simulator run with a logging handler on the input oracles: in every
  outcome, the input-oracle part of the reported log equals the handler's log.

The simulator takes `D` as an argument, so it may depend on `D` in any way. The simulators of
[CFW26] run `D` on a simulated output statement and answer its queries themselves.
As for `hvzk`, the type bounds no running time ([D23](D23-resource-indexed-security.md) owns
cost classes), and a failing simulator is charged for the failure.

### 6.4 Inputs and outputs: freshness

The masked Sum-check is zero knowledge only if the masks and seeds of its input word are uniform.
[CFW26] calls such an input fresh (Definition 4.2). The notion here takes a class of input
distributions as a parameter:

```lean
-- intended, not existing
/-- `R` is zero knowledge on the input distributions `inputs` for the distinguishers `𝒟`. -/
def OracleReduction.hvzkOn
    (inputs : Set (StmtIn × ProbComp (inputOracles.Data × WitIn)))
    (𝒟 : Set (OutputDistinguisher StmtOut outputOracles Out))
    (error : StmtIn → OutputDistinguisher StmtOut outputOracles Out → ℝ≥0∞)
    (queries : OutputDistinguisher StmtOut outputOracles Out → ℕ) : Prop
```

The error depends on the statement, as the error of `hvzk` does and as D12, section 3, plans.

Point distributions on the relation give zero knowledge for every input. For a hiding level, the
fresh inputs are the distributions that fix the statement and the payload and auxiliary lanes,
and draw `σ` and the seeds uniformly. Both the honest view and the simulated view average over the
input distribution.

A reduction has *fresh output* if, for every input of its relation, its prover sends the output
oracle and, given the verifier's view and the output message, the output randomness is uniform
(Definition 4.5). The code switch has fresh output because the prover uses the new seeds and the
new `σ` only to form the new oracle, and the verifier does not query that oracle (Lemma 9.10).

The signature above does not yet carry freshness. PR Z2 must add four things, and this record
fixes only what they say:

- A split of a witness into a message part and a randomness part, with the set of randomness
  values that are valid for a statement and a message (`R[x, m]` in [CFW26]).
- The fresh inputs of a relation as a set that this split determines: for each statement and
  message with a valid randomness, the distribution that draws the randomness uniformly. The
  composition proof conditions on the first view and the message, so an arbitrary set of
  distributions is not enough.
- Fresh output as an equation of joint distributions: the triple of view, output message and
  output randomness has the law that draws the view and the message first and then the randomness
  uniformly from its valid set.
- A predicate that the output oracle is an oracle message of the prover and not a virtual map.

### 6.5 Uniform queries and the routing law

The encodings of 3.2 hide a bounded number of positions. So the distinguisher class is the
uniform-query class `D≤t` (Definition 4.9): a distinguisher fixes a number `t' ≤ t` of queries
from its own coins, receives the answers at `t'` uniform positions, and computes its output. A
uniform-query simulator makes its input queries in the same way (Definition 4.10). Then a
simulator with `b` queries, composed with a distinguisher, is again a distinguisher in `D≤b`
(Claim 4.11).

Definition 4.9 is stated for one oracle with a finite set of positions. An `OracleBundle` may be
a sum of oracles with arbitrary query types. The class is therefore a predicate on distinguishers
over a bundle whose oracles each have a finite, sampleable position type. The predicate says that
the distinguisher has the form: choose the counts from the statement and its own coins, draw that
many uniform positions per oracle, query them, and compute the output from the answers. The same
predicate on simulators gives Definition 4.10.

This class needs one law from the stage library. The output word of a level is the virtual fold of
its input word. A uniform position of the folded word must route to the same position of the old
word, and to no other query. This is item 1 of issue #1843. `OracleMap.worstCaseCost_simulateQ`
bounds the number of routed queries and does not state where they go.

`QueryHiding` gives the strong form of hiding, for every fixed query list. Lemma 3.29 gives the
same form for Reed–Solomon codes. So zero knowledge for arbitrary bounded-query distinguishers is
plausible for the Reed–Solomon instance, but [CFW26] does not prove it: Lemma 6.5 and Theorem 9.12
are stated for the uniform-query class. Theorem 4.7 holds for any class. This record keeps the
uniform-query class because the stage lemmas of [CFW26] use it and because other encodings hide
only uniform queries.

### 6.6 Composition

The composition theorem (Theorem 4.7) reads as follows for `R₁` followed by `R₂`. Suppose that
`R₂` is zero knowledge on fresh inputs for `𝒟` with error `ζ₂` and simulator `S₂`. Suppose that
`R₁` has fresh output and is zero knowledge on fresh inputs, with error `ζ₁` and `b` queries, for
the distinguishers `S₂ D` with `D ∈ 𝒟`. Then the composition is zero knowledge on fresh inputs for
`𝒟`, with error `ζ₁ + ζ₂` and `b` queries. If `R₂` is zero knowledge for every input, `R₁` need
not have fresh output.

The second clause matters for a level. The masked Sum-check has no fresh output, since its output
word is virtual. The code switch is zero knowledge for every input (Lemma 9.10), so the two compose
(Theorem 9.12). The theorem is to be proved once for `append`, and then along stage chains. The
target statement for the Reed–Solomon instance is perfect zero knowledge on fresh inputs with `t₁`
simulator queries (Theorem 10.2 with every error 0).

### 6.7 Relation to the existing notions

- **No oracles.** Take a protocol without oracle messages and without input or output oracles.
  The query log is then empty and the distinguisher is a function of the output statement.
  `OracleVerifier` has no ambient oracle, so the comparison is with `Reduction.hvzk` for the empty
  ambient specification. For point inputs and the class of all distinguishers, `hvzkOn` must be
  equivalent to `hvzk` with the same error per statement. This equivalence is the acceptance test
  that issue #1753 names for item C1.
- **Proofs.** For the trivial output relation the distinguisher has nothing to query, and the
  notion is honest-verifier zero knowledge of an oracle proof (Remark 4.4).
- **D12.** D12, section 3, plans `DistinguisherModel` and `SimulatorInterface` (rework 8). The
  distinguisher here is a different object: it is part of the experiment and has oracle access.
  The definitions of this section should be stated so that rework 8 can wrap the extended view as
  its `View`.
- **Fiat–Shamir.** The duplex-sponge zero-knowledge theorems of PR #1689 assume an
  honest-verifier simulator for a plain reduction over a stateless ambient oracle. Its description
  excludes protocols with a stateful or programmable ambient random oracle, and names BCS and
  WHIR among them. A random oracle that hashes Merkle trees is a stateful world. So PR #1689, as
  scoped, does not apply to the output of a BCS transform, hiding or not. Item C5 of issue #1753
  needs one of two things first: an extension of PR #1689 to a stateful oracle that is shared and
  not programmed, or a model of the Merkle hash as a fixed function. This record does not design
  that step ([CFW26], Appendix B, describes the hiding commitment).

## 7. Target theorem

For a field `F`, a smooth domain that avoids `0`, the `monomial` encoding and the lane layouts of
3.1 with at least `tᵢ` seed entries at level `i`, where `tᵢ` is the number of queries to that
level, the composed protocol of 4.4 should satisfy:

1. Perfect completeness for inputs whose rows meet their support bounds.
2. Round-by-round knowledge soundness through
   `Choreo.oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents`, with the error function of
   Theorem 10.2. List sizes and mutual-correlated-agreement errors are hypotheses, as in D22.
3. `hvzkOn` for fresh inputs, with error 0 and `t₁` simulator queries. The composed protocol is a
   proof of proximity and has no output oracle, so the statement holds for every distinguisher.
   The class `D≤t₁` matters only for a reduction that runs before it.

Corollary 2 is the reading of this theorem under the parameter choices of Section 10.1. Its
asymptotic cost claims are not part of the Lean statement.

## 8. Alternatives considered

- **A randomness argument, `enc : message → randomness → word`.** It separates two things that the
  protocol treats as one vector: reads of a word are claims on both, the mask moves from one
  argument to the other between two reductions, and injectivity is needed on pairs. Every lemma of
  D22's data layer would need a second form.
- **Extension lanes outside the cube.** A row could be a cube and a separate vector, as in the
  notation of Theorem 10.2. This gives the same code and the same rate as 3.1, since the support
  bound already removes the unused lane. It would duplicate rows, folds, weights and claims for
  the pair.
- **A masked `foldRound` variant.** A variant would be needed for masking degree above 3, where
  the mask weight is not multilinear. Over a field, degree 3 gives perfect zero knowledge, so the
  variant buys nothing for Corollary 2.
- **A separate mask oracle.** Libra-style masks and the compiler of VEIL commit to the mask
  apart from the word. That is a different protocol with different transcripts. It is not what
  the implementations of [CFW26] run.
- **`hvzk` through `toPlain`.** Section 6.1 shows that no simulator exists.
- **A view without the distinguisher.** Section 6.1 gives the counterexample to composition.

## 9. PR plan

| PR | Content | Depends on |
|---|---|---|
| Z1 | This record, `QueryHiding` with the `monomial` instance, the mask weight | `main` |
| Z2 | Section 6.2 to 6.5: the extended view, simulators, `hvzkOn`, the randomness split, fresh inputs and fresh output, the uniform-query predicate, the equivalence with `hvzk` without oracles, and the two reductions of [CFW26], Section 2.3, as tests | `main` |
| Z3 | The composition theorem of 6.6 on `append` and stage chains, with the transport of logs through output maps | Z2, #1843 item 1 |
| Z4 | Lane layouts, the lane map of 3.4, the payload extension of weights, the restricted point weight, the private out-of-domain sample with its relative collision bound (Lemma 9.5), the relations of 5.1 with the two monotonicity lemmas, injectivity on the support, query hiding as a statement about distributions, rows and columns | Z1, D22 PR 4 |
| Z5 | The masked Sum-check: completeness, the lemma of the mask batch, uniformity of the mask transcript (Lemma 6.2, item 2), zero knowledge on fresh inputs | Z2, Z4, D22 PRs 3 and 5 |
| Z6 | The zero-knowledge code switch: completeness, round-by-round lemmas, zero knowledge, fresh output | Z3, Z4, #1843 item 2 |
| Z7 | The masked final step: `combineWords`, the close with the support check | Z2, Z4, D22 PRs 3 and 5, #1843 item 3 |
| Z8 | The composition and the theorem of section 7 | Z5, Z6, Z7 |
| Z9 | Hiding BCS and zero knowledge of the argument | Z8, #1747, #1748, and an extension of #1689 (6.7) |

Z2 does not depend on WHIR and can start at once. Items C1 to C5 of issue #1753 map to Z2, Z3,
Z5, Z4 with Z6 to Z8, and Z9.

## 10. Decisions

1. **Encodings.** A hiding encoding is an evaluable code with a lane layout. `enc` takes no
   randomness argument, and D22's data layer does not change.
2. **Rate.** Rows carry a support bound `n`, and the code of a hiding level is the code of the
   rows supported below `n`. Every boundary relation uses this code (5.1).
3. **Hiding.** `QueryHiding` implies the strong, perfect form. The Reed–Solomon instance takes the
   seed in a window of coefficients. The default layout puts the payload lowest and needs a domain
   without `0`.
4. **Masking degree.** The masking degree is 3. The mask claim is a linear claim with an evaluable
   weight, and the mask persists in the running claim.
5. **Masked Sum-check.** `reply`, `batchSeed` with the mask claim first, then the unchanged
   `foldRound scalar`.
6. **Code switch.** D22's stages with a lane map at `commit` and a private out-of-domain sample
   whose point weight avoids the pad.
7. **Final step.** A mask oracle, a reply and the new stage `combineWords`, then D22's close on
   the virtual word `v + γ · u`, sending only the lanes below the support bound.
8. **Invariant.** The candidate list holds support-bounded messages, and out-of-domain samples
   separate projections.
9. **Zero knowledge.** The view contains the view transcript, the logged queries and the output of
   a distinguisher with access to the output oracles. Inputs are distributions. The class of
   distinguishers is a parameter, and WHIR uses uniform queries.
10. **Scope.** Fields only. The Fiat–Shamir step is separate work.

## 11. Open points

- **Independent row masks.** The honest prover could draw the two mask coordinates of each row
  independently, instead of from `σ`. The uniformity argument of Lemma 6.2, item 2, appears to
  survive, since a linear map that is onto on a subspace is onto on the whole space. This costs
  `2 ^ (k + 1)` field elements in place of `2 (k + 1)` and would shorten the definition of a fresh
  input. The observation is not in [CFW26]. An independent review of this record sketched the
  proof through Lemma 6.5 and found no counterexample. No machine has checked it. PR Z5 should
  decide it.
- **Domains that contain `0`.** The default layout excludes them. Whether binary-field instances
  use the coefficient order of Section 11 through a reindexing, or a second layout, is open.
- **Seed lengths.** Section 10.1 takes `r₁ ≥ t₁` and `rᵢ = tᵢ` for the later levels, and the
  implementation of Section 11 takes one more seed entry to commit without salts (Appendix B). The
  layout should take the seed length as a parameter.
- **Arbitrary bounded queries.** Section 6.5 keeps the uniform-query class. A second class, for
  encodings that are hiding in the strong form, would remove the routing law of 4.5 from the
  zero-knowledge proofs at the cost of a second composition theorem.
- **Several out-of-domain samples.** Section 3.5 covers one sample. Definition 9.2 and Lemma 9.4
  are general, as item C4 of issue #1753 asks.
- **Rework 8.** The order of this work and D12's rework 8 is open. Section 6.7 states the
  constraint.

## References

- [CFW26] Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
  Interleaved Codes*, Cryptology ePrint Archive, Paper 2026/391. Knowledge-base page:
  [`docs/kb/papers/CFW26.md`](../../kb/papers/CFW26.md).
- [D22](D22-whir.md) for the data layer, the stages and the security properties.
- Issue #1753 for the roadmap, and issue #1843 for the three stage interfaces.
