# D24. Zero-knowledge WHIR: hiding levels, masked claims and zero knowledge for oracle reductions

**Status:** Proposed: awaiting maintainer approval. Two data-layer facts of section 3 are proved:
query hiding of the monomial encoding (3.2) and the mask weight (3.3). The rest of the record
states decisions. The scripts, simulators and security proofs are the later PRs of section 9.
**Implemented by:** `Hiding.lean`, `MaskWeight.lean` and `EntryWeight.lean` under
`ArkLib/ProofSystem/Whir/` for section 3. The PRs of section 9 implement the rest.
**Scope:** Zero-knowledge WHIR as in [CFW26] (ePrint 2026/391, called ZOOK in issue #1753), stated
on the data layer, stage library and security properties of [D22](D22-whir.md). The target is the
Reed–Solomon instantiation over a field ([CFW26], Section 10.1 and Corollary 2). The record fixes
how hiding encodings enter the data layer, which declarations of the stage library the masked
Sum-check, the zero-knowledge code switch and the masked final step use, which pieces they add,
which queries the composed verifier makes, what changes in the candidate-list invariant, and what
honest-verifier zero knowledge for oracle reductions needs from the interaction layer.

Every Lean block in this record is marked as a quotation or as intended. A quotation is of the file
that its first line names. An intended block is not in the library. Each intended definition and
statement elaborates against this branch merged with ArkLib `main` at `5ef00c631`, and proofs are
left out. A name marked "intended" in the text is a declaration that a later PR adds. Names of
existing declarations refer to that commit and are cited with their files. The WHIR stages are
declarations of `ArkLib/ProofSystem/Whir/Stage/` (`foldLoop`, `commit`, `oodBlock`, `positions`,
`reply`, `readColumns`, `batchSeed`, `finalCheck`) and of `ArkLib/ProofSystem/Whir/Protocol/`
(`levelStep`, `deferredCombine`, `closeStage`). Section 4 adds these names: `sendScalar`,
`maskedFold`, `LinearClaim.transport`, `commitLane`, `combineOnce`, `zkSwitch`, `zkLevel`,
`OutputReplacement`, `replaceOutput`, `combineWords`, `virtualFold`, `maskedWord`, `commitMask`,
`maskAndCombine`, `finalMessageBelow` and `zkClose`. Numbered definitions, lemmas, claims, remarks,
theorems, corollaries and constructions without another citation are those of [CFW26]. So are
Sections 2.3, 10.1 and 11 and Appendix B. The open points of this record are its own section 11.
Codes over rings and modules, which [CFW26] also covers, are out of scope here, as in issue #1753.

## 1. Goal

ArkLib should state zero-knowledge WHIR as a composition of the WHIR stages on `main`, and prove
it once for every system that uses the same stages. The record answers the four questions of issue
#1753:

1. Do hiding encodings enter as codes or as a randomness argument to `enc`? As codes. A hiding
   level is a D22 level whose rows reserve some coordinates for randomness (section 3).
2. Is the masked Sum-check a `foldRound` variant or a new stage? Neither. It is a scalar send and
   a `batchSeed` in front of the unchanged `foldLoop` (section 4.1). The scalar send is the one
   new node.
3. How do the zero-knowledge code switch and the masked final step read in the stage library? The
   code switch is one script of existing stages with four new pieces: a commit of a lane-mapped
   message with a fresh pad and fresh coins, a transport of claims through the lane map, one joint
   draw of positions and seed, and one application of the seed. Its verifier returns the new word
   through an output map that makes one query (section 4.2). The final step adds a mask word, a
   combination of two words, and a final message below the support bound (section 4.3). Section 4.5
   states what the three interfaces of issue #1843 must provide.
4. What does honest-verifier zero knowledge for oracle reductions need? A view with ordered query
   logs, a simulator with oracle access, input laws given by coins, a log law for output maps and
   a composition theorem (section 6).

The first three answers hold at masking degree 3 over a field. This is the setting of
Corollary 2 (Section 10.1 sets `ds = 3`).

## 2. What ZOOK adds to WHIR

One stage of [CFW26] (Theorem 9.12) is a Sum-check reduction followed by a code switch. The
protocol of Theorem 10.2 runs `L - 1` stages and ends with a base case. The table lists each
ingredient and where this record puts it. Section 4 maps the steps of the three constructions to
declarations.

| Ingredient of [CFW26] | Source | Here |
|---|---|---|
| Encoding `Enc(f, r)`, linear in message and randomness | Definition 3.21 | A D22 evaluable code and a seed lane (3.1, 3.2) |
| Spare coordinates: the mask is randomness that later counts as message | Definition 3.25 | A mask lane. Relabelling it changes no code (3.1) |
| Reed–Solomon hiding encoding | Lemma 3.29 | `monomial` with a window of seed coefficients (3.2) |
| Mask polynomial `U^σ` | Definition 6.1 | A linear claim on the mask lane (3.3) |
| Masked Sum-check, code switch and masked base case | Constructions 6.4, 9.9 and 7.2 | `maskedFold`, `zkSwitch` and `zkClose` (section 4) |
| Private out-of-domain sample | Definition 9.2, Lemma 9.4 | `oodBlock` with a sample whose weight covers the pad entries (3.5) |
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
| mask | the next `p` entries, with `p = 2` | the mask of the next Sum-check, computed from `σ` (3.3) | mask, `p_i` |
| seed | the next `r` entries | uniform values that hide the queried columns | seed, `r_i` |
| unused | `n ≤ j < 2 ^ c` | zero | none |

```lean
-- intended, not existing
structure LaneLayout (c : ℕ) where
  /-- The payload has `2 ^ c₀` entries. -/
  c₀ : ℕ
  /-- The length of the auxiliary lane. -/
  a : ℕ
  /-- The length of the mask lane: `2` before a masked Sum-check, else `0`. -/
  p : ℕ
  /-- The length of the seed lane. -/
  r : ℕ
  /-- The four lanes fit in a row. -/
  fits : 2 ^ c₀ + a + p + r ≤ 2 ^ c

/-- The support bound of a row: the number of entries below the unused lane. -/
def n : ℕ := 2 ^ lanes.c₀ + lanes.a + lanes.p + lanes.r
```

Here `n = 2 ^ c₀ + a + p + r` is the *support bound*, and `c` is taken least with `n ≤ 2 ^ c`. The
structure asks only that the lanes fit. The rate comparison in 5.1 is the one place that uses the
least `c`. The mask length `p` is 2 at a level that a masked Sum-check follows, and 0 otherwise. In
Theorem 10.2 the last level has no mask, and the variant of Section 11 keeps one because it folds
once more.

Two numbers of a level stay apart in this record. The *seed length* `r` is a parameter of the
layout. The *query count* `t` is the number of positions that the verifier reads from the word of
the level. Hiding needs `r ≥ t` (3.2), and section 7 assumes it. Every miss term uses `t`. Section
10.1 of [CFW26] chooses `r₁ ≥ t₁` and `rᵢ = tᵢ` for the later levels.

The honest prover fills the unused lane with zeros, so its rows satisfy `RowsSupportLT k n`
(`ArkLib/ProofSystem/Whir/FoldingRound.lean`), the predicate that D22 already uses for the
overflow coefficients of affine folds. For the `monomial` encoding the rows supported below `n`
encode to the Reed–Solomon code of degree below `n`. The rate of a hiding level is therefore
`n / |ι|`, as in Section 10.1, and not `2 ^ c / |ι|`.

D22's properties of a folding round already cover this bound. `Whir.FoldingRound.McaBound` and
`Whir.FoldingRound.NonExceptionalWitnessLift` take the degree `d` of the output code, and
`Whir.FoldingRound.Complete` holds for every support bound `D` with `D + growth ≤ 2 ^ c`. A hiding
level uses them at `d = n - 1` and `D = n`, with growth 0 for the scalar fold. The knowledge
theorems of the fold rounds need a version at this width (5.2). So the errors of a hiding level are
those of the code of rate `n / |ι|`. Section 5.1 fixes the relations that make this consistent
across the protocol.

Four reasons support lanes over a randomness argument:

1. The code switch reads the old word, and each read is a linear claim on the old message and the
   old randomness together (`⟨(f, ρ), G_C[x]⟩` in Construction 2.14, with `ρ` the randomness). With
   lanes this claim is `foldColumn_interleavedWord`, unchanged.
2. Definition 3.25 moves the mask from the randomness to the message (the code `C^{+p}`). With
   lanes, the code and the message stay the same, and only the lane's name changes.
3. D22's candidate list holds messages and needs an injective encoder. [CFW26] requires `Enc` to
   be injective on pairs, which is injectivity of the code on all lanes.
4. D22's data layer stays as it is, which issue #1753 asks for.

**The payload extension is `EvaluableWeight.zeroExtend`.** The row bits are the low bits of an
index (`rows`), and the payload is the low subcube of a row. So the payload entries of all rows
are the indices below `2 ^ (k + c₀)`, and a caller's `EvaluableWeight F (k + c₀)` extends to the
level along `k + c₀ ≤ k + c` with the existing constructor of `Protocol/Overflow.lean`.
The first claim of `OverflowSpec.padClaims` is this extension. The extended weight has three
properties:

- Its table is the caller's weight on the payload lane of every row, and zero on the auxiliary,
  mask, seed and unused lanes.
- Its inner product with a level message is the caller's claim on the payload of that message.
- Its evaluator is the caller's evaluator on the low `k + c₀` variables, times `∏ i, (1 - x i)`
  over the `c - c₀` high entry variables.

A weight that reads the auxiliary lane, or that moves entries from one lane to another as the lane
map of 3.4 does, is not a zero extension. It needs its own constructor.

### 3.2 Query hiding

A code hides `t` queries through a seed lane when the seed coordinates alone reach every view of
`t` positions. The definition is in `ArkLib/ProofSystem/Whir/Hiding.lean`.

```lean
-- quotation: ArkLib/ProofSystem/Whir/Hiding.lean
def QueryHiding (C : EvaluableCode F c ι) (seed : Finset (Fin (2 ^ c))) (t : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ t → ∀ v : ι → F,
    ∃ r : Fin (2 ^ c) → F, (∀ j, j ∉ seed → r j = 0) ∧ ∀ x ∈ S, C.enc r x = v x
```

**What `QueryHiding` gives.** `QueryHiding.exists_translation` gives, for two messages `m` and `m'`
and a set `S` of at most `t` positions, one seed-supported vector `ρ₀` such that `enc (m + ρ)` and
`enc (m' + (ρ + ρ₀))` agree on `S` for every `ρ`. Translation by `ρ₀` is a bijection of the seed
values. Over a finite field, the two messages therefore show each view of `S` under equally many
seeds (`card_view_eq`, intended). So, for a finite field and a uniform seed, the view of `S` has the
same distribution for every message. A list of queries with repeated positions is a function of the
view of its set of positions. This is the condition on the two viewing distributions in the strong
form of Definition 3.21, with error 0. The simulator of that condition encodes the zero message with
a uniform seed and reads the queried positions.

**What Definition 3.21 asks in addition.** The definition also asks for an encoder that is injective
with the code as its image, for an inverse that runs in polynomial time, and for a simulator that
runs in polynomial time. `QueryHiding` gives none of the three. For `monomial`, the encoder is
injective on the support-bounded rows when `n ≤ |ι|` (5.2, item 1). This record states no running
times, as D23 owns cost classes.

The Reed–Solomon instance is
`Whir.ProductEncoding.monomial_queryHiding dom c s t`: the `monomial` encoding hides `t` queries
through the coefficients `s ≤ j < s + t`, if `s + t ≤ 2 ^ c` and either `s = 0` or the domain
avoids `0`. The case `s = 0` is the hiding condition of Lemma 3.29. The layout of 3.1 uses the
window of `r` coefficients that starts at `s = n - r`, which keeps the payload a subcube. It hides
`r` queries, and so every `t ≤ r` (`QueryHiding.mono`). In that layout a domain point `0` would
read payload entry `0` in the clear, so the hypothesis is needed. Smooth multiplicative cosets
satisfy it. The proof interpolates: a polynomial of degree below `t` takes any values at `t`
distinct points, and the factor `x ^ s` is invertible.

Three remarks fix the reach of this property.

- Mask and auxiliary lanes count as message here. So `QueryHiding` through the seed lane is the
  hiding condition of Definition 3.25, hiding with `p` spare coordinates.
- A column of the interleaved word holds one symbol of each of the `2 ^ k` rows. Each row has its
  own seed, so the column view is hidden row by row (Claim 3.24). The interleaved statement is
  intended, not existing.
- [CFW26], Section 11, orders the coefficients as seed, mask, message. That order is the case `s =
  0` with the payload shifted by `r + p`. D22 states another row layout through a reindexing of the
  message and the weights together (D22, decision 9). An instance that models a deployed prover uses
  that route. A binary-field level over a linear subspace contains the point `0`, where a window
  with `s > 0` does not hide, and needs the order of Section 11. An affine coset that avoids `0`
  does not. `monomial_queryHiding` covers the `monomial` encoding only. The statement for
  `novelBasis` is not proved.

### 3.3 The mask claim and the coins of a level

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

`EvaluableWeight.ones` and `EvaluableWeight.bitSum` carry the evaluators `1` and `∑ i, x i`, and
`inner_maskWeight` reads the inner product as `∑ u, (rows k m u j₀ + (∑ i, bitsOf u i) * rows k m u
j₁)`. After `k` folds the weight on the mask lane is `(1, γ₁ + ⋯ + γ_k)`, which is the linear form
`sl_U(γ)` of Definition 6.1. This follows from D22's `inner_partialEvalLow` and the two evaluators,
`tableEval_one` and `tableEval_bitSum`, which `MaskWeight.lean` proves. The part of Lemma 6.2, item
1, that describes the folded mask in terms of `σ` is not needed in this reading.

**Masking degree.** The record fixes masking degree 3. At a higher degree the mask polynomial has
factors `X₁ ^ e + ⋯ + X_k ^ e` with `e ≥ 2`. On Boolean inputs `X ^ e = X` for `e ≥ 1`, so the table
of every such factor is the table of `bitSum`, and the sum over the cube stays linear in the mask
table (`powSum_table`, intended). The polynomial differs off the cube: over `ZMod 17`, at the point
`2`, the factor `X ^ 2` is `4` and the multilinear extension of its table is `2`
(`powSum_ne_tableEval`, intended). A Sum-check round evaluates its polynomial off the cube. At
degree 3 the weight and the mask coordinates are multilinear, so the unchanged round of `foldRound
scalar` sends the round polynomials of `U^σ`. Above degree 3 it does not, and the round needs
polynomials of every degree below the masking degree.

**The mask table is computed from `σ`.** The honest prover does not draw one mask per row. It
draws `σ = (σ₀, …, σ_k)` with two coordinates each, and sets the mask of row `u` from the
polynomials `ŝ_e = ∑ i, σ_{i,e} · X_{i+1} ⋯ X_k` (Definition 6.1). Row bit `l` is the variable
`X_{l+1}`, since row bit `0` is folded first. So the monomial `X_{i+1} ⋯ X_k` is `1` on the rows
whose bits `i, …, k - 1` are all one.

```lean
-- intended, not existing
/-- One mask polynomial `∑ i, σ i * X_{i+1} ⋯ X_k` of [CFW26, Definition 6.1], with the variable
`X_{l+1}` at index `l : Fin k`. -/
def maskPoly (σ : Fin (k + 1) → F) (x : Fin k → F) : F :=
  ∑ i : Fin (k + 1), σ i * ∏ l : Fin k, if i.val ≤ l.val then x l else 1

/-- One mask coordinate of every row: row `u` holds the mask polynomial at the bits of `u`. Row bit
`l` is the variable `X_{l+1}`, so the first fold fixes `X₁`. -/
def maskTable (σ : Fin (k + 1) → F) (u : Fin (2 ^ k)) : F :=
  maskPoly σ (bitsOf u)
```

The map from `σ` to the mask table is injective for every `k`, and it is not onto when `k ≥ 2`
(`maskTable_injective` and `maskTable_not_surjective`, intended). One coordinate of `σ` has `k + 1`
coefficients, and a mask column has `2 ^ k` entries. For `k ≥ 2` rows `0` and `1` always agree,
because every monomial but the constant contains the variable of the highest row bit. At `k = 2` the
table is `[σ₂, σ₂, σ₁ + σ₂, σ₀ + σ₁ + σ₂]`, so the column `[0, 1, 0, 0]` is the table of no `σ`. The
weight `maskWeight` and the claim `(maskWeight, μ̃)` are defined for every mask column. Only the law
of the honest prover's input uses `σ`.

**The coins of a level** with layout `lanes : LaneLayout c` are `σ` and one seed for each row. The
other lanes, payload and auxiliary, are the *body* of the level message, which zero knowledge treats
as message.

```lean
-- intended, not existing
/-- The payload and auxiliary lanes of every row. Zero knowledge treats them as message. -/
abbrev Body (F : Type) (k : ℕ) := Fin (2 ^ k) → Fin (2 ^ lanes.c₀ + lanes.a) → F

/-- **The coins of a hiding level with `k` row bits**: the coefficients `σ` of each mask
coordinate, and one seed for each row. -/
abbrev Coins (F : Type) (k : ℕ) :=
  (Fin lanes.p → Fin (k + 1) → F) × (Fin (2 ^ k) → Fin lanes.r → F)
```

`lanes.message k body coins` (intended) is the level message that the coins build around a body. Row
`u` holds the body entries of the row, the mask table of `σ` at `u`, the seed of the row, and zeros
on the unused lane. `Coins` is a finite type when `F` is finite, and `message` is injective in the
coins for every body. So the uniform law on the coins is the uniform law on the level messages that
they build. For claims that are blind to the coins (5.1), this is the instance, for a hiding level,
of the coins that section 6.4 asks of a class of fresh inputs. A level without a mask lane has `p =
0`, and its coins are the row seeds alone.

### 3.4 The lane map of the code switch

The code switch commits a new message `(f, ρ, ρ_ood)`: the folded message, the old randomness and a
fresh pad `ρ_ood` of `r_ood` entries (Construction 9.9, step 1). The paper writes `r` and `r_ood`
for these vectors. In lanes, `(f, ρ)` is the folded row of the old level below its support bound,
and the new level stores it as follows.

- The old payload, a table of `2 ^ c₀` entries, becomes the payloads of the `2 ^ k'` new rows,
  with D22's `rows`. So `c₀' = c₀ - k'`.
- The old auxiliary, mask and seed entries and the pad, `a + p + r + r_ood` values, fill the
  auxiliary lanes of the new rows in equal blocks. So `2 ^ k' · a' = a + p + r + r_ood`, which is
  the equation `2 ^ k_{i+1} · a_{i+1} = a_i + p_i + r_i + r_ood,i` of Theorem 10.2.
- The new mask lane holds the mask table of a new `σ`, at a level that a masked Sum-check
  follows. The new seed lanes hold new seeds.

In the terms of 3.3, the folded old row and the pad are the body of the new level message.

The lane map is linear and injective. It has a left inverse on bodies: the body of a new message
determines the folded old row, and the new mask and seed lanes do not enter. Section 5 calls this
map from a new message to the old row its *projection*.

A read of the old word at `x`, after the virtual fold, is the claim `⟪colWeight x, folded row⟫`.
Its weight on the new message is `colWeight x` on the payload part, and `a + p + r` explicit
coefficients on the auxiliary lanes. This weight moves entries across lanes, so it is not a zero
extension (3.1), and its constructor is one to add. The unused lane of the old row has no place in
the new message. Section 5 states why this is sound.

### 3.5 Private out-of-domain samples

An out-of-domain answer is the value of a public linear form on the message, so it leaks. [CFW26]
appends a pad `ρ_ood` to the message and extends the sample to the pad (Definition 9.2,
Lemma 9.4). For Reed–Solomon codes with one sample, the challenge is a point `z` and a nonzero
vector `β`, and the answer is the evaluation at `z` plus `⟨β, ρ_ood⟩` (Section 11). The
evaluation at `z` does not involve the pad.

The pad entries are a marked subset of the auxiliary lanes of the new rows, with `r_ood ≥ 1`. On
D22's data layer the sample is an `OutOfDomainSample` whose challenge is `(z, β)`. Its weight is the
point weight of `z` on the payload lanes and on the auxiliary entries outside the pad, `β` on the
pad entries, and zero on the mask, seed and unused lanes. The point weight and the pad weight have
disjoint supports. If the point weight also covered the pad, the pad coefficient `z ^ w + β_w` could
vanish, and privacy would hold only up to an error. `ProductEncoding.pointWeight` covers all `2 ^ c`
coefficients, so the restricted weight and its evaluator are a constructor to add. This record
covers one sample. Two laws are needed:

- Privacy: for a fixed challenge, the answer is uniform when the pad is uniform. This holds
  because `β ≠ 0`.
- Collisions: the weights are zero on the new mask and seed lanes. D22's `CollisionBound` asks that
  every two distinct messages agree on few challenges. Two messages that differ only on the new mask
  and seed lanes agree on every challenge, so this sample has no such bound below the size of its
  challenge space. The bound is therefore stated for pairs of messages with different bodies
  (`CollisionBoundOn`, 5.2, item 3). By Lemma 9.4 it is the larger of two, and Z4 proves this for
  the restricted weight: the bound of the point evaluation, and the bound `1 / (|F| - 1)` of Lemma
  9.5 for pairs that differ on the pad.

The point weight here follows the row order of the new level. [CFW26], Section 11, evaluates in the
order of the old message. The two samples have the same laws and different transcripts. An instance
that must match a deployed transcript uses the reindexing of D22, decision 9.

## 4. Transcript layer

The stages of D22, section 4, are Lean declarations on `main`. The table maps each step of the
three constructions to a declaration. "New" marks a piece that this record adds. The other
entries name the file under `ArkLib/ProofSystem/Whir/`.

| Construction | Step | Declaration | Where |
|---|---|---|---|
| 6.4 | 1. The prover sends `μ̃` | `sendScalar` | new (4.1) |
| 6.4 | 2. The verifier sends `ε` | `batchSeed (BatchSchedule.power F 2)` on the pair (mask claim, running claim) | `Stage/Sample.lean` |
| 6.4 | 3. `k` rounds | `foldLoop R k ⟨cl, []⟩` with `FoldingRound.scalar` | `Stage/Fold.lean`, `FoldingRound/Scalar.lean` |
| 6.4 | Decision: the tests `ĥ(0) + ĥ(1)` | No check. The pair of the scalar round passes them by its format (4.1) | `FoldingRound/Scalar.lean` |
| 6.4 | Output oracle `Fold(f, γ)` | The old word, with the challenges in `FoldStmt.history` | `Stage/State.lean` |
| 9.9 | 1. The prover sends the new word | `commitLane` | new (4.2), an adapter of `commit` |
| 9.9 | 2, 3. Out-of-domain sample and answers | `oodBlock P 1 idx` with the private sample `P` of 3.5 | `Stage/Sample.lean` |
| 9.9 | 4. Positions and batching challenge together | One challenge of type `PosChal × BatchChal` | as `pairedLevel`, `Instances/ACFY24Reschedule.lean` |
| 9.9 | Decision: the reads `y(xᵢ)` | `readColumns` | `Stage/Read.lean` |
| 9.9 | Decision: the new value `μ'` | `LinearClaim.transport`, then `combineOnce` | new (4.2), as `deferredCombine`, `Protocol/Reschedule.lean` |
| 9.9 | Output oracle: the new word | A direct output map, given as an `OutputReplacement` | new (4.2) |
| 7.2 | 1. The prover sends the mask word and `μ̃` | `commitMask`, then `sendScalar` | new (4.3) |
| 7.2 | 2. The verifier sends `γ` | A challenge. The output oracle is `maskedWord` | new (4.3) |
| 7.2 | 3. The prover sends `f*` and `ρ*` | `finalMessageBelow` | new (4.3) |
| 7.2 | 4. The verifier sends the positions | `positions` | `Stage/Sample.lean` |
| 7.2 | Decision: target check and spot checks | `readColumnsWord` on the virtual word, then `finalCheck` | `Stage/Read.lean`, `Stage/Final.lean` |

### 4.1 The masked Sum-check

Construction 6.4 has three parts. The prover sends `μ̃`, the claimed sum of the mask polynomial.
The verifier sends `ε`. Then `k` Sum-check rounds run on `U^σ + ε · G` with claimed sum
`μ̃ + ε · μ`, where `G` is the polynomial of the running claim. By 3.3 the pair
`(maskWeight, μ̃)` is a `LinearClaim` on the level message.

The value `μ̃` needs a stage of its own. `reply` (`Stage/Read.lean`) does not fit. Its statement is
a list of positions and its message is `pos.map (C.enc m)`, the code symbols at these positions. It
takes no weight. Its output becomes `ReadStmt.expected`, which `readColumns` compares with the
folded columns (`checkAnnounced`). The mask sum is the value of a weight on the message, and no read
checks it. The scalar send, `sendScalar`, sends one field element in the clear, a function of the
statement and of the prover's state, and adds it to the statement. The final step uses the same
stage (4.3).

`maskedFold` runs `sendScalar` for `μ̃`, `batchSeed (BatchSchedule.power F 2)` on the pair (mask
claim, running claim), and `foldLoop` from the combined claim with an empty history. Four facts fix
how this script reads as Construction 6.4.

- **Coefficients.** `BatchSchedule.power F 2` has the coefficients `(1, ε)`, and the claims are
  in the order mask, running. The combined claim has the value `μ̃ + ε · μ` and the weight
  `maskWeight + ε • running` (`combine_mask_running`, intended). The order matters. In the other
  order the mask term vanishes at `ε = 0`, and the rounds would then show `G` without a mask.
- **Checks.** The stage makes no check. On the transcript `(μ̃, ε, tr)` it outputs
  `foldLoopEval R k ⟨combined, []⟩ tr`, the statement of `foldLoop` from the combined claim with
  an empty history (`eval_maskedFold`, intended). The pending claim `(maskWeight, μ̃)` is a value
  that the prover chose. The knowledge state does not ask that it holds.
- **Round transcript.** A round of `foldLoop` sends a pre-challenge, a message and a challenge
  (`foldRoundSpec`). For `FoldingRound.scalar` the pre-challenge has type `PUnit` and the message
  is a pair `(a, b)` of field elements. A round of Construction 6.4 sends a polynomial `ĥ` of
  degree at most 2 and a challenge, and the decision tests `ĥ(0) + ĥ(1)` against the current
  claim value `τ`. The pair stands for `ĥ = a + (b - 2 a) X + (τ - b) X ^ 2`. This polynomial
  passes the test for every pair, and its value at the challenge `γ` is `scalarFoldValue τ γ a b`,
  the next claim value. The map from pairs to polynomials of degree at most 2 that pass the test
  at `τ` is a bijection (`roundPolyEquiv`, intended). `scalarMsgEquivOmitCoeffOne τ`
  (`FoldingRound/Scalar.lean`) sends `(a, b)` to `![a, τ - b]`, the coefficients of degree 0 and 2
  of the same polynomial, which is D21's `omitCoeff 1` format.
- **The bijection of transcripts.** Drop the unit pre-challenges and replace each pair by its
  polynomial, with `τ = μ̃ + ε · μ` in the first round and the value `ĥ(γ)` of the round before
  in the later ones. This maps the transcripts of `maskedFold` one-to-one onto the transcripts of
  Construction 6.4 that pass every test of its decision. Each claim value is a function of the
  input statement and the earlier moves, so the map and its inverse are functions of the public
  transcript. The zero-knowledge statement of Z5 transports a simulator and its error along this
  map. A transcript of Construction 6.4 that fails a test has no counterpart. The honest prover
  sends none.

`maskedFold` returns its input oracles unchanged, with the challenges in `FoldStmt.history`.
Construction 6.4 returns the folded word `Fold(f, γ)`, and answers a query to it at `x` by a query
to the old word at `x`. Here the next stage reads the old word and folds the columns itself
(`readColumns`), so `maskedFold` outputs the old word itself. One output query makes one query,
to the old word, and the decision makes none. Section 4.5 states when the folded word is an
oracle of its own.

The mask stays a term of the running claim, and no stage opens it. So no round codec, rule or
fold of D21 and D22 changes. Zero knowledge of this stage is a statement about its prover. The
mask weight adds a uniform consistent transcript to the transcript of `ε · G` (Lemma 6.2,
item 2). The proof of Lemma 6.5 also needs a counting argument for the queried positions and the
bound of Claim 3.26 on the encoding. Section 6 states the notion.

### 4.2 The zero-knowledge code switch

Construction 9.9 sends the new oracle, receives the out-of-domain challenge, sends the answers,
and receives the positions and the batching challenge together. The verifier then reads the old
word. The code switch is one script, `zkSwitch`. `levelStep` (`Protocol/Level.lean`) is not used,
for three reasons.

1. **The new message is not the folded message.** `levelStep` takes the old code as
   `C₀ : EvaluableCode F (k' + c') ι`. Its folded message is the message of the new word, and the
   claims of `readColumns` are claims on it. In Construction 9.9 the new message holds the folded
   message, the old randomness, a pad and fresh lanes. It is the lane-mapped message of 3.4. The
   running claim and every read claim are claims on the folded message, so the script transports
   them.
2. **The prover draws randomness.** `commit` (`Stage/Commit.lean`) sends `C'.interleavedWord k' m`
   for the state `m` and draws nothing. The prover of Construction 9.9 draws the pad, the new seeds
   and, on a masked level, the new `σ`.
3. **Positions and seed are one challenge.** `levelStep` draws the batching seed after the reads
   (`batchStage`). `pairedLevel` (`Instances/ACFY24Reschedule.lean`) records the joint draw for
   the ACFY24 instance. The script keeps the seed and applies it once, after the reads, as
   `deferredCombine` (`Protocol/Reschedule.lean`) does.

The lane map sends the entries of a folded row below the support bound of the old level to entries
of the new message. A claim moves with it (`LinearClaim.transport`). The transported claim has the
old value. Its weight holds the old weight on the image entries and zero on the others, with the
generic evaluator of `EvaluableWeight.dense`. If the folded row is zero from the support bound on,
the transported claim holds on the lane-mapped message exactly when the old claim holds on the row
(`holds_transport`, intended). The support condition is needed. The weight `(2, 3, 5, 7)` on the
message `(1, 2, 3, 4)` has inner product 51, and its transport along a map of the first three
entries has inner product 23. `EvaluableWeight.zeroExtend` does not give this weight, since it keeps
every entry in place. A lane map with a fast evaluator needs a construction of its own (3.4).

Two short scripts adapt `commit` and `deferredCombine`.

- `commitLane` draws the pad and the coins of the new level with a `prover runs` line
  (`Choreo/Notation.lean`), builds the new message from the folded message, the pad and the coins,
  sends its interleaved word under the new code, and makes it the prover's state. The line and the
  oracle message below it expand to one `Choreo.sendOracle`.
- `combineOnce` takes a seed drawn earlier. It checks that the claims fit the schedule, combines
  them at the seed, and keeps only the new word.

`zkSwitch` starts from the statement of the folding loop, with the old word as the oracle and the
folded message as the state. It runs these steps:

1. `commitLane` sends the word of the lane-mapped message.
2. `oodBlock P 1 idx` runs on the pending list that holds the transported running claim, and adds
   the claims of the private sample `P`.
3. The verifier draws the positions and the seed in one challenge of type `PosChal × BatchChal`.
4. `readColumns` reads and folds the columns of the old word at the positions.
5. `combineOnce` applies the seed once, to the pending claims followed by the transported read
   claims.

`readColumns` only appends the claims `readClaims C₀ st (readValues dom st col)` to `st.claims` and
returns all its input oracles (`oracles f`). Both words therefore reach `combineOnce`, which keeps
the new one. The seed applies to the pending claims in this order: the transported running claim,
the claims of the private sample, the transported read claims. `BatchSchedule.power` and
`BatchSchedule.independent` (`BatchSchedule.lean`) are two schedules that fit. Construction 9.9
allows any zero-evader, and Section 11 uses the powers of one challenge.

**The output map.** The output oracle of the code switch is an oracle that its prover sent. A
later reduction and a distinguisher query it, and section 6 puts the queries that they induce
into the view. This record requires a *direct output map* of every reduction of the composition:

- If the output oracle is an oracle message of the prover, a query at `x` makes exactly one
  query, to that oracle at `x`.
- If the output oracle is a virtual fold, a query at `x` makes exactly one query, to the old word
  at `x`.
- If the output oracle is an input oracle passed through, as in the masked Sum-check (4.1), a query
  at `x` makes exactly one query, to that oracle at `x`.
- If the output oracle combines two words, as in the final step (4.3), a query at `x` makes one
  query to each, at `x`.
- The reads of the decision stay in the decision.

The map that `Choreo.oracleVerifier` compiles is not direct for a level. `Choreo.Public.outputMap`
(`Interactive/Choreo/Public.lean`) runs the query program of every `verifierRun` step again before
it answers (`OracleMap.bind`). The notation guide (`Choreo/Notation.lean`, implementation notes)
states which lines become such a step: every `run` line that is not the last line of its block, and
every query or check before a later move. The table gives the queries of the test level of
`ArkLibTest/ProofSystem/Whir/Protocol.lean` on an honest run, by source. "old" is a query to the
input word and "message" a query to a word of the prover.

| Verifier | Decision | One output query |
|---|---|---|
| `levelStep` | old, old, old | old, old, old, message |
| `levelStepDeferredRead` | old, old, old | old, old, old, message |
| Reads and combination in one script on a `run` line that ends the block | old, old, old | message |
| Two such levels under `Choreo.bind` | old ×3, message ×3 | old, old, old, message |
| `levelStep` with the output map replaced | old, old, old | message |
| Two levels with replaced maps under `OracleVerifier.append` | old ×3, message ×3 | message |

With the compiled map, each later query to the new word costs `tᵢ` more reads of the old word, which
exceeds the `tᵢ` reads of Construction 9.9. A script that ends in a `run` line, with all reads in
the script of that line, has a direct map by itself. `Choreo.bind` with a next script turns its
decision into a `verifierRun` step, and the reads return (fourth row). The decision of this record
is therefore that the code switch carries its own output map.

```lean
-- intended, not existing
/-- An output map for `V`, with a proof that it returns the data of `V.outputMap` whenever the
decision of `V` accepts. The two maps may make different queries. -/
structure OutputReplacement (V : OracleVerifier p S T I O) where
  /-- The new output map. -/
  outputMap : S → (v : ViewTranscript p) → OracleMap (pathBundle I p v.path) O
  /-- On accepted data the new map returns the data of the old one. -/
  agrees : ∀ stmt v data out, V.verifyWith stmt v data = some out →
    (outputMap stmt v).f data = (V.outputMap stmt v).f data

/-- The verifier `V` with the output map of `R`. The decision is unchanged. -/
def replaceOutput (V : OracleVerifier p S T I O) (R : OutputReplacement V) :
    OracleVerifier p S T I O where
  verify := V.verify
  outputMap := R.outputMap
```

Z6 defines the verifier of the code switch as `replaceOutput` of the compiled verifier, with the
projection to the new word as the map. The decision does not change (`replaceOutput_verify`, by
`rfl`), so transcripts and checks stay those of `zkSwitch`. For the test level the projection is
`((OracleMap.fst _ _).comp (OracleMap.snd _ _)).comp (OracleVerifier.splitPathBundle v)`, and it
returns the data of the compiled map on every view (proved for that level, not in the library).
The map has four obligations. Z8 owns the third, and Z6 the others:

- the agreement proof for `zkSwitch`, on accepted data;
- a transfer lemma: completeness and round-by-round knowledge soundness of the compiled verifier
  carry over to the verifier with the replaced map. The two verifiers have the same decision
  and, on accepted data, the same output data;
- composition with `OracleVerifier.append` (`Interactive/Composition.lean`), which takes the output
  map of the composition as an argument, and not with `Choreo.bind`. This holds inside a level and
  between levels. For direct maps the argument is the direct map of the suffix after `suffixRoute`.
  It does not depend on the intermediate statement. For the test level `OutputCompatibility.agrees`
  then holds by `rfl`;
- a test in the style of `readCounts` (`ArkLibTest/ProofSystem/Fri/Protocol.lean`): the decision
  makes its `tᵢ` reads of the old word, one output query makes one query, to the new word, and
  two equal output queries make two.

### 4.3 The masked final step

Construction 7.2 proves the last claim `(W, μ)` on a word `u` whose message is `(f, ρ)`, with `ρ`
its randomness:

1. The prover sends a mask word `v`, the encoding of a uniform message `g` with a uniform seed `ρ'`
   (in lanes, a uniform row supported below `n_L`), and the value `μ̃ = ⟪W, g⟫`.
2. The verifier sends `γ`.
3. The prover sends `f* = g + γ · f` and `ρ* = ρ' + γ · ρ` in the clear.
4. The verifier draws positions, checks `⟪W, f*⟫ = μ̃ + γ · μ`, and checks that the encoding of
   `(f*, ρ*)` equals `v(x) + γ · u(x)` at each position `x`.

The construction takes a word without row bits. The final step therefore runs after a folding loop,
on the statement of the loop: the word `u` is the virtual fold of the last committed word. This is
the point where `closeStage` (`Protocol/Close.lean`) runs `closeMessage`.

Step 2 is not `batchSeed`. That stage combines claims about one word. Here `γ` combines two
words, as batched FRI does. The combination is an `OracleMap`, built from two maps.

- `combineWords γ` maps two words `v` and `u` of one shape to `v + γ • u`. A query at `x` reads `v`
  at `x`, then `u` at `x`.
- `virtualFold` maps a word to its fold by a list of challenges. A query at `x` reads the word at
  `x` and folds the column.

`maskedWord` is `combineWords` on the mask word and the virtual fold of the old word, so it is the
word `v + γ · u` of Construction 7.2, with `u` the folded last word.

One query to `maskedWord` at `x` makes two queries: the mask word at `x`, then the old word at `x`.
A second query at `x` makes the same two queries again. So the `t_L` spot checks of step 4 make
`t_L` queries to each word, as Construction 7.2 states. Section 5.3 states the lemma of this
combination.

`commit` cannot send the mask word, since it keeps the committed message as the prover's state.
After step 1 the prover still needs `f`. The commit of the mask word, `commitMask`, therefore
changes the state to the pair of the folded message `f` and the mask message `g`. `sendScalar` then
sends `μ̃ = ⟪W, g⟫`, the verifier draws `γ`, and the script hands the combined message `g + γ • f`
to the final message. The output claim is `(W, μ̃ + γ · μ)`, and the output oracle is `maskedWord`.
These steps form the script `maskAndCombine`.

Steps 3 and 4 need a final message of exactly `n_L` entries, where `n_L` is the support bound of the
last level. `closeMessage` sends a power of two of entries and at most `k * R.growth` more
(`CloseSpec.excess`), and the scalar fold has `growth = 0`. So with the scalar fold the close on
`main` sends a power of two of entries. The final step has its own message stage,
`finalMessageBelow`. The prover sends the first `n_L` entries, and the verifier restores the others
as zeros (`extendZero`), so no message with a nonzero unused lane can be sent. The verifier then
draws the positions, reads `maskedWord` there with `readColumnsWord`, and runs `finalCheck` on the
combined claim and the read claims. The whole script is `zkClose`.

The bound matters for soundness. Let the prover send all `2 ^ c` entries, and let the word encode
a message that satisfies the claim and has a nonzero entry at or above `n_L`. Every check passes.
For `monomial` this word is a polynomial of degree at least `n_L` and below `2 ^ c`. It agrees
with each codeword of the support-bounded code on fewer than `2 ^ c` positions. So it is far from
that code whenever `2 ^ c` is below the agreement that the relation of 5.1 asks for.

The folded message of the old word is never sent. Only the message of the virtual word is. `zkClose`
is the last reduction. The composed protocol of section 7 has no output oracle and drops the virtual
word.

### 4.4 Levels

```text
ZOOK level  = maskedFold ; zkSwitch
maskedFold  = sendScalar ; batchSeed ; foldLoop
zkSwitch    = commitLane ; oodBlock 1 ; positions and seed ; readColumns ; combineOnce
ZOOK close  = commitMask ; sendScalar ; γ ; finalMessageBelow ; positions ; readColumnsWord ;
              finalCheck
ZOOK        = (L - 1) levels ; close
```

A level is `OracleReduction.append` of the reductions of `maskedFold` and `zkSwitch`, with the
direct output map of `zkSwitch` after `suffixRoute` as its output map. Levels, and the last level
and the close, compose in the same way. The types fit: `maskedFold` ends in `FoldStmt R c` with the
old word and the folded message, which is the input of `zkSwitch`, and `zkSwitch` ends in a claim on
the new message with the new word, which is the input of the next `maskedFold`. The last word has no
row bits, so the close starts from its claim `cl` with an empty history, `⟨cl, []⟩`, after a cast of
the claim and the message along `0 + c = c`.

The script that runs `maskedFold` and `zkSwitch` under `Choreo.bind` is `zkLevel` (intended). It has
the same moves, and its compiled output map is not direct (4.2). An instance that is given as a
script needs a proof that its decision is that of the appended reductions. That proof belongs to Z8.

Hiding levels commit interleaved words. A level that enters through the fiber chart of D22, section
3, is out of scope, because one query to its folded word reads `2 ^ k` points of the committed word.
Theorem 10.2 ends with an uninterleaved last word. The implementation of Section 11 folds the last
word once more before the close (Theorem 8.1). That form is `maskedFold ; zkClose`, a level without
a code switch.

### 4.5 What the stage library must expose

Issue #1843 tracks three interfaces. This record states what it needs from each.

1. **The virtual fold as an `OracleMap`, with a law on ordered logs.** The map is `virtualFold`
   of 4.3. A query at `x` makes one query, to the old word at `x`, and returns
   `R.foldList (dom x) hist col`, the value that `readValues` computes for the same column. For a
   list of queries, the log is the list of the same positions on the old word, in the same order,
   with repetitions and with the columns as answers. This is the second case of the direct
   output map of 4.2. This record uses the map in the final step. Between `maskedFold` and
   `zkSwitch` no folded word is formed (4.1).
2. **The code switch as a reduction.** Its boundary is that of `zkSwitch`: the statement of the
   folding loop, the old word and the folded message on input, and the claim on the new message,
   the new word and the new message on output. The commitment is part of the reduction. The
   reduction has a direct output map and a test of its read counts (4.2). Section 5.1 gives the
   relations, and section 6 the fresh-output property on this boundary.
3. **A close that can be replaced before `closeMessage`.** `closeStage` runs `closePad`,
   `foldLoop` and then `closeMessage`. The replacement point is after `foldLoop`, with the
   statement `FoldStmt S.R S.p`, the old word and the folded message. `zkClose` has this input,
   and its first prover message is an oracle. Nothing is sent in the clear before the mask word.

## 5. Soundness: what changes in D22, section 5

Zero knowledge changes the honest prover. It adds one challenge per level, the mask batch `ε`, and
one challenge `γ` in the final step. The candidate-list invariant stays, with four changes.
Section 7 lists the resulting errors, which are those of Theorem 10.2.

### 5.1 Boundary relations

Write `C_n` for the code of the rows supported below `n` (Reed–Solomon of degree below `n` for
`monomial`). A boundary of the protocol has a committed word, a running claim and a level message
as witness. Three relations on this data are in use, and each theorem of section 7 uses one of
them.

| Relation | Condition on the level message `m` | Used by |
|---|---|---|
| relaxed | `RowsSupportLT k n m`, `m` satisfies the running claim, and the word is `δ`-close to the interleaved word of `m` | round-by-round knowledge soundness |
| exact support | `RowsSupportLT k n m`, `m` satisfies the running claim, and the word is the interleaved word of `m` | completeness |
| fresh inputs | `m = lanes.message k body coins` for some coins (3.3), with the claim and word conditions of the exact support relation, and a running claim that is blind to the coins (below) | zero knowledge and freshness (section 6) |

**Blind claims.** A running claim is blind to the coins of a boundary when its weight is zero on the
lanes that hold them. The fresh inputs ask for this. In [CFW26] the linear form acts on the message
only, so the condition is built into the types. Here one weight covers the whole row, and the
condition must be stated. Without it the claim value can publish a coin: a weight that is one at one
seed entry gives that entry away. Most coins then violate the claim, and the `r - 1` free seed
entries that are left do not hide `t = r` queries. The condition holds at the two boundaries that
enter a masked fold. The caller's weight is a zero extension (3.1). The claim after a code switch is
zero on the new mask and seed lanes, since the lane map sends old entries to payload and auxiliary
entries only (3.4) and the private sample is zero on those lanes (3.5). After a fold the mask lane
is message, and the claim is zero on the seed lane.

Each relation contains the next. The relaxed relation asks nothing of the mask lane beyond the
support bound, since a candidate of the list is any nearby message of `C_n`. The exact support
relation is the relaxed relation at distance 0. Completeness holds on all of it: the honest prover
computes `μ̃` and its round messages from the level message, whatever the mask lane holds. The fresh
inputs are the image of the coins under blind claims. For each statement and body that satisfy the
claim, every coin is valid, and the fresh law draws the coins uniformly.

The exact support relation is strictly larger than the fresh inputs when `k ≥ 2` and the level has a
mask lane (3.3; `exists_support_not_message`, intended). So the uniform law on `R[x, m]` (Definition
4.2) means the uniform law on the coins. It is not the uniform law on the mask and seed lanes of the
support-bounded messages, which would give another law of the mask column.

The boundaries are caller to fold, fold to code switch, code switch to fold, code switch to close,
and fold to close, each with the `n`, `δ` and claim of its level. The coins differ by boundary. At
the input of a masked fold they are `σ` and the row seeds. At the output of the fold no new word is
committed and the folded mask is part of the message. At the output of the code switch they are the
new seeds, with the new `σ` at a masked level, and the pad is auxiliary message (3.4).

This record takes `C_n` at every boundary. For knowledge soundness, two reductions compose when the
input relation of the second is contained in the output relation of the first. For completeness the
inclusion is the other way. If the fold rounds were proved for the code of all `2 ^ c` coefficients,
the code switch would have to deliver that larger relation. Its candidates could then differ on the
new unused lane, which no out-of-domain weight sees, and every error would be that of a code of rate
up to `2n / |ι|`. With `C_n` throughout, the fold rounds use D22's properties at `d = n - 1` (3.1),
and the close needs the support check of 4.3. Stages proved apart from each other also need two
monotonicity lemmas: a reduction stays sound when its input relation grows or its output relation
shrinks.

### 5.2 Changes to the invariant

1. **The list holds messages of the support-bounded code.** Candidates are messages with
   `RowsSupportLT k n`. They need an encoder that is injective on that support, which holds for
   `monomial` when `n ≤ |ι|`. `ProductEncoding.enc_injective` assumes `2 ^ c ≤ |ι|`, which can fail
   when the container `2 ^ c` is larger than the domain. The list bounds of
   `Security/Candidates.lean` take an encoder that is injective on all messages. Their forms for the
   support-bounded list, at the degree `n - 1`, are lemmas to add, with the injectivity on the
   support (`monomial_enc_injOn_support`, intended).
2. **The mask batch is one more challenge.** If a candidate violates the running claim, at most one
   `ε` makes it satisfy the combined claim. This is `BatchSchedule.power F 2` on the claims mask,
   running, with evasion bound 1, and its lemma has error `Λ · 1 / |F|`, where `Λ` is the list size
   of the interleaved code. This is the first error term of Theorem 6.3.
3. **Out-of-domain samples separate projections, and the position bound uses one old row.** After
   the sample, and outside its collision event, the surviving candidates agree on the payload and
   auxiliary lanes, the pad included. They may differ on the new mask and seed lanes (Lemma 9.1 and
   Lemma 2.13). So the invariant after the sample is "one projection", not "one candidate". Four
   statements carry it.

   - The collision bound is relative to a projection `π`. With `π = id` it is D22's
     `CollisionBound`. The relative form is `CollisionBoundOn` (intended). Its list form keeps the
     factor `choose Λ 2`, which is at most the factor `Λ² / 2` of the term `Λ² / 2 · ε_ood` of
     Theorem 10.2.
   - If two candidates that satisfy the pending claims have different bodies after the sample,
     the challenge is a collision relative to the body. Outside this event all surviving
     candidates have one body, and hence one projection to the old row.
   - The bad event of the positions names that one old row. It has one agreement set, however
     many candidates share the row. So its bound is the single miss term `(1 - δ) ^ t` of
     `prob_positionsBad_le`, with the same hypothesis and no list factor.
   - Ambiguity is allowed only before the collision event is excluded: the input relation of the
     position stage holds for every witness when two candidates have different projections, and
     the out-of-domain node pays for that case. D22 does the same with `MultiCandidate`.

   The list factor stays on the batching term: a candidate whose claims fail survives the seed
   with the error of the schedule, and the union is over the list of the new word. The verifier
   draws the positions and the seed as one challenge (Construction 9.9). That node is charged the
   sum of the two bounds.

   `UniqueCandidateRel` (`Security/Candidates.lean`), and `positionsChalBad` and
   `prob_positionsBad_le` of `Security/Positions.lean`, are the case `π = id`. On `main` the
   position proof uses the uniqueness of the whole candidate. The forms above are an obligation of
   Z4, and Z6 uses them.
4. **The code switch keeps the support bound.** A candidate of the new word determines an old row
   with zeros on the unused lane (3.4), so a codeword of the old `C_n`. Suppose the old word is
   far from every codeword of `C_n` whose message satisfies the old claim. Then this codeword is
   far from the old word or its message violates the claim. The reads catch the first case with
   probability at least `1 - (1 - δ) ^ t`, and the batching step catches the second (Lemma 9.11).
   The input relation of the code switch is thus the relaxed relation over `C_n` of 5.1, the
   output relation of the fold rounds.

The fold rounds themselves are D22's, with round polynomials of degree at most 2. On `main` their
knowledge theorems (`Security/Fold.lean`) assume `d + 1 = 2 ^ c` and `2 ^ c ≤ |ι|`, so they cover
the code of all `2 ^ c` coefficients. `supportedLoop_word` (`Protocol/SupportedFold.lean`) adds a
row bound to that route. It does not yet give the relation over `C_n`, for three reasons.

- Its premise `SupportedLift` is proved for these folds at full width only (`SupportedLift.full`).
  `withSupport_lift` gives it at any width, but for a round whose exceptional set is the failure of
  the lift. The mutual-correlated-agreement hypothesis of that round is not the one of `C_n`.
- It assumes `2 ^ c + R.loss ≤ thr j`, because `decodeAt` interpolates a row from `2 ^ c` agreeing
  positions. The agreement of a hiding level can be below `2 ^ c`. For `n = 9`, `c = 4`, `|ι| = 16`
  and `δ = 0.2` it is 13.
- Its bad event `foldChalBad` ranges over all candidates of the `2 ^ c`-coefficient code, so its
  claim term has the list size of that code.

Z5 therefore owns three lemmas for the scalar fold on `monomial`: `SupportedLift` at `d = n - 1` and
width `n`, a round extractor that decodes a row supported below `n` from `n` agreeing positions, and
the bad event over support-bounded candidates with its bound.

### 5.3 The final step

`combineWords` forms `v + γ · u` before the close (4.3). Its lemma needs the
mutual-correlated-agreement bound for this line, with the threshold as a hypothesis as in D22. That
bound is the `McaBound` of the scalar fold for one round, with the same error, and the rewriting
excludes no `γ`. The identity `v + γ · u = (1 - γ) · v + γ · (v + u)` holds at every `γ`, the value
`-1` included. So the line is the scalar fold of the pair `(v, v + u)`, and the exceptional
challenges of that fold are those of the line (`line_mcaBound`, intended; [CFW26], after Definition
3.19).

`McaBound` at `j = 0`, one pair of rows, is the case of two words. The lemma of `combineWords` uses
`line_witness` (intended): outside the exceptional challenges, a candidate close to the virtual word
splits into candidates of `v` and `u` that agree with them on the same positions. The pair then lies
in a list fixed before `γ`, and a false claim survives `γ` with probability at most `Λ / |F|`, where
`Λ` is the list size of `C_n` interleaved twice. The node of `γ` is charged the sum of the two
terms, and the close adds the spot-check term `(1 - δ) ^ t`. These are the two errors of Theorem
7.1, with no further term.

## 6. Honest-verifier zero knowledge for oracle reductions

### 6.1 Why the plain notion does not apply

`Interactive.Reduction.hvzk` (`ArkLib/Interactive/Security/ZeroKnowledge.lean`) is stated for
plain reductions, and its simulator receives the whole input statement. `OracleVerifier.toPlain`
(`ArkLib/Interactive/Oracle/ToPlain.lean`) gives the plain verifier of an oracle verifier. Its
statement is the input statement paired with the input oracle data, and its transcript carries
every oracle message in full.

The plain notion through `toPlain` therefore gives the input word to the simulator. It says nothing
about hiding that word. The exact support relation of a hiding level (5.1) shows this. For
`monomial` with `n ≤ |ι|`, its encoder is injective on the support (5.2), so the statement and the
word determine the witness. `Reduction.hvzk_of_uniqueWitness` then gives error 0, whatever the
protocol sends. The same bound holds for a prover that sends its witness in the clear, so it carries
no information about the protocol.

A second gap is specific to reductions. [CFW26], Section 2.3, gives two reductions that are each
zero knowledge for the view of their own verifier, while their composition reveals the witness.
The first sends the witness as an oracle and reads nothing. The second reads its input oracle in
full. A notion that composes must account for later queries to the output oracle.

### 6.2 The view

The view has two layers. The *prefix view* is what exists before any distinguisher runs: the view
transcript, the log of the verifier's decision and the output statement. The *extended view* adds
the log that the queries of a distinguisher induce, and its result (Definition 4.1).

```lean
-- intended, not existing
/-- What exists before any distinguisher runs. -/
structure PrefixView (protocol : OracleProtocolSpec) (inputOracles : OracleBundle)
    (StmtOut : Type) where
  /-- Challenges and plain messages. Oracle messages are markers. -/
  transcript : ViewTranscript protocol
  /-- The queries of the verifier's decision, in order, with repetitions and answers. -/
  decisionLog : QueryLog (pathBundle inputOracles protocol transcript.path).spec
  /-- The output statement, or `none` when the verifier rejects. -/
  stmtOut : Option StmtOut

/-- A distinguisher stands for the rest of a protocol. It reads the path and the output statement
and queries the output oracles. Its result type may depend on the path, because the protocol that
follows may. -/
structure OutputDistinguisher (protocol : OracleProtocolSpec) (StmtOut : Type)
    (outputOracles : OracleBundle) where
  /-- The result type at each path. -/
  Out : Path protocol → Type
  /-- The program, over its own randomness and the output oracles. -/
  run : (path : Path protocol) → StmtOut → OracleComp (unifSpec + outputOracles.spec) (Out path)

/-- The prefix view, the log that the distinguisher's queries induce, and its result. -/
structure OracleView (protocol : OracleProtocolSpec) (inputOracles : OracleBundle)
    (StmtOut : Type) (Out : Path protocol → Type)
    extends PrefixView protocol inputOracles StmtOut where
  /-- The queries that the distinguisher's queries induce, in order, with repetitions and
  answers. Empty when the verifier rejects. -/
  outputLog : QueryLog (pathBundle inputOracles protocol transcript.path).spec
  /-- The distinguisher's result, or `none` when the verifier rejects. -/
  out : Option (Out transcript.path)
```

Both logs are lists over the sum of the input oracles and the oracle messages on the path. They
keep the order of the queries, their repetitions and their answers. `ViewTranscript` exists
(`ArkLib/Interactive/Oracle/ProtocolSpec.lean`): it keeps challenges and plain messages and has a
marker for each oracle message. `OracleVerifier.runWithLog`
(`ArkLib/Interactive/Security/Extractor.lean`) returns the decision log on the path bundle. The
honest experiment runs it with fresh uniform challenges, as `Reduction.honestVerifierView` does.
On acceptance it then runs the distinguisher on the path and the output statement, and answers
each of its queries through `outputMap.impl` under a logging handler. A query to an output oracle
is thus recorded as the queries that it induces on the input oracles and the oracle messages.

On a rejection `stmtOut` is `none`, the distinguisher does not run, `outputLog` is empty and `out`
is `none`. The transcript is still complete, and `decisionLog` holds the queries that the decision
made before it rejected.

The distinguisher receives the path, and its result type depends on the path. `append` selects
the suffix protocol by the prefix path, so the rest of a protocol can differ from path to path
(6.6).

This view is at least as fine as the view of Definition 4.1, so a simulator for it is a simulator
for the view of [CFW26]. That definition keeps one list per oracle: the verifier's queries, then
the induced ones. Here the list of an oracle is the part of `decisionLog ++ outputLog` that
addresses it. For the input oracles this is `view.inputLog`, defined as
`(view.decisionLog ++ view.outputLog).fst`. The two logs record in addition the order across
oracles and the point where the decision ends, and the view names the output statement. Plain
messages stand in the transcript in full, where Definition 4.1 treats them as oracles that the
verifier reads entirely.

### 6.3 The simulator

```lean
-- intended, not existing
/-- A simulator reads the input statement, queries the input oracles and runs the distinguisher. It
does not receive the witness. Outer `none` is failure of the simulator. A view whose `stmtOut` is
`none` is a simulated rejection. -/
abbrev OracleSimulator (protocol : OracleProtocolSpec) (StmtIn : Type)
    (inputOracles : OracleBundle) (StmtOut : Type) (outputOracles : OracleBundle) :=
  (D : OutputDistinguisher protocol StmtOut outputOracles) → StmtIn →
    OracleComp (unifSpec + inputOracles.spec)
      (Option (OracleView protocol inputOracles StmtOut D.Out))
```

Three conditions make a simulator valid for a reduction `R`, a distinguisher, a statement and an
input law (Definition 4.3). Section 6.4 defines input laws.

```lean
-- intended, not existing
/-- The three conditions of [CFW26], Definition 4.3, for one distinguisher, statement and input
law. -/
structure ValidFor (S : OracleSimulator protocol StmtIn inputOracles StmtOut outputOracles)
    (D : OutputDistinguisher protocol StmtOut outputOracles) (stmt : StmtIn)
    (law : InputLaw inputOracles WitIn) (ζ : ℝ≥0∞) (b : ℕ) : Prop where
  /-- Distance. The honest view is tagged `some`, so a failing simulator is charged. -/
  distance : ENNReal.ofReal
    (discreteTVDist (some <$> honestViewOn R D stmt law) (simulatedOn S D stmt law)) ≤ ζ
  /-- Budget. At most `b` queries to the input oracles on every run, the failing ones included. -/
  budget : (S D stmt).IsQueryBoundP (fun q => q.isRight = true) b
  /-- Log check. In every `some` outcome, on every oracle data, the input-oracle part of the
  reported logs is the log of the simulator's own queries. -/
  reports : ∀ data, ∀ z ∈ support (runLogged inputOracles data (S D stmt)),
    ∀ view, z.1 = some view → view.inputLog = z.2
```

- **Distance.** `honestViewOn` draws the oracle data and the witness from the law and runs the
  honest experiment of 6.2. `simulatedOn` draws from the same law and answers the simulator's
  queries from the data. For a law that is not a point law the two sides draw the data
  independently. The condition compares the laws of the views, not the views together with the data.
  The honest view is tagged `some`, so a failing simulator is charged for the failure, as for
  `hvzk`.
- **Budget.** `IsQueryBoundP` bounds the queries to the input oracles on every path of the
  program, and so on every run, the failing ones included. The bound cannot be limited to the
  successful runs. The composition runs a simulator as a distinguisher of the prefix (6.6). The
  view of the prefix records the answers to every query of that distinguisher, also on a run in
  which its result is `none`, and the class `D≤t` of 6.5 bounds the queries of every run.
- **Log check.** `runLogged` runs the simulator on the data under a logging handler. In every
  outcome `some view`, on every oracle data, `view.inputLog` is the log of the simulator's own
  queries, in order and with answers. Without this condition a simulator could report answers
  that it did not read. An outer `none` reports no log. The budget still applies to that run.

The simulator takes `D` as an argument, so it may depend on `D` in any way. The simulators of
[CFW26] run `D` on a simulated output statement and answer its queries themselves. As for `hvzk`,
the type bounds no running time ([D23](D23-resource-indexed-security.md) owns cost classes).

### 6.4 Inputs and outputs: freshness

Lemma 6.5 proves the masked Sum-check zero knowledge for input words whose coins, `σ` and the row
seeds, are uniform. [CFW26] calls such an input fresh (Definition 4.2). The notion here takes a set
of input laws as a parameter. An input law is a distribution of oracle data and witness for one
statement: `InputLaw inputOracles WitIn` is `ProbComp (inputOracles.Data × WitIn)`.

```lean
-- intended, not existing
/-- `S` is a valid simulator for `R` on the input laws `inputs` and the distinguishers `𝒟`. -/
def hvzkOnWith (S : OracleSimulator protocol StmtIn inputOracles StmtOut outputOracles)
    (inputs : Set (StmtIn × InputLaw inputOracles WitIn))
    (𝒟 : Set (OutputDistinguisher protocol StmtOut outputOracles))
    (error : StmtIn → OutputDistinguisher protocol StmtOut outputOracles → ℝ≥0∞)
    (budget : OutputDistinguisher protocol StmtOut outputOracles → ℕ) : Prop :=
  ∀ D ∈ 𝒟, ∀ stmt law, (stmt, law) ∈ inputs →
    ValidFor R S D stmt law (error stmt D) (budget D)

/-- `R` is honest-verifier zero knowledge on the input laws `inputs` for the distinguishers `𝒟`:
one simulator is valid for all of them. -/
def hvzkOn (inputs : Set (StmtIn × InputLaw inputOracles WitIn))
    (𝒟 : Set (OutputDistinguisher protocol StmtOut outputOracles))
    (error : StmtIn → OutputDistinguisher protocol StmtOut outputOracles → ℝ≥0∞)
    (budget : OutputDistinguisher protocol StmtOut outputOracles → ℕ) : Prop :=
  ∃ S, hvzkOnWith R S inputs 𝒟 error budget
```

One simulator serves every input law and every distinguisher of the class. The error depends on
the statement and the distinguisher. The point laws of a relation, `pointInputs rel`, give zero
knowledge for every input of the relation.

Fresh inputs are given by coins:

```lean
-- intended, not existing
/-- A class of fresh inputs: a type of coins for each statement and message, and the map that
builds the oracle data and the witness from them. -/
structure FreshInputs (Stmt : Type) (oracles : OracleBundle) (Wit : Type) where
  /-- The message part of a witness. -/
  Msg : Type
  /-- The valid coins for a statement and a message. -/
  Coins : Stmt → Msg → Type
  /-- An inhabited type of coins has a uniform sampler. It is then finite. -/
  sample : ∀ stmt msg, Nonempty (Coins stmt msg) → SampleableType (Coins stmt msg)
  /-- Build the oracle data and the witness. -/
  build : (stmt : Stmt) → (msg : Msg) → Coins stmt msg → oracles.Data × Wit
  /-- Read the message and the coins back. -/
  split : (stmt : Stmt) → oracles.Data × Wit → Option ((msg : Msg) × Coins stmt msg)
  /-- `split` inverts `build`. -/
  split_build : ∀ stmt msg coins, split stmt (build stmt msg coins) = some ⟨msg, coins⟩
```

Let `Φ` be such a class. `Φ.law stmt msg` draws the coins uniformly and applies `build`. It
exists when the coins are inhabited, since `sample` then gives the uniform sampler. By
`split_build` the map `build` is injective in the coins, so this is the uniform law on `R[x, m]`
of Definition 4.2. `Φ.laws` is the set of these laws, and `Φ.relation` is the image of `build`.

Section 5.1 keeps this class apart from the relaxed relation of knowledge soundness and from the
exact support relation of completeness.

Sections 3.3 and 5.1 give the message and the coins of a hiding level at the input of a masked fold
and at the output of a code switch.

A reduction has *fresh output* for `Φ` when two conditions hold (Definition 4.5). First, its output
oracles are oracle messages of its prover. The predicate `SentOutput` states this through queries,
so it says nothing about output data that no query reveals: on accepted data, a query to an output
oracle makes exactly one query, to an oracle message, and the logged entry is determined by the
prefix view, the query and its answer. The prefix view is needed. The entry of a suffix can depend
on its input statement, which the prefix decision computes from the data. Second, a fresh draw of
the output coins leaves the joint law of five components of the accepted prefix unchanged:
transcript, decision log, output statement, output message and output coins.

```lean
-- intended, not existing
/-- Fresh output as an equality of joint laws: redrawing the output coins leaves the joint law of
transcript, decision log, output statement, output message and output coins unchanged. -/
def FreshOutputLaw (inputs : Set (StmtIn × InputLaw inputOracles WitIn))
    (Φ : FreshInputs StmtOut outputOracles WitOut) : Prop :=
  ∀ stmt law, (stmt, law) ∈ inputs →
    (do
      let r ← freshRecord R Φ stmt law
      match r with
      | none => pure none
      | some r => some <$> r.redraw) =ᵈ freshRecord R Φ stmt law
```

`freshRecord` runs the honest prefix on the input law and reads the message and the coins of the
prover's output with `Φ.split`. It is `none` on a rejection, and when `split` finds no coins. The
law says nothing about such runs, and `hcomplete` (6.6) excludes them in the composition theorem.
Definition 4.5 ranges over every input of the relation. The law here ranges over the input laws
`inputs`, which is what the composition theorem uses. `redraw` replaces the coins by a uniform draw
from `Φ.Coins r.stmtOut r.msg`. Freshness is stated on the prefix view, before any distinguisher
runs. An extended log can already hold answers from the new word, so it serves simulation only. The
code switch has fresh output because the prover uses the new seeds and the new `σ` only to form the
new oracle, and the verifier does not query that oracle (Lemma 9.10). Its output map must be direct
(4.2), which gives `SentOutput`.

### 6.5 Uniform queries and the routing law

The encodings of 3.2 hide a bounded number of positions. So the distinguisher class is the
uniform-query class `D≤t` (Definition 4.9): a distinguisher fixes a number `t' ≤ t` of queries from
its own randomness, receives the answers at `t'` uniform positions, and computes its output. A
uniform-query simulator makes its input queries in the same way (Definition 4.10). The uniform-query
predicate, described below, bounds the count of a simulator by `b` at every statement and on every
run, while the budget of 6.3 covers only the statements of `inputs`. So a uniform-query simulator
with bound `b`, run on a distinguisher, is again a distinguisher in `D≤b` (Claim 4.11).

Definition 4.9 is stated for one oracle with a finite set of positions. An `OracleBundle` may be a
sum of oracles with arbitrary query types. The class is therefore a predicate on distinguishers over
a bundle whose oracles each have a finite, sampleable position type. The predicate says that the
distinguisher has this form: choose the counts from its own randomness alone, the same at every
path, draw that many uniform positions per oracle, query them, and compute the output from the path,
the statement, its randomness, the positions and the answers. The same predicate on simulators gives
Definition 4.10. For the family `S₂ path` of suffix simulators (6.6), the counts are also the same
at every prefix path. The counts depend neither on the path, which holds the plain messages of the
prover, nor on the statement. The proof of Lemma 6.5 fixes them with the randomness of the
distinguisher, and the simulator of Lemma 9.10 draws the positions before the path and the output
statement exist.

This class needs the direct output map of 4.2. A query to the output oracle of a reduction makes one
query at the same position, to the word that the output stands for, and the reads that a decision
needs stay in the decision. The masked final step reads two words at that position. A uniform
position of the output word is then a uniform position of each word that is read, and `t'` output
queries cost `t'` reads of each such word. `OracleMap.worstCaseCost_simulateQ` bounds the number of
routed queries and does not state where they go.

`QueryHiding` gives the strong form of hiding, for every fixed query list. Lemma 3.29 gives the same
form for Reed–Solomon codes. So zero knowledge for arbitrary bounded-query distinguishers is
plausible for the Reed–Solomon instance, but [CFW26] does not prove it: Lemma 6.5 and Theorem 9.12
are stated for the uniform-query class. Theorem 4.7 holds for any class. This record keeps the
uniform-query class because the stage lemmas of [CFW26] use it and because Definition 3.21 asks for
the hiding of uniform queries only.

### 6.6 Composition

The composition theorem (Theorem 4.7) is stated on `OracleReduction.append`
(`ArkLib/Interactive/Composition/Reduction.lean`). The suffix `R₂ path` depends on the prefix
path, and so do its simulator `S₂ path` and its error.

The theorem needs one law that `OutputCompatibility` does not give. `OutputCompatibility.agrees`
equates the data of the composed output map with the data of the routed suffix map. A composed
map that makes one more read and discards the answer satisfies it, and the extended view records
that read. The log law asks for the same queries:

```lean
-- intended, not existing
/-- The log law. On accepted data, a query to the composed output map and the same query to the
suffix output map, routed through `suffixRoute`, make the same queries in the same order with
the same answers. The suffix's own oracle messages are part of that log. -/
def LogAgrees {V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle}
    {V₂ : (path : Path protocol₁) →
      OracleVerifier (protocol₂ path) StmtMid StmtOut middle outputOracles}
    (compat : OracleVerifier.OutputCompatibility V₁ V₂) : Prop :=
  ∀ stmt (v : ViewTranscript (protocol₁.append protocol₂)) data mid,
    V₁.verifyWith stmt (Generic.Transcript.split protocol₁ protocol₂ v).1
      ((OracleVerifier.prefixRoute (inputOracles := inputOracles) v).f data) = some mid →
    ∀ q : outputOracles.Query,
      runLog ((pathBundle inputOracles (protocol₁.append protocol₂) v.path).answer data)
          ((compat.outputMap stmt v).impl q) =
        runLog ((pathBundle inputOracles (protocol₁.append protocol₂) v.path).answer data)
          (simulateQ (OracleVerifier.suffixRoute V₁ stmt v).impl
            (((V₂ (Generic.Transcript.split protocol₁ protocol₂ v).1.path).outputMap mid
              (Generic.Transcript.split protocol₁ protocol₂ v).2).impl q))
```

The log on the right holds the queries to the suffix's own oracle messages and, through
`suffixRoute`, the queries that the prefix output map makes. The answers agree already, by
`agrees`.

The suffix simulators, run on a distinguisher `D` of the composition, form a distinguisher of the
prefix (Definition 4.6). Its result at a prefix path is an optional view of the suffix at that
path. This is why a distinguisher carries its result type. `D.suffix path` is `D` after the
prefix path.

```lean
-- intended, not existing
/-- [CFW26], Definition 4.6: the suffix simulators, run on a distinguisher of the composition,
form a distinguisher of the prefix. Its result at a prefix path is an optional view of the suffix
at that path. -/
def sWise
    (S₂ : (path : Path protocol₁) →
      OracleSimulator (protocol₂ path) StmtMid middle StmtOut outputOracles)
    (D : OutputDistinguisher (protocol₁.append protocol₂) StmtOut outputOracles) :
    OutputDistinguisher protocol₁ StmtMid middle where
  Out path := Option (OracleView (protocol₂ path) middle StmtOut (D.suffix path).Out)
  run path mid := S₂ path (D.suffix path) mid
```

```lean
-- intended, not existing
variable
  (R₁ : OracleReduction protocol₁ StmtIn inputOracles WitIn StmtMid middle WitMid)
  (R₂ : (path : Path protocol₁) →
    OracleReduction (protocol₂ path) StmtMid middle WitMid StmtOut outputOracles WitOut)
  (compat : OracleVerifier.OutputCompatibility R₁.verifier fun path => (R₂ path).verifier)
  (inputs : Set (StmtIn × InputLaw inputOracles WitIn))
  (𝒟 : Set (OutputDistinguisher (protocol₁.append protocol₂) StmtOut outputOracles))
  (S₂ : (path : Path protocol₁) →
    OracleSimulator (protocol₂ path) StmtMid middle StmtOut outputOracles)
  (ζ₁ : StmtIn → OutputDistinguisher protocol₁ StmtMid middle → ℝ≥0∞)
  (b₁ : OutputDistinguisher protocol₁ StmtMid middle → ℕ)
  (ζ₂ : (path : Path protocol₁) → StmtMid →
    OutputDistinguisher (protocol₂ path) StmtOut outputOracles → ℝ≥0∞)
  (b₂ : (path : Path protocol₁) → OutputDistinguisher (protocol₂ path) StmtOut outputOracles → ℕ)
  (η₂ : OutputDistinguisher (protocol₁.append protocol₂) StmtOut outputOracles → ℝ≥0∞)

/-- Composition when the prefix has fresh output ([CFW26], Theorem 4.7). -/
theorem hvzkOn_append_of_freshOutput (Φ : FreshInputs StmtMid middle WitMid)
    -- The composed output map makes the queries of the routed suffix map.
    (hlog : LogAgrees compat)
    -- The prefix is perfectly complete on the input laws, into the fresh inputs of the suffix.
    (hcomplete : R₁.completeness (StatefulOracle.fresh _) (supportRelation inputs) Φ.relation 0)
    -- The prefix has fresh output, and its output oracles are oracle messages.
    (hfresh : FreshOutputLaw R₁ inputs Φ) (hsent : SentOutput R₁.verifier)
    -- Each suffix is zero knowledge on fresh inputs, with the simulator `S₂ path`.
    (h₂ : ∀ path, hvzkOnWith (R₂ path) (S₂ path) Φ.laws ((fun D => D.suffix path) '' 𝒟)
      (ζ₂ path) (b₂ path))
    -- `η₂ D` bounds the suffix error at every intermediate statement that is reached and accepted.
    (hη : ∀ D ∈ 𝒟, ∀ stmt law, (stmt, law) ∈ inputs → ∀ pm ∈ reached R₁ stmt law,
      ζ₂ pm.1 pm.2 (D.suffix pm.1) ≤ η₂ D)
    -- The prefix is zero knowledge for the distinguishers `S₂ D`.
    (h₁ : hvzkOn R₁ inputs (sWise S₂ '' 𝒟) ζ₁ b₁) :
    hvzkOn (R₁.append R₂ compat) inputs 𝒟
      (fun stmt D => ζ₁ stmt (sWise S₂ D) + η₂ D) (fun D => b₁ (sWise S₂ D))
```

`supportRelation inputs` holds the inputs in the supports of the laws. `reached R₁ stmt law`
holds the pairs of a prefix path and an intermediate statement that the honest prefix reaches
with acceptance on the law.

- **Error.** The first term is the error of the prefix at the input statement, for the
  distinguisher `sWise S₂ D`. The second term `η₂ D` bounds the error of the suffix for `D` at
  every reached intermediate statement. With constant errors this is `ζ₁ + ζ₂`.
- **Budget.** The composed simulator queries the input oracles exactly as the prefix simulator
  does on `sWise S₂ D`. Its budget is `b₁ (sWise S₂ D)`, on every run.
- **Uniform queries.** The composed simulator queries the input oracles only through the prefix
  simulator. So it satisfies the uniform-query predicate of 6.5 when the prefix simulator does. Z3
  states the two zero-knowledge theorems for a named composed simulator (`hvzkOnWith`), proves that
  this simulator is uniform-query, and proves Claim 4.11. A chain needs all three, since the next
  application takes the composition as its suffix `S₂` (proofs of Theorems 9.12 and 10.2).
- **Completeness.** The prefix is perfectly complete on the input laws. `hcomplete` gives three
  facts with probability 1: the prefix accepts, the prover's claim is the verifier's output
  statement with its oracle data, and that claim with the prover's witness lies in `Φ.relation`.
- **Rejection.** `append` rejects nothing early. On a prefix rejection the provers still play
  both parts (`OracleReduction.append_runOutcome_eq_onAccept`), so the transcript is complete.
  The suffix decision is skipped, the decision log holds the prefix reads only, the distinguisher
  does not run and its log is empty. By `hcomplete` this has probability 0 in the honest run.
- **The composed simulator.** It runs the prefix simulator on `sWise S₂ D`. It fails with the outer
  `none` in four cases: the prefix simulator fails, it returns a rejecting view, the result `out` is
  missing or is `some none` (the suffix simulator failed), or the logs do not fit together (below).
  A rejecting view of the prefix cannot be completed, since no simulator supplies the suffix
  transcript. Otherwise `out` holds a view of the suffix. If that view rejects, the composed view is
  a rejection: the joined transcript, the joined decision log, no output statement and an empty
  output log.
- **Logs.** The transcript is the join of the two view transcripts. The decision log is the prefix
  decision log followed by the suffix decision log, in which an entry for a suffix oracle message is
  kept and an entry for a query to the intermediate oracles is replaced by the entries that this
  query induced. The output log is the suffix output log with the same replacement. The induced
  entries are read off the output log of the view of the prefix, in order: that log holds what the
  queries of `S₂ D` induced, and by the log check these queries are the entries of the suffix view
  for the intermediate oracles. The segment of one query is found by running `outputMap.impl` on the
  reported answers. For a direct map (4.2) it is one entry, or two when the output combines two
  words. If this does not use that output log exactly, the composed simulator fails. Then every
  `some` outcome passes the log check. In the honest composed run the decision log has this shape by
  `OracleComp.runLog_simulateQ`, and the output log by the log law.

The second form of Theorem 4.7 is `hvzkOn_append_of_everyInput`. It replaces `Φ`, `hfresh` and
`hsent` by a relation `relMid`, and the suffix is zero knowledge on `pointInputs relMid`. The prefix
then needs no fresh output, and its output oracles may be virtual. This form matters for a level.
The masked Sum-check has no fresh output, since its output oracle is its input word, which its
prover does not send (4.1). The code switch is zero knowledge for every input (Lemma 9.10), so the
two compose (Theorem 9.12). `freshOutput_append` states the third part of Theorem 4.7 as two facts
with separate hypotheses. The log law and `SentOutput` of every suffix give `SentOutput` of the
composition. A prefix that is perfectly complete on the input laws, into `relMid`, and
`FreshOutputLaw` of every suffix on `pointInputs relMid` give `FreshOutputLaw` of the composition on
`inputs`.

The theorems are to be proved once for `append`, and then along stage chains. The target
statement for the Reed–Solomon instance is perfect zero knowledge on fresh inputs with `t₁`
simulator queries (Theorem 10.2 with every error 0).

### 6.7 Relation to the existing notions

- **No oracles.** `OracleVerifier` has no ambient oracle, so the comparison is with `Reduction.hvzk`
  for the empty ambient specification, on the plain reduction of 6.1 and on point inputs. Z2 proves
  two implications, each with one hypothesis. If the protocol has no oracle message, `hvzkOn` on
  point inputs for one distinguisher, with error `ζ` and any budget, implies `hvzk` of the plain
  reduction with error `ζ`. The view transcript is then the plain transcript, and the plain
  simulator is given the input data, so it answers the queries of the oracle simulator. With an
  oracle message this direction fails: the first reduction of [CFW26], Section 2.3, is zero
  knowledge here against a distinguisher that makes no query, and its plain view reveals the
  witness. If the reduction has no input oracle, `hvzk` of the plain reduction implies `hvzkOn` on
  point inputs for every distinguisher, with the same error and budget 0. With an input oracle the
  plain simulator is given the whole input word, and an oracle simulator with a budget is not. A
  prover that sends the input word as a plain message separates the two at budget 0. The two
  implications are the acceptance test that issue #1753 names for item C1.
- **Proofs.** For the trivial output relation the distinguisher has nothing to query, and the
  notion is honest-verifier zero knowledge of an oracle proof (Remark 4.4).
- **D12.** D12, section 3, plans `DistinguisherModel` and `SimulatorInterface` (rework 8). The
  distinguisher here is a different object: it is part of the experiment and has oracle access.
  The definitions of this section should be stated so that rework 8 can wrap the extended view as
  its `View`.
- **Fiat–Shamir.** PR Z9 uses one Merkle hash oracle, sampled lazily and shared by the prover, the
  verifier, the simulator and the distinguisher. The simulator does not program it. Only the
  permutation of the Fiat–Shamir transformation is programmed. Lemma B.2 supports this choice:
  against `T` queries, the digests of the unopened leaves can be replaced by uniform strings at cost
  `T · 2^(-κ)`, with no change to the oracle, when each unopened leaf takes every value with
  probability at most `2^(-κ)` given the opened ones and the rest of the view. Salted leaves have
  this property. Unsalted leaves have it with `rᵢ ≥ tᵢ + 1` and at least two rows (Lemma B.1). Its
  proof carries over to the seed window of 3.1, where the seed polynomial has the nonzero factor `x
  ^ s`. The last word and the mask word of the close have one row, and Lemma B.1 gives no bound for
  one row. The paper takes the mask as a further row of the last oracle, because the close discloses
  `ρ* = ρ' + γ · ρ`. Here they are two oracles, so Z9 needs salts, a joint commitment to both, or
  its own argument. The merged duplex-sponge theorems
  (`ArkLib/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge.lean`) do not cover this yet. They take
  a stateless handler `ambImpl` for the ambient oracle and a simulator that is valid for `hvzkWith
  (StatefulOracle.ofStateless ambImpl)`. A lazily sampled oracle is stateful, and `hvzkWith` samples
  the view in a fresh world and bounds a total variation distance. Z9 therefore needs an extension
  to a shared stateful ambient oracle, with an honest-verifier hypothesis whose distinguisher
  queries that oracle under a budget. Fixing the hash function first does not give this: Lemma B.2
  bounds an average over the function, against `T` queries, and gives no bound for one fixed
  function. A fixed hash function needs its own hiding assumption. Task 4.10 of issue #1769 extends
  the measured knowledge transfers to a shared ambient oracle and gives no privacy.

## 7. Target theorem

The theorem is stated for the composed protocol of 4.4, with words `1, …, L`. Word `i` has `kᵢ`
row bits, the lane layout of 3.1 with support bound `nᵢ`, seed length `rᵢ` and query count `tᵢ`,
and a proximity parameter `δᵢ` below the relative distance of its code. It assumes:

- `F` is a finite field.
- The encoding of every word is `monomial`, on a domain that avoids `0`.
- `nᵢ ≤ |ιᵢ|` for every word, so that the encoder is injective on the support-bounded rows.
- `rᵢ ≥ tᵢ` for every word, so that the seed lane hides the queries to it.
- `L ≥ 2`, and `kᵢ ≥ 1` for `i < L`.
- The lane lengths satisfy the equations of 3.4, with `pᵢ = 2` for `i < L` and `p_L = 0`, and every
  pad has `r_ood,i ≥ 1` entries.
- The positions of a level are independent and uniform, with repetition.
- For zero knowledge, the input is fresh (5.1): the coins `σ` and row seeds of the first word are
  uniform, and the input claim is blind to them. The honest prover draws the pads, the coins of the
  later words and the mask message of the close uniformly and independently.

Under these hypotheses the protocol should satisfy:

1. Perfect completeness on the exact support relation of 5.1.
2. Round-by-round knowledge soundness on the relaxed relation of 5.1, with the errors of Theorem
   10.2 below. Each script goes through
   `Choreo.oracleVerifier_rbrKnowledgeSoundnessUsing_of_badEvents`, the code switch through the
   transfer lemma of 4.2, and the composition through
   `OracleVerifier.rbrKnowledgeSoundnessUsing_append`
   (`Interactive/Security/Composition/RoundByRoundSoundness.lean`). List sizes and
   mutual-correlated-agreement errors are hypotheses, as in D22.
3. `hvzkOnWith` for the fresh inputs, with a named simulator, error 0 and `t₁` simulator queries.
   The simulator satisfies the uniform-query predicate of 6.5 with bound `t₁`. The composed protocol
   is a proof of proximity and has no output oracle, so the statement holds for every distinguisher.
   A reduction that runs before it takes this simulator as its `S₂` and uses Claim 4.11 (6.6).

Write `Λᵢ(j)` for the list size, at `δᵢ`, of the code of word `i` interleaved `2 ^ j` times, and
`ε_mca,ᵢ(j)` for its mutual-correlated-agreement error. Level `i < L` contributes `kᵢ + 3` errors,
and the close contributes two. The unit pre-challenge nodes of the scalar rounds carry error 0.

| Node | Error |
|---|---|
| mask batch `ε` of level `i` | `Λᵢ(kᵢ) · 1 / |F|` |
| fold round `j = 1, …, kᵢ` of level `i` | `ε_mca,ᵢ(kᵢ - j) + Λᵢ(kᵢ - j + 1) · 2 / |F|` |
| out-of-domain challenge of level `i` | `Λᵢ₊₁(kᵢ₊₁)² / 2 · ε_ood,i` |
| positions and seed of level `i`, one node | `(1 - δᵢ) ^ tᵢ + Λᵢ₊₁(kᵢ₊₁) · ε_zero,i` |
| `γ` of the close | `ε_mca,L(0) + Λ_L(1) · 1 / |F|` |
| positions of the close | `(1 - δ_L) ^ t_L` |

Here `k_L = 0`, since the last word is not interleaved. `ε_ood,i` is the collision error of the
private sample (3.5), and `ε_zero,i` is the error of the batching schedule (4.2). The factors `1 /
|F|` and `2 / |F|` are the bounds of Lemma 3.10 on the polynomial-identity errors `ε_pil(F, 1, 2)`
and `ε_pil(F, 1, 3)` of Theorem 10.2. The table has no term outside that theorem: the position bound
has no list factor (5.2, item 3), and rewriting the line of the close as a scalar fold excludes no
challenge. Its exceptional challenges are the ones that `ε_mca,L(0)` counts (5.3).

The zero-knowledge error of Theorem 10.2 is `∑ (2 ^ kᵢ · ζ_Cᵢ + 2 ^ kᵢ₊₁ · ζ_Cᵢ₊₁ + ζ_ze,i)`.
It is 0 here, because every encoding error `ζ_Cᵢ` is 0 when `rᵢ ≥ tᵢ` on a domain that avoids
`0` (3.2), and the private sample has error `ζ_ze,i = 0` (3.5).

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
- **A masked `foldRound` variant.** A variant would be needed for masking degree above 3. The
  round polynomials of Construction 6.4 can then have degree above 2, and the pair of the scalar
  round cannot carry them (4.1). Over a field, degree 3 gives perfect zero knowledge, so the
  variant buys nothing for Corollary 2. At degree 3 the only new node is the scalar send.
- **A separate mask oracle for the Sum-check.** The mask of the Sum-check could be committed
  apart from the word, as in Libra-style masking. That is another protocol, with one more oracle
  and another transcript. Construction 6.4 keeps the mask in spare coordinates of the committed
  rows (Definition 3.25), and this record follows it. The final step does send a mask word (4.3),
  as Construction 7.2 prescribes.
- **`hvzk` through `toPlain`.** Its simulator is given the input word, so the notion says nothing
  about hiding the word (6.1).
- **A view without the distinguisher.** [CFW26], Section 2.3, gives the counterexample to
  composition (6.1).

## 9. PR plan

| PR | Content | Depends on |
|---|---|---|
| Z1 | This record, `QueryHiding` with the `monomial` instance, the mask weight | `main` |
| Z2 | Sections 6.2 to 6.5: the two views and their honest experiments, simulators with the three validity conditions, `hvzkOn`, `FreshInputs`, fresh output as a joint law, the uniform-query predicate, the two implications between `hvzkOn` and `hvzk` (6.7), and the two reductions of [CFW26], Section 2.3, as tests | `main` |
| Z3 | The three theorems of 6.6 on `OracleReduction.append`, the two zero-knowledge theorems for a named composed simulator, and along stage chains, Claim 4.11 and the uniform-query predicate of the composed simulator, and the log law `LogAgrees` beside `OutputCompatibility`. Two tests: a repeated address keeps its order and repetition, and a map with an extra discarded read satisfies `agrees` and fails the log law | Z2 |
| Z4 | Lane layouts, the mask table of `σ` with its injectivity, the coins and the message of a level, the lane map of 3.4 with its projection, the payload extension through `zeroExtend`, the weight of a read on the new message, the restricted point weight, the private out-of-domain sample with its privacy law (error 0) and its collision bound relative to the body (Lemmas 9.4 and 9.5), the three relations of 5.1 with the two monotonicity lemmas, injectivity and list bounds on the support, the one-projection forms of the position definitions with their bound and the joint node (5.2), query hiding as a statement about distributions, rows and columns | Z1 |
| Z5 | The masked Sum-check: completeness on the exact support relation, round-by-round knowledge soundness of `maskedFold` on the relaxed relation, with the lemma of the mask batch and the lift, the extractor and the bad event at the support bound (5.2), uniformity of the mask transcript for a uniform `σ` (Lemma 6.2, item 2), zero knowledge on fresh inputs, whose claims are blind to the coins (5.1), with a named uniform-query simulator (`hvzkOnWith`) | Z2, Z4 |
| Z6 | The zero-knowledge code switch `zkSwitch`, with `commitLane`, `LinearClaim.transport` and `combineOnce`: completeness on the exact support relation and into the fresh inputs of the next level (`hcomplete`, 6.6), the round-by-round lemmas of section 5, the direct output map as an `OutputReplacement` with its agreement proof, the transfer of completeness and soundness to the verifier with that map, a `readCounts`-style test, zero knowledge with a named uniform-query simulator (`hvzkOnWith`), fresh output | Z3, Z4, #1843 item 2 |
| Z7 | The masked final step `zkClose`, with `combineWords`, `maskedWord`, `commitMask` and `finalMessageBelow`: the routing law of `maskedWord` (4.3), completeness, the lemma of 5.3, zero knowledge with a named uniform-query simulator (`hvzkOnWith`) | Z2, Z4, Z5, #1843 items 1 and 3 |
| Z8 | The level `maskedFold ; zkSwitch` and the protocol of 4.4, composed with `OracleReduction.append`, and the theorem of section 7 | Z5, Z6, Z7 |
| Z9 | Hiding BCS and zero knowledge of the argument, with one shared, lazily sampled Merkle oracle that no simulator programs | Z8, #1747, #1748, and an extension of the merged duplex-sponge theorems to a shared stateful ambient oracle (6.7) |

Z2 does not depend on WHIR and can start at once. Items C1 to C5 of issue #1753 map to Z2, Z3,
Z5, Z4 with Z6 to Z8, and Z9.

## 10. Decisions

1. **Encodings.** A hiding encoding is an evaluable code with a lane layout. `enc` takes no
   randomness argument, and D22's data layer does not change. A caller's weight extends to the
   level with `EvaluableWeight.zeroExtend`.
2. **Rate and relations.** Rows carry a support bound `n`, and the code of a hiding level is the
   code of the rows supported below `n`. Every boundary uses this code, in three relations that
   stay apart: the relaxed relation for knowledge soundness, the exact support relation for
   completeness, and the fresh inputs, the image of the coins, for zero knowledge (5.1).
3. **Hiding.** For a finite field and a uniform seed, `QueryHiding` gives equal viewing
   distributions on every `t` positions. This is the hiding condition of the strong form of
   Definition 3.21 with error 0. It does not give that definition's injective encoder onto the
   code, its efficient inverse or its efficient simulator. The Reed–Solomon instance takes the
   seed in a window of `r ≥ t` coefficients. The default layout puts the payload lowest and needs
   a domain without `0`.
4. **Masking degree and mask randomness.** The masking degree is 3. The mask claim is a linear
   claim with an evaluable weight, and the mask persists in the running claim. The honest prover
   draws the shared `σ` of Definition 6.1 and computes the mask table from it. The coins of a
   level are `σ` and the row seeds. Independent row masks are not selected (section 11).
5. **Masked Sum-check.** `sendScalar` for `μ̃`, then `batchSeed (BatchSchedule.power F 2)` on the
   pair (mask claim, running claim), then the unchanged `foldLoop` with an empty history. `reply`
   is not used. The stage returns the old word with the challenges. Its transcripts correspond to
   those of Construction 6.4 through `roundPolyEquiv`.
6. **Code switch.** One script, `zkSwitch`: a commit of the lane-mapped message with a fresh pad and
   fresh coins, the private out-of-domain block, one challenge for positions and seed,
   `readColumns`, the transport of the running claim and the read claims, and one application of the
   seed. Its verifier returns the new word by a direct output map, given as an `OutputReplacement`.
   The two scripts of a level, the levels and the close compose with `OracleReduction.append`. The
   stages inside a script stay `run` lines.
7. **Final step.** After the folding loop: a mask word, with the folded message kept in the prover's
   state, `sendScalar`, the challenge `γ`, the virtual word `maskedWord`, a final message of exactly
   `n_L` entries, reads of the virtual word, and `finalCheck`.
8. **Invariant.** The candidate list holds support-bounded messages. Out-of-domain samples
   separate projections. Outside the collision event the candidates share one old row, and the
   position bound uses the single agreement set of that row, with no list factor. The list
   factor stays on the batching terms, and a joint node is charged the sum of its bounds.
9. **Zero knowledge.** The view has two layers. The prefix view holds the view transcript, the
   decision log and the output statement. The extended view adds the log and the result of a
   distinguisher with access to the output oracles. Logs keep order, repetitions and answers. Inputs
   are laws built from coins, and fresh output asks for output oracles that the prover sent and for
   an equality of joint laws on the accepted prefix view. One simulator serves all input laws and
   distinguishers, and its query budget holds on every run. Composition has error `ζ₁ stmt (sWise S₂
   D) + η₂ D`. It assumes a perfectly complete prefix and the log law for the composed output map.
   The class of distinguishers is a parameter, and WHIR uses uniform queries.
10. **Scope.** Fields only. The Fiat–Shamir step is separate work, with one shared Merkle oracle
    that no simulator programs (6.7).

## 11. Open points

- **Independent row masks.** A prover could draw the two mask coordinates of every row
  independently. Its coins and its input law would differ, and [CFW26] proves Lemma 6.2, item 2, and
  Lemma 6.5 for `σ` only. The option would need its own proofs. No statement of this record depends
  on it.
- **Domains that contain `0`.** The default layout excludes them. Whether binary-field instances
  use the coefficient order of Section 11 through a reindexing, or a second layout, is open.
- **Seed lengths.** Section 7 assumes `rᵢ ≥ tᵢ`. Whether an instance takes `rᵢ = tᵢ` with salted
  leaves, or `rᵢ = tᵢ + 1` without salts for the words with at least two rows (Appendix B), is open.
  The last word and the mask word have one row and need the treatment of 6.7.
- **Arbitrary bounded queries.** Section 6.5 keeps the uniform-query class. A second class, for
  encodings that are hiding in the strong form, would need its own form of Claim 4.11. The
  composition theorem has the class as a parameter, so it would not change.
- **Several out-of-domain samples.** Section 3.5 covers one sample. Definition 9.2 and Lemma 9.4
  cover any number of samples. No PR of section 9 covers more than one.
- **Rework 8.** The order of this work and D12's rework 8 is open. Section 6.7 states the
  constraint.

## References

- [CFW26] Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
  Interleaved Codes*, Cryptology ePrint Archive, Paper 2026/391. Knowledge-base page:
  [`docs/kb/papers/CFW26.md`](../../kb/papers/CFW26.md).
- [D22](D22-whir.md) for the data layer, the stages and the security properties.
- Issue #1753 for the roadmap, and issue #1843 for the three stage interfaces.
