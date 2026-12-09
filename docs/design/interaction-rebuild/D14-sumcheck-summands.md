# D14. Summands of relative Sum-check, and the boundary with commitments

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** the PR that adds this record (`Sumcheck.Relative.Summand`, the round and the
chain over a summand, and their security theorems).
**Scope:** Replaces `ArkLib/ProofSystem/Sumcheck/Relative.lean` (#1719, [D13](D13-choreo.md)
section 6) with the folder `ArkLib/ProofSystem/Sumcheck/Relative/`:

- `Basic.lean`: claims, input oracles, the round protocol, the round check and the honest round
  message, which do not depend on the summand (the contents of #1719 before its round);
- `Summand.lean`: the structure `Summand`, its language, `oracleSummand` and `recordChallenges`;
- `Round.lean`: `Summand.round` and its completeness and round-by-round soundness;
- `Chain.lean`: `Summand.chain` and its completeness, round-by-round soundness and soundness.

The record also fixes what Sum-check leaves to functional commitments and to the compiler, and
how code-presented summands (BaseFold, FRI-Binius, WHIR, Blaze) and knowledge soundness extend
the design. Sections 1 and 2 document existing code and quote it. Sections 3 to 6 describe
intended work: their Lean blocks are intended, not existing. Section 6 of D13 described the
layout of #1719; this record supersedes that section and leaves the rest of D13 unchanged.

## Context

Sum-check proves a claim `∑_{y ∈ D^k} F(y) = t` about a polynomial `F` in `k` variables with
degree at most `deg` in each variable. In plain Sum-check the verifier has oracle access to `F`.
In the protocols that use Sum-check, `F` is built from other data:

| Protocol | Summand `F(y)` | Public data | Oracles |
|---|---|---|---|
| Plain Sum-check | `f(y)` | none | `f` |
| Zero-check, Spartan's first Sum-check | `eq(τ, y) · (Az(y) · Bz(y) − Cz(y))` | `τ` | `Az`, `Bz`, `Cz` |
| GKR layer, HyperPlonk gate check | products of `eq`, wiring and layer polynomials | points from earlier layers | layer polynomials |
| BaseFold, FRI-Binius, WHIR, Blaze | `eq(z, y) · f(y)` | evaluation point `z` | a codeword close to an encoding of `f` |

Legacy ArkLib handles the second row by lifting plain Sum-check into the larger statement with
`liftContext` (`Spartan.FirstSumcheck.oracleVerifier_eq_liftContext`), and Binius keeps a separate
witness-mode Sum-check (`ArkLib/ProofSystem/Sumcheck/Structured.lean`) for the fourth row. Each
variant has its own definitions and proofs. This record gives Sum-check one presentation of the
summand, which covers the first three rows with one round, one chain and one set of security
theorems. The code instantiates the first row. The second and third rows need two CompPoly lemmas
(section 6). The record also names the extension that the fourth row needs (section 4).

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
  `eq(τ, ·) · G` it holds the remaining coordinates of `τ` and a scalar factor.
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
from the empty list, the final claim names the point `(r₁, …, r_k)`, which a downstream verifier
needs to open a commitment or to evaluate a public polynomial there.

### 2. One round, one chain and one set of security theorems for every summand

`Summand.round` (`Round.lean`) is a `Choreo` script on the claim `(t, x)` with `k + 1` variables
left. The prover sends `roundMessage deg D (S.poly x o)`, the polynomial
`g(X) = ∑_{y} F(X, D ∘ y)`, as an oracle. The verifier draws `r`, checks `∑ i, g(D i) = t` with
`d` queries to `g`, and outputs the claim `(g(r), S.fixStmt r x)` about the oracles
`S.fixOracle r`. Because the check sits in the body of `finish`, the output oracle map does not
depend on the claim (`outputMap_round`, with the explicit map `roundOutputMap`).

`Summand.chain` (`Chain.lean`) iterates the round with `StageChain.Composed.iterateDownFree`, one
`consFree` segment per round (`roundSegment`), from `k` variables left down to `0`.
`S.chain D (k + 1)` is `S.round D k` in front of `S.chain D k` by definition. A query to the oracles
of the final claim runs as queries of `S.fixOracle r₁`, …, `S.fixOracle r_k` to the input oracles,
and queries no round message. The chain does not check its final claim (see section 6, item 2).

The theorems hold for every summand `S`, with no hypothesis on it:

| Theorem | Statement |
|---|---|
| `round_completeness`, `chain_completeness` | perfect completeness for every stateless challenge implementation |
| `round_rbrSoundness` | round-by-round soundness with error `deg / \|R\|` |
| `chain_rbrSoundness`, `rbrStages_error_le` | round-by-round soundness with error at most `deg / \|R\|` at every challenge |
| `chain_soundness` | soundness with error `k * deg / \|R\|` |

The soundness theorems assume that `R` is a finite integral domain (`IsDomain R`, `Fintype R`)
and that the chain draws its challenges uniformly (`draw`, through `SampleableType R`). The proofs
are those of #1719 with one rewrite by `poly_fix`.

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
  commitment for each input oracle. It commits to the input oracles and turns every query of the
  verifier into an opening. [Doc 04](../04-oracle-elimination-compiler.md) describes its
  obligations: its `LowerAccesses` row asks for opening correctness and trace coherence for
  soundness, and for extraction for knowledge soundness. Its `ComProblem` keeps commitment
  randomness and openings in the witness of the compiled relation.
- **What Sum-check provides to the compiler.** Since `fixOracle` is virtual, the rounds create no
  new input oracles. The compiled verifier therefore opens only the original commitments, and only
  for the final check. For `oracleSummand` it opens one commitment, once, at `(r₁, …, r_k)`. The
  round messages are prover messages with `d + 1` queries each. Section 6, item 5 describes
  sending them in the clear.

Sum-check therefore has no `Wit` field, no binding hypothesis and no extractor. Its relations on
oracle data have the trivial witness `Unit`, and its knowledge soundness reduces to its soundness
(section 5).

### 4. Code-presented summands extend the design through a witness (intended)

In BaseFold, FRI-Binius (`ArkLib/ProofSystem/Binius/BinaryBasefold/`), WHIR and Blaze, the oracle
is a codeword `π`. The summand is built from the message polynomial `f`, whose encoding `π` is
close to, not from `π` itself. A total function `poly x π` does not exist: the decoder is not
computable on every word, and a word far from the code encodes no polynomial. The rounds of these
protocols fold the codeword with the same challenge `r` that fixes the first variable of `f`,
and a folding identity `fold_r (Enc f) = Enc (f(r, ·))` replaces `poly_fix`.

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
  /-- The oracle data is consistent with the witness, for example `δ`-close to its encoding. -/
  Consistent {k : ℕ} : (Oracle k).Data → Wit k → Prop
  fixStmt {k : ℕ} : R → Stmt (k + 1) → Stmt k
  fixWit {k : ℕ} : R → Wit (k + 1) → Wit k
  /-- Folding: a virtual oracle over the oracles before the fix. -/
  fixOracle {k : ℕ} : R → OracleMap (Oracle (k + 1)) (Oracle k)
  poly_fix {k : ℕ} (r : R) (x : Stmt (k + 1)) (w : Wit (k + 1)) :
    (poly (fixStmt r x) (fixWit r w)).val = CMvPolynomial.partialEvalFirst r (poly x w).val
  consistent_fix {k : ℕ} (r : R) {o : (Oracle (k + 1)).Data} {w : Wit (k + 1)} :
    Consistent o w → Consistent ((fixOracle r).f o) (fixWit r w)
  /-- Binding: within the unique-decoding radius, oracle data determines the witness. -/
  binding {k : ℕ} {o : (Oracle k).Data} {w w' : Wit k} :
    Consistent o w → Consistent o w' → w = w'
  /-- Reflection, with the error of a proximity gap: oracle data consistent with no witness folds,
  except with probability `reflectError` over `r`, to oracle data consistent with no witness. -/
  reflectError : ℝ≥0∞
  reflects [Fintype R] [SampleableType R] {k : ℕ} (o : (Oracle (k + 1)).Data) :
    (∀ w, ¬ Consistent o w) →
      Pr{let r ← $ᵗ R}[∃ w, Consistent ((fixOracle r).f o) w] ≤ reflectError
```

A claim `((t, x), o)` holds when some witness `w` satisfies `Consistent o w` and
`∑_{y} (poly x w)(D ∘ y) = t`. The round has the same script, with the honest message computed from
the witness. Its round-by-round soundness error is `deg / |R| + reflectError`. If `o` is
consistent with no witness, `reflects` bounds the probability that the folded oracle becomes
consistent with one. If `o` is consistent with a witness `w`, `binding` makes `w` unique. Then
`consistent_fix` and `binding` at the next level make `fixWit r w` the only witness of the folded
oracle, and the argument of section 2 applies to `poly x w`. A functional `Summand` is the case
`Wit k = (Oracle k).Data`, `Consistent o w ↔ o = w` and `reflectError = 0`.

This record does not add `CodeSummand` yet, for three reasons:

- The first consumers (plain Sum-check, zero-checks, Spartan, GKR) are functional.
- The interleaved protocols need proximity-gap theorems in the form of `reflects` and relations
  that record the proximity relaxation. Doc 04 states that proximity testing establishes
  closeness, not consistency with an exact codeword. [D10](D10-relations-on-data.md) states
  relaxed relations as promises `L ∪ ¬A`. The interface should be fixed against the first such
  consumer.
- In BaseFold the prover also commits to the folded codewords, so that a query to the last fold
  does not cost `2^k` queries to `π`. Those commitments optimize query cost. They belong to the
  compiler or to the commitment scheme, not to the Sum-check interface. With a virtual
  `fixOracle` the IOP stays correct, and a compiler may materialize the folds.

### 5. Knowledge soundness follows from soundness for these relations (intended)

A Sum-check relation on oracle data has the witness `Unit`: the claim `((t, x), o)` determines
whether it holds. For such statement-determined relations, round-by-round knowledge soundness
follows from round-by-round soundness with the same error, with the extractor that returns `()`.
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

together with `StageChain.RbrKnowledgeStages.iterateDown` and the error helpers that
`StageChain.RbrSoundnessStages` already has (`StageErrorsLE`, `error_le`,
`iterateDown_errorsLE`). The `RBRKnowledgeTree` smart constructors `oracleKeep` and
`oracleChallenge` already exist (#1728). Knowledge soundness with a nontrivial witness enters
only with `CodeSummand` (section 4) or after compilation (section 3).

### 6. Instances and follow-ups (intended)

1. **The `eq`-weighted summand.** For zero-checks and Spartan, `Stmt k = R × (Fin k → R)` holds a
   scalar `c` and the remaining coordinates of `τ`. The summand is `c · eq(τ, ·) · G(o)` for a
   summand `G` of the oracles, and
   `fixStmt r (c, τ) = (c · (τ₀ r + (1 − τ₀)(1 − r)), Fin.tail τ)`. Its `poly_fix` needs
   `partialEvalFirst` to commute with products and the degree bound `degreeOf_mul_le` in CompPoly.
   CompPoly has neither lemma yet (`partialEvalFirst_mul`, `degreeOf_mul_le`).
2. **The final check.** `S.chain` outputs its final claim and does not check it. A final stage
   takes a map `view : ∀ x : S.Stmt 0, OracleMap (S.Oracle 0) (input R deg 0)` with the
   agreement `(view x).f o = S.poly x o`, queries it once and compares with the target. The stage
   is appended to the chain and leaves the existing definitions unchanged.
3. **The product summand.** GKR and HyperPlonk multiply summands, and so does the `m · t`
   summand of `Structured.lean`, whose committed factor `t` also needs section 4. The product of
   summands with degrees `deg₁` and `deg₂` has degree `deg₁ + deg₂`, and it needs the same two
   CompPoly lemmas as item 1.
4. **Out of scope.** Hachi's Sum-check (`ArkLib/Commitments/Functional/Hachi/Sumcheck/`) proves
   vector claims with special soundness. LogUp and other lookup arguments sum fractions. Neither
   fits a scalar summand, and neither is planned here.
5. **Round messages in the clear.** The round message is an oracle message (`sendOracleInterface`),
   which the verifier queries `d + 1` times. Deployed systems send its coefficients in the clear.
   A plain-message round has the same soundness argument, since the argument uses only the
   evaluations of `g`.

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
   the output oracles of a round would depend on the claim. The chain would need
   `StageChain.Composed.cons` instead of `consFree`, and a query to the final oracles would first
   rerun every earlier round's accepted-statement program. Statement-dependent factors such as
   `eq(τ, ·)` belong in `poly`.
4. **One summand type per protocol, with its own proofs.** This is the current state of
   `Structured.lean` and of the legacy Spartan Sum-checks. It repeats the security proofs, which
   `poly_fix` makes generic.

## Consequences

- **API change from #1719.** `Sumcheck.Relative.round deg D k t` becomes
  `(oracleSummand R deg).round D k (t, ())`, `chain D k` becomes `(oracleSummand R deg).chain D k`,
  and claims carry their public statement: the input `((t, ()), f)` replaces `(t, f)`. The
  summand-independent definitions keep their names in `Basic.lean`.
- **Security for every summand.** A new summand proves `poly_fix` and gets completeness,
  round-by-round soundness and soundness from section 2.
- **Tests.** `ArkLibTest/ProofSystem/Sumcheck/Relative.lean` runs the two-round chain over
  `oracleSummand` and over its `recordChallenges`, and checks that the final statement lists the
  challenges `[3, 5]`.
- **Commitments stay outside Sum-check.** The functional commitment PRs #1609 and #1612 and a
  later BCS compiler can compile Sum-check over a summand without changes to it.

## Open points

1. **Relation to `indexedVerifier`** (carried over from D13, tracked on the
   [roadmap](../05-roadmap.md)). Relate `(oracleSummand R deg).chain` to `indexedVerifier`.
2. **The interface of `CodeSummand`** (section 4), to be fixed against BinaryBasefold or WHIR,
   including how `Consistent` records the proximity parameter `δ`.
3. **The CompPoly lemmas** `partialEvalFirst_mul` and `degreeOf_mul_le` (section 6, items 1
   and 3).
4. **The compiled statement.** Once a functional BCS compiler exists, state the compiled
   Sum-check argument over a summand, with the commitment errors of #1609 and #1612 added to
   `k * deg / |R|`.
