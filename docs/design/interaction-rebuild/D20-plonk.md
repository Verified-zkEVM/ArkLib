# D20. PLONK as a `protocol` block

**Status:** Proposed. The maintainer confirmed the decisions of section 11 on 2026-12-11. The
record awaits design re-review.
**Implemented by:** the stack planned in section 13 (a CompPoly PR, then six ArkLib PRs). No PR
exists yet.
**Scope:** the unblinded point-evaluation polynomial IOP of PLONK, derived from GWZC19
([ePrint 2019/953](https://eprint.iacr.org/2019/953)), sections 5 to 8, written in the `protocol`
notation (D15). The record covers its completeness, round-by-round soundness, round-by-round
knowledge soundness, soundness and straight-line knowledge soundness. The commitment scheme,
Fiat–Shamir and zero knowledge are out of scope. A later record covers blinding and zero
knowledge (section 12).

Every Lean block in this record is intended, not existing. Code citations are `path:line` at ArkLib
`bea0988328` (main after #1766), as merged into `feat/plonk-protocol` at `b78a516194`. CompPoly
citations are at the manifest pin `86af59e4b5`, which is also CompPoly's current `main`. Paper
citations use the July 2025 revision of GWZC19.

The record leads with the protocol (section 2), the seam table (section 3) and the stage contracts
(section 4). Proof plumbing comes after the security statements, in section 8.

## 1. Goal

PLONK should read in ArkLib as it reads in the paper. Its security should be proved in the
interaction layer from the theorems of its stages, round by round, with a bad event at each
challenge line. No module of the port imports `ArkLib.OracleReduction`, `ArkLib.Interactive.Legacy`,
`ArkLib.ProofSystem.Component` or a legacy PLONK reduction. No legacy security theorem is
transferred. The port reuses the pure mathematics of the legacy development (section 10).

The port proves every result that the legacy development proves, on the new layer, and adds the
cheap strengthenings of section 7.

The honest prover, the verifier, the challenge sampler and the extractors are computable and run
with `#eval`. `noncomputable` appears only in analysis: the Mathlib view of an executable
polynomial, the error functions and the proofs.

## 2. The protocol

### 2.1 Conventions

The protocol is the polynomial IOP that GWZC19 sections 5 to 7 build and section 8.3 rolls out,
with blinding, commitments, linearisation and the opening round removed. The verifier queries each
oracle at the evaluation point and evaluates the fixed polynomials itself. Four conventions differ
from the paper's text or are left implicit there.

- **Rows.** Row `i` of the circuit sits at `ω ^ i` for `0 ≤ i < N`, and `L₀` is the Lagrange
  polynomial with `L₀(1) = 1`. The accumulator is normalized by `Z(1) = 1`. The paper numbers rows
  `1` to `n`, puts row `i` at `ω ^ i`, and normalizes by `L₁(ω) = 1` and `Z(ω) = 1`. Both describe
  the same subgroup `H`. Only the starting row of the product differs.
- **Public input.** The prepared circuit reserves the first `ℓ` rows for the public input
  (`Relation/Prepared.lean:108`). The public-input polynomial has `PI(ω ^ i) = −x_i` on the reserved
  rows and `0` elsewhere (`publicInputTerm`, `Relation/Prepared.lean:217`; `publicInputPolynomial`,
  `Encoding/Basic.lean:136`). This is the sign of GWZC19 section 7, `PI = −∑ᵢ xᵢ Lᵢ`. The
  verifier's step 7 in section 8.3 prints a positive sum, and the port follows section 7.
- **Index polynomials.** The selectors and the permutation polynomials are those of the circuit
  prepared with zero public constants, `ix.prepared := ix.cs.prepare ix.hℓ (fun _ => 0)`. The public
  input enters only through `PI(x)`. This is the form of `preparedGatePolynomial`
  (`Encoding/Basic.lean:227`) and of the legacy input relation, and
  `inputRelation_iff_polynomialRelation` (`Assembly/Data.lean:87–102`) shows that it is the circuit
  relation.
- **Recurrence sign.** The permutation residual is the paper's,
  `perm = Z · N_βγ − Z(ωX) · Q_βγ` (section 8.3, round 3). The legacy `recurrenceResidual`
  (`Accumulator/Residual.lean:34`) is its negation. The port defines `permResidual` as
  `−recurrenceResidual` and uses it everywhere: in the batch, the quotient, both read-backs and the
  seam table (section 3.1).

### 2.2 Parameters

The common preprocessed input is one structure, like Spartan's `PublicParams`:

```lean
/-- The common preprocessed input of PLONK: a circuit with `ℓ` public inputs, prepared on the
domain of the `ℓ + n`-th roots of unity, with the two coset labels of the permutation. -/
structure Index (F : Type) [Field F] where
  m : ℕ
  n : ℕ
  ℓ : ℕ
  cs : ConstraintSystem F m n
  hℓ : ℓ ≤ m
  ω : F
  hω : IsPrimitiveRoot ω (ℓ + n)
  labels : CosetLabels (EvaluationDomain.primitiveRoot ω hω)
  two_le : 2 ≤ ℓ + n
```

`ix.N := ix.ℓ + ix.n` is the domain size and `ix.domain := EvaluationDomain.primitiveRoot ix.ω ix.hω`
is the domain. Write `N` for `ix.N` and `H = {1, ω, …, ω ^ (N − 1)}`. The bound `2 ≤ N` is the
hypothesis of the legacy degree lemmas (`degree_accumulatorNumerator_le`,
`Accumulator/Residual.lean:95`). It also gives `0 < N` and `N ≤ 4 (N − 1)`, which the zero test
needs (section 4.4).

The field `F` has `[Field F] [DecidableEq F]`. Soundness also needs `[Fintype F]
[SampleableType F]`. The protocol draws `(β, γ)` from `F × F` with VCVio's product instance, which
draws the two coordinates independently (`VCVio/OracleComp/Constructions/SampleableType/Basic.lean:180`,
`uniformSample_prod_eq_bind` at `:193`).

The fixed polynomials are the selectors `q_M, q_L, q_R, q_O, q_C` and the permutation polynomials
`S_σ0, S_σ1, S_σ2` of `ix.prepared`, the public-input polynomial `PI(x)` and `L₀`. They are
executable functions of `ix` and `x` (`Encoding/Computable.lean:49`, `:63`, `:68`). The identity
labels are `k_c X` with `k₀ = 1`, as in GWZC19 section 8.1.

Write `F<d` for CompPoly's executable polynomials of degree less than `d`,
`CPolynomial.DegreeLT F d := ↥(CPolynomial.degreeLT (R := F) d)` (section 9). The witness of the
block is the wire table `Wires ix := Fin 3 → F<N`. The circuit witness `Fin (m − ℓ) → F` enters
through the circuit endpoints of section 6.5.

### 2.3 The block

```lean
def plonk (ix : Index F) :
    Choreo.OracleScript (Fin ix.ℓ → F) OracleBundle.empty Unit OracleBundle.empty
      (plonkProtocol ix) (Wires ix) Unit :=
  protocol
    input x
    run Choreo.attachWitness (wireInterface ix)
    run copyFingerprint ix
    run (accumulatorFactors ix).grandProduct ix.ω ix.hω
    run (plonkResiduals ix).powerBatch (plonkBatch ix)
    run (plonkBatch ix).zeroTest ix.ω ix.N
```

`plonkAfterWitness ix` is the script of lines 2 to 5, as Spartan's `spartanAfterWitness`
(`Spartan/Choreo/Protocol.lean:127`). The stage blocks, written in the notation:

```lean
-- Choreo.attachWitness (wireInterface ix): line 1 (AttachWitness.lean:78)
protocol
  input x, oracles M, witness w
  prover sends oracle z : Wires ix using wireInterface ix := w
  output x, oracles M.weaken.pair z, witness ()

-- copyFingerprint ix: line 2, PLONK-specific (section 4.2)
protocol
  input x, oracles a
  verifier sends challenge βγ : F × F
  output (x, βγ), oracles a

-- G.grandProduct ω hω: line 3, generic (section 4.3)
protocol
  input s, oracles o
  prover sends oracle Z : F<N := G.honestAccumulator s o
  output s, oracles o.weaken.pair Z

-- polys.powerBatch B: line 4, generic (section 4.4)
protocol
  input s, oracles o
  verifier sends challenge α : F
  output (s, α), oracles o

-- P.zeroTest ω N: line 5, generic (section 4.5)
protocol
  input s, oracles o
  prover sends oracle t : F<(d + 1 − N) := P.quotient s o
  verifier sends challenge ζ : F
  verifier runs v := (P.evalAt s ζ).mapBundle weakenT
  verifier queries tζ := t ζ
  verifier checks "quotient" : v = tζ * (ζ ^ N - 1)
  output ()
```

Unfolded, the block makes the moves of GWZC19 section 8.3, rounds 1 to 4, without blinding and
without the opening round 5:

```text
input x, witness a
prover sends oracle a : Fin 3 → F<N                                -- round 1: a, b, c
verifier sends challenge (β, γ) : F × F                            -- round 2
prover sends oracle Z : F<N := honestAccumulator …                 -- round 2: z
verifier sends challenge α : F                                     -- round 3
prover sends oracle t : F<(3N − 3) := B /ₘ (X ^ N − 1)             -- round 3: t
verifier sends challenge ζ : F                                     -- round 4
verifier queries ā₀ := a (0, ζ); ā₁ := a (1, ζ); ā₂ := a (2, ζ)
verifier queries z̄ := Z ζ; z̄ω := Z (ω ζ)
verifier queries t̄ := t ζ
verifier checks "quotient" :
  gate(ā, ζ) + α · perm(ā, z̄, z̄ω, ζ) + α² · L₀(ζ) (z̄ − 1) = t̄ · (ζ ^ N − 1)
```

Here `gate(ā, ζ) = q_M ā₀ ā₁ + q_L ā₀ + q_R ā₁ + q_O ā₂ + q_C + PI` at `ζ`, and
`perm = z̄ ∏_c (ā_c + β k_c ζ + γ) − z̄ω ∏_c (ā_c + β S_σc(ζ) + γ)`. This is GWZC19's quotient
identity at `ζ`, term by term, with the batch degree `d = 4 (N − 1)` and `d + 1 − N = 3N − 3`.

| Line | Stage | Moves | Paper | Reusable |
|---|---|---|---|---|
| 1 | `Choreo.attachWitness` | the prover sends the wire polynomials `a₀, a₁, a₂` as one oracle | round 1 | yes, exists |
| 2 | `copyFingerprint` | the verifier draws `(β, γ)` | round 2, challenges | PLONK-specific |
| 3 | `grandProduct` | the prover sends the accumulator `Z` | round 2, `z` | yes, new |
| 4 | `powerBatch` | the verifier draws `α` | round 3, challenge | yes, new |
| 5 | `zeroTest` | the prover sends `t`, the verifier draws `ζ`, makes six queries and one check | rounds 3 (`t`) and 4 | yes, new |

### 2.4 The verifier's evaluator and its query schedule

The batch `B = gate + α perm + α² bnd` has one evaluator, `plonkEval ix`. It queries each wire, `Z(ζ)`
and `Z(ωζ)` once, and reuses the five answers in all three terms:

```lean
/-- Evaluate the batched PLONK residual at `ζ` with five oracle queries: the three wires at `ζ`,
then the accumulator at `ζ` and at `ω ζ`. The fixed polynomials are evaluated locally. -/
def plonkEval (ix : Index F) (s : PlonkBatchStmt ix) (ζ : F) :
    VerifierComp (.base (AccBundle ix)) F := do
  let a₀ ← VerifierComp.query (wiresHandle ix) (0, ζ)
  let a₁ ← VerifierComp.query (wiresHandle ix) (1, ζ)
  let a₂ ← VerifierComp.query (wiresHandle ix) (2, ζ)
  let z ← VerifierComp.query (accHandle ix) ζ
  let zω ← VerifierComp.query (accHandle ix) (ix.ω * ζ)
  pure (gateValue ix s ζ ![a₀, a₁, a₂] + s.α * permValue ix s ζ ![a₀, a₁, a₂] z zω +
    s.α ^ 2 * boundaryValue ix ζ z)
```

`PlonkBatchStmt ix` is `((Fin ix.ℓ → F) × (F × F)) × F`, the statement after line 4, and `s.α` is
its last component. Its correctness law is the `Residual` law of section 4.1:
`(plonkEval ix s ζ).eval o = ([], (plonkBatch ix).poly s o |>.1.eval ζ)`. The proof uses the
pointwise evaluation lemmas `eval_gate`, `eval_recurrence` and `eval_boundary`
(`GrandProduct/Data.lean:135`, `:171`, `:181`), with the sign flipped for `perm`.

`plonkEval` is a program over the scope after line 4. The zero test runs it after `t` is sent, in
a larger scope. The zero-test block moves it there with `VerifierComp.mapBundle`
(`Choreo/Context.lean:263`) along the weakening `weakenT` of the input handles, and
`VerifierComp.eval_mapBundle` (`:307`) carries the law across. The notation passes the program of a
`verifier runs` line through as written (`Choreo/Notation.lean:248–250`). The verifier therefore
makes six queries, in this order: `a₀(ζ)`, `a₁(ζ)`, `a₂(ζ)`, `Z(ζ)`, `Z(ωζ)`, `t(ζ)`.

`Choreo.eval` does not see the number or order of queries (`Choreo/Notation.lean:255–266`). The test
of PR 4 runs the verifier with a query log, as `ArkLibTest/ProofSystem/Fri/BatchedChoreo.lean:211`
does, and checks the six reads above. Combining three separate residual programs would reread the
wires and `Z(ζ)`, and this test catches that.

## 3. The seam table

### 3.1 Claims at each seam

Write `N_βγ = ∏_c (a_c + β k_c X + γ)` and `Q_βγ = ∏_c (a_c + β S_σc + γ)`, `gate` for the
prepared gate residual with `PI(x)`, `perm = Z · N_βγ − Z(ωX) · Q_βγ` and `bnd = L₀ · (Z − 1)`.
"Vanishes on `H`" is `ZeroOn H` (`Data/Polynomial/FiniteDomainQuotient.lean:34`).

| After | Statement; oracles | Claim passed on (language) | Honest relation adds |
|---|---|---|---|
| input | `x`; none | some wire table satisfies the prepared circuit with public input `x` (`∃ a, wireRelation ix (x, ()) a`) | the witness `a` |
| line 1 | `x`; `a` | `gate` vanishes on `H` and the copy constraints hold (`wireLanguage`) | nothing |
| line 2 | `(x, (β, γ))`; `a` | `gate` vanishes on `H` and `∏_H N_βγ = ∏_H Q_βγ` | no factor `a_c(h) + β S_σc(h) + γ` is zero on `H` |
| line 3 | `(x, (β, γ))`; `a`, `Z` | `gate` vanishes on `H`, `Z(1) = 1`, and `perm` vanishes on `H` | nothing |
| line 4 | `((x, (β, γ)), α)`; `a`, `Z` | `B = gate + α perm + α² bnd` vanishes on `H` | nothing |
| line 5, after `t` | the same; `a`, `Z`, `t` | `B = t · (X ^ N − 1)` as polynomials | nothing |
| line 5, end | `()`; none | the check `"quotient"` passed; the language is `Set.univ` | nothing |

After line 3, `Z(1) = 1` and `bnd` vanishing on `H` are the same claim
(`vanishes_boundaryResidual_iff`, `Accumulator/Residual.lean:38`). The line-3 claim is therefore
the claim that `gate`, `perm` and `bnd` all vanish on `H`, which is the input language of the power
batch (section 4.4).

### 3.2 What each seam needs

| Seam | Honest handoff | Soundness implication |
|---|---|---|
| line 1 | the honest message is the witness `a` | the claim after line 1 is the input claim read from the first oracle message |
| line 2 | copy consistency makes the products agree for every pair; outside the zero-factor event the denominators are nonzero | a failed gate stays failed; if the copies fail but the products agree, the labeled fingerprint is zero at `(β, γ)`, and the wires were fixed before the draw |
| line 3 | equal products and nonzero denominators give the normalized ratio-prefix accumulator | `perm` and `bnd` vanishing give the product equality without division; no challenge is drawn |
| line 4 | if all three residuals vanish on `H`, then `B` vanishes on `H` for every `α` | if some residual fails at a point of `H`, the batch at that point is a nonzero polynomial of degree at most two in `α` |
| line 5 | `B` vanishing makes `X ^ N − 1` divide `B`, and monic division gives `t` of degree less than `3N − 3` | if `B` fails on `H`, every `t` leaves a nonzero difference of degree at most `4 (N − 1)`, which vanishes at `ζ` with probability at most `4 (N − 1) / \|F\|` |

### 3.3 A test that tells the two signs apart

The two recurrence signs have the same vanishing claim on `H`, but the batches differ off `H`. A
prover that builds `t` with one sign and a verifier that checks with the other reject honest runs.
The test of PR 4 evaluates `plonkBatch` at a point off `H` where the signs disagree. Take `F₁₃`,
`N = 2`, `ω = −1`, zero wires and zero selectors, coset multipliers `1, 2, 3`, and a permutation
that swaps the two rows within the left column and within the right column. At
`(β, γ, α, ζ) = (1, 4, 1, 2)` the denominators are nonzero on `H`, `perm` is `1` at `ζ` and the
boundary term is `10`. The batch is `11`. The legacy sign gives `−1` and `9`. The example comes
from the design review.

## 4. Stage contracts

Each stage below states its statements, oracle bundles, languages and honest relations, and the
hypotheses its theorems take. All stages after line 1 have witness `Unit`: the prover computes
every message from the oracle data. A witness relation is therefore a language paired with `()`.

`H` is `rootsOfUnityPoints ω N`, the `Finset` of the powers `ω ^ i` for `i < N` (moved from
`Plonk/Batch/Data.lean:26`, section 10.3). Every generic stage takes `ω`, `hω : IsPrimitiveRoot ω N`
and `hN : 0 < N`. Over an infinite field an element of infinite order satisfies
`IsPrimitiveRoot ω 0`, and with `N = 0` the empty power list and `X ^ 0 − 1 = 0` would make the
zero test accept a false claim. `0 < N` rules this out.

### 4.1 `SubgroupCheck.Residual`

`ArkLib/ProofSystem/SubgroupCheck/Residual.lean`. A residual pairs an executable polynomial of
bounded degree with a verifier program that evaluates it, modelled on the Sum-check summand of D14:

```lean
/-- A polynomial of degree at most `d`, read from the statement and the oracle data, with a
verifier program that computes its value at a point from oracle queries and makes no checks. -/
structure Residual (F : Type) [Field F] [DecidableEq F] (Stmt : Type) (In : OracleBundle)
    (d : ℕ) where
  poly : Stmt → In.Data → F<(d + 1)
  evalAt : Stmt → F → VerifierComp (.base In) F
  eval_evalAt : ∀ s o z, (evalAt s z).eval o = ([], (poly s o).1.eval z)

/-- The claims whose polynomial vanishes on `H`. -/
def Residual.language (P : Residual F Stmt In d) (H : Finset F) : Set (Stmt × In.Data) :=
  {q | ZeroOn H (P.poly q.1 q.2).1.toPoly}
```

### 4.2 `copyFingerprint` (PLONK-specific)

`ArkLib/ProofSystem/Plonk/Choreo/Fingerprint.lean`.

- **Statements.** In: `Fin ℓ → F`. Out: `(Fin ℓ → F) × (F × F)`.
- **Bundles.** In and out: `WireBundle ix := OracleBundle.empty.sum (OracleBundle.of (Wires ix)
  (wireInterface ix))`, the bundle that `attachWitness` produces.
- **Moves.** One challenge `(β, γ) : F × F`.
- **Languages.** In: `wireLanguage ix`, the claims `(x, ((), a))` with `wireRelation ix (x, ()) a`.
  Out: `(accumulatorFactors ix).inLanguage H` (section 4.3), the claims where `gate` vanishes on
  `H` and the products agree.
- **Honest relations.** In: `wireLanguage ix` with `()`. Out: the output language with nonzero
  denominators on `H`.
- **Completeness.** `copyFingerprint_completeOutside`: complete outside the bad event
  `BadChallenge ix.domain a σ β γ` (`Accumulator/Basic.lean:165`), a zero factor of the
  denominator. The bound is `3N / |F|` for any fixed wires (`prob_badChallenge_le`, `:180`).
- **Soundness.** `copyFingerprint_rbrSoundness`, error `(3N − 1) / |F|` at `(β, γ)`. The bad event
  is that the copy constraints fail but the products agree (`prob_fingerprint_eq_zero_le`,
  `Relation/PermutationFingerprint.lean:55`, with `accumulator_products_sub_eq_fingerprint`,
  `Accumulator/Basic.lean:58`). The fingerprint identifies the wiring through the injective labels
  (`label_injective`, `Encoding/Domain.lean:135`) and the permutation of `ix.prepared`.

### 4.3 `SubgroupCheck.grandProduct`

`ArkLib/ProofSystem/SubgroupCheck/GrandProduct.lean`. The data of the stage:

```lean
/-- A grand-product claim: an executable numerator and denominator of bounded degree, read from
the statement and the oracle data, and a frame claim that the stage passes on unchanged. -/
structure GrandProduct (F : Type) [Field F] [DecidableEq F] (Stmt : Type) (In : OracleBundle)
    (dN dQ : ℕ) where
  num : Stmt → In.Data → F<(dN + 1)
  den : Stmt → In.Data → F<(dQ + 1)
  frame : Set (Stmt × In.Data)
```

- **Statements.** In and out: `Stmt`.
- **Bundles.** In: `In`. Out: `In.sum (OracleBundle.of F<N degreeLTInterface)`.
- **Moves.** One oracle message `Z : F<N`, the totalized honest accumulator
  `Computable.honestAccumulator ω hω num den` (`Accumulator/Computable.lean:51`), with its degree
  bound from `honestAccumulator_mem_degreeLT` (`:67`).
- **Languages.** In: `G.inLanguage H`, the claims in `G.frame` with `∏_H num = ∏_H den`. Out:
  `G.outLanguage H`, the claims `(s, (o, Z))` with `(s, o) ∈ G.frame`, `Z(1) = 1` and
  `ZeroOn H (permResidual ω num den Z)`. Normalization is part of the output: the recurrence alone
  holds for `Z = 0` and any products.
- **Honest relations.** In: `G.inLanguage H` with nonzero `den` on `H`. Out: `G.outLanguage H`.
- **Hypotheses.** `hω`, `hN : 0 < N`.
- **Output degrees.** `perm` has degree at most `(N − 1) + max dN dQ`, and `bnd` at most
  `2 (N − 1)` (`degree_boundaryResidual_le`, `Accumulator/Residual.lean:81`). PLONK has
  `dN = dQ = 3 (N − 1)`, which gives `4 (N − 1)`.
- **Completeness.** `grandProduct_perfectlyComplete`, from `honestAccumulator_relation`
  (`Accumulator/Basic.lean:138`), which needs nonzero denominators and `0 < N`.
- **Soundness.** `grandProduct_rbrSoundness`, error `0`. No challenge is drawn. When the products
  differ, no `Z` with `Z(1) = 1` satisfies the recurrence: both endpoints of the telescoping product
  use `Z(1) = 1` (`accumulator_products_eq`, `:97`).

`permResidual ω N Q Z := −recurrenceResidual ω N Q Z`, executable as
`Computable.permResidual := −Computable.recurrenceResidual`. Its lemmas follow from the legacy ones
through negation: `ZeroOn` is invariant under negation and `natDegree_neg` keeps the degree.

### 4.4 `SubgroupCheck.powerBatch`

`ArkLib/ProofSystem/SubgroupCheck/PowerBatch.lean`. The stage takes a family of `k` polynomials and
one evaluator for their power batch:

```lean
def powerBatch (polys : Fin k → Stmt → In.Data → F<(d + 1))
    (B : Residual F (Stmt × F) In d)
    (hB : ∀ s α o, (B.poly (s, α) o).1.toPoly = ∑ i, α ^ (i : ℕ) • ((polys i s o).1.toPoly)) :
    Stmt → Choreo .oracle (.base In) In Unit Unit (Stmt × F) (OracleProtocol.challenge F .done)
```

- **Statements.** In: `Stmt`. Out: `Stmt × F`.
- **Bundles.** In and out: `In`.
- **Moves.** One challenge `α : F`.
- **Languages.** In: the claims where every `polys i` vanishes on `H`. Out: `B.language H`.
- **Honest relations.** The languages with `()`.
- **Completeness.** `powerBatch_perfectlyComplete`.
- **Soundness.** `powerBatch_rbrSoundness`, error `(k − 1) / |F|` at `α`. With a false input, fix a
  point of `H` where some `polys i` is nonzero. The batch there is a nonzero polynomial of degree at
  most `k − 1` in `α`. The proof uses `prob_zeroOn_generatorBatch_le`
  (`Data/Polynomial/GeneratorBatch.lean:96`) with `powerBatchGenerator` and
  `prob_dotProduct_powerBatchGenerator_eq_zero_le` (`Data/CodingTheory/ProximityGenerator/ZeroEvading.lean:43`).
  For `k = 0` there is no false input.

`Residual.ofPowerBatch R` builds a default `B` from `k` residuals `R`. Its evaluator runs the `k`
evaluators in turn and may repeat queries. PLONK passes `plonkResiduals ix := ![gate, perm, bnd]`
and its own `plonkBatch ix`, whose evaluator is `plonkEval ix` (section 2.4). The executable
polynomial of `plonkBatch` is `GeneratorBatch.batch` (`Data/Polynomial/GeneratorBatch.lean:160`)
of the three residuals, and `batch_toPoly` (`:168`) gives `hB`.

### 4.5 `SubgroupCheck.zeroTest`

`ArkLib/ProofSystem/SubgroupCheck/ZeroTest.lean`. The quotient test of GWZC19 Lemma 4.5 for the
subgroup `H`, for a residual `P : Residual F Stmt In d`.

- **Statements.** In: `Stmt`. Out: `Unit`.
- **Bundles.** In: `In`. Inside the block: `In.sum (OracleBundle.of F<(d + 1 − N) _)`. Out:
  `OracleBundle.empty`.
- **Moves.** The oracle message `t := P.quotient s o`, the challenge `ζ : F`, the evaluator
  `P.evalAt s ζ` moved by `mapBundle`, the query `t(ζ)` and the check `"quotient"`.
- **Honest prover.** `t` is the monic division of `P` by `X ^ N − 1`, through
  `FiniteDomainQuotient.quotient` (`Data/Polynomial/FiniteDomainQuotient.lean:149`) and the identity
  `nodal H = X ^ N − 1` (`nodal_eq`, moved from `Plonk/Quotient/Data.lean:30`, which needs
  `0 < N`). Its degree is at most `d − N`, which lies in `F<(d + 1 − N)`.
- **Languages.** In: `P.language H`. Out: `Set.univ` on `OracleVerifier.Output Unit OracleBundle.empty`.
  Acceptance is enforced by the check.
- **Honest relations.** The languages with `()`.
- **Hypotheses.** `hω`, `hN : 0 < N` and `hNd : N ≤ d`. PLONK has `d = 4 (N − 1)`, and `N ≤ d`
  follows from `2 ≤ N`. The case `d < N` is not needed and is not covered.
- **Completeness.** `zeroTest_perfectlyComplete`, from `quotient_identity` (`:158`).
- **Soundness.** `zeroTest_rbrSoundness`, error `d / |F|` at `ζ`. The prover move adds no error:
  when `P` does not vanish on `H`, no `t` makes `P = t (X ^ N − 1)`. The bad event at `ζ` is that
  the nonzero difference vanishes at `ζ` (`prob_eval_eq_mul_nodal_le`, `:97`, which takes
  `S.card ≤ d`, `natDegree f ≤ d` and `natDegree q ≤ d − S.card`; the degree of the difference is
  bounded by `natDegree_sub_mul_nodal_le`, `:84`).

### 4.6 The seams of PLONK

Two seams join a generic language to a PLONK-specific one. PLONK proves each as a set equality and
rewrites with it before `rbrSoundness_bind`:

- `copyFingerprint_outLanguage`: the output language of line 2 is
  `(accumulatorFactors ix).inLanguage H`, by definition of `accumulatorFactors ix`, whose frame is
  `gate` vanishing on `H`.
- `grandProduct_outLanguage_eq`: `(accumulatorFactors ix).outLanguage H` equals the input language
  of `(plonkResiduals ix).powerBatch`, by `vanishes_boundaryResidual_iff`.

Both sides of each seam use the same bundle definitions and the same association, including the
empty bundle inside `WireBundle ix`.

## 5. Reading the protocol back

`Plonk.Choreo.plonk_eq_bind` and `plonkAfterWitness_eq_bind` expand the block into `Choreo.bind` of
the five stages, by `rfl`, as `spartan_eq_bind` does (`Spartan/Choreo/Protocol.lean:165`).

`Plonk.Choreo.eval_plonk` gives the verifier's checks and output on a full transcript
`plonkTranscript a βγ Z α t ζ`. The list of checks is the single check `"quotient"`, written with
the oracle answers `a_c(ζ)`, `Z(ζ)`, `Z(ωζ)` and `t(ζ)` and the verifier's own values of the fixed
polynomials at `ζ`. The three terms appear in the paper's order and with the paper's sign: the gate
term, `α` times `perm`, and `α²` times the boundary term. The output is `()`. Spartan's
`eval_spartan` (`Spartan/Choreo/Protocol.lean:262–277`) is the precedent.

`Plonk.Choreo.eval_plonk_residuals` states the same check through the Mathlib polynomials: the
check holds exactly when `(gate + α perm + α² bnd).eval ζ = t.toPoly.eval ζ * (ζ ^ N − 1)`, with
the residuals built from the Mathlib views of the oracles.

The query count and order are not part of either theorem. The query-log test of section 2.4 checks
them.

## 6. Security statements

### 6.1 Relations

```lean
/-- The input relation: the wire polynomials satisfy the prepared circuit with public input `x`. -/
def wireRelation (ix : Index F) (q : (Fin ix.ℓ → F) × OracleBundle.empty.Data)
    (a : Wires ix) : Prop :=
  PolynomialRelation ix.domain ix.cs ix.hℓ q.1 (fun c => (a c).toPoly)

/-- The claims after line 1: the sent wire table satisfies the input relation. -/
def wireLanguage (ix : Index F) : Set ((Fin ix.ℓ → F) × (WireBundle ix).Data) :=
  {q | wireRelation ix (q.1, ()) q.2.2}
```

`wireLanguage` holds exactly when `wireRelation` holds for the sent table. This is the pointwise
hypothesis `hL` of `attachWitness_bind_extractAlong` (`AttachWitness.lean:178`): membership of
`(x, ((), a))` in `wireLanguage ix` gives `wireRelation ix (x, ()) a`, by definition.

### 6.2 Theorems

```lean
variable [Fintype F] [SampleableType F] (ix : Index F)

theorem plonk_completeness :
    (Choreo.oracleReduction (plonk ix)).completeness
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocol ix)⟩)
      {q | wireRelation ix q.1 q.2} Set.univ
      ((((3 * ix.N : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

theorem plonk_rbrSoundness :
    (Choreo.oracleVerifier (plonk ix)).rbrSoundness {q | ∃ a, wireRelation ix q a} Set.univ
      ⟨Choreo.uniformDraw (plonkProtocol ix)⟩ (plonkError ix)

theorem plonk_soundness :
    (Choreo.oracleVerifier (plonk ix)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocol ix)⟩)
      {q | ∃ a, wireRelation ix q a} Set.univ
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

theorem plonk_rbrKnowledgeSoundness :
    (Choreo.oracleVerifier (plonk ix)).rbrKnowledgeSoundnessOfNodes (wireRelation ix)
      (fun _ _ out (_ : Unit) => out ∈ Set.univ) ⟨Choreo.uniformDraw (plonkProtocol ix)⟩
      (plonkError ix)

theorem plonk_extractAlong :
    ∃ K : KnowledgeStateFunction oracleRoles (plonkProtocol ix)
        ((Fin ix.ℓ → F) × OracleBundle.empty.Data) (fun _ _ => Unit) (fun _ => Wires ix)
        (wireRelation ix)
        (fun stmt tr _ => (Choreo.oracleVerifier (plonk ix)).validAcceptance stmt tr
          {out | out ∈ Set.univ}),
      K.LocallyBoundedOfNodes ⟨Choreo.uniformDraw (plonkProtocol ix)⟩ (plonkError ix) ∧
      ∀ stmt tr, K.extractAlong stmt tr () = some tr.1

theorem plonk_knowledgeSoundnessWith :
    (Choreo.oracleVerifier (plonk ix)).classicalKnowledgeSoundnessWith
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocol ix)⟩)
      {q | wireRelation ix q.1 q.2} plonkOutputRelation plonkDecoder (plonkExtractor ix)
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

theorem plonk_knowledgeSoundness :
    (Choreo.oracleVerifier (plonk ix)).classicalKnowledgeSoundness
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocol ix)⟩)
      {q | wireRelation ix q.1 q.2} plonkOutputRelation plonkDecoder
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)
```

### 6.3 The extractor, the decoder and the output relation

The extractor is a definition, not the projection of an existential:

```lean
/-- The straight-line extractor of PLONK: it returns the wire polynomials of line 1 and draws no
coins. -/
def plonkExtractor (ix : Index F) :
    Extractor.OracleStraightLine (plonkProtocol ix) ((Fin ix.ℓ → F) × OracleBundle.empty.Data)
      (Wires ix) (fun _ => Unit) :=
  fun _ tr _ => OptionT.mk (pure (some tr.1))

/-- The output decoder of PLONK: no claim, and the output witness `()` for every accepted
output. -/
def plonkDecoder : Extractor.OutputDecoder (roles := oracleRoles) (protocol := plonkProtocol ix)
    (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit)
    (OracleVerifier.Output Unit OracleBundle.empty) Unit where
  claim _ _ := none
  witness _ _ _ := some ()
  convert _ _ _ := ()

/-- The output relation of PLONK: every output pair. Acceptance is the verifier's check. -/
def plonkOutputRelation : Set (OracleVerifier.Output Unit OracleBundle.empty × Unit) := Set.univ
```

`plonkDecoder` returns `some ()` on every acceptance, and `plonkOutputRelation` contains the sole
output pair. The knowledge statement therefore covers every accepted proof. A decoder that returns
`none` would drop every acceptance from the knowledge game. The test decoder `unitDecoder`
(`ArkLibTest/Interactive/Choreo/Extraction.lean:67–75`) has the same shape.

The proof of `plonk_knowledgeSoundnessWith` opens the existential and rewrites:

1. Obtain `K`, its local bound and its extractor equation from `plonk_extractAlong`.
2. Apply `OracleVerifier.classicalKnowledgeSoundnessWith_of_rbrKnowledgeSoundness`
   (`Security/Implications/KnowledgeSoundness.lean:584`) to `K`, `plonkDecoder` and the decoder
   `plonkDecode := fun _ _ _ => some ()`. Its premise `hrel` holds with `d := ()`. The result has
   the extractor `K.oracleStraightLineExtractor plonkDecode` (`:554`) and the error
   `⨆ path, ∑ c ∈ challengeNodesOn oracleRoles (plonkProtocol ix) path, plonkError ix c`.
3. Rewrite the extractor. `K.oracleStraightLineExtractor plonkDecode stmt tr ()` is
   `OptionT.mk (pure ((some ()).bind (K.extractAlong stmt tr)))`, which is
   `OptionT.mk (pure (some tr.1))` by the extractor equation. By function extensionality it equals
   `plonkExtractor ix`.
4. Bound the error by `(7N − 3) / |F|` with `sum_plonkError_le` and
   `AdversaryModel.knowledgeSoundnessWith_mono` (`:340`).

`plonk_knowledgeSoundness` follows by exhibiting `plonkExtractor ix`.

The Choreo wrapper `Choreo.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness`
(`Choreo/Extraction.lean:79`) gives `k • e` for a uniform node bound `e` and a path count `k`. Here
`k = 3`, and the least uniform bound gives `15 / |F|` at `N = 2` and `12 (N − 1) / |F|` for `N ≥ 3`,
against the exact `(7N − 3) / |F|` (`11 / |F|` at `N = 2`). The port uses the explicit-state
theorem to keep the exact sum.

### 6.4 Errors

`plonkError ix` charges each challenge node the error of its stage:

| Challenge | Error | Bad event | Stage theorem | Legacy |
|---|---|---|---|---|
| `(β, γ)` | `(3N − 1) / \|F\|` | the copy constraints fail, but `∏_H N_βγ = ∏_H Q_βγ` | `copyFingerprint_rbrSoundness` | grand-product stage, `(3n − 1) / \|F\|` |
| `α` | `2 / \|F\|` | `gate`, `perm` or `bnd` does not vanish on `H`, but `B` does | `powerBatch_rbrSoundness` at `k = 3` | batch stage, `2 / \|F\|` |
| `ζ` | `4 (N − 1) / \|F\|` | `B ≠ t (X ^ N − 1)`, but the two agree at `ζ` | `zeroTest_rbrSoundness` at `d = 4 (N − 1)` | quotient stage, `4 (n − 1) / \|F\|` |

Lines 1 and 3 draw no challenge and add no error. Along every path the errors sum to
`(7N − 3) / |F|` (`sum_plonkError_le`, from `Assembly.error_sum`, `Assembly/Data.lean:23`). The
legacy `n` is the full domain size, here `N`. `Choreo.rbrSoundness_bind` (`Choreo/Soundness.lean:108`)
composes the samplers and node errors with `combineDraw`. `uniformDraw_append` (`Choreo/Draw.lean:254`)
gives the sampler equation, and `soundness_of_rbrSoundness_le` (`Choreo/Soundness.lean:346`) sums
along paths. The errors are defined into `ℝ≥0∞`, and the legacy arithmetic is transported with the
cardinality of `F`.

The completeness error is `3N / |F|`, charged at the `(β, γ)` node only. For fixed wires and `β`,
each of the `3N` affine factors `a_c(h) + β S_σc(h) + γ` excludes one value of `γ`.

### 6.5 Circuit endpoints

The circuit relation `Plonk.relation ix.cs ix.ℓ ix.hℓ` has witness `Fin (m − ℓ) → F`. Two
executable adapters connect it to the wire relation:

```lean
/-- The honest prover's input: interpolate the wire columns of a circuit witness. -/
def honestWireTable (ix : Index F) (x : Fin ix.ℓ → F) (z : Fin (ix.m - ix.ℓ) → F) : Wires ix :=
  honestWires ix.domain (by have := ix.two_le; omega) ix.cs ix.hℓ x z

/-- The extractor's output: decode a circuit witness from extracted wires. -/
def circuitWitness (ix : Index F) (x : Fin ix.ℓ → F) (a : Wires ix) : Fin (ix.m - ix.ℓ) → F :=
  circuitExtractor ix.domain ix.cs ix.hℓ x a
```

`honestWires` (`Assembly/Data.lean:118`) and `circuitExtractor` (`:68`) are executable already.
After PR 1 their carrier is `F<N`.

- `plonk_completeness_circuit`: for `(x, z)` in the circuit relation, `honestWireTable ix x z` is in
  `wireRelation` (`inputRelation_honestWires`, `:144`), and `plonk_completeness` applies.
- `plonk_knowledgeSoundness_circuit`: the extractor
  `fun stmt tr out => (plonkExtractor ix stmt tr out).map (circuitWitness ix stmt.1)` returns a
  circuit witness whenever `plonkExtractor` returns wires in `wireRelation`
  (`relation_circuitExtractor`, `:105`). It is computable and draws no coins.

The legacy circuit section also has a round-by-round knowledge endpoint,
`Plonk.Assembly.Circuit.oracleVerifier_rbrKnowledgeSoundnessWith`. The blueprint is its only client
(`blueprint/src/proof_systems/plonk.tex:81–83`). PR 6 repoints that entry to
`plonk_rbrKnowledgeSoundness` with the circuit witness map, and states the changed claim.

## 7. Strengthenings beyond the paper

The port proves what the legacy development proves. The items below are stronger than the paper's
statements. Each costs little, and the table says what.

| Strengthening | Paper | Port | Cost | Legacy has it |
|---|---|---|---|---|
| Quotient degree | `deg t < 3N` (Corollary 7.2), error `(4N − 1) / \|F\|` at `ζ` | `deg t < 3N − 3`, error `4 (N − 1) / \|F\|` | none: `residualDegree` (`GrandProduct/Data.lean:38`) already bounds the batch | yes |
| Batching error | `k / \|F\|` (Claim 4.6, part 2) | `(k − 1) / \|F\|` | none: the existing generator bound gives it | yes, at `k = 3` |
| Per-node knowledge error | knowledge soundness with a uniform bound | the exact sum `(7N − 3) / \|F\|` instead of `12 (N − 1) / \|F\|` | one rewrite of the named extractor and one monotonicity step (section 6.3) | yes, with a different extractor |
| Round-by-round soundness and knowledge | soundness only | round-by-round soundness and round-by-round knowledge soundness with per-node errors | none: the stage proofs are round by round | yes |
| Named computable extractor | existence | `plonkExtractor` returns `tr.1`, and the circuit extractor is executable | the adapters of section 6.5 | partly: `circuitExtractor` is executable |
| Query schedule | one evaluation per polynomial | exactly six queries, in a fixed order, checked by a query-log test | one test in PR 4 | no: the legacy verifier queried virtual oracles |
| Completeness bound | the prover aborts (footnote 9) | the totalized prover, with failure at most `3N / \|F\|` from an explicit bad event | `CompleteOutside` (section 8.1), which other grand-product arguments reuse | the same error, without the bad-event API |

## 8. Proof plumbing

### 8.1 Completeness with an error

`Choreo.PerfectlyComplete` (`Choreo/Completeness.lean:252`) quantifies over the support of the
honest joint run. It cannot state completeness with an error, and its module docstring (`:55`)
records the gap. PLONK needs it. The record keeps the paper's verifier and proves completeness
outside a bad event at the `(β, γ)` challenge.

**The honest prover is totalized.** The paper's prover aborts when a denominator factor is zero
(GWZC19 section 5.1, footnote 9). The port's prover never aborts. It computes `Z` with totalized
field division, `x / 0 = 0` (`Accumulator/Computable.lean:51–55`). A zero denominator makes the
paper's ratio construction undefined, but a normalized `Z` in multiplication form can still exist:
if `N_βγ = Q_βγ`, then `Z = 1` works even at zeros. The completeness theorem claims acceptance only
outside the bad event, and its bound `3N / |F|` is an upper bound on failure. Some challenges in the
bad event can still lead to acceptance.

**The new definitions.** `ArkLib/Interactive/Choreo/CompletenessError.lean`, in oracle mode:

```lean
/-- **Completeness outside bad events.** For every input `(stmt, w) ∈ relIn`, every possible
outcome of the joint run whose transcript avoids the bad events `bad stmt` accepts the prover's
output claim, and that claim with the prover's final state lies in `relOut`. The bad events read
only the input claim and the transcript, not the prover's private state. -/
def Choreo.CompleteOutside {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocol}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : Set ((StmtIn × In.Data) × P)) (relOut : Set ((StmtOut × Out.Data) × Q))
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p) : Prop :=
  ∀ stmt w, (stmt, w) ∈ relIn → ∀ obs ∈ support (jointRun s stmt.1 stmt.2 w),
    ¬ (bad stmt).Occurs obs.1 → obs.2.2 = some obs.2.1.1 ∧ obs.2.1 ∈ relOut

/-- The claim that `Choreo.eval` recovers from a transcript: the output statement and the output
oracle data. -/
def Choreo.evalClaim (s : Choreo m c Out P Q StmtOut p) (d : c.bundle.Data)
    (tr : Generic.Transcript m.roles p) : StmtOut × Out.Data :=
  ((s.eval d tr).2.1, (s.eval d tr).2.2)

theorem Choreo.CompleteOutside.completeness (h : CompleteOutside s relIn relOut bad)
    (hb : ∀ stmt w, (stmt, w) ∈ relIn → (bad stmt).Bounded draw ε) :
    (oracleReduction s).completeness (.ofStateless ⟨draw⟩) relIn relOut
      (⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, ε c)

theorem Choreo.PerfectlyComplete.completeOutside (h : PerfectlyComplete s relIn relOut) :
    CompleteOutside s relIn relOut (fun _ => BadEventTree.none p)

theorem Choreo.CompleteOutside.bind (h₁ : CompleteOutside s₁ relIn relMid bad₁)
    (h₂ : CompleteOutside s₂ relMid relOut bad₂) :
    CompleteOutside (fun x => (s₁ x).bind s₂) relIn relOut
      (fun q => (bad₁ q).append fun tr₁ => bad₂ (Choreo.evalClaim (s₁ q.1) q.2 tr₁))
```

**Appending bad events.** `Security/RoundByRound/BadEvents.lean` gains two constructions. Both are
generic in the roles:

```lean
/-- No challenge is bad. -/
def BadEventTree.none (p : FreeM P Unit) : BadEventTree roles p

/-- The bad events of `b₁`, followed by the bad events `b₂ tr₁` of the suffix, which may depend on
the whole prefix transcript `tr₁`. -/
def BadEventTree.append {p₁ : FreeM P Unit} {p₂ : Path p₁ → FreeM P Unit}
    (b₁ : BadEventTree roles p₁)
    (b₂ : (tr₁ : Generic.Transcript roles p₁) → BadEventTree roles (p₂ tr₁.path)) :
    BadEventTree roles (FreeM.append p₁ p₂)
```

Their laws:

- `occurs_none : ¬ (BadEventTree.none p).Occurs tr` and
  `bounded_none : (BadEventTree.none p).Bounded draw 0`.
- `occurs_append`: `(b₁.append b₂).Occurs (Generic.Transcript.append p₁ p₂ tr₁ tr₂) ↔
  b₁.Occurs tr₁ ∨ (b₂ tr₁).Occurs tr₂`, with `Generic.Transcript.append` and `split`
  (`Interactive/Transcript.lean:98`, `:105`, `split_append` at `:127`).
- `bounded_append`: if `b₁.Bounded draw₁ ε₁` and `(b₂ tr₁).Bounded (draw₂ tr₁.path) (ε₂ tr₁.path)`
  for every `tr₁` on which `b₁` does not occur, then `(b₁.append b₂).Bounded
  (combineDraw roles p₁ p₂ draw₁ draw₂) (combineDraw (m := fun _ => ℝ≥0∞) roles p₁ p₂ ε₁ ε₂)`.

`CompleteOutside.bind` indexes the suffix events by the prefix transcript through the claim that
prefix evaluation recovers, `Choreo.evalClaim (s₁ q.1) q.2 tr₁`. This is sound because the suffix
events in `CompleteOutside` depend only on the input claim. A family of suffix events that depends
on the prover's private state cannot be indexed this way. For example, let a prefix privately sample
a bit and pass it to the suffix without a move, let the suffix declare its next challenge bad when it
equals that bit, and let the honest prover send an equality flag that the verifier checks. Each
suffix has error `1/2`, but a transcript-only family that covers both private bits flags both
challenges and has error `1`. The API excludes such families: `bad` takes the claim, not the
witness. PLONK needs only the claim after the wire send, which contains the wires as oracle data.

**Proof of `bind`.** It follows `PerfectlyComplete.bindPath` (`Choreo/Completeness.lean:276`) with
two new lemmas, proved by the same induction on `s₁`:

- `support_jointRunAux_bindPath_append`: the support split of `support_jointRunAux_bindPath`
  (`:167`), which also gives `obs.1 = Generic.Transcript.append p₁ p₂ o₁.1 o₂.1`. The existing
  lemma gives only `obs.2 = o₂.2`, and `occurs_append` needs the transcript.
- `jointRunAux_claim_eq_evalClaim`: for every possible outcome `o` of a joint run, the prover's
  output claim `o.2.1.1` is `Choreo.evalClaim` of the script on `o.1`. The verifier code at the leaf
  computes the claim in both, which makes the proof a case split on the script.

**Proof of `completeness`.** It bounds the probability of failure by the probability that a bad
event occurs on the run:

1. `oracleReduction_runOutcome_eq_jointRun` (`Choreo/Projection.lean:668`) writes the reduction's
   run as the joint run, as `oracleReduction_completeness_of_jointRun` (`:687`) does for perfect
   completeness.
2. On the support, `h` gives that an unsuccessful outcome has a transcript on which a bad event
   occurs.
3. `prEvent_run_le` (`Security/Implications/RoundByRound.lean:661`) bounds the probability that a
   bad event occurs on the run of any prover under the sampler by the path sum of `ε`. The honest
   prover is one such prover.
4. The run has total mass one. The completeness definition (`Security/Completeness.lean:79`) is a
   lower bound `1 − ε` on success, which follows from the failure bound. `completeness_mono`
   (`:90`) adjusts the error.

**PLONK's bad events.** Lines 1, 3, 4 and 5 are perfectly complete and enter through
`PerfectlyComplete.completeOutside` with `BadEventTree.none`. Line 2 has the bad event
`BadChallenge` at its single challenge. Its bound `3N / |F|` holds for any fixed wires, which
`Bounded` needs: it quantifies over every prefix, honest or not. The path sum is `3N / |F|`.

### 8.2 Proof map

**Completeness.**

| After line | Claim | Honest relation | Stage theorem |
|---|---|---|---|
| 1 | the wires satisfy the circuit | `wireLanguage` | `attachWitness_perfectlyComplete` (`AttachWitness.lean:100`) |
| 2 | `gate` vanishes, the products agree, no denominator factor is zero | outside `BadChallenge` | `copyFingerprint_completeOutside` |
| 3 | `gate` vanishes, `Z(1) = 1`, `perm` vanishes | `(accumulatorFactors ix).outLanguage H` | `grandProduct_perfectlyComplete` |
| 4 | `B` vanishes on `H` | `(plonkBatch ix).language H` | `powerBatch_perfectlyComplete` |
| 5 | the check holds | `Set.univ` | `zeroTest_perfectlyComplete` |

`CompleteOutside.bind` composes the stages, and `CompleteOutside.completeness` gives
`plonk_completeness`.

**Round-by-round soundness.** Each stage after line 1 has a round-by-round soundness theorem from
its bad events (`oracleVerifier_rbrSoundness_of_badEvents`, `Security/Implications/BadEvents.lean:147`)
between the claims of the seam table. `rbrSoundness_bind` composes lines 2 to 5 into
`plonkAfterWitness_rbrSoundness`, with the two set equalities of section 4.6 at the seams.
`attachWitness_rbrSoundness` (`AttachWitness.lean:149`) adds line 1.
`soundness_of_rbrSoundness_le` and `sum_plonkError_le` give `plonk_soundness`.

**Knowledge.** `attachWitness_bind_extractAlong` (`AttachWitness.lean:178`) applied to
`plonkAfterWitness_rbrSoundness` and the pointwise `hL` of section 6.1 gives `plonk_extractAlong`.
`plonk_rbrKnowledgeSoundness` forgets the extractor equation. Section 6.3 gives the straight-line
theorems.

## 9. Polynomial oracles of bounded degree

In GWZC19's model the trusted party accepts only `f ∈ F_{<d}[X]` (Definition 4.1). The bound is part
of the oracle's type, and the verifier never checks it. Soundness needs it: without it, the identity
at `ζ` has no error bound.

The existing instances `instPolynomialDegreeLE` and `instPolynomialDegreeLT`
(`ArkLib/Relation/OracleInterface.lean:252`, `:259`) are on Mathlib's `Polynomial`, whose arithmetic
is noncomputable. The port uses CompPoly's carrier `↥(CPolynomial.degreeLT (R := F) d)`
(`CompPoly/Univariate/Linear.lean:55`), which already has membership and size lemmas
(`mem_degreeLT`, `:64`; `mem_degreeLT_iff_size_le`, `:69`), the zero polynomial at every cutoff
(`zero_mem_degreeLT`, `:78`), a module structure (`:229`), a finite enumeration (`:138`), the
coefficient equivalence `degreeLTEquiv` (`ToPoly/Degree.lean:145`) with `degreeLTEquiv_toPoly`
(`:169`), and quantifier transport to Mathlib (`:212–245`).

### 9.1 What goes to CompPoly (PR 0)

I checked CompPoly `main` at `86af59e4b5`, which is the ArkLib pin. None of the following exists
there. They go in a new file `CompPoly/Univariate/DegreeLT.lean`:

| Declaration | Content | Built from |
|---|---|---|
| `CPolynomial.DegreeLT R n` | a reducible short name for `↥(degreeLT (R := R) n)`; the existing instances apply through it | `Linear.lean:55` |
| `DegreeLT.toPoly` | the Mathlib view `DegreeLT R n → Polynomial.degreeLT R n` (noncomputable, for proofs) | `degreeLT_toPoly` (`ToPoly/Impl.lean:226`) |
| `DegreeLT.coe_toPoly` | `(p.toPoly : R[X]) = p.1.toPoly` | definition |
| `DegreeLT.toPoly_injective`, `DegreeLT.toPoly_surjective` | the view is a bijection | `toPoly_inj` (`ToPoly/Core.lean:271`), `exists_degreeLT_toPoly_iff` (`ToPoly/Degree.lean:212`) |
| `DegreeLT.eval_eq_eval_toPoly` | `p.1.eval z = (p.toPoly : R[X]).eval z` | `eval_toPoly` (`ToPoly/Impl.lean:61`) |
| `neg_mem_degreeLT`, `sub_mem_degreeLT`, `mul_mem_degreeLT` | closure under negation and subtraction, and `p * q ∈ degreeLT (m + n − 1)` | `degreeLT_toPoly` and Mathlib |
| `CLagrange.interpolate_mem_degreeLT`, `CLagrange.eval_interpolate_at_node` | an interpolant on `s` with injective nodes has degree less than `s.card` and takes the given values | `cinterpolate_eq_interpolate` (`Lagrange.lean:226`) and Mathlib's `Lagrange` |
| `DegreeLT.interpolate` | the interpolant as an element of `DegreeLT R s.card` | the two lemmas above |
| `divByMonic_mem_degreeLT` | for monic `q`, `p ∈ degreeLT (d + 1)` gives `p.divByMonic q ∈ degreeLT (d + 1 − q.natDegree)` | `divByMonic_toPoly_eq_divByMonic` (`DivisionCorrectness.lean:488`) and `Polynomial.natDegree_divByMonic` |
| `DegreeLT.divByMonic` | monic division into the carrier | the lemma above |

The cutoff `d + 1 − q.natDegree` is right in every case. When `q.natDegree ≤ d` it is
`d − q.natDegree + 1`. Otherwise the quotient is zero, which lies in `degreeLT 0`.

CompPoly also has a radix-two NTT domain, vanishing-polynomial code and fast interpolation
(`NTT/Domain.lean:29–43`, `Vanishing.lean:26`, `NTTFast/Interpolation.lean:60`). The port does not
need them: it uses Lagrange interpolation on an arbitrary-order subgroup, as the legacy development
does. A later performance PR can switch to them.

### 9.2 What stays in ArkLib (PR 1)

The `OracleInterface` class is ArkLib's, and the instance stays in ArkLib, in a new file
`ArkLib/Relation/OracleInterface/CPolynomial.lean`:

```lean
/-- A polynomial of degree less than `d` answers an evaluation query at `z` with its value,
computed by Horner's rule. -/
instance CPolynomial.DegreeLT.instOracleInterface : OracleInterface (CPolynomial.DegreeLT F d) where
  Query := F
  spec := F →ₒ F
  answer p z := CPolynomial.evalHorner z p.1

theorem CPolynomial.DegreeLT.answer_eq_eval (p : CPolynomial.DegreeLT F d) (z : F) :
    OracleInterface.answer p z = (p.toPoly : F[X]).eval z
```

The legacy carriers become abbreviations of the CompPoly carrier in the same PR:

- `GeneratorBatch.Poly d := CPolynomial.DegreeLT F d` (was `natDegree p.toPoly < d`,
  `Data/Polynomial/GeneratorBatch.lean:155`). **Cutoff change:** the old `Poly 0` is empty, and the
  new one contains `0`. The only operation that takes `Poly d` with a hypothesis on `d`, `batch`,
  requires `0 < d` (`:160`), and no caller uses `d = 0`.
- `FiniteDomainQuotient.Poly d := CPolynomial.DegreeLT F (d + 1)` (was `natDegree p.toPoly ≤ d`,
  `Data/Polynomial/FiniteDomainQuotient.lean:128`). The inclusive cutoff converts exactly through
  `d + 1`.

The two legacy instances `instance (d) : OracleInterface (Poly F d)` at
`ProofSystem/Component/GeneratorBatch.lean:30` and `ProofSystem/Component/QuotientZeroTest.lean:55`
are deleted in the same PR. The new instance answers the same values, and keeping them would give
two instances for the same type. PR 1 migrates every caller of the two carriers: the two clean
clients `Fri/Choreo/Batched/Completeness.lean` and `Data/CodingTheory/ReedSolomon/PowerAgreement.lean`,
the legacy components and the legacy PLONK modules. Their membership proofs change from
`natDegree` bounds to `degreeLT` membership through `degreeLT_toPoly`.

The wire oracle `Fin 3 → F<N` uses the product interface `instProdForall`
(`Relation/OracleInterface.lean:157`), which answers a query `(c, z)` with `a_c(z)`. The function
interface `instFunction` (`:107`) also matches this type. The block names the interface:
`wireInterface ix := instProdForall (fun _ : Fin 3 => F<N)`, used with `using`.

## 10. The legacy development

The legacy PLONK is in `ArkLib/ProofSystem/Plonk/`, with the circuit model in
`ArkLib/ProofSystem/ConstraintSystem/Plonk.lean` and shared lemmas in `ArkLib/Data/`. A module is
*clean* when its import closure contains no `ArkLib.OracleReduction`, `ArkLib.Interactive.Legacy`
or `ArkLib.ProofSystem.Component` module. I checked the transitive imports of every module.

### 10.1 Clean mathematics the port reuses

| Module | What the port takes from it |
|---|---|
| `ConstraintSystem/Plonk.lean` | `Gate`, `Selector`, `ConstraintSystem` (:116), `accepts` (:123), `CopyConstraintsSatisfied` (:190), `isPreparedFor` (:202), the circuit relation `relation cs ℓ hℓ` (:214) |
| `Plonk/Relation/Basic.lean` | `occurrences` (:26), `rowResidual` (:82), `occurrenceRelation` (:101) |
| `Plonk/Relation/Prepared.lean` | `prepare` (:108), `decodePrepared` (:183), `clearPublicConstants` (:212), `publicInputTerm` (:217) |
| `Plonk/Relation/PermutationFingerprint.lean` | `labelEmbedding` (:25), `copyConstraints_iff_fingerprint_eq_zero` (:44), `prob_fingerprint_eq_zero_le` (:55), `(3n − 1) / \|F\|` for a joint uniform `(β, γ)` |
| `Plonk/Encoding/Domain.lean` | `CosetLabels` (:74), `label_injective` (:135) |
| `Plonk/Encoding/Basic.lean` | the encoding polynomials, `preparedGatePolynomial` (:227), `PolynomialRelation` (:248), `relation_iff_polynomialRelation` (:280) |
| `Plonk/Encoding/Computable.lean` | `selectorPolynomials` (:49), `permutationPolynomials` (:63), `publicInputPolynomial` (:68), with `_toPoly` lemmas |
| `Plonk/Accumulator/Basic.lean` | `accumulatorNumerator` (:30), `accumulatorDenominator` (:35), `accumulator_products_sub_eq_fingerprint` (:58), `BadChallenge` (:165), `prob_badChallenge_le` (:180), `3n / \|F\|` |
| `Plonk/Accumulator/Residual.lean` | `degree_accumulatorNumerator_le` (:95), `degree_accumulatorDenominator_le` (:114), `degree_accumulatorRecurrenceResidual_le` (:133) |
| `Plonk/Accumulator/Computable.lean` | executable `accumulatorNumerator` (:27) and `accumulatorDenominator` (:32) |
| `Plonk/GrandProduct/Data.lean` | `residualDegree n = 4 (n − 1)` (:38), the executable residuals `gate` (:68), `recurrence` (:96), `boundary` (:118), with `eval_gate` (:135), `eval_recurrence` (:171), `eval_boundary` (:181) |
| `Plonk/Assembly/Data.lean` | `error_sum` (:23), `circuitExtractor` (:68), `inputRelation_iff_polynomialRelation` (:87), `relation_circuitExtractor` (:105), `honestWires` (:118), `inputRelation_honestWires` (:144) |
| `Data/Polynomial/GeneratorBatch.lean` | `prob_zeroOn_generatorBatch_le` (:96), `Poly` (:155), executable `batch` (:160) with `batch_toPoly` (:168) |
| `Data/Polynomial/FiniteDomainQuotient.lean` | `ZeroOn` (:34), `natDegree_sub_mul_nodal_le` (:84), `prob_eval_eq_mul_nodal_le` (:97), `Poly` (:128), `nodal` (:140), executable `quotient` (:149), `quotient_identity` (:158) |
| `Data/CodingTheory/ProximityGenerator/ZeroEvading.lean` | `powerBatchGenerator` (:38), `prob_dotProduct_powerBatchGenerator_eq_zero_le` (:43) |
| `Data/Finset/CyclicProduct.lean` | `products_eq` (:49), `ratioPrefix` (:61) |

These are lemmas about polynomials, products and probabilities of polynomial events. None mentions
a reduction, a verifier or a security notion, and reusing them transfers no security theorem.

### 10.2 Legacy protocol code the port replaces

| Module | Content | Replaced by |
|---|---|---|
| `ProofSystem/Component/QuotientZeroTest.lean` | the legacy quotient zero test; it imports `OracleReduction.Security.GuardedBridges` (:9) | `SubgroupCheck.zeroTest` |
| `ProofSystem/Component/GeneratorBatch.lean` | the legacy generator batching, built on `QuotientZeroTest` | `SubgroupCheck.powerBatch` |
| `Plonk/SendWitness.lean` | the wire-sending stage | `Choreo.attachWitness` |
| `Plonk/GrandProduct/{Reduction,Completeness,Security}.lean` | the permutation stage and its proofs | `copyFingerprint`, `SubgroupCheck.grandProduct` |
| `Plonk/Batch/Reduction.lean`, `Plonk/Quotient/Reduction.lean` | the batching and quotient stages | `SubgroupCheck.powerBatch`, `SubgroupCheck.zeroTest` |
| `Plonk/Assembly/Reduction.lean`, `Plonk/Assembly/CircuitExtraction.lean` | the composed reduction, `oracleReduction_completeness` (:243, error `3n / \|F\|`), `oracleVerifier_rbrKnowledgeSoundnessWith` (:216), `error` (:211), `sum_error` (:276), `transcriptExtractor` (:298), `oracleVerifier_knowledgeSoundnessWith` (:310, error `(7n − 3) / \|F\|`), and the `Circuit.*` forms | `Plonk.Choreo.plonk` and section 6 |

`Component/QuotientZeroTest.lean` is imported by `Component/GeneratorBatch.lean:9`,
`ArkLibTest/ProofSystem/QuotientZeroTest.lean:7` and `ArkLib.lean`. `Component/GeneratorBatch.lean`
is imported by `Plonk/GrandProduct/Reduction.lean`, `ArkLib.lean` and
`ArkLibTest/ProofSystem/GeneratorBatch.lean`.

### 10.3 Generic declarations that move out of `Plonk/` (PR 3a)

The generic stages must not import `Plonk`. Every declaration they use from `Plonk/` moves to
`ArkLib/Data/Polynomial/`, and the legacy callers are updated in the same PR.

| From | Declarations | To |
|---|---|---|
| `Plonk/Encoding/Domain.lean` | `EvaluationDomain` (:24), `nodes` (:35), `scaledNodes` (:38), `primitiveRoot` (:42), `primitiveRoot_node` (:47), `primitiveRoot_nodes` (:51), `primitiveRoot_nodes_eq_rootsOfUnity` (:64) | `EvaluationDomain.lean` |
| `Plonk/Encoding/Basic.lean` | `interpolate` (:34), `eval_interpolate` (:39), `interpolate_unique` (:44), `interpolate_eval` (:52), `Vanishes` (:57), `lagrange` (:61), `eval_lagrange` (:65) | `EvaluationDomain.lean` |
| `Plonk/Encoding/Computable.lean` | `interpolate` (:27), `interpolate_toPoly` (:32), `interpolate_mem_degreeLT` (:37), `eval_interpolate` (:44) | `EvaluationDomain.lean` |
| `Plonk/Batch/Data.lean` | `points` (:26) as `rootsOfUnityPoints`, `vanishes_iff_zeroOn` (:30) | `EvaluationDomain.lean` |
| `Plonk/Quotient/Data.lean` | `points_card` (:23), `nodal_eq` (:30), `eval_nodal` (:51) | `EvaluationDomain.lean` |
| `Plonk/Accumulator/Basic.lean` | `AccumulatorRelation` (:53), `accumulator_products_eq` (:97), `honestAccumulator` (:124), `eval_honestAccumulator` (:131), `honestAccumulator_relation` (:138) | `CyclicAccumulator.lean` |
| `Plonk/Accumulator/Residual.lean` | `boundaryResidual` (:30), `recurrenceResidual` (:34), `vanishes_boundaryResidual_iff` (:38), `eval_recurrenceResidual` (:52), `vanishes_recurrenceResidual_iff` (:57), `accumulatorRelation_iff_vanishes` (:65), `degree_boundaryResidual_le` (:81) | `CyclicAccumulator.lean` |
| `Plonk/Accumulator/Computable.lean` | `honestAccumulator` (:51), `honestAccumulator_toPoly` (:59), `honestAccumulator_mem_degreeLT` (:67), `boundaryResidual` (:73), `boundaryResidual_toPoly` (:79), `recurrenceResidual` (:85), `recurrenceResidual_toPoly` (:91) | `CyclicAccumulator.lean` |
| new | `permResidual` and its executable form, with `_toPoly`, vanishing and degree lemmas, including `natDegree_permResidual_le` with the budget `(N − 1) + max dN dQ` | `CyclicAccumulator.lean` |

The PLONK numerator and denominator, `BadChallenge`, the coset labels, the circuit preparation and
the PLONK degree lemmas (`Accumulator/Residual.lean:95–133`) stay in `Plonk/`. The finite-domain
lemmas and the executable quotient stay in `Data/Polynomial/FiniteDomainQuotient.lean`. The legacy
`Plonk.Batch.batch` (`Plonk/Batch/Data.lean:35`) stays, since no generic stage uses it.

## 11. Decisions

The maintainer confirmed decisions 1 to 8 on 2026-12-11. Decisions 9 to 12 follow from them.

1. **Completeness error `3N / |F|` with the paper's checks.** Perfect completeness fails for a
   general circuit. If `Q_βγ(1) = 0` and `N_βγ(1) ≠ 0` for some `(β, γ)`, every `Z` violates the
   boundary or the recurrence at `1`. The batched point check fails too: at `ζ = 1` the gate and
   nodal values are zero, and at least one coefficient of `α` or `α²` is nonzero, which fails for
   some `α` in the support of the draw. For example, over `F₇` take two zero-selector rows, no
   public input, a shared left variable and otherwise distinct variables, all assigned zero, with
   `ω = −1`, coset multipliers `1, 2, 3` and a wiring that swaps the two left occurrences. At
   `β = γ = 1` the numerator row products are `(3, 0)` and the denominator row products are
   `(0, 4)`. The wires are valid and the products agree, but the normalized recurrence has no
   solution. In this example 37 of the 49 pairs `(β, γ)` have a zero factor. GWZC19 section 5.1,
   footnote 9, describes the abort and a variant in which the prover proves a zero denominator and
   the verifier accepts. The footnote says this adds a negligible soundness loss. In this protocol
   a correctly verified zero-factor branch would add at most `3N / |F|` by the same affine-factor
   bound. That variant is a different verifier with a new soundness proof, and the port keeps the
   paper's verifier. Footnote 11 concerns the abort's leakage in the blinded protocol.
2. **The verifier computes the fixed polynomials** from the circuit in `ix` (section 2.1). The
   relation is then the circuit relation, with no decoding of index data, and the legacy theorems
   about `cs` apply unchanged. A later client that needs oracle access to preprocessed data must
   give that data a consistency contract with the circuit.
3. **Bounded-degree polynomials go to CompPoly.** The carrier `↥(CPolynomial.degreeLT d)` already
   exists at the pin. PR 0 adds the pure API the port needs (section 9.1). The `OracleInterface`
   instance stays in ArkLib (section 9.2).
4. **One `run` line per stage, plus `eval_plonk`.** The block is written with one `run` per stage,
   `plonk_eq_bind` is `rfl`, and `eval_plonk` reads the unfolded moves back (section 5).
5. **`(β, γ)` is one challenge in `F × F`.** The product sampler draws the coordinates
   independently, no prover move separates them, and `prob_fingerprint_eq_zero_le` is stated for
   the joint pair. Two nodes would need a bound on bad `β` prefixes and one on `γ` conditional on
   them.
6. **No blinding in this record.** Zero knowledge is deferred to a later record, which will specify
   the blinding, the observations available to a simulator, the challenge domains and the treatment
   of denominator aborts.
7. **The prepared circuit and `2 ≤ N`.** The public inputs occupy `ℓ` reserved rows. Preparation
   has executable maps in both directions that preserve the circuit relation. At `N = 1` the
   identity-label terms `k_c X` exceed the degree bound `N − 1`, and the degree estimates would
   change.
8. **`SubgroupCheck/` holds the subgroup blocks.** Lemmas over an arbitrary finite domain stay with
   their current owner in `Data/Polynomial/`. Generic domain and accumulator operations move to
   `Data/Polynomial/` (section 10.3).
9. **One evaluator for the batch.** `plonkEval` makes five queries and the zero test one more
   (section 2.4). The generic batch accepts this evaluator with its correctness law.
10. **The quotient has degree less than `3N − 3`** (section 7).
11. **The witness of the block is the wire table.** `Choreo.attachWitness` sends it, and the
    extractor returns `tr.1`. The circuit witness enters through the adapters of section 6.5.
12. **Names.** The PLONK declarations live in the namespace `Plonk.Choreo` and the folder
    `ArkLib/ProofSystem/Plonk/Choreo/` permanently, as FRI's and Spartan's do. No rename PR follows
    the removal of the legacy reductions.

## 12. Departures from the paper

- **No zero knowledge yet.** GWZC19 section 8 adds the blinding scalars `b₁, …, b₁₁`, draws
  challenges from `F \ H` and splits `t` into three parts. The port has none of these and claims no
  zero knowledge. A later record covers blinding and zero knowledge (decision 6).
- **The polynomial IOP alone.** Oracles replace KZG commitments. Round 5 (the opening challenge `v`
  and the opening proofs) and the linearisation are out of scope.
- **Conventions.** The row numbering, the public-input sign, the prepared index polynomials and the
  recurrence sign are as in section 2.1.
- **Domain size.** The port assumes `2 ≤ N`. The paper assumes nothing explicit.
- **The fixed polynomials are computed by the verifier** (decision 2).
- **The honest prover is totalized** (section 8.1) instead of aborting.

## 13. PR plan

Every PR keeps the current public clients and tests building. The PLONK declarations live in
`Plonk.Choreo` from PR 4 on, and no rename PR follows.

0. **CompPoly: `feat(univariate): API for polynomials of bounded degree`.** In a CompPoly worktree
   off `origin/main` (`86af59e4b5`). Adds `CompPoly/Univariate/DegreeLT.lean` with the
   declarations of section 9.1 and their tests. Unblocks PR 1.
1. **`feat(polynomial): CompPoly bounded-degree polynomials as oracles`.** Bumps the CompPoly pin
   to the merge of PR 0. Adds `ArkLib/Relation/OracleInterface/CPolynomial.lean` (section 9.2).
   Redefines `GeneratorBatch.Poly` and `FiniteDomainQuotient.Poly` on the CompPoly carrier, states
   the cutoff change at `d = 0`, deletes the two legacy instances, and migrates the FRI and
   Reed–Solomon clients, the legacy components and the legacy PLONK modules. Adds a test with
   `#eval` of oracle answers. Unblocks PRs 3b and 4.
2. **`feat(choreo): completeness with an error from bad events at challenge lines`.** Adds
   `ArkLib/Interactive/Choreo/CompletenessError.lean` and `BadEventTree.none` and
   `BadEventTree.append` with their laws (section 8.1), and the lemmas
   `support_jointRunAux_bindPath_append` and `jointRunAux_claim_eq_evalClaim`. Its test proves
   completeness with an error for a small two-stage script whose second stage has a bad event read
   from the first stage's claim. It also computes, with `#eval`, the private-bit example of
   section 8.1, where a transcript-only family flags both challenges. Independent of PRs 0, 1
   and 3. Unblocks PR 5.
3. **Subgroup blocks, in three PRs.** Each leaves the legacy tests buildable.
   - **3a. `refactor(polynomial): move the generic domain and accumulator mathematics out of
     Plonk`.** The moves of section 10.3 to `ArkLib/Data/Polynomial/EvaluationDomain.lean` and
     `ArkLib/Data/Polynomial/CyclicAccumulator.lean`, with `permResidual`. Updates the legacy
     callers and runs `~/claude-work/check-blueprint-decls.sh`. Independent of PRs 0 to 2.
   - **3b. `feat(subgroup-check): residuals, power batching and the zero test over a multiplicative
     subgroup`.** `ArkLib/ProofSystem/SubgroupCheck/{Residual,PowerBatch,ZeroTest}.lean` with the
     contracts of sections 4.1, 4.4 and 4.5, and tests under `ArkLibTest/ProofSystem/SubgroupCheck/`.
     Depends on PRs 1 and 3a.
   - **3c. `feat(subgroup-check): the grand product over a multiplicative subgroup`.**
     `ArkLib/ProofSystem/SubgroupCheck/GrandProduct.lean` with the contract of section 4.3 and its
     test. Depends on PR 3b.
4. **`feat(plonk): PLONK as a protocol block, with round-by-round soundness and knowledge`.**
   `ArkLib/ProofSystem/Plonk/Choreo/{Index,Fingerprint,Protocol,Security}.lean`. Theorems:
   `plonk_eq_bind`, `plonkAfterWitness_eq_bind`, `eval_plonk`, `eval_plonk_residuals`,
   `copyFingerprint_rbrSoundness`, `plonkAfterWitness_rbrSoundness`, `plonk_rbrSoundness`,
   `plonk_soundness`, `sum_plonkError_le`, `plonk_rbrKnowledgeSoundness`, `plonk_extractAlong`.
   The sampler equation comes from `uniformDraw_append`, and a test checks the composed node errors
   on the actual protocol. `ArkLibTest/ProofSystem/Plonk/Choreo.lean` runs the honest prover and the
   verifier with `#eval` over `ZMod` on a small circuit, reads back the full transcript, checks the
   six-query log of section 2.4 and evaluates the sign test of section 3.3. A compiled check
   `scripts/PlonkRuntime.lean` (a `lean_exe` like `sumcheck-runtime` in `lakefile.toml`) runs the
   prover, the verifier and the sampler. Depends on PRs 1 and 3c.
5. **`feat(plonk): completeness and straight-line knowledge soundness of PLONK`.**
   `Plonk/Choreo/Security.lean` and `Plonk/Choreo/Circuit.lean`. Theorems:
   `copyFingerprint_completeOutside`, `plonk_completeness`, `plonk_knowledgeSoundnessWith`,
   `plonk_knowledgeSoundness`, `plonk_completeness_circuit`, `plonk_knowledgeSoundness_circuit`,
   with the definitions `plonkExtractor`, `plonkDecoder`, `plonkOutputRelation`, `honestWireTable`
   and `circuitWitness`. Uses the merged #1766. Its test runs `plonkExtractor` and the circuit
   extractor with `#eval` on accepted and rejected outcomes, as
   `ArkLibTest/Interactive/Choreo/Extraction.lean` does. Depends on PRs 2 and 4.
6. **`refactor(plonk)!: remove the legacy PLONK reductions`.** Depends on PR 5.
   - **Deletes** `Plonk/SendWitness.lean`, `Plonk/GrandProduct/{Reduction,Completeness,Security}.lean`,
     `Plonk/Batch/Reduction.lean`, `Plonk/Quotient/Reduction.lean`,
     `Plonk/Assembly/{Reduction,CircuitExtraction}.lean` and
     `Component/{QuotientZeroTest,GeneratorBatch}.lean`.
   - **Tests.** Deletes `ArkLibTest/ProofSystem/{GeneratorBatch,QuotientZeroTest}.lean` and
     `ArkLibTest/ProofSystem/Plonk/GrandProduct.lean`, and removes the parts of
     `ArkLibTest/ProofSystem/Plonk/Assembly.lean` that import `CircuitExtraction`. The tests of
     PRs 3b to 5 cover the same behaviour on the new layer.
   - **Blueprint.** In `blueprint/src/proof_systems/plonk.tex`, repoints lines 19–20
     (`Plonk.Assembly.oracleReduction`, `Plonk.Assembly.rel`, `Plonk.GrandProduct.InputRelation`),
     line 22
     (`\uses{def:sendsinglewitness_oracle_reduction,def:generator_batch,def:quotient_zero_test}`), the references at lines 33 and 36, line 42
     (`oracleReduction_completeness`), lines 52–54 (`oracleVerifier_rbrKnowledgeSoundnessWith`,
     `error`, `sum_error`, `transcriptExtractor`, `oracleVerifier_knowledgeSoundnessWith`) and
     lines 81–83 (`Plonk.relation`, `Plonk.Assembly.Circuit.oracleReduction`, `Circuit.relIn`,
     `Circuit.oracleVerifier_rbrKnowledgeSoundnessWith`,
     `Circuit.oracleVerifier_knowledgeSoundnessWith`) to `plonk`, `wireRelation`, the theorems of
     PRs 4 and 5 and the circuit endpoints of section 6.5. In
     `blueprint/src/proof_systems/simple_protocols.tex`, repoints `def:quotient_zero_test`
     (lines 207–227) and `def:generator_batch` (lines 233–253) to the `SubgroupCheck` blocks. The
     `SendSingleWitness` and `SendWitness` entries (lines 43–119) cite the generic
     `Component/SendWitness.lean`, which stays.
   - **Declaration index.** In `blueprint/lean_decls`, replaces lines 150–152 (`GeneratorBatch.*`),
     284–297 (`Plonk.Assembly.*`, `Plonk.GrandProduct.InputRelation`; `Plonk.relation` stays) and
     370–373 (`QuotientZeroTest.*`). Lines 452–454 (`SendWitness.*`) stay.
   - **Docs.** Rewrites the PLONK and component paragraphs of `docs/wiki/repo-map.md`
     (lines 203–252) and the component list in
     `docs/design/interaction-layer/oracle-consolidation.md:798`.
   - **Checks.** Regenerates `ArkLib.lean` through the repository workflow and runs
     `~/claude-work/check-blueprint-decls.sh`.

The clean data modules of section 10.1 stay. A later cleanup may move `GrandProduct/Data.lean`,
`Assembly/Data.lean` and the PLONK parts of `Accumulator/` next to `Plonk/Choreo/`.
