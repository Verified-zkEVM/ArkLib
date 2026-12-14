# D20. PLONK as a `protocol` block

**Status:** Proposed: awaiting maintainer approval. The maintainer confirmed decisions 1 to 8 of
section 11 on 2026-12-11, including the change of decision 8, the folder of the generic blocks,
that followed the second design review. After the review of PR 3b, the maintainer chose the
`Univariate/` subfolder of decision 8. Decision 12 follows decision 7 of #1769.
**Implemented by:** the stack planned in section 13: a CompPoly PR, then eight ArkLib PRs (1, 2,
3a, 3b, 3c, 4, 5 and 6). The CompPoly PR (CompPoly#466) and ArkLib PRs 1 (#1782), 2 (#1780),
3a (#1779), 3b (#1788), 3c (#1789), 4 (#1790) and 5 (#1792) have merged. PR 6 removes the legacy
PLONK reductions and completes the stack.

## 1. Scope

The record ports the unblinded point-evaluation polynomial IOP of PLONK, from GWZC19
([ePrint 2019/953](https://eprint.iacr.org/2019/953)) sections 5 to 8, to the `protocol` notation
(D15). It states completeness, round-by-round soundness, round-by-round knowledge soundness,
soundness and straight-line knowledge soundness, for the wire relation and for the circuit
relation. The commitment scheme, Fiat–Shamir and zero knowledge are out of scope. A later record
will specify blinding and zero knowledge (section 12).

The port proves security on the interaction layer from the theorems of its stages, round by round,
with a bad event at each challenge line. No module of the port imports `ArkLib.OracleReduction`,
`ArkLib.Interactive.Legacy`, `ArkLib.ProofSystem.Component` or a legacy PLONK reduction. The port
transfers no legacy security theorem. It reuses the pure mathematics of the legacy development
(section 10) and proves every result that the legacy development proves, on the new layer.
Section 7 lists the bounds that are sharper than the paper's statements and what each costs.

The honest prover, the verifier, the challenge sampler and the extractors are computable and run
with `#eval`. `noncomputable` appears only in analysis: the Mathlib view of an executable
polynomial, the error functions and the proofs.

Section 2 gives the block and its seam table. Section 3 gives the conventions, the parameters, the
stage bodies and the verifier's evaluator. Section 3.2 defines `Index`, `F<d` and `Wires`, which
section 2 uses.

Every Lean block in this record is intended, not existing. Code citations are `path:line` at ArkLib
`bea0988328` (main after #1766), as merged into `feat/plonk-protocol` at `b78a516194`. #1768
(`a99d3e97b0`) adds a measured extraction theorem. The design review checked that it leaves the
cited extraction APIs and the round-by-round probability bridge unchanged. CompPoly
citations are at `86af59e4b5`, the manifest pin when this record was written. Since CompPoly#466
merged, ArkLib pins CompPoly at `ab99722d73`. Paper
citations use the July 2025 revision of GWZC19.

## 2. The block and its seams

### 2.1 The block

```lean
def plonk (ix : Index F) :
    Choreo.OracleScript (Fin ix.ℓ → F) OracleBundle.empty Unit OracleBundle.empty
      (plonkProtocolSpec ix) (Wires ix) Unit :=
  protocol
    input x
    run Choreo.attachWitness (wireInterface ix)
    run copyFingerprint ix
    run (accumulatorFactors ix).grandProduct ix.ω ix.hω
    run (plonkResiduals ix).powerBatch (plonkBatch ix) (plonkBatch_toPoly ix)
    run (plonkBatch ix).zeroTest ix.subgroupDomain
```

`plonkAfterWitness ix` is the script of lines 2 to 5, as Spartan's `spartanAfterWitness`
(`Spartan/Protocol.lean:127`). Section 3.3 gives the stage bodies and the unfolded moves.

| Line | Stage | Moves | Paper | Reusable |
|---|---|---|---|---|
| 1 | `Choreo.attachWitness` | the prover sends the wire polynomials `a₀, a₁, a₂` as one oracle | round 1 | yes, exists |
| 2 | `copyFingerprint` | the verifier draws `(β, γ)` | round 2, challenges | PLONK-specific |
| 3 | `grandProduct` | the prover sends the accumulator `Z` | round 2, `z` | yes, new, over a multiplicative subgroup |
| 4 | `powerBatch` | the verifier draws `α` | round 3, challenge | yes, new, the power instance of `generatorBatch` |
| 5 | `zeroTest` | the prover sends `t`, the verifier draws `ζ`, makes six queries and one check | rounds 3 (`t`) and 4 | yes, new, over any certified finite domain |

### 2.2 Claims at each seam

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
batch (section 4.4). The generic grand product states its output with the generic recurrence
orientation, and the PLONK seam converts it to `perm` (section 4.6).

### 2.3 What each seam needs

| Seam | Honest handoff | Soundness implication |
|---|---|---|
| line 1 | the honest message is the witness `a` | the claim after line 1 is the input claim read from the first oracle message |
| line 2 | copy consistency makes the products agree for every pair; outside the zero-factor event the denominators are nonzero | a failed gate stays failed; if the copies fail but the products agree, the labeled fingerprint is zero at `(β, γ)`, and the wires were fixed before the draw |
| line 3 | equal products and nonzero denominators give the normalized ratio-prefix accumulator | `perm` and `bnd` vanishing give the product equality without division; no challenge is drawn |
| line 4 | if all three residuals vanish on `H`, then `B` vanishes on `H` for every `α` | if some residual fails at a point of `H`, the batch at that point is a nonzero polynomial of degree at most two in `α` |
| line 5 | `B` vanishing makes the nodal polynomial `X ^ N − 1` divide `B`, and monic division gives `t` of degree less than `3N − 3` | if `B` fails on `H`, every `t` leaves a nonzero difference of degree at most `4 (N − 1)`, which vanishes at `ζ` with probability at most `4 (N − 1) / \|F\|` |

## 3. Conventions, stage bodies and evaluator

### 3.1 Conventions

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
- **Recurrence sign.** PLONK's permutation residual is the paper's,
  `perm = Z · N_βγ − Z(ωX) · Q_βγ` (section 8.3, round 3). The generic `recurrenceResidual`
  (`Accumulator/Residual.lean:34`, moved to `CyclicAccumulator.lean` in section 10.3) keeps its
  orientation `Z(ωX) · Q − Z · N`, the negation. The generic grand product states its output with
  `recurrenceResidual`. PLONK defines `permResidual := −recurrenceResidual` and uses it in the
  batch, the quotient, both read-backs and the seam table. The seam lemma
  `grandProduct_outLanguage_eq` (section 4.6) converts between the two orientations.

### 3.2 Parameters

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
is the domain. Write `N` for `ix.N` and `H = {1, ω, …, ω ^ (N − 1)}`, the Finset
`rootsOfUnityPoints ix.ω ix.hω` (section 10.3). `ix.subgroupDomain := rootsOfUnityDomain ix.ω ix.hω
ix.N_pos` is the certified domain of the zero test (section 4.5), with points `H` and nodal
evaluation `ζ ^ N − 1`.

The bound `2 ≤ N` is the hypothesis of the legacy degree lemmas (`degree_accumulatorNumerator_le`,
`Accumulator/Residual.lean:95`). It also gives `ix.N_pos : 0 < N`, which the nodal certificate of
`ix.subgroupDomain` needs, and `N ≤ 4 (N − 1)`, which is the zero test's hypothesis
`D.points.card ≤ d` (section 4.5). The paper assumes a positive number of gates. The port requires
`2 ≤ N` (decision 7). Without `0 < N`, the identity `nodal H = X ^ N − 1` fails: `H` is empty, its
nodal polynomial is `1`, and `X ^ 0 − 1 = 0`. A check against `ζ ^ 0 − 1` would then reject true
claims, since every vanishing claim on the empty set holds, `P = 1` included.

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

### 3.3 The stage bodies and the unfolded moves

The stage blocks, written in the notation:

```lean
-- Choreo.attachWitness (wireInterface ix): line 1 (AttachWitness.lean:79)
protocol
  input x, oracles M, witness w
  prover sends oracle z : Wires ix using wireInterface ix := w
  output x, oracles (M, z), witness ()

-- copyFingerprint ix: line 2, PLONK-specific (section 4.2)
protocol
  input x, oracles a
  verifier sends challenge βγ : F × F
  output (x, βγ), oracles a

-- G.grandProduct ω hω: line 3, generic (section 4.3)
protocol
  input s, oracles o
  prover sends oracle Z : F<N := G.honestAccumulator s o
  output s, oracles (o, Z)

-- polys.generatorBatch G B hB: line 4 with G = powerBatchGenerator F 3, generic (section 4.4)
protocol
  input s, oracles o
  verifier sends challenge σ : S
  output (s, σ), oracles o

-- P.zeroTest D: line 5, generic (section 4.5)
protocol
  input s, oracles o
  prover sends oracle t : F<(d − D.points.card + 1) := P.quotient D s o
  verifier sends challenge ζ : F
  verifier runs v := (P.evalAt s ζ).mapBundle weakenT
  verifier queries tζ := t ζ
  verifier checks "quotient" : v = tζ * D.evalNodal ζ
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
verifier queries ā₀ := a ⟨0, ζ⟩; ā₁ := a ⟨1, ζ⟩; ā₂ := a ⟨2, ζ⟩
verifier queries z̄ := Z ζ; z̄ω := Z (ω ζ)
verifier queries t̄ := t ζ
verifier checks "quotient" :
  gate(ā, ζ) + α · perm(ā, z̄, z̄ω, ζ) + α² · L₀(ζ) (z̄ − 1) = t̄ · (ζ ^ N − 1)
```

Here `gate(ā, ζ) = q_M ā₀ ā₁ + q_L ā₀ + q_R ā₁ + q_O ā₂ + q_C + PI` at `ζ`, and
`perm = z̄ ∏_c (ā_c + β k_c ζ + γ) − z̄ω ∏_c (ā_c + β S_σc(ζ) + γ)`. This is GWZC19's quotient
identity at `ζ`, term by term, with the batch degree `d = 4 (N − 1)` and
`d − N + 1 = 3N − 3`. The subgroup domain evaluates its nodal polynomial as `ζ ^ N − 1`.

### 3.4 The verifier's evaluator and its query schedule

The batch `B = gate + α perm + α² bnd` has one evaluator, `plonkEval ix`. It queries each wire, `Z(ζ)`
and `Z(ωζ)` once, and reuses the five answers in all three terms:

```lean
/-- Evaluate the batched PLONK residual at `ζ` with five oracle queries: the three wires at `ζ`,
then the accumulator at `ζ` and at `ω ζ`. The verifier evaluates the fixed polynomials locally. -/
def plonkEval (ix : Index F) (s : PlonkBatchStmt ix) (ζ : F) :
    VerifierComp (.base (AccBundle ix)) F := do
  let a₀ ← VerifierComp.query (wiresHandle ix) ⟨0, ζ⟩
  let a₁ ← VerifierComp.query (wiresHandle ix) ⟨1, ζ⟩
  let a₂ ← VerifierComp.query (wiresHandle ix) ⟨2, ζ⟩
  let z ← VerifierComp.query (accHandle ix) ζ
  let zω ← VerifierComp.query (accHandle ix) (ix.ω * ζ)
  pure (gateValue ix s.1 ζ ![a₀, a₁, a₂] + s.2 * permValue ix s.1 ζ ![a₀, a₁, a₂] z zω +
    s.2 ^ 2 * boundaryValue ix ζ z)
```

`PlonkBatchStmt ix` is `((Fin ix.ℓ → F) × (F × F)) × F`, the statement after line 4. Its first
component `s.1 = (x, (β, γ))` is the statement after line 2, and `s.2` is `α`. The wire oracle's
query type comes from `instProdForall` (`Relation/OracleInterface.lean:157–161`) and is a dependent
pair, hence `⟨c, ζ⟩`. The evaluator's correctness law is the `Residual` law of section 4.1:
`(plonkEval ix s ζ).eval o = ([], (plonkBatch ix).poly s o |>.1.eval ζ)`. The proof uses the
pointwise evaluation lemmas `eval_gate`, `eval_recurrence` and `eval_boundary`
(`GrandProduct/Data.lean:135`, `:171`, `:181`), with the sign flipped for `perm`.

`plonkEval` is a program over the scope after line 4. The zero test runs it after the prover sends
`t`, in a larger scope. The zero-test block moves it there with `VerifierComp.mapBundle`
(`Choreo/Context.lean:263`) along the weakening `weakenT` of the input handles. `mapBundle` changes
handles only and keeps the read sequence, and `VerifierComp.eval_mapBundle` (`:307`) carries the law
across. The notation passes the program of a `verifier runs` line through as written
(`Choreo/Notation.lean:262–264`). The verifier therefore makes six queries, in this order:
`a₀(ζ)`, `a₁(ζ)`, `a₂(ζ)`, `Z(ζ)`, `Z(ωζ)`, `t(ζ)`.

`Choreo.eval` does not see the number or order of queries (`Choreo/Notation.lean:269–280`). The test
of PR 4 runs the compiled decision program `(Choreo.oracleVerifier (plonk ix)).verify x view`
(`Choreo/Public.lean:440–450`) on a concrete view under an interpreter that records each query as a
slot tag and a point. It asserts that the log is exactly
`[(wires, ⟨0, ζ⟩), (wires, ⟨1, ζ⟩), (wires, ⟨2, ζ⟩), (Z, ζ), (Z, ω ζ), (t, ζ)]`. The FRI test
(`ArkLibTest/ProofSystem/Fri/Batched.lean:194–219`) logs a query of the output map. PLONK's
output bundle is empty, and its test logs the decision program instead. Combining three separate
residual programs would reread the wires and `Z(ζ)`, and this test catches that.

### 3.5 A test that tells the two signs apart

The two recurrence signs have the same vanishing claim on `H`, but the batches differ off `H`. A
prover that builds `t` with one sign and a verifier that checks with the other reject honest runs.
Take `F₁₃`, `N = 2`, `ω = −1`, zero wires and zero selectors, coset multipliers `1, 2, 3`, and a
permutation that swaps the two rows within the left column and within the right column. At
`(β, γ, α, ζ) = (1, 4, 1, 2)` the denominators are nonzero on `H` and the honest accumulator has
`Z(−1) = 5`. The paper-oriented `perm` is `1` at `ζ`, the boundary term is `10`, and
`B(2) = 11`. The legacy sign gives `−1` and a batch of `9`. The paper-oriented quotient is
`t = 2X² + 7X − 1`, which the design review checked at every point of `F₁₃`.

The test of PR 4 fixes `t = 2X² + 7X − 1` independently of the prover and checks three facts:
`plonkBatch` evaluates to `11` at `2`, the honest prover's quotient equals `t`, and the verifier
accepts the run at these challenges, since `t(2) · (2² − 1) = 8 · 3 = 11`. A verifier with the
legacy sign computes `9` and rejects. The test couples the arithmetic to both executable sides.

## 4. Stage contracts

Each stage below states its statements, oracle bundles, languages and honest relations, and the
hypotheses its theorems take. All stages after line 1 have witness `Unit`: the prover computes
every message from the oracle data. A witness relation is therefore a language paired with `()`.

The residual, batch and zero-test stages work over an arbitrary finite set `H : Finset F`, or a
certified finite domain `D` (section 4.5). They are as general as the legacy components
`Component/{QuotientZeroTest,GeneratorBatch}.lean`, except for the virtual batch oracle
(section 10.4). Only the grand product needs a multiplicative subgroup, given by `ω`,
`hω : IsPrimitiveRoot ω N` and `hN : 0 < N`. PLONK instantiates `H` with `rootsOfUnityPoints ix.ω
ix.hω` and `D` with `ix.subgroupDomain`.

The generic blocks live in `ArkLib/ProofSystem/VanishingCheck/Univariate/`, in the namespace
`VanishingCheck.Univariate` (decision 8).

### 4.1 `VanishingCheck.Univariate.Residual`

`ArkLib/ProofSystem/VanishingCheck/Univariate/Residual.lean`. A residual pairs an executable
polynomial of bounded degree with a verifier program that evaluates it, modelled on the Sum-check
summand of D14:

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

/-- One polynomial oracle as a residual: the evaluator makes one query. -/
def Residual.ofOracle (d : ℕ) :
    Residual F Unit (OracleBundle.of F<(d + 1) CPolynomial.DegreeLT.instOracleInterface) d
```

`Residual.ofOracle` is the input shape of the legacy quotient zero test: one polynomial oracle of
degree at most `d` and no statement.

### 4.2 `copyFingerprint` (PLONK-specific)

`ArkLib/ProofSystem/Plonk/Fingerprint.lean`.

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
  denominator. The bound is `3N / |F|` for every fixed wire table (`prob_badChallenge_le`, `:180`),
  honest or not. Section 8.1 needs that uniformity.
- **Soundness.** `copyFingerprint_rbrSoundness`, error `(3N − 1) / |F|` at `(β, γ)`. The bad event
  is that the copy constraints fail but the products agree (`prob_fingerprint_eq_zero_le`,
  `Relation/PermutationFingerprint.lean:55`, with `accumulator_products_sub_eq_fingerprint`,
  `Accumulator/Basic.lean:58`). The fingerprint identifies the wiring through the injective labels
  (`label_injective`, `Encoding/Domain.lean:135`) and the permutation of `ix.prepared`.

### 4.3 `VanishingCheck.Univariate.grandProduct`

`ArkLib/ProofSystem/VanishingCheck/Univariate/GrandProduct.lean`. The data of the stage:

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
- **Bundles.** In: `In`. Out: `In.sum (OracleBundle.of F<N CPolynomial.DegreeLT.instOracleInterface)`.
- **Moves.** One oracle message `Z : F<N`, the totalized honest accumulator
  `CyclicAccumulator.Computable.honestAccumulator ω hω num den`, with its degree bound from
  `CyclicAccumulator.Computable.honestAccumulator_mem_degreeLT`. PR 3a moved both to
  `ArkLib/Data/Polynomial/CyclicAccumulator.lean` (`:243` and `:259` at `4e0b84ee98`).
- **Languages.** In: `G.inLanguage H`, the claims in `G.frame` with `∏_H num = ∏_H den`. Out:
  `G.outLanguage H`, the claims `(s, (o, Z))` with `(s, o) ∈ G.frame`, `Z(1) = 1` and
  `ZeroOn H (recurrenceResidual ω N num den Z)`, in the generic orientation. Normalization is part
  of the output: the recurrence alone holds for `Z = 0` and any products.
- **Honest relations.** In: `G.inLanguage H` with nonzero `den` on `H`. Out: `G.outLanguage H`.
- **Hypotheses.** `hω`, `hN : 0 < N`.
- **Products over `H`.** The telescoping lemmas `accumulator_products_eq` (`Accumulator/Basic.lean:97`)
  and `honestAccumulator_relation` (`:138`) take products over `Fin N`. The contract states products
  over the Finset `H`. `prod_points` (section 10.3) reindexes them through the node embedding.
- **Output degrees.** The recurrence residual has degree at most `(N − 1) + max dN dQ`, and `bnd` at
  most `2 (N − 1)` (`degree_boundaryResidual_le`, `Accumulator/Residual.lean:81`). PLONK has
  `dN = dQ = 3 (N − 1)`, which gives `4 (N − 1)`.
- **Completeness.** `grandProduct_perfectlyComplete`, from `honestAccumulator_relation`, which needs
  nonzero denominators and `0 < N`.
- **Soundness.** `grandProduct_rbrSoundnessUsing`, error `0`. The verifier draws no challenge. When the
  products differ, no `Z` with `Z(1) = 1` satisfies the recurrence: both endpoints of the
  telescoping product use `Z(1) = 1` (`accumulator_products_eq`).

### 4.4 `VanishingCheck.Univariate.generatorBatch` and `powerBatch`

`ArkLib/ProofSystem/VanishingCheck/Univariate/GeneratorBatch.lean`. The stage takes a generator
`G : Generator S (Fin k) F` over a seed type `S` (`Data/CodingTheory/ProximityGenerator/Basic.lean:65`),
a family of `k` polynomials and one evaluator for their batch:

```lean
def generatorBatch (G : Generator S (Fin k) F) (polys : Fin k → Stmt → In.Data → F<(d + 1))
    (B : Residual F (Stmt × S) In d)
    (hB : ∀ s σ o, (B.poly (s, σ) o).1.toPoly = ∑ i, G σ i • (polys i s o).1.toPoly) :
    Stmt → Choreo .oracle (.base In) In Unit Unit (Stmt × S) (OracleProtocolSpec.challenge S .done)

/-- Batching with the powers `1, α, …, α ^ (k − 1)` of one field element. -/
abbrev powerBatch (polys : Fin k → Stmt → In.Data → F<(d + 1)) (B : Residual F (Stmt × F) In d)
    (hB : ∀ s α o, (B.poly (s, α) o).1.toPoly =
      ∑ i, powerBatchGenerator F k α i • (polys i s o).1.toPoly) :=
  generatorBatch (powerBatchGenerator F k) polys B hB
```

- **Statements.** In: `Stmt`. Out: `Stmt × S`.
- **Bundles.** In and out: `In`.
- **Moves.** One challenge `σ : S`.
- **Languages.** In: the claims where every `polys i` vanishes on `H`, for an arbitrary
  `H : Finset F`. Out: `B.language H`.
- **Honest relations.** The languages with `()`.
- **Completeness.** `generatorBatch_perfectlyComplete`, from `zeroOn_generatorBatch`.
- **Soundness.** `generatorBatch_rbrSoundness`, for `[SampleableType S]` and a pointwise bound
  `hG : ∀ v ≠ 0, Pr{let σ ← $ᵗ S}[G σ ⬝ᵥ v = 0] ≤ ε`, with error `ε` at `σ`. The seed type needs no
  other instance, as in the legacy theorems, which omit `[Fintype S] [Nonempty S]`
  (`Component/GeneratorBatch.lean:200–245`). The dot product needs `Fintype` only on the coordinate
  type `Fin k`, and Choreo builds the uniform sampler of the one-challenge protocol from
  `SampleableType S` alone (`HasUniformChallenges.challenge`, `Choreo/Draw.lean:199–202`, and
  `uniformDraw_challenge_root`, `:247`). The knowledge corollaries take the same instance.
  Both proofs apply the shared soundness lemma described below.
  `generatorBatch_rbrSoundness_of_isZeroEvading` takes `IsZeroEvadingGenerator G ε` instead of the
  pointwise bound. For the power instance, `powerBatch_rbrSoundness` has error `(k − 1) / |F|`, from
  `prob_dotProduct_powerBatchGenerator_eq_zero_le` (`Data/CodingTheory/ProximityGenerator/ZeroEvading.lean`).
  Only this specialization takes `[Fintype F] [SampleableType F]`, which it uses to state and prove
  the bound.
  For `k = 0` there is no false input.
- **Knowledge.** `generatorBatch_rbrKnowledgeSoundness` follows from the soundness theorem by
  `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing` (`Choreo/Knowledge.lean:312`), with witness `Unit`.

**The shared soundness lemma (follow-up 2 on #1769).** Spartan's `batch` and the zero-check's
`drawEqPoint` have the same shape as `generatorBatch`: the verifier draws one seed, and the output
claim combines the input claims with the weights of a generator. The first PR of follow-up 2
states this shape once and proves its soundness once.

- `ArkLib/ProofSystem/Batching/Generator.lean` defines
  `Batching.IsGeneratorBatch G stage inputLanguage outputLanguage`, for any oracle script `stage`
  on `OracleProtocolSpec.challenge S .done`, with any output and any prover state. It holds when
  every false input claim `q` has a nonzero error vector `v` such that the output claim of `stage`
  at a seed `σ`, read through `Choreo.eval`, lies in `outputLanguage` only when `G σ ⬝ᵥ v = 0`.
- `Batching.IsGeneratorBatch.rbrSoundness` turns it into round-by-round soundness with error `ε` at
  the seed, from the pointwise bound `hG` of `generatorBatch_rbrSoundness`.
  `IsGeneratorBatch.rbrSoundness_of_isZeroEvading` takes `IsZeroEvadingGenerator G ε` instead.
- The module lives under `ProofSystem` because `ArkLib/Interactive` does not import the
  coding-theory library. `VanishingCheck` and `Sumcheck` can both import it without importing
  each other. `VanishingCheck`, `Spartan/RowValues` and `Sumcheck/ZeroCheck` import it.
- `generatorBatch_rbrSoundness` keeps its statement. Its proof is now
  `isGeneratorBatch_generatorBatch` followed by the shared lemma. The error vector holds the values
  of the family at a point of `H` where some polynomial is nonzero
  (`Polynomial.exists_ne_zero_forall_zeroOn_generatorBatch_dotProduct`).
- `ProximityGenerator/ZeroEvading.lean` adds the two generators of the other stages, with their
  pointwise bounds and zero-evasion statements: `independentGenerator ℓ R` (`ρ ↦ ρ`, error
  exactly `1 / |F|`) and `eqGenerator R k` (weights `eq(τ, y)` on `{0, 1}^k`, error `k / |F|`,
  over any finite integral domain). The eq generator and the monomial generators both use one bound
  for linearly independent polynomial families, `prob_dotProduct_polynomialGenerator_eq_zero_le`.
  It needs `MvPolynomial.linearIndependent_eqPolynomial_zeroOne` (`Data/MvPolynomial/Multilinear`).
- The second PR of follow-up 2 proves `IsGeneratorBatch` for the other two stages and rebuilds
  their soundness theorems on the shared lemma, with unchanged statements.
  - `Spartan.isGeneratorBatch_batch`: Spartan's `batch` with the independent generator, error vector
    `v - rowValuesAt pp x o`. `Spartan.batch_rbrSoundnessUsing` rewrites `batchDraw` to `uniformDraw`
    (`uniformDraw_batchProtocolSpec`) and applies `IsGeneratorBatch.rbrSoundness` with the bound
    `prob_dotProduct_independentGenerator_eq_zero`. The stage-specific proof
    `Spartan.prob_batchedValue_eq_le` is replaced by the corollary `Spartan.prob_batchedValue_eq`
    (the exact probability `1 / |R|`, a sharpening of Spartan's Lemma 5.1, which states it as an
    upper bound), proved from the independent generator's bound.
    `Spartan.Batching.independent_batch_collision_eq_inv_card` is removed.
  - `Sumcheck.Summand.isGeneratorBatch_drawEqPoint`: `drawEqPoint` with `eqGenerator R k`, error
    vector the values of the summand on the cube. The bridge
    `mem_eqWeighted_language_iff_dotProduct_eqGenerator` reads the output claim as the batch
    `eq(τ, ·) ⬝ᵥ v = 0`. `drawEqPoint_rbrSoundnessUsing` applies the shared lemma with
    `prob_dotProduct_eqGenerator_eq_zero_le`.
  - `Sumcheck.Summand.isGeneratorBatch_drawEqFactoredPoint`: Gruen's step, with the same error
    vector through `mem_eqFactored_language_iff_eqWeighted`. `drawEqFactoredPoint_rbrSoundnessUsing`
    goes through the shared lemma too. The Schwartz–Zippel bound of the zero-check,
    `prob_mem_eqWeighted_language_le` (Lemma 4.3 of Spartan), keeps its statement as a corollary
    of the bridge and `prob_dotProduct_eqGenerator_eq_zero_le`. The eq generator's bound is now
    the only Schwartz–Zippel proof.

**The batch carrier.** The inputs are in `F<(d + 1)`, and the batch must stay there. The legacy
`GeneratorBatch.batch` (`Data/Polynomial/GeneratorBatch.lean:160`) returns
`FiniteDomainQuotient.Poly F d'` for input cutoff `d'`. Applied at `d' = d + 1`, it would return
`F<(d + 2)` after PR 1 and widen the quotient cutoff and the `ζ` bound. PR 3b adds a generic helper
that builds the weighted sum in the inputs' own carrier, with the existing addition and scalar
multiplication of `↥(degreeLT n)` (`CompPoly/Univariate/Linear.lean:187–229`):

```lean
/-- The weighted sum of a family of polynomials of degree less than `n`, in the same carrier. -/
def GeneratorBatch.batchLT (w : Fin k → F) (f : Fin k → F<n) : F<n := ∑ i, w i • f i

theorem GeneratorBatch.batchLT_toPoly (w : Fin k → F) (f : Fin k → F<n) :
    (batchLT w f).1.toPoly = Polynomial.generatorBatch (fun i => (f i).1.toPoly) w
```

The proof of `batchLT_toPoly` reduces the value of the subtype sum to the sum of values, which holds
by definition of `+` and `•` on the subtype, and then uses `CPolynomial.toPoly_sum` and
`toPoly_smul`.

`Residual.ofBatch G R` builds a default `B` from `k` residuals `R`. Its evaluator runs the `k`
evaluators in turn and may repeat queries. PLONK passes `plonkResiduals ix := ![gate, perm, bnd]`
and its own `plonkBatch ix`, whose evaluator is `plonkEval ix` (section 3.4). The polynomial of
`plonkBatch ix` at `(s, α)` is `GeneratorBatch.batchLT (powerBatchGenerator F 3 α)` of the three
residuals, in `F<(4 (N − 1) + 1)`. `plonkBatch_toPoly` is `hB`, from `batchLT_toPoly`.

### 4.5 `VanishingCheck.Univariate.zeroTest`

`ArkLib/ProofSystem/VanishingCheck/Univariate/ZeroTest.lean`. The quotient test of GWZC19
Lemma 4.5 over a certified finite domain, for a residual `P : Residual F Stmt In d`. The domain is
the legacy `QuotientZeroTest.Domain` (`Component/QuotientZeroTest.lean:35–50`), moved to
`Data/Polynomial/FiniteDomainQuotient.lean` by PR 3a:

```lean
/-- A finite domain with a certified executable nodal evaluation. -/
structure FiniteDomainQuotient.Domain (F : Type) [Field F] where
  points : Finset F
  evalNodal : F → F
  evalNodal_eq : ∀ z, evalNodal z = (Lagrange.nodal points id).eval z
```

Its instances are `finiteDomain S`, which evaluates the product `∏ x ∈ S, (z − x)`,
`subgroupDomain H` for a finite subgroup of `Fˣ`, and the new `rootsOfUnityDomain ω hω hN`, with
points `rootsOfUnityPoints ω hω` and `evalNodal z = z ^ N − 1`. Its certificate is
`eval_nodal` (moved from `Plonk/Quotient/Data.lean:51`), which needs `0 < N`.

- **Statements.** In: `Stmt`. Out: `Unit`.
- **Bundles.** In: `In`. Inside the block: `In.sum (OracleBundle.of F<(d − D.points.card + 1) _)`.
  Out: `OracleBundle.empty`.
- **Moves.** The oracle message `t := P.quotient D s o`, the challenge `ζ : F`, the evaluator
  `P.evalAt s ζ` moved by `mapBundle`, the query `t(ζ)` and the check `"quotient"`,
  `v = t(ζ) · D.evalNodal ζ`.
- **Honest prover.** `t` is the monic division of `P` by `nodal D.points`, through
  `FiniteDomainQuotient.quotient` (`Data/Polynomial/FiniteDomainQuotient.lean:149`), whose result
  type `FiniteDomainQuotient.Poly F (d − D.points.card)` is `F<(d − D.points.card + 1)` after PR 1.
  For the subgroup domain, `nodal H = X ^ N − 1` (`nodal_eq`, moved from `Plonk/Quotient/Data.lean:30`).
- **Languages.** In: `P.language D.points`. Out: `Set.univ` on
  `OracleVerifier.Output Unit OracleBundle.empty`. The check enforces acceptance.
- **Honest relations.** The languages with `()`.
- **Hypotheses.** Soundness takes `hcard : D.points.card ≤ d`, as the legacy component does.
  Completeness takes none. PLONK has `d = 4 (N − 1)` and `D.points.card = N`, and `N ≤ d` follows
  from `2 ≤ N`.
- **Completeness.** `zeroTest_perfectlyComplete`, from `quotient_identity` (`:158`) and
  `D.evalNodal_eq`.
- **Soundness.** `zeroTest_rbrSoundness`, error `d / |F|` at `ζ`. The prover move adds no error:
  when `P` does not vanish on `D.points`, no `t` makes `P = t · nodal`. The bad event at `ζ` is that
  the nonzero difference vanishes at `ζ` (`prob_eval_eq_mul_nodal_le`, `:97`, which takes
  `S.card ≤ d`, `natDegree f ≤ d` and `natDegree q ≤ d − S.card`; the degree of the difference is
  bounded by `natDegree_sub_mul_nodal_le`, `:84`).
- **Knowledge.** `zeroTest_rbrKnowledgeSoundness` follows by `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`.
  The straight-line theorem names its extractor, as the legacy
  `oracleVerifier_knowledgeSoundnessWith` (`Component/QuotientZeroTest.lean:264`) names
  `rbrExtractor` (`:164`). The witness is `Unit`, and the extractor is the constant one:

  ```lean
  theorem zeroTest_nonAdaptiveKnowledgeSoundnessWith (hcard : D.points.card ≤ d) :
      (Choreo.oracleVerifier (zeroTest P D)).nonAdaptiveKnowledgeSoundnessWith
        (.ofStateless ⟨Choreo.uniformDraw _⟩) {q | q.1 ∈ P.language D.points} Set.univ
        (zeroTestDecoder P D) (fun _ _ _ => OptionT.mk (pure (some ())))
        ((d : ℝ≥0∞) / Fintype.card F)
  ```

  The proof goes through the explicit-state #1766 bridge
  `OracleVerifier.nonAdaptiveKnowledgeSoundnessWith_of_rbrKnowledgeSoundness`
  (`Security/Implications/KnowledgeSoundness.lean:584`), not the existential Choreo wrapper:

  1. `OracleVerifier.rbrSoundnessUsing_iff` (`Security/RoundByRound/Soundness.lean:276`) turns
     `zeroTest_rbrSoundness` into a soundness state function `S` with its local bound.
  2. `S.toKnowledgeStateFunction` (`Security/RoundByRound/KnowledgeOfSoundness.lean:66`) installs
     the root extractor `some ()` and the constant step maps, and
     `locallyBounded_toKnowledgeStateFunction` (`:87`) transfers the bound.
  3. The bridge certifies `S.toKnowledgeStateFunction.oracleStraightLineExtractor` with the decoder
     map `fun _ _ _ => some ()` and the decoder premise at `d := ()`. A new public lemma
     `extractAlong_toKnowledgeStateFunction` states `extractAlong = some ()` on every transcript.
     Its proof is `rfl`: `extractAlong` applies the root extractor to the result of the backward
     fold (`Security/RoundByRound/Extraction.lean:195–200`), and the root extractor that
     `toKnowledgeStateFunction` installs ignores that result. PR 3b uses the equation at call sites
     without unfolding the definitions. The extractor is then equal to the constant
     one by `funext`.
  4. The protocol has one challenge on every path, and the path sum is `d / |F|`.

  The new `zeroTestDecoder P D` is a `Unit` output decoder with the fields of `unitDecoder`
  (`ArkLibTest/Interactive/Choreo/Extraction.lean:67–75`): no claim, and the witness `some ()`.
  `zeroTest_nonAdaptiveKnowledgeSoundness` forgets the extractor.

### 4.6 The seams of PLONK

Two seams join a generic language to a PLONK-specific one. PLONK proves each as a set equality and
rewrites with it before `rbrSoundnessUsing_bind`:

- `copyFingerprint_outLanguage`: the output language of line 2 is
  `(accumulatorFactors ix).inLanguage H`, by definition of `accumulatorFactors ix`, whose frame is
  `gate` vanishing on `H`.
- `grandProduct_outLanguage_eq`: `(accumulatorFactors ix).outLanguage H` equals the input language
  of `(plonkResiduals ix).powerBatch`, by `vanishes_boundaryResidual_iff` and the invariance of
  `ZeroOn` under negation, which turns the generic recurrence residual into `perm`.

Both sides of each seam use the same bundle definitions and the same association, including the
empty bundle inside `WireBundle ix`.

## 5. Reading the protocol back

`Plonk.plonk_eq_bind` and `plonkAfterWitness_eq_bind` expand the block into `Choreo.bind` of
the five stages, by `rfl`, as `spartan_eq_bind` does (`Spartan/Protocol.lean:165`).

`Plonk.eval_plonk` gives the verifier's checks and output on a full transcript
`plonkTranscript a βγ Z α t ζ`. The list of checks is the single check `"quotient"`, written with
the oracle answers `a_c(ζ)`, `Z(ζ)`, `Z(ωζ)` and `t(ζ)` and the verifier's own values of the fixed
polynomials at `ζ`. The three terms appear in the paper's order and with the paper's sign: the gate
term, `α` times `perm`, and `α²` times the boundary term. The output is `()`. Spartan's
`eval_spartan` (`Spartan/Protocol.lean:262–277`) is the precedent.

`Plonk.eval_plonk_residuals` states the same check through the Mathlib polynomials: the
check holds exactly when `(gate + α perm + α² bnd).eval ζ = t.toPoly.eval ζ * (ζ ^ N − 1)`, with
the residuals built from the Mathlib views of the oracles.

The query count and order are not part of either theorem. The decision-program log of section 3.4
checks them.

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

/-- The circuit relation on the block's input claim. -/
def circuitRelation (ix : Index F) (q : (Fin ix.ℓ → F) × OracleBundle.empty.Data)
    (z : Fin (ix.m - ix.ℓ) → F) : Prop :=
  Plonk.relation ix.cs ix.ℓ ix.hℓ q.1 z
```

`wireLanguage` holds exactly when `wireRelation` holds for the sent table. This is the pointwise
hypothesis `hL` of `attachWitness_bind_extractAlong` (`AttachWitness.lean:179`): membership of
`(x, ((), a))` in `wireLanguage ix` gives `wireRelation ix (x, ()) a`, by definition.

### 6.2 Theorems

```lean
variable [Fintype F] [SampleableType F] (ix : Index F)

theorem plonk_completeness :
    (Choreo.oracleReduction (plonk ix)).completeness
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩)
      {q | wireRelation ix q.1 q.2} Set.univ
      ((((3 * ix.N : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

theorem plonk_rbrSoundness :
    (Choreo.oracleVerifier (plonk ix)).rbrSoundness {q | ∃ a, wireRelation ix q a} Set.univ
      ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩ (plonkError ix)

theorem plonk_nonAdaptiveSoundness :
    (Choreo.oracleVerifier (plonk ix)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩)
      {q | ∃ a, wireRelation ix q a} Set.univ
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

theorem plonk_rbrKnowledgeSoundness :
    (Choreo.oracleVerifier (plonk ix)).rbrKnowledgeSoundnessUsing (wireRelation ix)
      (fun _ _ out (_ : Unit) => out ∈ Set.univ) ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩
      (plonkError ix)

theorem plonk_extractAlong :
    ∃ K : KnowledgeStateFunction oracleRoles (plonkProtocolSpec ix)
        ((Fin ix.ℓ → F) × OracleBundle.empty.Data) (fun _ _ => Unit) (fun _ => Wires ix)
        (wireRelation ix)
        (fun stmt tr _ => (Choreo.oracleVerifier (plonk ix)).validAcceptance stmt tr
          {out | out ∈ Set.univ}),
      K.LocallyBounded ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩ (plonkError ix) ∧
      ∀ stmt tr, K.extractAlong stmt tr () = some tr.1

theorem plonk_nonAdaptiveKnowledgeSoundnessWith :
    (Choreo.oracleVerifier (plonk ix)).nonAdaptiveKnowledgeSoundnessWith
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩)
      {q | wireRelation ix q.1 q.2} plonkOutputRelation (plonkDecoder ix) (plonkExtractor ix)
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

theorem plonk_nonAdaptiveKnowledgeSoundness :
    (Choreo.oracleVerifier (plonk ix)).nonAdaptiveKnowledgeSoundness
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩)
      {q | wireRelation ix q.1 q.2} plonkOutputRelation (plonkDecoder ix)
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)
```

Every theorem uses the stateless uniform sampler `.ofStateless ⟨Choreo.uniformDraw (plonkProtocolSpec
ix)⟩`. None quantifies over an initial ambient state or an oracle implementation, as the legacy
completeness theorem does.

### 6.3 The extractor, the decoder and the output relation

The extractor is a definition, not the projection of an existential:

```lean
/-- The straight-line extractor of PLONK: it returns the wire polynomials of line 1 and draws no
coins. -/
def plonkExtractor (ix : Index F) :
    Extractor.OracleStraightLine (plonkProtocolSpec ix) ((Fin ix.ℓ → F) × OracleBundle.empty.Data)
      (Wires ix) (fun _ => Unit) :=
  fun _ tr _ => OptionT.mk (pure (some tr.1))

/-- The output decoder of PLONK: no claim, and the output witness `()` for every accepted
output. -/
def plonkDecoder (ix : Index F) :
    Extractor.OutputDecoder (roles := oracleRoles) (protocol := plonkProtocolSpec ix)
      (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit)
      (OracleVerifier.Output Unit OracleBundle.empty) Unit where
  claim _ _ := none
  witness _ _ _ := some ()
  convert _ _ _ := ()

/-- The output relation of PLONK: every output pair. Acceptance is the verifier's check. -/
def plonkOutputRelation : Set (OracleVerifier.Output Unit OracleBundle.empty × Unit) := Set.univ
```

`plonkDecoder ix` returns `some ()` on every acceptance, and `plonkOutputRelation` contains the
sole output pair. The knowledge statement therefore covers every accepted proof. A decoder that
returns `none` would drop every acceptance from the knowledge game. The test decoder `unitDecoder`
(`ArkLibTest/Interactive/Choreo/Extraction.lean:67–75`) has the same shape.

The proof of `plonk_nonAdaptiveKnowledgeSoundnessWith` opens the existential and rewrites:

1. Obtain `K`, its local bound and its extractor equation from `plonk_extractAlong`.
2. Apply `OracleVerifier.nonAdaptiveKnowledgeSoundnessWith_of_rbrKnowledgeSoundness`
   (`Security/Implications/KnowledgeSoundness.lean:584`) to `K`, `plonkDecoder ix` and the decoder
   `plonkDecode := fun _ _ _ => some ()`. Its premise `hrel` holds with `d := ()`. The result has
   the extractor `K.oracleStraightLineExtractor plonkDecode` (`:554`) and the error
   `⨆ path, ∑ c ∈ challengeNodesOn oracleRoles (plonkProtocolSpec ix) path, plonkError ix c`.
3. Rewrite the extractor. `K.oracleStraightLineExtractor plonkDecode stmt tr ()` is
   `OptionT.mk (pure ((some ()).bind (K.extractAlong stmt tr)))`, which is
   `OptionT.mk (pure (some tr.1))` by the extractor equation. By function extensionality it equals
   `plonkExtractor ix`.
4. Bound the error by `(7N − 3) / |F|` with `sum_plonkError_le` and
   `AdversaryModel.knowledgeSoundnessWith_mono` (`:340`).

`plonk_nonAdaptiveKnowledgeSoundness` follows by exhibiting `plonkExtractor ix`.

The Choreo wrapper `Choreo.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness`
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
legacy `n` is the full domain size, here `N`. `Choreo.rbrSoundnessUsing_bind` (`Choreo/Soundness.lean:108`)
composes the samplers and node errors with `combineDraw`. `uniformDraw_append` (`Choreo/Draw.lean:254`)
gives the sampler equation, and `nonAdaptiveSoundness_of_rbrSoundnessUsing_le` (`Choreo/Soundness.lean:346`) sums
along paths. The errors are defined into `ℝ≥0∞`, and the proofs transport the legacy arithmetic with
the cardinality of `F`.

The completeness error is `3N / |F|`, charged at the `(β, γ)` node only. For fixed wires and `β`,
each of the `3N` affine factors `a_c(h) + β S_σc(h) + γ` excludes one value of `γ`.

### 6.5 Circuit endpoints

The circuit relation `Plonk.relation ix.cs ix.ℓ ix.hℓ` has witness `Fin (m − ℓ) → F`. Two
executable adapters connect it to the wire relation:

```lean
/-- The honest prover's input: interpolate the wire columns of a circuit witness. -/
def honestWireTable (ix : Index F) (x : Fin ix.ℓ → F) (z : Fin (ix.m - ix.ℓ) → F) : Wires ix :=
  honestWires ix.domain ix.cs ix.hℓ x z

/-- The extractor's output: decode a circuit witness from extracted wires. -/
def circuitWitness (ix : Index F) (x : Fin ix.ℓ → F) (a : Wires ix) : Fin (ix.m - ix.ℓ) → F :=
  circuitExtractor ix.domain ix.cs ix.hℓ x a
```

`honestWires` (`Assembly/Data.lean:118`) and `circuitExtractor` (`:68`) are executable already.
After PR 1 their carrier is `F<N`, and `honestWires` no longer takes a positivity proof
(`Assembly/Data.lean:110` at `4e0b84ee98`).

**The circuit reduction.** `plonkCircuit` is the block with the circuit witness as input. The
prover first interpolates the wire table:

```lean
/-- PLONK for the circuit relation: a prover update interpolates the wire table, then the block
runs. -/
def plonkCircuit (ix : Index F) :
    Choreo.OracleScript (Fin ix.ℓ → F) OracleBundle.empty Unit OracleBundle.empty
      (plonkProtocolSpec ix) (Fin (ix.m - ix.ℓ) → F) Unit :=
  fun x => .proverUpdate (fun z _ => pure (honestWireTable ix x z)) (plonk ix x)

/-- The circuit extractor: decode the circuit witness from the wire table of line 1. -/
def plonkCircuitExtractor (ix : Index F) :
    Extractor.OracleStraightLine (plonkProtocolSpec ix) ((Fin ix.ℓ → F) × OracleBundle.empty.Data)
      (Fin (ix.m - ix.ℓ) → F) (fun _ => Unit) :=
  fun stmt tr _ => OptionT.mk (pure (some (circuitWitness ix stmt.1 tr.1)))
```

The verifier projection drops prover updates (`toPublic`, `Choreo/Basic.lean:378`), and
`oracleVerifier_plonkCircuit : Choreo.oracleVerifier (plonkCircuit ix) = Choreo.oracleVerifier
(plonk ix)` holds by `rfl`.

**The circuit theorems.**

```lean
theorem plonk_completeness_circuit :
    (Choreo.oracleReduction (plonkCircuit ix)).completeness
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩)
      {q | circuitRelation ix q.1 q.2} Set.univ
      ((((3 * ix.N : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

theorem exists_wireRelation_iff (q : (Fin ix.ℓ → F) × OracleBundle.empty.Data) :
    (∃ a, wireRelation ix q a) ↔ ∃ z, circuitRelation ix q z

theorem plonk_circuit_rbrSoundness :
    (Choreo.oracleVerifier (plonkCircuit ix)).rbrSoundness {q | ∃ z, circuitRelation ix q z}
      Set.univ ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩ (plonkError ix)

theorem plonk_circuit_nonAdaptiveSoundness :
    (Choreo.oracleVerifier (plonkCircuit ix)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩)
      {q | ∃ z, circuitRelation ix q z} Set.univ
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

theorem plonk_circuit_extractAlong :
    ∃ K : KnowledgeStateFunction oracleRoles (plonkProtocolSpec ix)
        ((Fin ix.ℓ → F) × OracleBundle.empty.Data) (fun _ _ => Unit)
        (fun _ => Fin (ix.m - ix.ℓ) → F) (circuitRelation ix)
        (fun stmt tr _ => (Choreo.oracleVerifier (plonkCircuit ix)).validAcceptance stmt tr
          {out | out ∈ Set.univ}),
      K.LocallyBounded ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩ (plonkError ix) ∧
      ∀ stmt tr, K.extractAlong stmt tr () = some (circuitWitness ix stmt.1 tr.1)

theorem plonk_circuit_rbrKnowledgeSoundness :
    (Choreo.oracleVerifier (plonkCircuit ix)).rbrKnowledgeSoundnessUsing (circuitRelation ix)
      (fun _ _ out (_ : Unit) => out ∈ Set.univ) ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩
      (plonkError ix)

theorem plonk_circuit_nonAdaptiveKnowledgeSoundnessWith :
    (Choreo.oracleVerifier (plonkCircuit ix)).nonAdaptiveKnowledgeSoundnessWith
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩)
      {q | circuitRelation ix q.1 q.2} plonkOutputRelation (plonkDecoder ix)
      (plonkCircuitExtractor ix)
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)

theorem plonk_circuit_nonAdaptiveKnowledgeSoundness :
    (Choreo.oracleVerifier (plonkCircuit ix)).nonAdaptiveKnowledgeSoundness
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocolSpec ix)⟩)
      {q | circuitRelation ix q.1 q.2} plonkOutputRelation (plonkDecoder ix)
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)
```

**Proof of `plonk_completeness_circuit`.** `CompleteOutside.precompose` (section 8.1) maps the
circuit relation into `wireRelation` with `honestWireTable` (`inputRelation_honestWires`,
`Assembly/Data.lean:144`, with `inputRelation_iff_polynomialRelation`). The completeness argument of
`plonk_completeness` then applies with the same bad events.

**Proof of the circuit soundness theorems.** `exists_wireRelation_iff` equates the two input
languages. A satisfying circuit witness gives a satisfying wire table by `inputRelation_honestWires`
(`Assembly/Data.lean:144`), and a satisfying wire table decodes to a circuit witness by
`relation_circuitExtractor` (`:105`), both with `inputRelation_iff_polynomialRelation` (`:87–102`).
`plonk_circuit_rbrSoundness` and `plonk_circuit_nonAdaptiveSoundness` then specialize `plonk_rbrSoundness` and
`plonk_nonAdaptiveSoundness`: the proofs rewrite by `oracleVerifier_plonkCircuit` and by the language equality
`{q | ∃ a, wireRelation ix q a} = {q | ∃ z, circuitRelation ix q z}`, which
`Set.ext exists_wireRelation_iff` gives.

**Proof of `plonk_circuit_extractAlong`.** It maps the certificate of `plonk_extractAlong`:

1. Obtain `K`, its local bound and `K.extractAlong stmt tr () = some tr.1`.
2. Map the root witness. `K₁ := K.comap id (fun stmt a => circuitWitness ix stmt.1 a)
   (fun _ _ w => w) (fun _ _ _ h => h)` (`Composition/RoundByRoundKnowledge.lean:86`) keeps the
   history states, the step maps and the leaf map of `K`. Its root relation is
   `fun stmt z => ∃ a, wireRelation ix stmt a ∧ circuitWitness ix stmt.1 a = z`.
   `BoundedAtPrefixDraw.comap` (`:135`) keeps each local bound.
3. Widen the root relation. `K₂ := K₁.widen (circuitRelation ix) hwiden`, where `hwiden` turns the
   image relation into the circuit relation by `relation_circuitExtractor` (`Assembly/Data.lean:105`)
   and `inputRelation_iff_polynomialRelation` (`:87–102`). `widen` changes only the root obligation
   and keeps the states, and `BoundedAtPrefixDraw.widen` keeps each local bound by `rfl`.
4. The extractor equation. `extractAlong_comap` and `extractAlong_widen` give
   `K₂.extractAlong stmt tr () = (K.extractAlong stmt tr ()).map (circuitWitness ix stmt.1)`, which
   is `some (circuitWitness ix stmt.1 tr.1)` by step 1.

`KnowledgeStateFunction.widen`, `BoundedAtPrefixDraw.widen`, `extractAlong_comap` and `extractAlong_widen` are
new, in `ArkLib/Interactive/Security/Composition/RoundByRoundKnowledge.lean` next to `condition` and
`comap`. `plonk_circuit_rbrKnowledgeSoundness` forgets the extractor equation. The straight-line
theorems follow by the four steps of section 6.3 with `K₂`. Step 3 there rewrites the extractor to
`plonkCircuitExtractor ix`.

**What changes from the legacy interface.** The legacy
`Plonk.Assembly.Circuit.oracleVerifier_rbrKnowledgeSoundnessWith`
(`Assembly/CircuitExtraction.lean:45–89`) certifies a named fixed-prefix backward extractor
(`Circuit.rbrExtractor`, `Circuit.knowledgeStateFunction`) whose root decodes a circuit witness.
`plonk_circuit_rbrKnowledgeSoundness` is the nodewise interaction-layer statement, existential over
a knowledge state function. `plonk_circuit_extractAlong` names what that certificate extracts.

## 7. Sharper bounds and their costs

The port proves what the legacy development proves. The table says which guarantees are sharper
than the paper's statements, what the paper and the legacy development already have, and what the
port still has to build.

| Item | What holds and what it costs |
|---|---|
| Quotient degree | With `deg B ≤ 4 (N − 1)`, the port enforces `deg t < 3N − 3` and obtains the `4 (N − 1) / \|F\|` point-check bound. Corollary 7.2 supplies `deg T < 3N` in its compiled construction. `4N − 1` follows by applying root counting to the ideal point check with that looser cutoff. The legacy degree math exists. The port still has to enforce the carrier and prove the quotient and residual degree transports. |
| Batching error | The sharper `(k − 1) / \|F\|` holds for the one-power challenge of Claim 4.6(2), including the vacuous `k = 0` case. The port reuses `prob_dotProduct_powerBatchGenerator_eq_zero_le` and the finite-domain theorem. The stage still needs the `hB` evaluation and denotation bridge and its local round-by-round proof. |
| Per-node knowledge error | The exact path sum holds. The uniform comparison is to ArkLib's Choreo wrapper, which gives `15 / \|F\|` at `N = 2` and `12 (N − 1) / \|F\|` for `N ≥ 3`. The rewrite and monotonicity step are cheap once the path sum and the `extractAlong` certificate exist. |
| Round-by-round soundness and knowledge | The new deliverable is the compositional interaction-layer certificate with explicit per-node errors. The paper already proves knowledge soundness in the ideal model. The port needs stage-local bounds, seam transport and the `attachWitness` certificate, even though the underlying algebra is reusable. |
| Named computable extractor | The deliverables are the exact executable transcript function and its interaction-layer theorems. The paper describes a wire-to-assignment extractor, and the legacy port names executable wire and circuit transcript extractors (`Assembly/Reduction.lean:298–308`, `Assembly/CircuitExtraction.lean:37–43`). The new work is the checked extractor equation, the #1766 instantiation and the circuit certificate transport. |
| Query schedule | The six reads are an operational property of the port. GWZC19 section 8.3, round 4, sends six opening values for a different set of polynomials, with linearisation in round 5. The port requires a shared executable evaluator, scope routing, a correctness law and the decision-program log test. |
| Completeness bound | GWZC19 section 5, footnote 9, describes the abort and the optional changed verifier. Totalized execution with the explicit `3N / \|F\|` bound is a quantitative guarantee with the same error as the legacy theorem. The new costs are the generic completeness plumbing and its composition with the single bad-event bound. |

GWZC19 Theorem 7.1 proves knowledge soundness of the ranged polynomial protocol by describing a
witness extractor from the wire polynomials, and Corollary 7.2 gives knowledge soundness after
compilation in the AGM. The record claims no novelty for either.

## 8. Proof plumbing

### 8.1 Completeness with an error

`Choreo.PerfectlyComplete` (`Choreo/Completeness.lean:252`) quantifies over the support of the
honest joint run. It cannot state completeness with an error, and its module docstring (`:55`)
records the gap. PLONK needs it. The record keeps the paper's verifier and proves completeness
outside a bad event at the `(β, γ)` challenge.

**The prover continues through zero denominators using totalized division.** The paper's prover
aborts when a denominator factor is zero (GWZC19 section 5, footnote 9; section 5.1 carries the
abort convention forward). The port's prover never aborts. It computes `Z` with totalized field
division, `x / 0 = 0` (`Accumulator/Computable.lean:51–55`). A zero denominator makes the paper's
ratio construction undefined, but a normalized `Z` in multiplication form can still exist: if `N_βγ
= Q_βγ`, then `Z = 1` works even at zeros. The completeness theorem claims acceptance only outside
the bad event, and its bound `3N / |F|` is an upper bound on failure. Some challenges in the bad
event can still lead to acceptance.

**The new definitions.** `ArkLib/Interactive/Choreo/CompletenessError.lean`, in oracle mode:

```lean
/-- **Completeness outside bad events.** For every input `(stmt, w) ∈ relIn`, every possible
outcome of the joint run whose transcript avoids the bad events `bad stmt` accepts the prover's
output claim, and that claim with the prover's final state lies in `relOut`. The bad events read
only the input claim and the transcript, not the prover's private state. -/
def Choreo.CompleteOutside {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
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

/-- A deterministic prover update that maps `relIn'` into `relIn` keeps completeness outside the
same bad events. -/
theorem Choreo.CompleteOutside.precompose (h : CompleteOutside s relIn relOut bad)
    (step : (stmt : StmtIn × In.Data) → P' → P)
    (hstep : ∀ stmt w, (stmt, w) ∈ relIn' → (stmt, step stmt w) ∈ relIn) :
    CompleteOutside (fun x => .proverUpdate (fun w d => pure (step (x, d) w)) (s x)) relIn' relOut bad
```

`precompose` follows from `jointRunAux_proverUpdate`, which `AttachWitness.lean:106` already uses.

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

`none` recurses with `False` at challenge nodes. `append` carries the actual move into the suffix
family and, at a leaf of `b₁`, selects the suffix at the empty transcript. Their laws:

- `occurs_none : ¬ (BadEventTree.none p).Occurs tr` and
  `bounded_none : (BadEventTree.none p).Bounded draw 0`, by recursion.
- `occurs_append`: `(b₁.append b₂).Occurs (Generic.Transcript.append p₁ p₂ tr₁ tr₂) ↔
  b₁.Occurs tr₁ ∨ (b₂ tr₁).Occurs tr₂`, with `Generic.Transcript.append` and `split`
  (`Interactive/Transcript.lean:98`, `:105`, `split_append` at `:127`), by recursion and
  associativity of disjunction.
- `bounded_append`: if `b₁.Bounded draw₁ ε₁` and `(b₂ tr₁).Bounded (draw₂ tr₁.path) (ε₂ tr₁.path)`
  for **every** prefix transcript `tr₁` on which `b₁` does not occur, then `(b₁.append b₂).Bounded
  (combineDraw roles p₁ p₂ draw₁ draw₂) (combineDraw (m := fun _ => ℝ≥0∞) roles p₁ p₂ ε₁ ε₂)`. The
  proof follows the same recursion, with the child restrictions of `combineDraw`
  (`Interactive/Composition.lean:253–266`). `Bounded` (`BadEvents.lean:148`) quantifies over every
  clean prefix, and the premise must cover zero-probability prefixes too.

**The prefix-uniform premise.** `CompleteOutside.bind` establishes correctness on the honest
support. Its boundedness is a separate obligation. To prove `hb` for the composed tree with
`bounded_append`, the suffix bound must hold at `evalClaim` of every clean prefix transcript, not only
at claims in `relMid`. A client therefore proves the suffix bound for every claim:
`∀ q, (bad₂ q).Bounded draw₂ ε₂`. PLONK has exactly that premise: `prob_badChallenge_le` bounds
`BadChallenge` by `3N / |F|` for every fixed wire table (section 4.2).

**Why the events read the claim.** `CompleteOutside.bind` indexes the suffix events by the prefix
transcript through the claim that prefix evaluation recovers, `Choreo.evalClaim (s₁ q.1) q.2 tr₁`.
Indexing by the claim keeps `CompleteOutside.bind` sound, because the suffix events in
`CompleteOutside` depend only on the input claim. The
prefix transcript cannot select a family of suffix events that depends on the prover's private
state, since the transcript does not carry that state. For example, let a prefix privately
sample a bit and pass it to the suffix without a move, let the
suffix declare its next challenge bad when it equals that bit, and let the honest prover send an
equality flag that the verifier checks. Each suffix has error `1/2`, but a transcript-only family
that covers both private bits flags both challenges and has error `1`. The API excludes such
families: `bad` takes the claim, not the witness. PLONK needs only the claim after the wire send,
which contains the wires as oracle data.

**Proof of `bind`.** It follows `PerfectlyComplete.bindPath` (`Choreo/Completeness.lean:276`) with
two new lemmas:

- `support_jointRunAux_bindPath_append`: the existing induction on the prefix script
  (`support_jointRunAux_bindPath`, `:167`) gives only `obs.2 = o₂.2`. The strengthened induction also
  returns `obs.1 = Generic.Transcript.append p₁ p₂ o₁.1 o₂.1`. At a move, it prepends the actual
  transcript value to the induction hypothesis. At a private update or a verifier run, it keeps the
  transcript protocol spec.
- `jointRunAux_claim_eq_evalClaim`: for every possible outcome `o` of a joint run, the prover's
  output claim `o.2.1.1` is `Choreo.evalClaim` of the script on `o.1`. The proof is a structural
  induction with the support hypotheses. At the leaf, the output oracle map and the evaluated
  statement are identical in `evalClaim` and `jointRunAux`, even after an earlier rejection.

The bind proof then uses the clean prefix to obtain an accepted intermediate claim in `relMid`, sets
the suffix's inherited verdict flag to `true`, and applies `h₂` at that claim.

**Proof of `completeness`.** It bounds the probability of failure by the probability that a bad
event occurs on the run:

1. `oracleReduction_runOutcome_eq_jointRun` (`Choreo/Projection.lean:668`) writes the reduction's
   run as the joint run, as `oracleReduction_completeness_of_jointRun` (`:687`) does for perfect
   completeness.
2. `RBRSoundnessTree.ofBadEvents` (`Security/RoundByRound/BadEvents.lean:222`), with initial state
   `False` and terminal predicate `(bad stmt).Occurs`, builds a tree whose `stateAt`
   (`RoundByRound/Tree.lean:300`) records whether an event has occurred. `stateAt_challengeBound`
   (`:439`) gives the local bound on a false-to-true flip at each challenge node, from `hb`.
3. `escapeAlong_of_accepts` (`Security/Implications/RoundByRound.lean:137`), applied to `stateAt`
   and `Occurs`, gives an escape along every transcript on which an event occurs. Its premises hold:
   the root state is `False`, prover moves keep the state, and at a leaf a false state means that
   no event occurred.
4. `OracleVerifier.prEvent_run_le_of_escape` (`:1243`), with the event "a bad event occurs on the
   outcome's transcript", bounds that event's probability on the honest prover's run by the path
   sum of `ε`. The reduction's `runOutcome` is definitionally this verifier run with the honest
   strategy. `runOutcome` returns `OracleComp` (`Interactive/Oracle/Reduction.lean:85–96`), and
   `oracle.experiment` interprets it as the `ProbComp` that the completeness definition measures.
5. The failure event is `¬ OutputJudgement.ofPair.honest relOut obs`. By
   `OutputJudgement.ofPair_honest_iff` (`Security/Completeness.lean:133`), the lemma that the
   perfect-completeness proof uses (`Choreo/Projection.lean:687–705`), an outcome fails when the
   verifier rejects, when the verifier's output claim differs from the prover's, or when the
   prover's claim with its final state lies outside `relOut`. `CompleteOutside` excludes all three
   off the bad events: it gives both `obs.2.2 = some obs.2.1.1` and `obs.2.1 ∈ relOut`. On the
   support of `oracle.experiment`, which lies in the support of the joint run by
   `StatefulOracle.support_experiment_subset` (VCVio), failure therefore implies
   `(bad stmt).Occurs obs.1`. Monotonicity of `Pr` on the support bounds failure by occurrence.
6. The run has total mass one. The completeness definition (`Security/Completeness.lean:79`) is a
   lower bound `1 − ε` on success, which follows from the failure bound by the complement. When the
   path sum `ε` is at least `1`, `1 − ε` is `0` in `ℝ≥0∞` and the bound holds trivially. The proof
   handles that case first if the complement lemma needs `ε ≤ 1`. `completeness_mono` (`:90`)
   adjusts the error.

**PLONK's bad events.** Lines 1, 3, 4 and 5 are perfectly complete and enter through
`PerfectlyComplete.completeOutside` with `BadEventTree.none`. Line 2 has the bad event
`BadChallenge` at its single challenge. Its bound holds for every fixed wire table, which is the
prefix-uniform premise above. The path sum is `3N / |F|`.

**Tests of PR 2.** The tests prove completeness with an error for a small two-stage script whose
second stage has a bad event read from the first stage's claim. One test exercises a suffix event
that changes with a concrete prefix oracle payload while the path of the protocol spec stays the same: the prefix
sends a value in `ZMod 3` as an oracle, and the suffix challenge is bad when it equals that value.
Two transcripts with the same path of the protocol spec and different payloads flag different challenges. The
private-bit example is an `#eval` fixture over an enumerated challenge table. For each private bit,
it lists the bad challenges of the private-state-indexed family (one of two) and of the
transcript-only family that covers both bits (two of two), with a decidable predicate for "bad".

### 8.2 Proof map

**Completeness.**

| After line | Claim | Honest relation | Stage theorem |
|---|---|---|---|
| 1 | the wires satisfy the circuit | `wireLanguage` | `attachWitness_perfectlyComplete` (`AttachWitness.lean:101`) |
| 2 | `gate` vanishes, the products agree, no denominator factor is zero | outside `BadChallenge` | `copyFingerprint_completeOutside` |
| 3 | `gate` vanishes, `Z(1) = 1`, the recurrence vanishes | `(accumulatorFactors ix).outLanguage H` | `grandProduct_perfectlyComplete` |
| 4 | `B` vanishes on `H` | `(plonkBatch ix).language H` | `powerBatch_perfectlyComplete` |
| 5 | the check holds | `Set.univ` | `zeroTest_perfectlyComplete` |

`CompleteOutside.bind` composes the stages, and `CompleteOutside.completeness` gives
`plonk_completeness`. `CompleteOutside.precompose` with `honestWireTable` gives
`plonk_completeness_circuit`.

**Round-by-round soundness.** Each stage after line 1 has a round-by-round soundness theorem from
its bad events (`oracleVerifier_rbrSoundnessUsing_of_badEvents`, `Security/Implications/BadEvents.lean:147`)
between the claims of the seam table. `rbrSoundnessUsing_bind` composes lines 2 to 5 into
`plonkAfterWitness_rbrSoundness`, with the two set equalities of section 4.6 at the seams.
`attachWitness_rbrSoundnessUsing` (`AttachWitness.lean:150`) adds line 1.
`nonAdaptiveSoundness_of_rbrSoundnessUsing_le` and `sum_plonkError_le` give `plonk_nonAdaptiveSoundness`.

**Knowledge.** `attachWitness_bind_extractAlong` (`AttachWitness.lean:179`) applied to
`plonkAfterWitness_rbrSoundness` and the pointwise `hL` of section 6.1 gives `plonk_extractAlong`.
`plonk_rbrKnowledgeSoundness` forgets the extractor equation. Section 6.3 gives the straight-line
theorems. Section 6.5 maps the certificate to the circuit relation.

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

I checked CompPoly `main` at `86af59e4b5`, which was then the ArkLib pin. None of the following
existed there. PR 0 (CompPoly#466, merged at `ab99722d73`) adds them in a new file
`CompPoly/Univariate/DegreeLT.lean`:

| Declaration | Content | Built from |
|---|---|---|
| `CPolynomial.DegreeLT R n` | a reducible short name for `↥(degreeLT (R := R) n)`, with only the carrier's `Zero` assumption; the existing instances apply through it | `Linear.lean:48–79`, `:138–151`, `:187–229` |
| `DegreeLT.toPoly` | the Mathlib view `DegreeLT R n → Polynomial.degreeLT R n` (noncomputable, for proofs), under `Semiring` and the lawful Boolean equality of `degreeLT_toPoly` | `degreeLT_toPoly` (`ToPoly/Impl.lean:226`) |
| `DegreeLT.coe_toPoly` | `(p.toPoly : R[X]) = p.1.toPoly`, by definition | definition |
| `DegreeLT.toPoly_injective`, `DegreeLT.toPoly_surjective` | the view is a bijection, with the same assumptions | `toPoly_inj` (`ToPoly/Core.lean:271`), `exists_degreeLT_toPoly_iff` (`ToPoly/Degree.lean:212`) |
| `DegreeLT.eval_eq_eval_toPoly` | `p.1.eval z = (p.toPoly : R[X]).eval z`, at the generality of `eval_toPoly` | `eval_toPoly` (`ToPoly/Impl.lean:61`) |
| `neg_mem_degreeLT`, `sub_mem_degreeLT`, `mul_mem_degreeLT` | closure under negation and subtraction (`Ring`), and `p * q ∈ degreeLT (m + n − 1)` (`Semiring`), valid at cutoff zero | `degreeLT_toPoly` and the Mathlib degree inequality |
| `CLagrange.interpolate_mem_degreeLT`, `CLagrange.eval_interpolate_at_node` | an interpolant on a finite index set `s`, with `[DecidableEq ι]` and nodes injective on `s`, has degree less than `s.card` and takes the given values; `s = ∅` gives zero | `cinterpolate_eq_interpolate` (`Lagrange.lean:226`) and Mathlib's `Lagrange` |
| `DegreeLT.interpolate` | the interpolant as an element of `DegreeLT R s.card` | the two lemmas above |
| `divByMonic_mem_degreeLT` | for monic `q` and any cutoff `n`, `p ∈ degreeLT n` gives `p.divByMonic q ∈ degreeLT (n − q.natDegree)` | `divByMonic_toPoly_eq_divByMonic` (`DivisionCorrectness.lean:488`), `Polynomial.natDegree_divByMonic`, and `divByMonic_eq_zero_iff` for the exhausted cutoff |
| `DegreeLT.divByMonic` | monic division into the carrier, over the existing commutative-ring kernel with lawful Boolean equality and `Nontrivial` | the lemma above |

The cutoff `n − q.natDegree` is right in every case. When `q.natDegree < n` the quotient has degree
`deg p − q.natDegree < n − q.natDegree`. Otherwise the quotient is zero, which lies in `degreeLT 0`.
`natDegree_divByMonic` alone cannot tell zero from a nonzero constant, and the proof uses the zero
law for that case. PR 0's tests cover cutoff zero, a divisor of degree at least `n`, and `q = 1`.
ArkLib uses the cutoff `n = d + 1`.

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

The proof of `answer_eq_eval` uses `eval_horner_eq_eval` and then `DegreeLT.eval_eq_eval_toPoly`.

The legacy carriers become abbreviations of the CompPoly carrier in the same PR:

- `GeneratorBatch.Poly d := CPolynomial.DegreeLT F d` (was `natDegree p.toPoly < d`,
  `Data/Polynomial/GeneratorBatch.lean:155`). **Cutoff change:** the old `Poly 0` is empty, and the
  new one contains `0`. With the new carrier, `batch` and `batch_toPoly` no longer need the old
  hypothesis `0 < d` (`:160`): at `d = 0` every input and the batch are zero. PR 1 removes the
  hypothesis from them and from the generator-batching component. `batch_natDegree_lt` keeps it,
  since it bounds `natDegree` by `d`.
- `FiniteDomainQuotient.Poly d := CPolynomial.DegreeLT F (d + 1)` (was `natDegree p.toPoly ≤ d`,
  `Data/Polynomial/FiniteDomainQuotient.lean:128`). The inclusive cutoff converts exactly through
  `d + 1`.

The two legacy instances `instance (d) : OracleInterface (Poly F d)` at
`ProofSystem/Component/GeneratorBatch.lean:30` and `ProofSystem/Component/QuotientZeroTest.lean:55`
are deleted in the same PR. The new instance answers the same values, and keeping them would give
two instances for the same type. PR 1 migrates every caller of the two carriers: the legacy
components and the legacy PLONK modules. Their membership proofs change from `natDegree` bounds to
`degreeLT` membership through `degreeLT_toPoly`, and unused positivity hypotheses on the row count
go away with the old carrier. The clean clients `Fri/Batched/Completeness.lean` and
`Data/CodingTheory/ReedSolomon/PowerAgreement.lean` use the mathematical batching API
(`Polynomial.generatorBatch`, `Polynomial.powerBatch`), which does not change.

The wire oracle `Fin 3 → F<N` uses the product interface `instProdForall`
(`Relation/OracleInterface.lean:157`), which answers a query `⟨c, z⟩` with `a_c(z)`. The function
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
| `Data/Polynomial/GeneratorBatch.lean` | `prob_zeroOn_generatorBatch_le_of_pointwise` (:78), `prob_zeroOn_generatorBatch_le` (:96), `Poly` (:155), executable `batch` (:160) with `batch_toPoly` (:168) |
| `Data/Polynomial/FiniteDomainQuotient.lean` | `ZeroOn` (:34), `natDegree_sub_mul_nodal_le` (:84), `prob_eval_eq_mul_nodal_le` (:97), `Poly` (:128), `nodal` (:140), executable `quotient` (:149), `quotient_identity` (:158) |
| `Data/CodingTheory/ProximityGenerator/ZeroEvading.lean` | `powerBatchGenerator` (:38), `prob_dotProduct_powerBatchGenerator_eq_zero_le` (:43) |
| `Data/Finset/CyclicProduct.lean` | `products_eq` (:49), `ratioPrefix` (:61) |

These are lemmas about polynomials, products and probabilities of polynomial events. None mentions
a reduction, a verifier or a security notion, and reusing them transfers no security theorem.

### 10.2 Legacy protocol code the port replaces

| Module | Content | Replaced by |
|---|---|---|
| `Plonk/SendWitness.lean` | the wire-sending stage | `Choreo.attachWitness` |
| `Plonk/GrandProduct/{Reduction,Completeness,Security}.lean` | the permutation stage and its proofs | `copyFingerprint`, `VanishingCheck.Univariate.grandProduct` |
| `Plonk/Batch/Reduction.lean`, `Plonk/Quotient/Reduction.lean` | the batching and quotient stages | `VanishingCheck.Univariate.powerBatch`, `VanishingCheck.Univariate.zeroTest` |
| `Plonk/Assembly/Reduction.lean`, `Plonk/Assembly/CircuitExtraction.lean` | the composed reduction, `oracleReduction_completeness` (:243, error `3n / \|F\|`), `oracleVerifier_rbrKnowledgeSoundnessWith` (:216), `error` (:211), `sum_error` (:276), `transcriptExtractor` (:298), `oracleVerifier_knowledgeSoundnessWith` (:310, error `(7n − 3) / \|F\|`), and the `Circuit.*` forms (`CircuitExtraction.lean:45–89`) | `Plonk.plonk`, `plonkCircuit` and section 6 |

The standalone components `Component/QuotientZeroTest.lean` and `Component/GeneratorBatch.lean` stay
through this stack (section 10.4). `Component/QuotientZeroTest.lean` is imported by
`Component/GeneratorBatch.lean:9`, `ArkLibTest/ProofSystem/QuotientZeroTest.lean:7` and
`ArkLib.lean`. `Component/GeneratorBatch.lean` is imported by `Plonk/GrandProduct/Reduction.lean`,
`ArkLib.lean` and `ArkLibTest/ProofSystem/GeneratorBatch.lean`.

### 10.3 Generic declarations that move out of `Plonk/` (PR 3a)

The generic stages must not import `Plonk`. Every declaration they use from `Plonk/` moves to
`ArkLib/Data/Polynomial/`, and the legacy callers are updated in the same PR.

| From | Declarations | To |
|---|---|---|
| `Plonk/Encoding/Domain.lean` | `EvaluationDomain` (:24), `nodes` (:35), `scaledNodes` (:38), `primitiveRoot` (:42), `primitiveRoot_node` (:47), `primitiveRoot_nodes` (:51), `primitiveRoot_nodes_eq_rootsOfUnity` (:64) | `EvaluationDomain.lean` |
| `Plonk/Encoding/Basic.lean` | `interpolate` (:34), `eval_interpolate` (:39), `interpolate_unique` (:44), `interpolate_eval` (:52), `Vanishes` (:57), `lagrange` (:61), `eval_lagrange` (:65) | `EvaluationDomain.lean` |
| `Plonk/Encoding/Computable.lean` | `interpolate` (:27), `interpolate_toPoly` (:32), `interpolate_mem_degreeLT` (:37), `eval_interpolate` (:44) | `EvaluationDomain.lean` |
| `Plonk/Batch/Data.lean` | `points` (:26), restated as below, and `vanishes_iff_zeroOn` (:30) | `EvaluationDomain.lean` |
| `Plonk/Quotient/Data.lean` | `points_card` (:23), `nodal_eq` (:30), `eval_nodal` (:51) | `EvaluationDomain.lean` |
| `Component/QuotientZeroTest.lean` | `Domain`, `finiteDomain`, `subgroupDomain` (:35–50) | `FiniteDomainQuotient.lean`, as `FiniteDomainQuotient.Domain` |
| new | `rootsOfUnityDomain ω hω hN`, with `evalNodal z = z ^ N − 1` and the certificate `eval_nodal` | `EvaluationDomain.lean` |
| `Plonk/Accumulator/Basic.lean` | `AccumulatorRelation` (:53), `accumulator_products_eq` (:97), `honestAccumulator` (:124), `eval_honestAccumulator` (:131), `honestAccumulator_relation` (:138) | `CyclicAccumulator.lean` |
| `Plonk/Accumulator/Residual.lean` | `boundaryResidual` (:30), `recurrenceResidual` (:34), `vanishes_boundaryResidual_iff` (:38), `eval_recurrenceResidual` (:52), `vanishes_recurrenceResidual_iff` (:57), `accumulatorRelation_iff_vanishes` (:65), `degree_boundaryResidual_le` (:81) | `CyclicAccumulator.lean` |
| `Plonk/Accumulator/Computable.lean` | `honestAccumulator` (:51), `honestAccumulator_toPoly` (:59), `honestAccumulator_mem_degreeLT` (:67), `boundaryResidual` (:73), `boundaryResidual_toPoly` (:79), `recurrenceResidual` (:85), `recurrenceResidual_toPoly` (:91) | `CyclicAccumulator.lean` |
| new | `natDegree_recurrenceResidual_le` with the budget `(N − 1) + max dN dQ` | `CyclicAccumulator.lean` |

**The points API.** The legacy `Plonk.Batch.points ω hω` is `Finset.univ.image` of the nodes and
needs `DecidableEq F`. The moved API takes the image through the node embedding:

```lean
/-- The nodes of an evaluation domain as a finite set, through the injective node map. -/
def EvaluationDomain.points (D : EvaluationDomain F n) : Finset F :=
  Finset.univ.map ⟨D.node, D.injective⟩

/-- The `n`-th roots of unity `ω ^ i` for `i < n`. -/
abbrev rootsOfUnityPoints (ω : F) (hω : IsPrimitiveRoot ω n) : Finset F :=
  (EvaluationDomain.primitiveRoot ω hω).points
```

`rootsOfUnityPoints` keeps `hω`, which supplies the injectivity through `primitiveRoot`.
`points_eq_image` connects it to the legacy image form for the updated callers. `card_points`
(`Finset.card_map`) replaces `points_card`. `prod_points : ∏ h ∈ D.points, f h = ∏ i, f (D.node i)`
(`Finset.prod_map`) is the reindexing that the grand-product contract needs (section 4.3).

**Orientation.** `recurrenceResidual` keeps its generic orientation `Z(ωX) · Q − Z · N` in
`CyclicAccumulator.lean`. `permResidual := −recurrenceResidual`, the paper-oriented difference, is a
PLONK name. It lives in `Plonk/Residuals.lean` (PR 4) with its executable form and its
`_toPoly`, vanishing and degree lemmas, which follow from the generic ones through negation.

**Interpolation after PR 0.** PR 3a moves the executable interpolation lemmas of
`Plonk/Encoding/Computable.lean` unchanged, since it does not depend on PR 0. Once PR 1 bumps the
CompPoly pin, PR 3b restates `interpolate_mem_degreeLT` and `eval_interpolate` as corollaries of
CompPoly's `CLagrange.interpolate_mem_degreeLT` and `CLagrange.eval_interpolate_at_node`.

The PLONK numerator and denominator, `BadChallenge`, the coset labels, the circuit preparation and
the PLONK degree lemmas (`Accumulator/Residual.lean:95–133`) stay in `Plonk/`. The finite-domain
lemmas and the executable quotient stay in `Data/Polynomial/FiniteDomainQuotient.lean`. The legacy
`Plonk.Batch.batch` (`Plonk/Batch/Data.lean:35`) stays, since no generic stage uses it.

### 10.4 The standalone components

`Component/QuotientZeroTest.lean:34–50,228–270` and `Component/GeneratorBatch.lean:35–67,204–245`
prove more general results than PLONK needs, and the blueprint states them
(`blueprint/src/proof_systems/simple_protocols.tex:207–253`). The port keeps every result:

| Legacy result | Choice | Reason |
|---|---|---|
| zero test over any certified finite domain | generalized: `zeroTest` takes `FiniteDomainQuotient.Domain`, and the subgroup domain is an instance (section 4.5) | cheap: the honest quotient, the degree lemma and the probability bound already work over any finite set |
| zero test on one polynomial oracle | generalized: `Residual.ofOracle` is that input (section 4.1) | cheap: a residual whose evaluator makes one query |
| zero test, fixed-prefix round-by-round knowledge and ordinary knowledge with the named extractor `rbrExtractor.foldExtractor` (`Component/QuotientZeroTest.lean:164`, `:264`) | generalized: `zeroTest_rbrKnowledgeSoundness`, and `zeroTest_nonAdaptiveKnowledgeSoundnessWith` for the named constant extractor `fun _ _ _ => OptionT.mk (pure (some ()))` (section 4.5) | cheap: `Choreo.rbrKnowledgeSoundnessUsing_of_rbrSoundnessUsing`, then the explicit-state #1766 bridge on `toKnowledgeStateFunction`; the round-by-round statement becomes nodewise, and both extractors return the only witness `()` |
| batching with a zero-evading generator over any seed type with `[SampleableType S]` | generalized: `generatorBatch G`, with `powerBatch` as the instance, and the same single instance on `S` (section 4.4) | cheap: `prob_zeroOn_generatorBatch_le_of_pointwise` and `prob_zeroOn_generatorBatch_le` already take `G` and only `[SampleableType S]` |
| batching on an arbitrary finite domain | generalized: `H` is any `Finset F` | cheap: no lemma uses the subgroup |
| batching, fixed-prefix round-by-round knowledge | generalized: `generatorBatch_rbrKnowledgeSoundness` | cheap: the same `Unit` lemma |
| batching exports the batch as a virtual output oracle, whose queries the verifier simulates by querying each input | **kept on the legacy component** for this stack | not needed by PLONK: the new batch keeps the input bundle and hands the next stage an evaluator, not an oracle. Choreo already supports the virtual oracle (`OracleMap`), and the follow-up below ports it |

PR 6 therefore repoints `def:quotient_zero_test` and its theorem to the new zero test and keeps
`def:generator_batch` and its theorem on `Component/GeneratorBatch.lean`. The legacy batch builds on
`Component/QuotientZeroTest.lean` for its output relation, its output oracle family and its composed
test (`ArkLibTest/ProofSystem/GeneratorBatch.lean:34–77`). Both component files and both tests stay.
The blueprint text of `def:generator_batch` describes the output relation as a vanishing claim of
degree at most `d`, which the repointed zero test states too.

**What the legacy batch proves.** `Component/GeneratorBatch.lean` proves four things about the
stage: query simulation of the batch oracle from the input oracles (`simulateQ_queryBatch`,
`outputSimulation`, `:84–130`), a materialized verifier output (`output`, `:65`, which
`oracleVerifier_toVerifier`, `:124`, shows the verifier returns), perfect completeness
(`oracleReduction_perfectCompleteness`, `:177`) and fixed-prefix knowledge
(`oracleVerifier_rbrKnowledgeSoundnessWith`, `:204–245`). Its output relation is definitionally the
quotient test's input relation (`relOut_eq_quotient_relIn`, `:60`). The query law and the quotient
seam are two separate guarantees. The query law comes from the query implementation. The direct
quotient seam comes from the matching output carrier and vanishing relation, not from the query
implementation. Exporting a materialized polynomial alone would lose the query law. The follow-up
keeps both guarantees.

**Follow-up.** A later PR ports the legacy batch as a component on the new layer. It needs no new
Choreo framework. `OracleMap` (`Relation/OracleBundle.lean:133–164`) pairs materialized output data
with a query implementation and a pointwise law that equates the two. `finish` accepts such a map
(`Choreo/Basic.lean:138–146`), and the public projection composes it with the route to the
verifier's input and transcript oracles (`Choreo/Public.lean:338–358`). Batched FRI uses exactly
this pattern: `combineWords` implements each query to the combined word as weighted queries to the
input words, and `batchRound` exports it at the sampled seed
(`Fri/Batched/Protocol.lean:104–168`). FRI proves round-by-round soundness of that stage and
composes it with the next verifier (`Fri/Batched/Soundness.lean:153–161`, `:200–218`). The
port follows that example:

1. An `OracleMap` sends the input family to one bounded batch polynomial built with `batchLT`. It
   widens the result into the legacy quotient input cutoff when the port keeps that interface.
2. Its query implementation simulates each evaluation of the batch with one evaluation of each
   input. `batchLT_toPoly` and `Polynomial.generatorBatch_eval`
   (`Data/Polynomial/GeneratorBatch.lean:32`) prove the law.
3. The port proves the stage's perfect completeness and nodewise knowledge, then composes the stage
   with `zeroTest (Residual.ofOracle ...)`.
4. When the blueprint switches `def:generator_batch` to the new stage, the PR replaces the legacy
   composition and query tests and deletes both component files and their tests.

PLONK itself keeps the evaluator path, which retains the input bundle.

## 11. Decisions

The maintainer confirmed decisions 1 to 8 on 2026-12-11. The second design review led to a change
of decision 8, which the maintainer confirmed the same day. After the review of PR 3b, the
maintainer chose the `Univariate/` subfolder of decision 8. Decisions 9 to 11 follow from the
others, and decision 12 follows decision 7 of #1769, which the maintainer accepted.

1. **Completeness error `3N / |F|` with the paper's checks.** Perfect completeness fails for a
   general circuit. If `Q_βγ(1) = 0` and `N_βγ(1) ≠ 0` for some `(β, γ)`, every `Z` violates the
   boundary or the recurrence at `1`. The batched point check fails too: at `ζ = 1` the gate and
   nodal values are zero, and at least one coefficient of `α` or `α²` is nonzero, which fails for
   some `α` in the support of the draw. For example, over `F₇` take two zero-selector rows, no
   public input, a shared left variable and otherwise distinct variables, all assigned zero, with
   `ω = −1`, coset multipliers `1, 2, 3` and a wiring that swaps the two left occurrences. At
   `β = γ = 1` the numerator row products are `(3, 0)` and the denominator row products are
   `(0, 4)`. The wires are valid and the products agree, but the normalized recurrence has no
   solution. In this example 37 of the 49 pairs `(β, γ)` have a zero factor. GWZC19 section 5,
   footnote 9, describes the abort, which section 5.1 carries forward, and a variant in which the
   prover proves a zero denominator and the verifier accepts. The footnote says this adds a
   negligible soundness loss. In this protocol a correctly verified zero-factor branch would add at
   most `3N / |F|` by the same affine-factor bound. That variant is a different verifier with a new
   soundness proof, and the port keeps the paper's verifier. Footnote 11 concerns the abort's
   leakage in the blinded protocol.
2. **The verifier computes the fixed polynomials** from the circuit in `ix` (section 3.1). The
   relation is then the circuit relation, with no decoding of index data, and the legacy theorems
   about `cs` apply unchanged. A later client that needs oracle access to preprocessed data must
   give that data a consistency contract with the circuit.
3. **Bounded-degree polynomials go to CompPoly.** The carrier `↥(CPolynomial.degreeLT d)` already
   exists at the pin. PR 0 adds the pure API the port needs (section 9.1). The `OracleInterface`
   instance stays in ArkLib (section 9.2).
4. **One `run` line per stage, plus `eval_plonk`.** The record writes the block with one `run` line
   per stage, `plonk_eq_bind` is `rfl`, and `eval_plonk` reads the unfolded moves back (section 5).
5. **`(β, γ)` is one challenge in `F × F`.** The product sampler draws the coordinates
   independently, no prover move separates them, and `prob_fingerprint_eq_zero_le` is stated for
   the joint pair. Two nodes would need a bound on bad `β` prefixes and one on `γ` conditional on
   them.
6. **No blinding in this record.** A later record will specify blinding and zero knowledge: the
   blinding scalars, the observations available to a simulator, the challenge domains and the
   treatment of denominator aborts.
7. **The prepared circuit and `2 ≤ N`.** The public inputs occupy `ℓ` reserved rows. Preparation
   has executable maps in both directions that preserve the circuit relation. At `N = 1` the
   identity-label terms `k_c X` exceed the degree bound `N − 1`, and the degree estimates would
   change.
8. **`VanishingCheck/Univariate/` holds the generic blocks.** The blocks are in
   `ArkLib/ProofSystem/VanishingCheck/Univariate/` with the namespace `VanishingCheck.Univariate`.
   Every block checks or reduces a claim that a univariate polynomial vanishes on a finite domain.
   ArkLib also has a multilinear check of the same kind of claim: the Sum-check zero-check on the
   Boolean cube. `ProofSystem/Sumcheck/ZeroCheck.lean` defines its language
   (`Sumcheck.Summand.zeroCheckLanguage`) and the reduction `zeroCheckReduction`. The
   reduction draws `τ` (`drawEqPoint`, with `drawEqPoint_rbrSoundnessUsing`) and runs Sum-check on the
   claim `∑ y, eq(τ, y) · G(y) = 0`. `Summand.zeroCheck` in `Checked.lean` adds the final check.
   Spartan runs the draw and the weighted Sum-check stages itself. Hachi has a
   second multilinear zero-check in `Commitments/Functional/Hachi/ZeroCheck/`. `VanishingCheck/`
   names the concept, and `Univariate/` marks the setting of these blocks. The maintainer first
   confirmed `SubgroupCheck/` for blocks over a multiplicative subgroup. The second review asked
   that the zero test and the batch be as general as the legacy components (section 10.4). After
   that change, three of the four blocks work over any finite domain, and only the grand product
   needs a subgroup. The name `SubgroupCheck` would then mislead, and the maintainer confirmed
   `VanishingCheck/` after the second review. The third review also recommended
   `VanishingCheck/`. After the review of PR 3b, the maintainer chose the `Univariate/` subfolder
   to separate the univariate blocks from the multilinear zero-check. Lemmas over an arbitrary
   finite domain stay in `Data/Polynomial/`, and the generic domain and accumulator operations
   move there (section 10.3).
9. **One evaluator for the batch.** `plonkEval` makes five queries and the zero test one more
   (section 3.4). The generic batch accepts this evaluator with its correctness law.
10. **The quotient has degree less than `3N − 3`** (section 7).
11. **The witness of the block is the wire table.** `Choreo.attachWitness` sends it, and the
    extractor returns `tr.1`. The circuit witness enters through `plonkCircuit` and the mapped
    certificate of section 6.5.
12. **Names.** The PLONK declarations are in the namespace `Plonk` and the folder
    `ArkLib/ProofSystem/Plonk/`, next to the legacy modules. Decision 7 of #1769, which the
    maintainer accepted, drops the `Choreo/` and `Relative/` markers from the folders and namespaces
    of interaction-layer protocols. Later ports go directly into the protocol's folder. This record
    first planned `Plonk/Choreo/` and the namespace `Plonk.Choreo`, and #1769 changes both to
    `Plonk`. Under #1769, a port whose file name would collide with a legacy file in the same folder
    picks another name. On `main` at `4e0b84ee98`, `Plonk/` holds the legacy `SendWitness.lean` and
    the subfolders `Accumulator/`, `Assembly/`, `Batch/`, `Encoding/`, `GrandProduct/`, `Quotient/`
    and `Relation/`. No umbrella file `Plonk.lean` sits beside the folder. The port's files `Index`,
    `Residuals`, `Fingerprint`, `ProtocolSpec`, `Security` and `Circuit` therefore collide with no
    legacy file. The port's test is `ArkLibTest/ProofSystem/Plonk/Protocol.lean`, not `Choreo.lean`.
    The legacy tests in that folder are `Accumulator`, `Assembly`, `Encoding`, `Fingerprint`,
    `GrandProduct` and `Relation`. At that commit, no declaration that this record plans for the
    namespace `Plonk` exists in the legacy namespace `Plonk` (`ProofSystem/Plonk/` and
    `ConstraintSystem/Plonk.lean`). PR 4 reruns that check. Inside the namespace `Plonk`, a relative
    name such as `GrandProduct.foo` can resolve to the legacy namespace `Plonk.GrandProduct`. PR 4
    therefore writes reused legacy names and univariate block names in full where the two could be
    confused. No rename PR follows the removal of the
    legacy reductions.

## 12. Departures from the paper

- **No zero knowledge yet.** GWZC19 section 8 adds the blinding scalars `b₁, …, b₁₁`, draws
  challenges from `F \ H` and splits `t` into three parts. The port has none of these and claims no
  zero knowledge. A later record will specify blinding and zero knowledge (decision 6).
- **The polynomial IOP alone.** Oracles replace KZG commitments. Round 5 (the opening challenge `v`
  and the opening proofs) and the linearisation are out of scope.
- **Conventions.** The row numbering, the public-input sign, the prepared index polynomials and the
  recurrence sign are as in section 3.1.
- **Domain size.** The paper assumes a positive number of gates. The port requires `2 ≤ N`
  (section 3.2).
- **The verifier computes the fixed polynomials** (decision 2).
- **The prover continues through zero denominators using totalized division** (section 8.1) instead
  of aborting.

## 13. PR plan

Every PR keeps the current public clients and tests building. PR 4 puts the PLONK files in the
folder `ArkLib/ProofSystem/Plonk/` and their declarations in the namespace `Plonk` (decision 12),
and no rename PR follows. The stack has a CompPoly PR and eight ArkLib PRs. PRs 2 and 3a do not
depend on PR 0 and can start at once.

0. **CompPoly: `feat(univariate): API for polynomials of bounded degree`.** In a CompPoly worktree
   off `origin/main` (`86af59e4b5`). Adds `CompPoly/Univariate/DegreeLT.lean` with the
   declarations of section 9.1 and their tests, including cutoff zero, a divisor of degree at least
   the cutoff, and `q = 1`. Unblocks PR 1.
1. **`feat(polynomial): CompPoly bounded-degree polynomials as oracles`.** Bumps the CompPoly pin
   to the merge of PR 0. Adds `ArkLib/Relation/OracleInterface/CPolynomial.lean` (section 9.2).
   Redefines `GeneratorBatch.Poly` and `FiniteDomainQuotient.Poly` on the CompPoly carrier, states
   the cutoff change at `d = 0`, deletes the two legacy instances, and migrates the legacy
   components and the legacy PLONK modules. Adds a test with `#eval` of oracle answers. Unblocks
   PRs 3b and 4.
2. **`feat(choreo): completeness with an error from bad events at challenge lines`.** Adds
   `ArkLib/Interactive/Choreo/CompletenessError.lean` with `CompleteOutside`, `evalClaim`,
   `completeness`, `completeOutside`, `bind` and `precompose`, and adds `BadEventTree.none` and
   `BadEventTree.append` with their laws (section 8.1). Adds the lemmas
   `support_jointRunAux_bindPath_append` and `jointRunAux_claim_eq_evalClaim`. The proof of
   `completeness` follows the route of section 8.1 through `RBRSoundnessTree.ofBadEvents`,
   `escapeAlong_of_accepts` and `OracleVerifier.prEvent_run_le_of_escape`. The tests are those of
   section 8.1: a two-stage script, a suffix event that changes with a prefix oracle payload on the
   same path of the protocol spec, and the private-bit `#eval` fixture. Independent of PRs 0, 1 and 3. Unblocks
   PR 5.
3. **Generic blocks, in three PRs.** Each leaves the legacy tests buildable.
   - **3a. `refactor(polynomial): move the generic domain and accumulator mathematics out of
     Plonk`.** The moves of section 10.3 to `ArkLib/Data/Polynomial/EvaluationDomain.lean`,
     `ArkLib/Data/Polynomial/CyclicAccumulator.lean` and `FiniteDomainQuotient.lean`, with the points
     API, `rootsOfUnityDomain` and `natDegree_recurrenceResidual_le`. Updates the legacy callers,
     including both components and their tests, and runs the blueprint declaration check that
     CI runs (`checkdecls` on `blueprint/lean_decls`).
     Independent of PRs 0 to 2.
   - **3b. `feat(vanishing-check): residuals, generator batching and the zero test over finite
     domains`.** `ArkLib/ProofSystem/VanishingCheck/Univariate/{Residual,GeneratorBatch,ZeroTest}.lean`
     with the contracts of sections 4.1, 4.4 and 4.5, including the knowledge theorems,
     `zeroTestDecoder` and `zeroTest_nonAdaptiveKnowledgeSoundnessWith`, and
     `GeneratorBatch.batchLT` with `batchLT_toPoly` in `Data/Polynomial/GeneratorBatch.lean`. Adds
     `extractAlong_toKnowledgeStateFunction` to
     `Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean`.
     Restates the interpolation lemmas as corollaries of PR 0 (section 10.3). Tests under
     `ArkLibTest/ProofSystem/VanishingCheck/Univariate/` run the zero test on a `finiteDomain` of
     arbitrary points and on `rootsOfUnityDomain`, and the batch with a generator that is not a
     power generator, as `ArkLibTest/ProofSystem/GeneratorBatch.lean` does. Depends on PRs 1 and 3a.
   - **3c. `feat(vanishing-check): the grand product over a multiplicative subgroup`.**
     `ArkLib/ProofSystem/VanishingCheck/Univariate/GrandProduct.lean` with the contract of
     section 4.3 and its test. Depends on PR 3b.
4. **`feat(plonk): PLONK as a protocol block, with round-by-round soundness and knowledge`.**
   `ArkLib/ProofSystem/Plonk/{Index,Residuals,Fingerprint,Protocol,Security}.lean`.
   `Residuals.lean` holds `permResidual`, `plonkResiduals`, `plonkBatch`, `plonkBatch_toPoly` and
   `plonkEval`. Theorems: `plonk_eq_bind`, `plonkAfterWitness_eq_bind`, `eval_plonk`,
   `eval_plonk_residuals`, `copyFingerprint_rbrSoundness`, `plonkAfterWitness_rbrSoundness`,
   `plonk_rbrSoundness`, `plonk_nonAdaptiveSoundness`, `sum_plonkError_le`, `plonk_rbrKnowledgeSoundness`,
   `plonk_extractAlong`. The sampler equation comes from `uniformDraw_append`, and a test checks
   the composed node errors on the actual protocol. `ArkLibTest/ProofSystem/Plonk/Protocol.lean`
   runs the honest prover and the verifier with `#eval` over `ZMod` on a small circuit, reads back
   the full transcript, logs the decision program of section 3.4, and runs the sign fixture of
   section 3.5 against `t = 2X² + 7X − 1`. A compiled check `scripts/PlonkRuntime.lean` (a
   `lean_exe` like `sumcheck-runtime` in `lakefile.toml`) runs the prover, the verifier and the
   sampler. Depends on PRs 1 and 3c.
5. **`feat(plonk): completeness and straight-line knowledge soundness of PLONK, for wires and
   circuits`.** `Plonk/Security.lean` and `Plonk/Circuit.lean`. Theorems:
   `copyFingerprint_completeOutside`, `plonk_completeness`, `plonk_nonAdaptiveKnowledgeSoundnessWith`,
   `plonk_nonAdaptiveKnowledgeSoundness`, `oracleVerifier_plonkCircuit`, `plonk_completeness_circuit`,
   `exists_wireRelation_iff`, `plonk_circuit_rbrSoundness`, `plonk_circuit_nonAdaptiveSoundness`,
   `plonk_circuit_extractAlong`, `plonk_circuit_rbrKnowledgeSoundness`,
   `plonk_circuit_nonAdaptiveKnowledgeSoundnessWith`, `plonk_circuit_nonAdaptiveKnowledgeSoundness`, with the
   definitions `plonkExtractor`, `plonkDecoder`, `plonkOutputRelation`, `circuitRelation`,
   `honestWireTable`, `circuitWitness`, `plonkCircuit` and `plonkCircuitExtractor`. Adds
   `KnowledgeStateFunction.widen`, `BoundedAtPrefixDraw.widen`, `extractAlong_comap` and `extractAlong_widen`
   to `Interactive/Security/Composition/RoundByRoundKnowledge.lean`. Uses the merged #1766. Its
   tests evaluate `plonkExtractor` and `plonkCircuitExtractor` directly on a transcript of an
   accepted run, and test rejection through the extraction game or an outcome wrapper that branches
   on the verdict, as `extractOutcome` does in `ArkLibTest/Interactive/Choreo/Extraction.lean:99–121`.
   Depends on PRs 2 and 4.
6. **`refactor(plonk)!: remove the legacy PLONK reductions`.** Depends on PR 5.
   - **Deletes** `Plonk/SendWitness.lean`, `Plonk/GrandProduct/{Reduction,Completeness,Security}.lean`,
     `Plonk/Batch/Reduction.lean`, `Plonk/Quotient/Reduction.lean` and
     `Plonk/Assembly/{Reduction,CircuitExtraction}.lean`. The components
     `Component/{QuotientZeroTest,GeneratorBatch}.lean` stay (section 10.4).
   - **Tests.** Deletes `ArkLibTest/ProofSystem/Plonk/GrandProduct.lean` and removes the parts of
     `ArkLibTest/ProofSystem/Plonk/Assembly.lean` that import `CircuitExtraction`. The tests of
     PRs 3b to 5 cover the same behaviour on the new layer.
     `ArkLibTest/ProofSystem/{GeneratorBatch,QuotientZeroTest}.lean` stay.
   - **Blueprint, PLONK.** In `blueprint/src/proof_systems/plonk.tex`, repoints lines 19–20
     (`Plonk.Assembly.oracleReduction`, `Plonk.Assembly.rel`, `Plonk.GrandProduct.InputRelation`)
     to `plonk` and `wireRelation`. Line 22
     (`\uses{def:sendsinglewitness_oracle_reduction,def:generator_batch,def:quotient_zero_test}`)
     drops `def:generator_batch`, since the new block does not use the legacy batch, and keeps the
     repointed `def:quotient_zero_test`. Line 33 replaces its reference to
     `def:generator_batch` with a plain description of power batching, and line 36 keeps its
     reference to `def:quotient_zero_test`. The completeness paragraph (lines 42–48) cites `plonk_completeness` and
     `plonk_completeness_circuit` and states the stateless uniform sampler in place of "every
     initial distribution of the shared oracle state and every implementation of that oracle".
     Lines 52–54 (`oracleVerifier_rbrKnowledgeSoundnessWith`, `error`, `sum_error`,
     `transcriptExtractor`, `oracleVerifier_knowledgeSoundnessWith`) become
     `plonk_rbrKnowledgeSoundness`, `plonkError`, `sum_plonkError_le`, `plonkExtractor` and
     `plonk_nonAdaptiveKnowledgeSoundnessWith`. The circuit theorem (lines 79–90) cites `Plonk.relation`,
     `plonkCircuit`, `circuitRelation`, `plonk_circuit_rbrKnowledgeSoundness`,
     `plonk_circuit_extractAlong` and `plonk_circuit_nonAdaptiveKnowledgeSoundnessWith`, and its text states
     nodewise round-by-round knowledge soundness, the extractor equation and knowledge soundness
     with error `(7N − 3) / |F|`.
   - **Blueprint, components.** In `blueprint/src/proof_systems/simple_protocols.tex`, repoints
     `def:quotient_zero_test` (lines 207–227) and its theorem to
     `VanishingCheck.Univariate.zeroTest`, `Residual.ofOracle`, `FiniteDomainQuotient.Domain`,
     `zeroTest_perfectlyComplete`, `zeroTest_rbrKnowledgeSoundness` and
     `zeroTest_nonAdaptiveKnowledgeSoundnessWith`, and states the round-by-round claim as nodewise.
     `def:generator_batch` and its theorem (lines 233–253) stay.
     The `SendSingleWitness` and `SendWitness` entries (lines 43–119) cite the generic
     `Component/SendWitness.lean`, which stays.
   - **Declaration index.** In `blueprint/lean_decls`, replaces lines 284–297 (`Plonk.Assembly.*`,
     `Plonk.GrandProduct.InputRelation`; `Plonk.relation` stays) and 370–373 (`QuotientZeroTest.*`).
     Lines 150–152 (`GeneratorBatch.*`) and 452–454 (`SendWitness.*`) stay.
   - **Docs.** Rewrites the PLONK paragraph of `docs/wiki/repo-map.md` (lines 203–252), adds the
     `VanishingCheck.Univariate` blocks to its component paragraph, and updates the component list
     in `docs/design/interaction-layer/oracle-consolidation.md:798`.
   - **Checks.** Regenerates `ArkLib.lean` through the repository workflow and runs the blueprint
     declaration check that CI runs (`checkdecls` on `blueprint/lean_decls`).

The clean data modules of section 10.1 stay. A later cleanup may move `GrandProduct/Data.lean`,
`Assembly/Data.lean` and the PLONK parts of `Accumulator/` next to the port's files in `Plonk/`.
The follow-up of section 10.4 removes the two components.
