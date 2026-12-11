# D20. PLONK as a `protocol` block

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** the PLONK stack planned in section 10. No PR exists yet.
**Scope:** the polynomial IOP of PLONK (GWZC19, sections 5 to 7, rolled out in section 8.3 without
blinding), written in the `protocol` notation (D15), with its completeness, round-by-round
soundness and knowledge soundness, soundness and straight-line knowledge soundness. The commitment
scheme and Fiat–Shamir are out of scope. The planned files are:

- `ArkLib/Data/Polynomial/DegreeLT.lean`: executable polynomials of bounded degree as oracles
  (section 4.1).
- `ArkLib/Interactive/Choreo/CompletenessError.lean`: completeness with an error from bad events
  at challenge lines (section 4.4).
- `ArkLib/ProofSystem/SubgroupCheck/`: four blocks over the multiplicative subgroup `H` of `N`-th
  roots of unity, each reusable outside PLONK: `Residual.lean`, `PowerBatch.lean`, `ZeroTest.lean`
  and `GrandProduct.lean` (section 4.3).
- `ArkLib/ProofSystem/Plonk/Choreo/`: `Index.lean` (the common preprocessed input),
  `Fingerprint.lean` (the copy-constraint challenge), `Protocol.lean` (the block, its expansion
  and its read-back), and `Security.lean` (the relations, the errors and the security theorems).

Every Lean block in this record is intended, not existing. Code citations are `path:line` at
2799d53bc6 unless they say otherwise. The round-by-round to straight-line knowledge theorem is in
[#1766](https://github.com/Verified-zkEVM/ArkLib/pull/1766), which is open and not on 2799d53bc6.
Its citations are at that PR's head a26e55e4af.

## 1. Goal

PLONK should read in ArkLib as it reads in the paper, and its security should be proved in the
interaction layer from the theorems of its stages, round by round, with a bad event at each
challenge line. No module of the port imports `ArkLib.OracleReduction`,
`ArkLib.Interactive.Legacy`, `ArkLib.ProofSystem.Component` or a legacy PLONK reduction. No legacy
security theorem is transferred. The port reuses the legacy development's pure mathematics, which
section 2 lists module by module.

The honest prover, the verifier, the challenge sampler and the extractors are computable and run
with `#eval`. `noncomputable` appears only in analysis: the Mathlib view of an executable
polynomial, the error functions and the proofs.

## 2. What the legacy PLONK provides

The legacy PLONK is in `ArkLib/ProofSystem/Plonk/`, with the circuit model in
`ArkLib/ProofSystem/ConstraintSystem/Plonk.lean` and shared lemmas in `ArkLib/Data/`. I checked the
transitive imports of every module. A module is *clean* when its import closure contains no
`ArkLib.OracleReduction`, `ArkLib.Interactive.Legacy` or `ArkLib.ProofSystem.Component` module.

### 2.1 Clean mathematics the port reuses

| Module | What the port takes from it |
|---|---|
| `ConstraintSystem/Plonk.lean` | `Gate`, `Selector`, `ConstraintSystem` (:116), `accepts` (:123), `CopyConstraintsSatisfied` (:190), `isPreparedFor` (:202), the circuit relation `relation cs ℓ hℓ` (:214) |
| `Plonk/Relation/Basic.lean` | `occurrences` (:26), `rowResidual` (:82), `occurrenceRelation` (:101) |
| `Plonk/Relation/Prepared.lean` | `prepare` (:108), `decodePrepared` (:183), `clearPublicConstants` (:212), `publicInputTerm` (:217) |
| `Plonk/Relation/PermutationFingerprint.lean` | `labelEmbedding` (:25), `copyConstraints_iff_fingerprint_eq_zero` (:44), and the bound `prob_fingerprint_eq_zero_le` (:55) of `(3n − 1) / \|F\|` for a joint uniform `(β, γ)` |
| `Plonk/Encoding/Domain.lean` | `EvaluationDomain` (:24), `primitiveRoot` (:42), `CosetLabels` with `k₁`, `k₂` (:74), `label_injective` (:135) |
| `Plonk/Encoding/Basic.lean` | the Mathlib polynomials of the encoding, `PolynomialRelation` (:248), `polynomialRelation_iff_occurrenceRelation`, `relation_iff_polynomialRelation` (:280), `degree_gatePolynomial_le` (:177) |
| `Plonk/Encoding/Computable.lean` | executable `interpolate` (:27, through CompPoly's `CLagrange.interpolate`), `selectorPolynomials` (:49), `permutationPolynomials` (:63), `publicInputPolynomial` (:68), each with a `_toPoly` lemma |
| `Plonk/Accumulator/Basic.lean` | `AccumulatorRelation` (:53), `accumulator_products_sub_eq_fingerprint` (:58), `accumulator_products_eq` (:97), `fingerprint_eq_zero_of_accumulator` (:110), `honestAccumulator_relation` (:138), `BadChallenge` (:165), `prob_badChallenge_le` (:180, bound `3n / \|F\|`) |
| `Plonk/Accumulator/Residual.lean` | `boundaryResidual` (:30), `recurrenceResidual` (:34), `accumulatorRelation_iff_vanishes` (:65), and the degree bounds (:81 to :133) |
| `Plonk/Accumulator/Computable.lean` | executable `accumulatorNumerator` (:27), `accumulatorDenominator` (:32), `honestAccumulator` (:51), `boundaryResidual` (:73), `recurrenceResidual` (:85), each with a `_toPoly` lemma |
| `Plonk/GrandProduct/Data.lean` | `residualDegree n = 4 (n − 1)` (:38), the executable residuals `gate` (:68), `recurrence` (:96), `boundary` (:118) with `eval_gate` (:135), `eval_recurrence` (:171), `eval_boundary` (:181), `residuals` (:190), the executable `honestAccumulator` (:196) |
| `Plonk/Batch/Data.lean`, `Plonk/Quotient/Data.lean` | the finite set of `N`-th roots of unity, `points_card`, `nodal_eq : nodal = X ^ N − 1`, `eval_nodal` |
| `Plonk/Assembly/Data.lean` | `error_sum` (:23, `(3n − 1) + 2 + 4(n − 1) = 7n − 3`), `occurrences` (:55), `circuitExtractor` (:68), `inputRelation_iff_polynomialRelation` (:87), `relation_circuitExtractor` (:105), `honestWires` (:118), `inputRelation_honestWires` (:144) |
| `Data/Polynomial/GeneratorBatch.lean` | `Poly d` (:155), executable `batch` with `batch_toPoly` (:168), `prob_zeroOn_generatorBatch_le` (:96) |
| `Data/Polynomial/FiniteDomainQuotient.lean` | `ZeroOn` (:34), `prob_eval_eq_mul_nodal_le` (:97, bound `d / \|F\|`), `Poly d` (:128), `nodal` (:140), executable `quotient` (:149), `quotient_identity` (:158) |
| `Data/CodingTheory/ProximityGenerator/ZeroEvading.lean` | `powerBatchGenerator` (:38) and `prob_dotProduct_powerBatchGenerator_eq_zero_le` (:43) |
| `Data/Finset/CyclicProduct.lean` | `products_eq` (:49), `ratioPrefix` (:61) |
| `Data/Polynomial/PermutationFingerprint.lean`, `Data/Polynomial/AffineFactorBadChallenge.lean` | the fingerprint polynomial and the zero-factor bound behind `prob_fingerprint_eq_zero_le` and `prob_badChallenge_le` |

These are lemmas about polynomials, products and probabilities of polynomial events. None of them
mentions a reduction, a verifier or a security notion. Reusing them transfers no security
theorem.

### 2.2 Legacy protocol code the port replaces

| Module | Content | Replaced by |
|---|---|---|
| `ProofSystem/Component/QuotientZeroTest.lean` | the legacy quotient zero test; it imports `OracleReduction.Security.GuardedBridges` | `SubgroupCheck.zeroTest` |
| `ProofSystem/Component/GeneratorBatch.lean` | the legacy generator batching, built on `QuotientZeroTest` | `SubgroupCheck.powerBatch` |
| `Plonk/SendWitness.lean` | the wire-sending stage | `Choreo.attachWitness` |
| `Plonk/GrandProduct/{Reduction,Completeness,Security}.lean` | the permutation stage and its proofs | `copyFingerprint` and `SubgroupCheck.grandProduct` |
| `Plonk/Batch/Reduction.lean`, `Plonk/Quotient/Reduction.lean` | the batching and quotient stages | `SubgroupCheck.powerBatch`, `SubgroupCheck.zeroTest` |
| `Plonk/Assembly/Reduction.lean`, `Plonk/Assembly/CircuitExtraction.lean` | the composed reduction with `rounds = ![1, 2, 1, 2]`, `oracleReduction_completeness` (:243, error `3n / \|F\|`), `oracleVerifier_rbrKnowledgeSoundnessWith` (:216), `error` (:211), `sum_error` (:276), `transcriptExtractor` (:298), `oracleVerifier_knowledgeSoundnessWith` (:310, error `(7n − 3) / \|F\|`), and their `Circuit.*` forms | `Plonk.Choreo.plonk` and section 6 |

The brief's list of legacy modules omitted `Component/QuotientZeroTest.lean`. It is legacy: it
imports `ArkLib.OracleReduction.Security.GuardedBridges`, and `Component/GeneratorBatch.lean`
imports it. Its only other consumer is the test `ArkLibTest/ProofSystem/QuotientZeroTest.lean`.
`Component/GeneratorBatch.lean` is imported only by `Plonk/GrandProduct/Reduction.lean`,
`ArkLib.lean` and the test `ArkLibTest/ProofSystem/GeneratorBatch.lean`.

Two clean modules outside PLONK import the shared data: `ArkLib/Data/CodingTheory/ReedSolomon/
PowerAgreement.lean` and `ArkLib/ProofSystem/Fri/Choreo/Batched/Completeness.lean` both import
`ArkLib.Data.Polynomial.GeneratorBatch`. Section 4.1 changes `GeneratorBatch.Poly`, and the PR that
changes it must keep both building.

## 3. The protocol as written

### 3.1 Parameters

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
is the domain. Write `N` for `ix.N` and `H = {1, ω, …, ω ^ (N − 1)}`. The prepared circuit
reserves the first `ℓ` rows for the public inputs (`Relation/Prepared.lean`), as the legacy
development does. The bound `2 ≤ N` is the hypothesis of the legacy degree lemmas
(`degree_accumulatorNumerator_le`, `Accumulator/Residual.lean:95`).

The field `F` has `[Field F] [DecidableEq F]`. Soundness also needs `[Fintype F]
[SampleableType F]`. The protocol draws `(β, γ)` from `F × F`, whose `SampleableType` instance is
VCVio's product instance.

The fixed polynomials (the selectors `q_M, q_L, q_R, q_O, q_C`, the permutation polynomials
`S_σ1, S_σ2, S_σ3`, the public-input polynomial `PI` and the Lagrange polynomial `L₀` at `1`) are
executable functions of `ix` and the public input `x`, computed by `Encoding/Computable.lean`. The
verifier evaluates them at `ζ` itself (section 8, decision 2). The identity permutation is `k_c X`, which the
verifier also evaluates itself, as in GWZC19 section 8.1.

The witness of the block is the table of wire polynomials,
`Wires ix := Fin 3 → CPolynomial.DegreeLT F N` (section 4.1). The circuit witness
`Fin (m − ℓ) → F` enters through the corollaries of section 6.4.

### 3.2 The block

```lean
def plonk (ix : Index F) :
    Choreo.OracleScript (Fin ix.ℓ → F) OracleBundle.empty Unit OracleBundle.empty
      (plonkProtocol ix) (Wires ix) Unit :=
  protocol
    input x
    run Choreo.attachWitness (wireInterface ix)
    run copyFingerprint ix
    run (accumulatorFactors ix).grandProduct ix.ω
    run (residuals ix).powerBatch
    run (batchedResidual ix).zeroTest ix.ω ix.N
```

The stage blocks, written in the notation:

```lean
-- Choreo.attachWitness (wireInterface ix): line 1 (#1756, AttachWitness.lean:78)
protocol
  input x, oracles M, witness w
  prover sends oracle z : Wires ix using wireInterface ix := w
  output x, oracles M.weaken.pair z, witness ()

-- copyFingerprint ix: line 2, PLONK-specific
protocol
  input x, oracles a
  verifier sends challenge βγ : F × F
  output (x, βγ), oracles a

-- G.grandProduct ω: line 3, general (G : SubgroupCheck.GrandProduct …)
protocol
  input s, oracles o
  prover sends oracle Z : CPolynomial.DegreeLT F N := G.honestAccumulator s o
  output s, oracles o.weaken.pair Z

-- R.powerBatch: line 4, general (R : Fin k → SubgroupCheck.Residual …)
protocol
  input s, oracles o
  verifier sends challenge α : F
  output (s, α), oracles o

-- P.zeroTest ω N: line 5, general (P : SubgroupCheck.Residual … d)
protocol
  input s, oracles o
  prover sends oracle t : CPolynomial.DegreeLT F (d + 1 - N) := P.quotient s o
  verifier sends challenge ζ : F
  verifier runs v := P.evalAt s ζ
  verifier queries tζ := t ζ
  verifier checks "quotient" : v = tζ * (ζ ^ N - 1)
  output ()
```

Unfolded, the block makes the moves of GWZC19 section 8.3, rounds 1 to 4, without blinding and
without the opening round 5, which belongs to the commitment scheme:

```text
input x, witness a
prover sends oracle a : Fin 3 → DegreeLT F N                       -- round 1: a, b, c
verifier sends challenge (β, γ) : F × F                            -- round 2
prover sends oracle Z : DegreeLT F N := honestAccumulator …        -- round 2: z
verifier sends challenge α : F                                     -- round 3
prover sends oracle t : DegreeLT F (3N − 3) := batch /ₘ (X^N − 1)  -- round 3: t
verifier sends challenge ζ : F                                     -- round 4
verifier queries ā c := a (c, ζ) for c < 3
verifier queries z̄ := Z ζ
verifier queries z̄ω := Z (ω ζ)
verifier queries t̄ := t ζ
verifier checks "quotient" :
  gate(ā, ζ) + α · perm(ā, z̄, z̄ω, ζ) + α² · L₀(ζ) (z̄ − 1) = t̄ (ζ ^ N − 1)
```

Here `gate(ā, ζ) = q_M ā₀ ā₁ + q_L ā₀ + q_R ā₁ + q_O ā₂ + q_C + PI` at `ζ`, and
`perm = z̄ ∏_c (ā_c + β k_c ζ + γ) − z̄ω ∏_c (ā_c + β S_σc(ζ) + γ)`, with `k₀ = 1`. This is
GWZC19's quotient identity at `ζ`, term by term, with `d = 4 (N − 1)` and
`d + 1 − N = 3N − 3`.

| Line | Stage | Moves | Paper | Reusable |
|---|---|---|---|---|
| 1 | `Choreo.attachWitness` | the prover sends the wire polynomials `a₀, a₁, a₂` as one oracle | round 1 | yes, exists |
| 2 | `copyFingerprint` | the verifier draws `(β, γ)` | round 2, challenges | PLONK-specific |
| 3 | `grandProduct` | the prover sends the accumulator `Z` | round 2, `z` | yes, new |
| 4 | `powerBatch` | the verifier draws `α` | round 3, challenge | yes, new |
| 5 | `zeroTest` | the prover sends `t`, the verifier draws `ζ`, queries `a`, `Z` at `ζ` and `ωζ`, `t`, and makes the one check | rounds 3 (`t`) and 4 | yes, new |

### 3.3 The seam table

Write `N_βγ = ∏_c (a_c + β k_c X + γ)` and `Q_βγ = ∏_c (a_c + β S_σc + γ)` (the accumulator
numerator and denominator), `gate` for the gate residual with `PI(x)`, `rec = Z (ωX) Q_βγ − Z N_βγ`
and `bnd = L₀ (Z − 1)`. "Vanishes on `H`" is `ZeroOn H` (`FiniteDomainQuotient.lean:34`).

| After | Claim passed on (statement; oracles) | Meaning |
|---|---|---|
| input | `x`; none | some wire table satisfies the prepared circuit with public input `x`: `gate` vanishes on `H` and the copy constraints hold (`wireRelation`, which is `PolynomialRelation`, `Encoding/Basic.lean:248`) |
| line 1 | `x`; `a` | the sent wires satisfy that relation (`wireLanguage`) |
| line 2 | `(x, (β, γ))`; `a` | `gate` vanishes on `H` and `∏_{h ∈ H} N_βγ(h) = ∏_{h ∈ H} Q_βγ(h)` |
| line 3 | `(x, (β, γ))`; `a`, `Z` | `gate`, `rec` and `bnd` vanish on `H` (the input language of `powerBatch` for `residuals ix`) |
| line 4 | `((x, (β, γ)), α)`; `a`, `Z` | `gate + α rec + α² bnd` vanishes on `H` |
| line 5, after `t` | the same; `a`, `Z`, `t` | `gate + α rec + α² bnd = t · (X ^ N − 1)` as polynomials |
| line 5, end | `()`; none | the check `"quotient"` passed; the output language is `Set.univ` |

The completeness relations are the same claims, except after line 2, where the relation also asks
that no factor `a_c(h) + β S_σc(h) + γ` vanishes for `h ∈ H` (the negation of `BadChallenge`,
`Accumulator/Basic.lean:165`). The grand-product stage needs it to build `Z`.

## 4. What the interaction layer provides and what is missing

The layer provides everything the block uses except four pieces. It provides the notation lines
`prover sends oracle … using I`, `verifier sends challenge`, `verifier runs`, `verifier queries`
and `verifier checks` (`ArkLib/Interactive/Choreo/Notation.lean`); `Choreo.attachWitness` and its
four theorems (`AttachWitness.lean:78`, `:100`, `:135`, `:149`, `:178`); the composition lemmas
`PerfectlyComplete.bind` (`Completeness.lean:295`), `rbrSoundness_bind` (`Soundness.lean:108`),
`rbrKnowledgeSoundness_bind` (`Knowledge.lean:165`) and `soundness_of_rbrSoundness_le`
(`Soundness.lean:346`); the bad-event compilers `oracleVerifier_rbrSoundness_of_badEvents`
(`Security/Implications/BadEvents.lean:147`) and `oracleVerifier_soundness_of_badEvents` (`:170`);
the sampler `Choreo.uniformDraw` (`Draw.lean:242`); and, after #1766, the straight-line knowledge
theorems of section 6.3.

No notation extension is needed.

### 4.1 Polynomial oracles of bounded degree

The prover's oracle messages are polynomials of bounded degree. In GWZC19's model the trusted
party accepts only `f ∈ F_{<d}[X]` (Definition 4.1). The bound is part of the oracle's type, and
the verifier never checks it. Soundness needs the bound: without it, the identity at `ζ` has no
error bound.

The existing instances `instPolynomialDegreeLE` and `instPolynomialDegreeLT`
(`ArkLib/Relation/OracleInterface.lean:252`, `:259`) are on Mathlib's `Polynomial`, whose
arithmetic is noncomputable. A prover that sends them is noncomputable. The port uses CompPoly
instead:

```lean
/-- Executable univariate polynomials of degree less than `d`. -/
abbrev CPolynomial.DegreeLT (F : Type) [Field F] (d : ℕ) : Type :=
  ↥(CPolynomial.degreeLT (R := F) d)

/-- A polynomial of degree less than `d` answers an evaluation query at `z` with its value. -/
instance CPolynomial.DegreeLT.instOracleInterface : OracleInterface (CPolynomial.DegreeLT F d) where
  Query := F
  spec := F →ₒ F
  answer p z := p.1.eval z
```

`CPolynomial.degreeLT` is CompPoly's set of polynomials of degree less than `d`
(`CompPoly/Univariate/Linear.lean:55` at the pinned revision 86af59e4b5). The bridge to Mathlib
uses existing CompPoly lemmas: `degreeLT_toPoly` (`ToPoly/Impl.lean:226`) for the bound,
`eval_toPoly` (`ToPoly/Impl.lean:61`) for the answers, `degreeLTEquiv` (`ToPoly/Degree.lean:145`)
for the linear equivalence, and `divByMonic_toPoly_eq_divByMonic` (`DivisionCorrectness.lean:488`)
for the quotient. The new file states them for the oracle type:

```lean
noncomputable def CPolynomial.DegreeLT.toMathlib (p : CPolynomial.DegreeLT F d) :
    Polynomial.degreeLT F d

theorem CPolynomial.DegreeLT.answer_eq_eval_toMathlib (p : CPolynomial.DegreeLT F d) (z : F) :
    OracleInterface.answer p z = (p.toMathlib : F[X]).eval z

theorem CPolynomial.DegreeLT.toMathlib_injective : Function.Injective (toMathlib (F := F) (d := d))
```

The type is general: every univariate polynomial IOP over a field sends such oracles (FRI's
final polynomial, Marlin, plookup, the univariate Sum-check). Two clean modules already define
variants: `GeneratorBatch.Poly d` (`natDegree < d`, `GeneratorBatch.lean:155`) and
`FiniteDomainQuotient.Poly d` (`natDegree ≤ d`, `FiniteDomainQuotient.lean:128`). The PR of
section 4.1 makes both abbreviations of `CPolynomial.DegreeLT` (with `d + 1` for the second), so
that the legacy residuals and quotient produce oracle messages with no conversion. The bound
`degree < d` differs from `natDegree < d` only at `d = 0`, which the port never uses.

The wire oracle is the family `Fin 3 → CPolynomial.DegreeLT F N` with the product interface
`instProdForall` (`OracleInterface.lean:157`), which answers a query `(c, z)` with `a_c(z)`. The
function interface `instFunction` (`:107`) also matches this type. The block therefore names the
interface: `wireInterface ix := instProdForall (fun _ : Fin 3 => CPolynomial.DegreeLT F N)`, used
with `using`.

### 4.2 Computable prover, verifier, sampler and extractor

The port computes with both the legacy executable modules and CompPoly. The legacy modules are
built on CompPoly and already have `_toPoly` lemmas to Mathlib.

| Object | Computed by |
|---|---|
| honest wires, from a circuit witness | `Assembly.honestWires` (`Assembly/Data.lean:118`), through `Plonk.Computable.interpolate` (`Encoding/Computable.lean:27`) |
| `Z` | `GrandProduct.honestAccumulator` (`GrandProduct/Data.lean:196`), through `Computable.honestAccumulator` (`Accumulator/Computable.lean:51`) |
| `t` | `GeneratorBatch.batch` of `GrandProduct.residuals` (`GrandProduct/Data.lean:190`), divided by the monic `X ^ N − 1` (`FiniteDomainQuotient.quotient`, `:149`, which calls CompPoly's `divByMonic`) |
| the verifier's fixed values at `ζ` | `CPolynomial.eval` of `Computable.selectorPolynomials` (`:49`), `permutationPolynomials` (`:63`), `publicInputPolynomial` (`:68`) and the interpolated `L₀` |
| the sampler | `Choreo.uniformDraw (plonkProtocol ix)` |
| the extractor | `tr.1`, the wire polynomials of line 1; the circuit witness is `Assembly.circuitExtractor` (`Assembly/Data.lean:68`) of it |

The honest quotient has degree at most `4 (N − 1) − N = 3N − 4` for every input, because the
batch has degree at most `4 (N − 1)` (`GrandProduct.residualDegree`). Its membership proof in
`DegreeLT F (3N − 3)` is the only proof inside a definition, and it does not depend on the
relation.

### 4.3 Reusable blocks over a multiplicative subgroup

These four blocks go in `ArkLib/ProofSystem/SubgroupCheck/`. Each is stated for any `ω` with
`IsPrimitiveRoot ω N` and any degree bound.

- **`SubgroupCheck.Residual F Stmt c d`** (`Residual.lean`) is a polynomial that the verifier can
  evaluate, modelled on the Sum-check summand of D14. It has an executable polynomial
  `poly : Stmt → c.bundle.Data → CPolynomial.DegreeLT F (d + 1)` read from the statement and the
  oracle data, a verifier program `evalAt : Stmt → F → VerifierComp c F` that computes the value
  at a point from oracle queries and makes no checks, and the law
  `(evalAt s z).eval o = ([], (poly s o).1.eval z)`. Its language `Residual.language ω N` holds the
  claims whose polynomial vanishes on `H`. The PLONK residuals `gate`, `rec` and `bnd` are
  `Residual`s whose `evalAt` laws are the legacy `eval_gate`, `eval_recurrence` and
  `eval_boundary`.
- **`R.powerBatch`** (`PowerBatch.lean`), for `R : Fin k → Residual`, draws `α` and passes on the
  residual `∑ i, α ^ i R i`. It is perfectly complete, and round-by-round sound with error
  `(k − 1) / |F|` at `α` (bad event: some `R i` does not vanish on `H`, but the batch does;
  `prob_zeroOn_generatorBatch_le` with `powerBatchGenerator`). GWZC19 Claim 4.6, part 2. The
  error is `2 / |F|` at `k = 3`, as in the legacy ledger.
- **`P.zeroTest ω N`** (`ZeroTest.lean`) is the quotient test of GWZC19 Lemma 4.5. The prover sends
  `t = P /ₘ (X ^ N − 1)`, the verifier draws `ζ` and checks `P(ζ) = t(ζ) (ζ ^ N − 1)`. It is
  perfectly complete from `P.language ω N`, and round-by-round sound with error `d / |F|` at `ζ`
  (bad event: `P ≠ t (X ^ N − 1)`, but the two agree at `ζ`; `prob_eval_eq_mul_nodal_le`). The
  prover move adds no error: when `P` does not vanish on `H`, no `t` makes the identity hold.
- **`G.grandProduct ω`** (`GrandProduct.lean`), for numerator and denominator residuals `N` and `Q`,
  takes the claim `∏_{h ∈ H} N(h) = ∏_{h ∈ H} Q(h)`. The prover sends the accumulator `Z`, and the
  block passes on the residuals `L₀ (Z − 1)` and `Z (ωX) Q − Z N`. It is perfectly complete from
  the relation that adds `∀ h ∈ H, Q(h) ≠ 0` (`honestAccumulator_relation`,
  `Accumulator/Basic.lean:138`), and round-by-round sound with error `0`: it draws no challenge,
  and when the products differ no `Z` satisfies the recurrence (`accumulator_products_eq`, `:97`).
  A frame predicate, which the block passes on unchanged, carries the gate claim.

The blocks are general. The zero test and the power batch are the univariate counterparts of the
zero-check and batching steps that Spartan uses, and Marlin, plookup and every
Halo2-style argument use them. The grand product is the core of every permutation and
multiset argument (plookup's sorted-vector check, GWZC19 section 5). The copy-constraint
fingerprint (`copyFingerprint`) stays PLONK-specific: it fixes the labels `k_c ω ^ i` and the
permutation `σ` of the circuit.

The generic accumulator mathematics (`AccumulatorRelation`, `honestAccumulator`,
`boundaryResidual`, `recurrenceResidual` and their computable forms) takes arbitrary `N` and `Q`
but lives in `Plonk/Accumulator/`, together with the PLONK numerator and denominator.
`EvaluationDomain` lives in `Plonk/Encoding/Domain.lean`. The `GrandProduct` block must not import
`Plonk`. The PR of section 4.3 moves the generic parts to `ArkLib/Data/Polynomial/GrandProduct.lean`
and `ArkLib/Data/Polynomial/EvaluationDomain.lean`, as D17 moved FRI's framework-free files, and
leaves the PLONK numerator, denominator and `BadChallenge` in `Plonk/Accumulator/`. The move
changes import paths only; the legacy reductions keep building.

### 4.4 Completeness with an error

`Choreo.PerfectlyComplete` (`Completeness.lean:252`) quantifies over the support of the honest
joint run. It cannot state completeness with an error. The module docstring
(`Completeness.lean:55`) records completeness with an error as intended and missing.

PLONK needs it. The honest `Z` does not exist when some denominator factor
`a_c(h) + β S_σc(h) + γ` is zero. GWZC19 footnote 9 says that the prover then aborts, which "ruins
the perfect completeness". The legacy completeness has error `3n / |F|` for this reason
(`Assembly/Reduction.lean:243`). Section 8, decision 1, shows that the paper's checks are not
perfectly complete.

The new piece states completeness outside bad events at challenge lines, and turns it into
completeness of the oracle reduction with the summed bounds as error:

```lean
/-- Every honest run from `relIn` whose transcript avoids the bad events `bad stmt w` accepts, and
its output claim with the prover's final state is in `relOut`. -/
def Choreo.CompleteOutside (s : StmtIn → Choreo m (.base In) Out P Q StmtOut p)
    (relIn : Set ((StmtIn × In.Data) × P)) (relOut : Set ((StmtOut × Out.Data) × Q))
    (bad : StmtIn × In.Data → P → BadEventTree oracleRoles p) : Prop

theorem Choreo.CompleteOutside.completeness (h : CompleteOutside s relIn relOut bad)
    (hb : ∀ stmt w, (stmt, w) ∈ relIn → (bad stmt w).Bounded draw ε) :
    (oracleReduction s).completeness (.ofStateless ⟨draw⟩) relIn relOut
      (⨆ path, ∑ c ∈ challengeNodesOn oracleRoles p path, ε c)

theorem Choreo.PerfectlyComplete.completeOutside (h : PerfectlyComplete s relIn relOut) :
    CompleteOutside s relIn relOut (fun _ _ => BadEventTree.none p)

theorem Choreo.CompleteOutside.bind (h₁ : CompleteOutside s₁ relIn relMid bad₁)
    (h₂ : CompleteOutside s₂ relMid relOut bad₂) :
    CompleteOutside (fun x => (s₁ x).bind s₂) relIn relOut (bad₁.append bad₂)
```

The proof of `completeness` bounds the probability of rejection by the probability that a bad
event occurs, as `prEvent_run_le` (`Security/Implications/RoundByRound.lean:656`) does for
soundness. It does not need the distribution law for joint runs of `bindPath` that the docstring
names, because the bound is on one run of the composed script. `BadEventTree.append` and
`BadEventTree.none` do not exist; `BadEventTree` (`Security/RoundByRound/BadEvents.lean:81`) has
`Occurs` (`:138`) and `Bounded` (`:148`). The piece is general: LogUp, plookup and every
grand-product argument have the same zero-denominator abort.

## 5. Reading the protocol back

`Plonk.Choreo.plonk_eq_bind` expands the block into `Choreo.bind` of the five stages, by `rfl`.

`Plonk.Choreo.eval_plonk` gives the verifier's checks and output on a full transcript
`plonkTranscript a βγ Z α t ζ`. The list of checks is the single check `"quotient"`, written out
with the oracle answers `a_c(ζ)`, `Z(ζ)`, `Z(ωζ)` and `t(ζ)` and the verifier's own values of the
fixed polynomials at `ζ`. The three terms appear in the paper's order: the gate term, `α` times the
permutation term, and `α²` times the boundary term. The output is `()`.

`Plonk.Choreo.eval_plonk_residuals` states the same check through the Mathlib polynomials:
the check holds exactly when
`(gate + α rec + α² bnd).eval ζ = (t.toMathlib).eval ζ * (ζ ^ N − 1)`, with the residuals built
from `toMathlib` of the oracles. The proofs use the `evalAt` laws of section 4.3, which are
`eval_gate`, `eval_recurrence` and `eval_boundary` (`GrandProduct/Data.lean:135`, `:171`, `:181`).

## 6. Security statements

### 6.1 Relations

```lean
/-- The input relation: the wire polynomials satisfy the prepared circuit with public input `x`. -/
def wireRelation (ix : Index F) (q : (Fin ix.ℓ → F) × OracleBundle.empty.Data)
    (a : Wires ix) : Prop :=
  PolynomialRelation ix.domain ix.cs ix.hℓ q.1 (fun c => (a c).toMathlib)

theorem wireRelation_iff_relation (ix : Index F) (x : Fin ix.ℓ → F) (a : Wires ix) :
    wireRelation ix (x, ()) a ↔
      Plonk.relation ix.cs ix.ℓ ix.hℓ x (circuitExtractor ix.domain ix.cs ix.hℓ x a) ∧
        a = honestWires … (circuitExtractor ix.domain ix.cs ix.hℓ x a)
```

The second statement is a sketch: its exact form follows `relation_circuitExtractor`
(`Assembly/Data.lean:105`) and `inputRelation_honestWires` (`:144`), which give the two directions
section 6.4 needs.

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

theorem plonk_knowledgeSoundness :
    (Choreo.oracleVerifier (plonk ix)).classicalKnowledgeSoundness
      (.ofStateless ⟨Choreo.uniformDraw (plonkProtocol ix)⟩)
      {q | wireRelation ix q.1 q.2} outputRelation D
      ((((7 * ix.N - 3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)
```

In `plonk_knowledgeSoundness`, `D` is any output decoder and `outputRelation` any output
relation, and the decoder `decode` is `fun _ _ _ => some ()`, since the output witness is `Unit`.
`plonk_knowledgeSoundnessWith` states the same bound for the named extractor
`K.oracleStraightLineExtractor decode` of `plonk_extractAlong`, which returns the wire polynomials
`tr.1` of line 1 and draws no coins.

### 6.3 Errors

`plonkError ix` charges each challenge node the error of its stage:

| Challenge | Error | Bad event | Stage theorem | Legacy |
|---|---|---|---|---|
| `(β, γ)` | `(3N − 1) / \|F\|` | the copy constraints fail, but `∏_H N_βγ = ∏_H Q_βγ` | `copyFingerprint_rbrSoundness`, from `prob_fingerprint_eq_zero_le` and `accumulator_products_sub_eq_fingerprint` | grand-product stage, `(3n − 1) / \|F\|` |
| `α` | `2 / \|F\|` | `gate`, `rec` or `bnd` does not vanish on `H`, but the batch does | `powerBatch_rbrSoundness` at `k = 3` | batch stage, `2 / \|F\|` |
| `ζ` | `4 (N − 1) / \|F\|` | `batch ≠ t (X ^ N − 1)`, but the two agree at `ζ` | `zeroTest_rbrSoundness` at `d = 4 (N − 1)` | quotient stage, `4 (n − 1) / \|F\|` |

Lines 1 and 3 draw no challenge and add no error. Along every path the errors sum to
`(7N − 3) / |F|` (`sum_plonkError_le`, from `Assembly.error_sum`). The ledger is the legacy one,
stage by stage, with the legacy `n` read as the domain size `N`. The completeness error is
`3N / |F|` at `(β, γ)`, from `prob_badChallenge_le`, also as in the legacy development.

### 6.4 Circuit-level corollaries

The circuit relation `Plonk.relation ix.cs ix.ℓ ix.hℓ` has witness `Fin (m − ℓ) → F`.

- `plonk_completeness_circuit`: for `(x, z)` in the circuit relation, the honest wires
  `honestWires … z` are in `wireRelation` (`inputRelation_honestWires`), and `plonk_completeness`
  applies to them.
- `plonk_knowledgeSoundness_circuit`: the extractor
  `circuitExtractor ix.domain ix.cs ix.hℓ x tr.1` returns a circuit witness whenever the wire
  extractor returns wires in `wireRelation` (`relation_circuitExtractor`). It is computable.

## 7. Proof map

**Completeness.** Each stage is `CompleteOutside`, and `CompleteOutside.bind` composes them.

| After line | Claim | Relation | Stage theorem |
|---|---|---|---|
| 1 | the wires satisfy the circuit | `wireLanguage` | `attachWitness_perfectlyComplete` |
| 2 | `gate` vanishes, the products agree, and no denominator factor is zero | outside `BadChallenge` | `copyFingerprint_completeOutside`, bad event `BadChallenge` bounded by `prob_badChallenge_le` |
| 3 | `gate`, `rec`, `bnd` vanish on `H` | `powerBatch`'s input relation | `grandProduct_perfectlyComplete` |
| 4 | the batch vanishes on `H` | `P.language ω N` | `powerBatch_perfectlyComplete` |
| 5 | the check holds | `Set.univ` | `zeroTest_perfectlyComplete` |

`plonk_completeness` follows by `CompleteOutside.completeness`. Every stage but line 2 is
perfectly complete, and enters through `PerfectlyComplete.completeOutside`.

**Round-by-round soundness.** Each stage after line 1 has a round-by-round soundness theorem from
its bad events (`oracleVerifier_rbrSoundness_of_badEvents`), between the claims of the seam table.
`rbrSoundness_bind` composes lines 2 to 5 into `plonkAfterWitness_rbrSoundness`.
`attachWitness_rbrSoundness` adds line 1. `soundness_of_rbrSoundness_le` and `sum_plonkError_le`
give `plonk_soundness`.

**Knowledge.** `attachWitness_bind_extractAlong` applied to `plonkAfterWitness_rbrSoundness` gives
`plonk_extractAlong`, with the extractor `tr.1`; the hypothesis `hL` is `wireLanguage ⊆
wireRelation`, which holds by definition. `plonk_rbrKnowledgeSoundness` forgets the extractor.
`OracleVerifier.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness` (#1766,
`ArkLib/Interactive/Security/Implications/KnowledgeSoundness.lean:630` at a26e55e4af) turns it
into classical knowledge soundness with error `⨆ path, ∑ c ∈ challengeNodesOn path, plonkError c`.
`AdversaryModel.knowledgeSoundness_mono` (`:346` there) and `sum_plonkError_le` bound it by
`(7N − 3) / |F|`. The Choreo wrapper `Choreo.classicalKnowledgeSoundness_of_rbrKnowledgeSoundness`
(`ArkLib/Interactive/Choreo/Extraction.lean:79` there) gives only `k • e` with a uniform node bound
`e`, which here is `3 · 4 (N − 1) / |F|` for `N ≥ 3`. The port therefore uses the
`OracleVerifier` theorem, which keeps the per-node errors.

## 8. Decisions

1. **The completeness error is `3N / |F|`.** With the paper's checks, perfect completeness fails for
   a general circuit. Suppose `Q(1) = 0` and `N(1) ≠ 0` for some `(β, γ)`, which a general
   satisfying wire table admits. The recurrence
   at `h = 1` gives `Z(ω) · 0 = Z(1) N(1)`, which forces `Z(1) = 0` and contradicts `Z(1) = 1`.
   `Choreo.PerfectlyComplete` quantifies over every challenge value, and no honest prover
   satisfies it for such a circuit.
   GWZC19 footnote 9 proposes a variant in which the prover shows that a denominator vanishes and
   the verifier accepts. That variant is a different protocol, with an extra soundness term. The
   record keeps the paper's protocol and the legacy error (open question 1).
2. **The verifier computes the fixed polynomials.** The circuit is part of the index `ix`, and the
   verifier evaluates the selectors, the permutation polynomials, `PI` and `L₀` at `ζ` itself.
   The relation is then the circuit relation, with no decoding of index data, and the legacy
   theorems about `cs` apply unchanged. The paper's model gives the preprocessed polynomials to
   the trusted party instead (open question 2).
3. **Oracles are `CPolynomial.DegreeLT`.** The alternatives were tables of values on `H`, with an
   interface that interpolates, or coefficient vectors. Both avoid proofs in prover messages, but
   neither matches the legacy executable residuals, which take degree-bounded CompPoly
   polynomials. With `DegreeLT` the residuals, the accumulator and the quotient become oracle
   messages with no conversion (section 4.1).
4. **No virtual oracles.** The legacy quotient stage queried the residuals "virtually" from the
   retained oracles. The port has no virtual oracle: the zero test's verifier runs the residual's
   `evalAt` program, which queries `a`, `Z` and the fixed values at `ζ` and `ωζ`. `eval_plonk`
   then lists real oracle answers.
5. **One query per polynomial, no linearisation.** The verifier queries each polynomial at `ζ` and
   `Z` at `ωζ`. GWZC19 section 8.3 replaces some of these by the linearisation polynomial `r` and
   the opening challenge `v`, which reduce the number of commitment openings. Those belong to the
   compiler with a commitment scheme, not to the polynomial IOP.
6. **`(β, γ)` is one challenge in `F × F`.** The bound `prob_fingerprint_eq_zero_le` is for a joint
   uniform pair, and the protocol has one challenge node there. Two nodes would need a bound for
   `β` alone (the fingerprint as a polynomial in `γ` vanishes identically) and another for `γ`.
7. **Stage boundaries follow the claims.** Each `run` line changes the claim, and each stage has
   its own theorems. The grouping differs from the paper's rounds: round 2 is lines 2 and 3, and
   line 5 spans rounds 3 and 4. The sequence of moves is the paper's. The unfolded form of
   section 3.2 is what `eval_plonk` reads back.
8. **The quotient has degree less than `3N − 3`.** GWZC19 Corollary 7.2 takes `T ∈ F_{<3n}[X]`. The
   honest quotient has degree at most `3N − 4`, and the tighter bound gives the legacy error
   `4 (N − 1) / |F|` at `ζ`, against `(4N − 1) / |F|` with `3N`.
9. **The witness of the block is the wire table.** `Choreo.attachWitness` sends the witness itself,
   and its extractor lemma returns `tr.1`. The circuit witness enters through the corollaries of
   section 6.4, as in the legacy `Assembly/CircuitExtraction.lean`.
10. **Names.** The new PLONK declarations are in the namespace `Plonk.Choreo` until the legacy
   reductions are removed, so that they cannot clash with legacy names such as
   `Plonk.Assembly.rel`. The final PR of section 10 renames them into `Plonk`.

## 9. Departures from the paper

- **No zero knowledge.** GWZC19 section 8 adds the blinding scalars `b₁, …, b₁₁`, draws challenges
  from `F \ H` and splits `t` into `t_lo`, `t_mid`, `t_hi`. The port proves no zero knowledge and
  has none of these. Footnote 11 notes that the zero-denominator abort leaks information. The
  paper's zero knowledge is therefore statistical.
- **The polynomial IOP alone.** Oracles replace KZG commitments. Round 5 (the opening challenge
  `v`, the opening proofs) and the linearisation are out of scope.
- **Prepared circuits.** The public inputs occupy `ℓ` reserved rows of the prepared circuit
  (`Relation/Prepared.lean`), with the constants of those rows cleared and `PI` added. The paper
  identifies the public inputs with the first `ℓ` wires. `relation_iff_polynomialRelation`
  (`Encoding/Basic.lean:280`) relates the two.
- **Domain size.** The port assumes `2 ≤ N`. The paper assumes nothing explicit.
- **The fixed polynomials are computed by the verifier** (decision 2).

## 10. PR plan

1. **`feat(polynomial): executable polynomials of bounded degree as oracles`.**
   Files: `ArkLib/Data/Polynomial/DegreeLT.lean`; `GeneratorBatch.lean` and
   `FiniteDomainQuotient.lean` rebased on it; their consumers, including
   `Fri/Choreo/Batched/Completeness.lean` and `ReedSolomon/PowerAgreement.lean`; a test with
   `#eval` of oracle answers. Theorems: `answer_eq_eval_toMathlib`, `toMathlib_injective`,
   `toMathlib_mem`. Unblocks PRs 3 and 4.
2. **`feat(choreo): completeness with an error from bad events at challenge lines`.**
   Files: `ArkLib/Interactive/Choreo/CompletenessError.lean`, and `BadEventTree.none` and
   `BadEventTree.append` in `Security/RoundByRound/BadEvents.lean`. Theorems:
   `CompleteOutside.completeness`, `PerfectlyComplete.completeOutside`, `CompleteOutside.bind`,
   `CompleteOutside.bindPath`. Independent of PRs 1 and 3. Unblocks PR 5.
3. **`feat(subgroup-check): zero test, power batching and grand product over a multiplicative
   subgroup`.** Files: `ArkLib/ProofSystem/SubgroupCheck/{Residual,PowerBatch,ZeroTest,
   GrandProduct}.lean`; the moves to `ArkLib/Data/Polynomial/{EvaluationDomain,GrandProduct}.lean`
   of section 4.3; tests under `ArkLibTest/ProofSystem/SubgroupCheck/`. Theorems:
   `eval_zeroTest`, `powerBatch_perfectlyComplete`, `powerBatch_rbrSoundness`,
   `zeroTest_perfectlyComplete`, `zeroTest_rbrSoundness`, `grandProduct_perfectlyComplete`,
   `grandProduct_rbrSoundness`. Depends on PR 1. Unblocks PR 4. If the PR is too large, the grand
   product and the moves split off into a second PR.
4. **`feat(plonk): PLONK as a protocol block, with round-by-round soundness and knowledge`.**
   Files: `ArkLib/ProofSystem/Plonk/Choreo/{Index,Fingerprint,Protocol,Security}.lean`;
   `ArkLibTest/ProofSystem/Plonk/Choreo.lean` with an `#eval` run of the honest prover and the
   verifier over `ZMod` on a small circuit. Theorems: `plonk_eq_bind`, `eval_plonk`,
   `eval_plonk_residuals`, `copyFingerprint_rbrSoundness`, `plonkAfterWitness_rbrSoundness`,
   `plonk_rbrSoundness`, `plonk_soundness`, `sum_plonkError_le`, `plonk_rbrKnowledgeSoundness`,
   `plonk_extractAlong`, `wireRelation_iff_relation`. Depends on PRs 1 and 3.
5. **`feat(plonk): completeness and straight-line knowledge soundness of PLONK`.** Files:
   `Plonk/Choreo/Security.lean`, and `Plonk/Choreo/Circuit.lean` for the corollaries of section 6.4.
   Theorems: `copyFingerprint_completeOutside`, `plonk_completeness`, `plonk_knowledgeSoundness`,
   `plonk_knowledgeSoundnessWith`, `plonk_completeness_circuit`,
   `plonk_knowledgeSoundness_circuit`. Depends on PRs 2 and 4 and on #1766.
6. **`refactor(plonk)!: remove the legacy PLONK reductions`.** Deletes `Plonk/SendWitness.lean`,
   `Plonk/GrandProduct/{Reduction,Completeness,Security}.lean`, `Plonk/Batch/Reduction.lean`,
   `Plonk/Quotient/Reduction.lean`, `Plonk/Assembly/{Reduction,CircuitExtraction}.lean`,
   `Component/{QuotientZeroTest,GeneratorBatch}.lean`, the tests
   `ArkLibTest/ProofSystem/{GeneratorBatch,QuotientZeroTest}.lean`,
   `ArkLibTest/ProofSystem/Plonk/GrandProduct.lean`, and the legacy parts of
   `ArkLibTest/ProofSystem/Plonk/Assembly.lean` (it imports `CircuitExtraction`), with their
   `ArkLib.lean` entries. It repoints `blueprint/src/proof_systems/plonk.tex`, which cites
   `Plonk.Assembly.oracleReduction`, `oracleReduction_completeness`,
   `oracleVerifier_rbrKnowledgeSoundnessWith`, `oracleVerifier_knowledgeSoundnessWith`,
   `transcriptExtractor`, `error`, `sum_error` and the `Assembly.Circuit.*` names, to the
   theorems of PRs 4 and 5, and runs `~/claude-work/check-blueprint-decls.sh`. It then renames
   `Plonk/Choreo/` to `Plonk/` and `Plonk.Choreo` to `Plonk`.

The legacy modules can be deleted once PR 5 has merged. Before then, the blueprint's completeness
and knowledge entries have no replacement. The clean data modules of section 2.1 stay; a later
cleanup may move `GrandProduct/Data.lean`, `Batch/Data.lean`, `Quotient/Data.lean` and
`Assembly/Data.lean` next to the new files.

## 11. Open questions

These need the maintainer's decision.

1. **Completeness error or the footnote-9 variant.** The record keeps the paper's checks with
   completeness error `3N / |F|` and adds `Choreo.CompleteOutside`. The alternative changes the
   protocol to be perfectly complete, as GWZC19 footnote 9 sketches.
2. **Index oracles.** The record has the verifier compute the fixed polynomials. The paper's
   model, and the compiled argument, put them in an input oracle, as Spartan does with its matrix
   oracle. That needs a relation decoded from arbitrary index data, with the copy constraints
   stated against arbitrary `S_σ` values. The change affects the relation and the final check
   only.
3. **The degree-bounded type.** The record makes `GeneratorBatch.Poly` and
   `FiniteDomainQuotient.Poly` abbreviations of `CPolynomial.DegreeLT`. The alternative is to keep
   them and give each its own oracle interface. Whether `CPolynomial.DegreeLT` and its oracle
   interface move upstream to CompPoly is also open.
4. **The block's shape.** The record writes the block with one `run` line per stage and reads the
   unfolded moves back with `eval_plonk`. The alternative writes the unfolded moves as the
   definition and proves `plonk_eq_bind` by hand, which would not be `rfl`.
5. **Joint or separate `β` and `γ`.** The record draws one challenge in `F × F` (decision 6).
6. **Zero knowledge.** The record omits blinding. A later record would cover the blinded prover
   and statistical zero knowledge.
7. **The prepared circuit and `2 ≤ N`.** The record keeps the legacy preparation with `ℓ`
   reserved rows and the hypothesis `2 ≤ N`.
8. **The new folder.** `ArkLib/ProofSystem/SubgroupCheck/` is a proposed name for the general
   blocks, and the moves of section 4.3 change the import paths of clean PLONK modules.
