# D19. Spartan as a `protocol` block

**Status:** Proposed: awaiting maintainer approval.
**Implemented by:** the Spartan PR that stacks on
[#1756](https://github.com/Verified-zkEVM/ArkLib/pull/1756) (branch
`feat/spartan-protocol-blocks`).
**Scope:** Spartan for R1CS written in the `protocol` notation (D15). ArkLib proves its perfect
completeness, its round-by-round soundness, its round-by-round knowledge soundness, its soundness,
its knowledge soundness with a straight-line extractor, and its state-restoration and
Fiat–Shamir knowledge soundness with named extractors. The whole protocol is one
`protocol` block with one line per stage. The files are in the folder
`ArkLib/ProofSystem/Spartan/`:

- `FirstSumcheck.lean`: the index and witness oracles, the residual summand
  `Spartan.residualSummand` of the first Sum-check, and the bridge from R1CS to the zero-check
  language (`Spartan.r1csLanguage`, `Spartan.mem_zeroCheckLanguage_residualSummand_iff`).
- `SecondSumcheck.lean`: the batched summand `Spartan.batchedSummand` of the second Sum-check and
  its final check `Spartan.batchedFinalEval`.
- `RowValues.lean`: the two blocks between the Sum-checks, `Spartan.rowValues` and
  `Spartan.batch`, with their completeness and round-by-round soundness.
- `Protocol.lean`: the whole protocol `Spartan.spartan`, the part after the witness step
  `Spartan.spartanAfterWitness`, their expansions into `Choreo.bind`, the read-back theorems
  `Spartan.eval_spartan` and `Spartan.eval_spartan_rounds`, and the extractor
  `Spartan.spartanExtract`.
- `Security.lean`: the input relation `Spartan.r1csRelation`, the round-by-round errors, the
  straight-line extractor `Spartan.spartanStraightLineExtractor`, and the security theorems of
  the whole protocol.
- `FiatShamir.lean`: the state-restoration error `Spartan.spartanSRError`, the extractors
  `Spartan.spartanSRExtractor` and `Spartan.spartanFiatShamirExtractor`, and the
  state-restoration and Fiat–Shamir knowledge soundness of the plain verifier.

The executable tests are in `ArkLibTest/ProofSystem/Spartan/`: `FirstSumcheck.lean`,
`SecondSumcheck.lean` and `Spartan.lean`. The Sum-check loop, the zero-check round, the final
check and the witness step come from [#1756](https://github.com/Verified-zkEVM/ArkLib/pull/1756)
and [D14](D14-sumcheck-summands.md).

## 1. Goal

Spartan should read in ArkLib as it reads in the paper, and its security should be proved in the
interaction layer from the theorems of its stages. The paper is Setty's Spartan (`spartan` in
`blueprint/src/references.bib`, CRYPTO 2020). No module in `ArkLib/ProofSystem/Spartan/`
imports the legacy layer (`ArkLib.OracleReduction`, `ArkLib.Interactive.Legacy`). The import
closure of `Security.lean` reaches only these other Spartan modules, which hold mathematics and
no protocol: `Algebra.Identities`, `Algebra.Layout`, `Algebra.Realization`, `Batching.Relation`,
`Context`, `Error` and `Evaluation.Relation`. A script of the development workflow checked this
rule; it is not in this repository and does not run in CI. No result transferred from the legacy
Spartan reductions, and a later PR deleted them (section 9).

## 2. Parameters

`pp : Spartan.PublicParams` fixes the sizes as powers of two: `2 ^ ℓ_m` constraints, `2 ^ ℓ_n`
variables and `2 ^ ℓ_w` witness entries. R1CS types are written over `pp.toSizeR1CS`. The ring
`R` is commutative with decidable equality. Completeness also needs `[Nontrivial R]`. The
soundness theorems need a finite field, `[Field R] [Fintype R]`, with challenges drawn uniformly
(`[SampleableType R]`).

The index oracle `Spartan.matrixOracle R pp ℓ_m` presents the three matrices as tables of their
multilinear extensions over the row and column variables. The witness oracle
`Spartan.witnessOracle R pp` presents the witness table, and a query `p : Fin ℓ_w → R` returns
the value of its multilinear extension at `p`.

## 3. The protocol as written

```lean
def spartan : Choreo.OracleScript (R1CS.Statement R pp.toSizeR1CS) (matrixOracle R pp pp.ℓ_m)
    Unit OracleBundle.empty (spartanProtocolSpec R pp) (R1CS.Witness R pp.toSizeR1CS) Unit :=
  protocol
    input x
    run Choreo.attachWitness (witnessInterface R pp)
    run (residualSummand R pp).drawEqPoint pp.ℓ_m
    run (residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m
    run rowValues R pp
    run batch R pp
    run (batchedSummand R pp).sumcheck ![0, 1] pp.ℓ_n
    run (batchedFinalEval R pp).finalCheck Unit
```

Write `G = Az ∘ Bz − Cz` for the residual, `eq` for the multilinear equality polynomial and `z`
for the assignment built from the public input and the witness.

| Line | Stage | Moves | What the verifier learns or checks |
|---|---|---|---|
| 1 | `Choreo.attachWitness` | the prover sends the witness table as an oracle | nothing yet |
| 2 | `drawEqPoint` | the verifier draws `τ : Fin ℓ_m → R` | the claim becomes `∑_y eq(τ, y) G(y) = 0` |
| 3 | first Sum-check | `ℓ_m` rounds of degree `3` | one `"sum"` check per round; the final claim `c · G(r_x) = t` with `c = eq(τ, r_x)` |
| 4 | `rowValues` | the prover sends `v = (v_A, v_B, v_C)` | `"row values"`: `c · (v_A v_B − v_C) = t` |
| 5 | `batch` | the verifier draws `ρ = (ρ_A, ρ_B, ρ_C)` | the target becomes `batchedValue ρ v = ∑ᵢ ρᵢ vᵢ` |
| 6 | second Sum-check | `ℓ_n` rounds of degree `2` | one `"sum"` check per round |
| 7 | `finalCheck` | none | `"final"`: four oracle queries and `terminalValue … = e` |

`Spartan.spartanAfterWitness` is the same block without line 1. Its input is the R1CS statement
with the index and witness oracles, and it has no private witness.

The verifier's oracle routing copies and folds no table. After round `k` of the first
Sum-check, the matrix oracle answers a query `(i, r', y)` with one query `(i, Fin.cons r r', y)` to
the oracle before it (the query map `impl` of `Spartan.fixMatrixOracle`). At the end, the final
check's query `(i, Fin.elim0, r_y)` is one query to the index oracle at `(r_x, r_y)`.

The honest prover does compute on tables. In the first Sum-check, the data map of
`Spartan.fixMatrixOracle` fixes the first row variable of each column slice with
`CMvPolynomial.partialEvalFirst`. In the second Sum-check, the oracle data stay as they are
(`OracleMap.id`), and the summand `Spartan.batchedPoly` restricts the batched column table and the
assignment table to the column challenges drawn so far (`Spartan.restrictTable`). The restriction
folds each table once at those challenges (`Spartan.foldTable`) and interpolates the folded
table. The prover computes it again in each round from the list of challenges.

## 4. Reading the protocol back

`Spartan.spartan_eq_bind` and `Spartan.spartanAfterWitness_eq_bind` expand the blocks into
`Choreo.bind` of the stages, by `rfl`. In this expansion lines 6 and 7 are
`(batchedSummand R pp).checkedSumcheck ![0, 1] (batchedFinalEval R pp) pp.ℓ_n`, the checked
Sum-check of #1756.

`Spartan.eval_spartan` gives the verifier's checks and output on a full transcript. The
transcript is built from its parts by `Spartan.spartanTranscript w τ tr₁ v ρ tr₂`: the witness
table, the zero-check point, the transcript of the first Sum-check, the row values, the batching
coefficients and the transcript of the second Sum-check. The list of checks is, in order, the
checks of the first Sum-check from `(0, (x, 1, τ))`, the `"row values"` check, the checks of the
second Sum-check from `(batchedValue ρ v, (x, ρ, []))`, and the `"final"` check, whose four
oracle answers the theorem writes out. The checks of each Sum-check are those of the loop's own
evaluation, `(S.sumcheck D n W c).eval`.

`Spartan.eval_spartan_rounds` reads these handoffs back. It lists the checks that `Choreo.eval`
logs on every full transcript, including the checks after a failed one. The compiled verifier may
skip the later oracle queries after a failed check, and it accepts exactly when every listed check
holds. Write `g₁, r_x` for the messages and challenges of the first Sum-check and `g₂, r_y` for
those of the second. The theorem lists:

- one `"sum"` check per round of the first Sum-check: round `i` checks `g₁ᵢ(0) + g₁ᵢ(1)` against
  `0` for the first round and against `g₁ᵢ₋₁(r_xᵢ₋₁)` after it;
- the `"row values"` check `eq(τ, r_x) · (v_A v_B − v_C) = t`, where `t` is the target that the
  first Sum-check ends in: the last message at its own challenge (`sumcheckTarget_succ`), or `0`
  when `ℓ_m = 0` (`sumcheckTarget_zero`);
- one `"sum"` check per round of the second Sum-check, with first target `batchedValue ρ v`;
- the `"final"` check, which applies `terminalValue` to the answers of the original index
  tables `M` at `(r_x, r_y)` and of the original witness table `w` at `witnessPoint pp r_y`.

The per-round checks come from the general lemma `Sumcheck.Summand.eval_sumcheck_checks`
of #1756's loop and its form `eval_sumcheck_checks_boolean` over the points `0` and `1`, which
this PR adds to `Loop.lean`. The round targets are `Sumcheck.sumcheckRoundTargets`. The
handoffs are rewritten with `eval_sumcheck_stmt`, `eval_sumcheck_target`, `eval_sumcheck_data`,
`Spartan.fixStmts_eqWeighted_residualSummand`, `Spartan.fixStmts_batchedSummand` and the
oracle answers of the restricted tables (`Spartan.matrixOracle_answer_restrictOracle`,
`Spartan.restrictOracle_snd`).

## 5. Security statements

The input relation reads the matrices from the index tables:

```lean
def r1csRelation (input : R1CS.Statement R pp.toSizeR1CS × (matrixOracle R pp pp.ℓ_m).Data)
    (w : R1CS.Witness R pp.toSizeR1CS) : Prop :=
  R1CS.relation R pp.toSizeR1CS input.1 (decodeMatrices input.2) w
```

`Spartan.r1csRelation_encodeMatrices` states that on encoded matrices it is `R1CS.relation`. The
theorems, as they are in `Security.lean`:

```lean
theorem spartan_perfectlyComplete :
    Choreo.PerfectlyComplete (spartan R pp) {q | r1csRelation R pp q.1 q.2} Set.univ

theorem spartan_rbrSoundness :
    (Choreo.oracleVerifier (spartan R pp)).rbrSoundness {q | ∃ w, r1csRelation R pp q w} Set.univ
      (spartanError R pp)

theorem spartan_nonAdaptiveSoundness :
    (Choreo.oracleVerifier (spartan R pp)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (spartanProtocolSpec R pp)⟩)
      {q | ∃ w, r1csRelation R pp q w} Set.univ
      (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)

theorem spartan_rbrKnowledgeSoundness :
    (Choreo.oracleVerifier (spartan R pp)).rbrKnowledgeSoundness (r1csRelation R pp)
      (fun _ _ out (_ : Unit) => out ∈ Set.univ) (spartanError R pp)

theorem spartan_extractAlong :
    ∃ F : KnowledgeStateFunction oracleRoles (spartanProtocolSpec R pp)
        (R1CS.Statement R pp.toSizeR1CS × (matrixOracle R pp pp.ℓ_m).Data) (fun _ _ => Unit)
        (fun _ => R1CS.Witness R pp.toSizeR1CS) (r1csRelation R pp)
        (fun stmt tr _ => (Choreo.oracleVerifier (spartan R pp)).validAcceptance stmt tr
          {out | out ∈ Set.univ}),
      F.LocallyBounded ⟨Choreo.uniformDraw (spartanProtocolSpec R pp)⟩ (spartanError R pp) ∧
      ∀ stmt tr, F.extractAlong stmt tr () = some (spartanExtract tr)

theorem spartan_nonAdaptiveKnowledgeSoundness
    {ProverOut WitOut : OracleTranscript (spartanProtocolSpec R pp) → Type} {DecodedWit : Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output Unit OracleBundle.empty) DecodedWit) :
    (Choreo.oracleVerifier (spartan R pp)).nonAdaptiveKnowledgeSoundnessWith
      (.ofStateless ⟨Choreo.uniformDraw (spartanProtocolSpec R pp)⟩)
      {q | r1csRelation R pp q.1 q.2} Set.univ D (spartanStraightLineExtractor R pp)
      (((4 * pp.ℓ_m + 2 * pp.ℓ_n + 1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)
```

`Spartan.spartanExtract tr` is `tr.1`, the witness table that the prover sends in line 1. It is
an executable function on transcripts. `spartan_extractAlong` states that the knowledge state
function behind `spartan_rbrKnowledgeSoundness` extracts with it on every transcript.
`Spartan.spartanStraightLineExtractor` is the straight-line extractor that draws no coins and
returns `spartanExtract tr`. `spartan_nonAdaptiveKnowledgeSoundness` holds for every output decoder `D`,
because the output relation is `Set.univ`.

`Spartan.spartanError` charges each challenge node the error of its stage:

| Challenge | Error | Bad event | Stage theorem |
|---|---|---|---|
| `τ`, once | `ℓ_m / \|R\|` | `G` is nonzero on the row cube, but `∑_y eq(τ, y) G(y) = 0` | `drawEqPoint_rbrSoundnessUsing` |
| first Sum-check, `ℓ_m` times | `3 / \|R\|` | a Sum-check round of degree `3` | `sumcheck_rbrSoundness` |
| `ρ`, once | `1 / \|R\|` | some `vᵢ` is wrong, but the batched values agree | `batch_rbrSoundnessUsing` |
| second Sum-check, `ℓ_n` times | `2 / \|R\|` | a Sum-check round of degree `2` | `checkedSumcheck_rbrSoundness` |

The witness step and the row values draw no challenge and add no error. Along every path the
errors sum to at most `(4 ℓ_m + 2 ℓ_n + 1) / |R|` (`Spartan.sum_spartanError_le`), which is the
bound `Spartan.totalError ℓ_m ℓ_n |R|` (`Spartan.error_ledger`). Every node error is at most
`max ℓ_m 3 / |R|` (`Spartan.spartanError_le`): `τ` contributes `ℓ_m` and the first Sum-check
contributes `3`.

`Spartan/FiatShamir.lean` applies `Choreo.toPlain_srKnowledgeSoundnessWith` and
`Choreo.toPlain_fiatShamir_knowledgeSoundnessWith` to the knowledge state function of
`spartan_extractAlong`, with the output-witness decoder that returns `()`. Both theorems hold for
every world of the empty ambient spec with a nonempty state, every output relation and every query
budget `Q`, when every keyed challenge query counts toward `Q`, with the error
`spartanSRError R pp Q`:

- `spartan_srKnowledgeSoundnessWith`: the plain verifier
  `(Choreo.oracleVerifier (spartan R pp)).toPlain` is state-restoration knowledge sound
  (`srKnowledgeSoundnessWith`) with the extractor `spartanSRExtractor R pp`.
- `spartan_fiatShamir_knowledgeSoundnessWith`: its Fiat–Shamir transform is knowledge sound
  (`NARG.Verifier.knowledgeSoundnessWith`) over `world.prod (.cached _)`, for every output decoder
  `dec`, with the extractor `spartanFiatShamirExtractor R pp`.

`spartan_srKnowledgeSoundness` and `spartan_fiatShamir_knowledgeSoundness` state that an
extractor exists, and the `_uniform` forms bound the error by `(Q + spartanChallenges pp) * e`
when every node error is at most `e`. `spartanSRError R pp Q` is at most
`Q * max ℓ_m 3 / |R| + (4 ℓ_m + 2 ℓ_n + 1) / |R|` (`spartanSRError_le`).

`Spartan.spartanSRExtractor` makes no queries and returns `spartanExtract` of the oracle transcript
of the completed view. The Fiat–Shamir extractor reconstructs that view from the verifier log and
fails if an entry is missing.

## 6. Proof map

Every proof composes the theorems of the stages with `Choreo.PerfectlyComplete.bind`,
`Choreo.rbrSoundnessUsing_bind` and `Choreo.rbrKnowledgeSoundnessUsing_bind`. No proof unfolds the whole
script.

**Completeness.** The relations at the stage boundaries are those of the stages:

| After line | Claim | Relation | Stage theorem |
|---|---|---|---|
| input | `(x, M)`, witness `w` | `r1csRelation` | |
| 1 | `(x, (M, w))` | `r1csLanguage`, the zero-check language of the residual | `Choreo.attachWitness_perfectlyComplete` |
| 2 | `(0, (x, 1, τ))` | `∑_y eq(τ, y) G(y) = 0` | `drawEqPoint_perfectlyComplete` |
| 3 | `(t, (x, c, ·))` | `c · G(r_x) = t` | `eqWeighted.sumcheck_perfectlyComplete` |
| 4 | `(x, v)` | `v` are the true row values (`rowValuesLanguage`) | `rowValues_perfectlyComplete` |
| 5 | `(batchedValue ρ v, (x, ρ, []))` | the batched column sum | `batch_perfectlyComplete` |
| 6, 7 | accept | | `checkedSumcheck_perfectlyComplete` |

`Spartan.spartanAfterWitness_perfectlyComplete` composes lines 2 to 7, and
`Spartan.spartan_perfectlyComplete` adds line 1. The Sum-check stages are complete for any
invariant of their summand. Spartan uses the invariant `⊤`, and a private monotonicity lemma
drops the `True` conjunct between the stages.

**Soundness.** The proof splits Spartan after line 1.

1. Lines 2 to 7 have no private witness. `Spartan.spartanAfterWitness_rbrSoundness` proves them
   round-by-round sound from `r1csLanguage` to acceptance, with the error
   `Spartan.spartanAfterWitnessError`. `rowValues_rbrSoundness` has error `0`: from a false final
   claim, no message `v` both passes the check and is the vector of true row values.
   `batch_rbrSoundnessUsing` rests on `Spartan.isGeneratorBatch_batch`: `batch` is a generator batch
   for the independent generator, and for two different vectors the batched values agree with
   probability `1 / |R|`.
2. Line 1 is round-by-round sound with error `0` from the instances that have a witness
   (`Choreo.attachWitness_rbrSoundnessUsing`): if the sent table puts the claim in `r1csLanguage`,
   the claim has a witness for `r1csRelation`. In Spartan that witness is the sent table.
3. `Spartan.spartan_rbrSoundness` composes 1 and 2. `Spartan.spartan_nonAdaptiveSoundness` follows from it
   and `sum_spartanError_le` by `Choreo.nonAdaptiveSoundness_of_rbrSoundnessUsing_le`.

**Knowledge soundness.** `Spartan.spartan_extractAlong` comes from the general lemma
`Choreo.attachWitness_bind_extractAlong` in `ArkLib/Interactive/Choreo/AttachWitness.lean`,
which this PR adds. For a script `s` that is round-by-round sound, the lemma builds the knowledge
state function of `attachWitness` followed by `s` by name. Its first part is the certificate of
`attachWitness`, with error `0`, whose extractor reads the witness from the oracle message. Its
second part is the state function of `s` with witness `Unit`
(`StateFunction.toKnowledgeStateFunction`). The lemma shows that the composed function is locally
bounded by the combined errors and extracts `tr.1` on every transcript. The bound on the second
part is the general lemma `StateFunction.locallyBounded_toKnowledgeStateFunction` in
`ArkLib/Interactive/Security/RoundByRound/KnowledgeOfSoundness.lean`, also new here.
`Spartan.spartan_rbrKnowledgeSoundness` is a corollary: it forgets the extractor
(`OracleVerifier.rbrKnowledgeSoundnessUsing_iff`). The composition
`Choreo.rbrKnowledgeSoundnessUsing_bind` would give the same theorem. Its knowledge state function is
existential, and for that reason it cannot state which extractor it uses.
`Spartan.spartan_nonAdaptiveKnowledgeSoundness` applies the interaction-layer implication
`OracleVerifier.nonAdaptiveKnowledgeSoundnessWith_of_rbrKnowledgeSoundnessUsing` (#1766) to the state
function of `spartan_extractAlong`, with the output-witness decoder that returns `()`. The
implication's extractor is then `spartanStraightLineExtractor`, and `sum_spartanError_le` bounds
the path sums.

## 7. Decisions

1. **Each Sum-check is one `run` line.** The plan wrote each Sum-check as a `repeat … downward`
   line over `S.round` inside the Spartan block. The block instead runs the loop
   `S.sumcheck D n`, which #1756 defines as a block with that one `repeat downward` line. The
   Spartan block then has one line per stage of the paper, and the Sum-check theorems apply to
   the line as they are.
2. **The final check is called, not unfolded.** Line 7 runs `(batchedFinalEval R pp).finalCheck`.
   Its four queries and its check appear in `eval_spartan`, which writes out the answers at
   `r_y = columnPoint cols`. The block has no query line over `R1CS.MatrixIdx`.
3. **The input line is `input x`.** The oracles and the witness pass to the stages unnamed, and
   the block has no unused names. The last `run` line names the prover state type `Unit`
   explicitly, because elaboration cannot infer it there.
4. **The batched target is `batchedValue ρ v`.** Its definition is the left-associated sum
   `ρ .A * v .A + ρ .B * v .B + ρ .C * v .C`, and `Spartan.batchedValue_eq_sum` writes it as
   `∑ᵢ ρᵢ vᵢ`. The batched summand reads `ρ` with the same function. For this reason the bridge
   between `batch` and the second Sum-check rewrites no sum.
5. **The blocks between the Sum-checks have prover state `Unit`.** The honest row values
   `rowValuesAt pp x o` are read from the oracle data, which holds the witness table after
   line 1.
6. **The degree of the first Sum-check is written `2 + 1`**, the degree of `eqWeighted` over a
   summand of degree `2`. In this form the shape matches the loop's type without a cast.
7. **The uniform-challenge instance is stated over free sizes.** Instance search for
   `Choreo.HasUniformChallenges` on the whole Spartan protocol spec exceeds the default
   `synthInstance.maxSize`. `Protocol.lean` gives the instance for the protocol spec after line 1 by
   splitting the appends by hand, over free `m n : ℕ`. An instance stated at `pp.ℓ_m` and
   `pp.ℓ_n` would not match a concrete `pp` whose fields reduce to numerals. Search finds the
   instance for the whole protocol spec through the append with line 1.
8. **Soundness over a finite field.** The batching bound needs a field: over a ring with zero
   divisors, a nonzero linear form can vanish on more than a `1 / |R|` fraction of the points.
   The Sum-check bounds hold over a finite integral domain, but the composed theorems assume
   `[Field R]`.
9. **The rewriting in `eval_spartan` uses `erw`.** The stage types agree with the goal only up to
   unfolding (`Choreo.Mode.oracle.Poly` against `OraclePoly`, and the bundle of
   `attachWitness` against that of the residual summand). The proof rewrites one stage at a time
   with the stage named.

## 8. Departures from the paper and the plan

The paper describes Spartan as a polynomial IOP compiled with a polynomial commitment. The block
is the polynomial IOP alone:

- **Oracles in place of commitments.** The prover sends the witness table as an oracle, and the
  verifier queries the multilinear extensions of the matrices and of the witness directly. The
  compiler to an argument, and the sparse-matrix commitment that the paper uses for the index,
  are out of scope.
- **Power-of-two sizes.** The paper pads the instance. The block takes sizes `2 ^ ℓ_m`,
  `2 ^ ℓ_n` and `2 ^ ℓ_w` (section 9).
- **The assignment layout** is that of `ArkLib/ProofSystem/Spartan/Algebra/Layout.lean`. The
  final check computes the assignment's value at `r_y` from the public input and one witness
  query at `Spartan.Realization.witnessPoint pp r_y`, with the arithmetic
  `Spartan.Realization.assignmentEval` of `Algebra/Realization.lean`
  (`Spartan.assignmentEval_witnessOracle_answer`).

The plan is the scope document that preceded this PR; it is not in the repository. The
implementation departs from it as follows.

- **Completeness has no sampler.** The plan stated
  `(spartan R pp).PerfectlyComplete r1csRelation ⊤ (spartanDraw R pp)`. `Choreo.PerfectlyComplete`
  takes no sampler. It quantifies over the support of the honest joint run (`Choreo.jointRun`)
  from a related input and witness, and every challenge value is in that support. The theorem
  therefore has no sampler. It says nothing about transcripts off the honest run: a dishonest
  first message can fail the checks. Its output relation is `Set.univ`.
- **The sampler is `Choreo.uniformDraw`.** The plan's `spartanDraw` is
  `⟨Choreo.uniformDraw (spartanProtocolSpec R pp)⟩`, and no separate name exists.
- **The output relation of knowledge soundness is `out ∈ Set.univ`.** The plan wrote
  `fun _ _ _ _ => True`. The form `out ∈ Set.univ` comes from the output set `Set.univ` of
  `spartanAfterWitness_rbrSoundness`, and it holds for every output.
- **Two soundness theorems for the whole protocol.** The plan's soundness of "the part after
  step 1" is `spartanAfterWitness_rbrSoundness`. The implementation also proves
  `spartan_rbrSoundness` for the whole protocol, from the instances that have a witness. It
  needs the new general lemma `Choreo.attachWitness_rbrSoundnessUsing` in
  `ArkLib/Interactive/Choreo/AttachWitness.lean`. `spartan_nonAdaptiveSoundness` is stated for the whole
  protocol.
- **The witness step is `Choreo.attachWitness`.** The plan called the general lemma
  `Choreo.sendWitness`. #1756 added it as `Choreo.attachWitness`.
- **Two read-back theorems.** `eval_spartan` lists the checks of each loop as the loop's
  evaluation. `eval_spartan_rounds` writes them out as one `"sum"` check per round, with the
  general lemma `Sumcheck.Summand.eval_sumcheck_checks` that this PR adds to #1756's
  loop.
- **A certified extractor.** The plan named no extractor. `spartanExtract` and
  `spartan_extractAlong` name it and prove that the knowledge state function uses it.

## 9. Open items

The following are intended, not existing.

- **Arbitrary R1CS sizes.** The block takes power-of-two sizes. A padding front end from
  arbitrary sizes, which the deleted legacy development did inside its witness step, is a later
  PR.
- **Renaming the folder.** The legacy Spartan reductions in `ArkLib/ProofSystem/Spartan/` and
  their tests are deleted. Their last version is at commit
  [`2799d53bc6`](https://github.com/Verified-zkEVM/ArkLib/tree/2799d53bc6c119c3f3749283495fe8c396c39be3/ArkLib/ProofSystem/Spartan/).
  A later PR renames `Spartan/` to `Spartan/`.
- **The review surface of [06](../06-protocol-definitions.md#status-and-plan).** A
  `Spartan/Spec.lean` with statements and proofs in separate files, and proofs of the main
  specification directly by rounds, are planned there.
