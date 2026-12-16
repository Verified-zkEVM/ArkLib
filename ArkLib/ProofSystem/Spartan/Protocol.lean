/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.AttachWitness
public import ArkLib.ProofSystem.Spartan.RowValues
public import ArkLib.ProofSystem.Sumcheck.Checked

/-!
# Spartan as a protocol block

This file writes Spartan for R1CS as one `protocol` block, `Spartan.spartan`, built from the
stages of the previous files. The input is the public input `x` and the index oracle `M`, the
three matrices as tables of multilinear extensions (`Spartan.matrixOracle`). The prover's witness
is `w`. The block has seven lines, one per stage:

1. `Choreo.attachWitness`: the prover sends its witness table as an oracle.
2. `drawEqPoint`: the verifier draws `τ` and turns the claim that the residual
   `Az ∘ Bz - Cz` vanishes on the row cube into the Sum-check claim `∑ y, eq(τ, y) G(y) = 0`.
3. The first Sum-check, `ℓ_m` rounds over the weighted residual (degree `3`).
4. `Spartan.rowValues`: the prover sends the three row values, and the verifier checks them against
   the final claim of the first Sum-check.
5. `Spartan.batch`: the verifier draws `ρ` and batches the three row values into one claim.
6. The second Sum-check, `ℓ_n` rounds over the batched summand (degree `2`).
7. The final check of `Spartan.batchedFinalEval`: four oracle queries and one check.

The file also names the part after step 1, `Spartan.spartanAfterWitness`. The security proofs
treat step 1 apart (`Spartan.Security`): it is the only stage that needs an extractor.

## Main definitions

* `Spartan.spartanAfterWitnessProtocolSpec`, `Spartan.spartanProtocolSpec`: the protocol specs of
  the block after step 1 and of the whole block, with an instance that makes their challenges
  uniform.
* `Spartan.spartanAfterWitness`: steps 2 to 7, from the claim that the residual vanishes on the
  row cube.
* `Spartan.spartan`: the whole block, from the R1CS statement, the index oracle and the witness.
* `Spartan.spartanExtract`: the extractor, which reads the witness table from the first message.

## Main statements

* `Spartan.spartan_eq_bind`, `Spartan.spartanAfterWitness_eq_bind`: the expansion of the blocks into
  `Choreo.bind` of the stages, by `rfl`. Steps 6 and 7 are `checkedSumcheck` over the batched
  summand.
* `Spartan.eval_spartan`: the checks of the verifier and its output on a full transcript, in the
  order of the paper. The checks are those of the first Sum-check, `"row values"`, those of the
  second Sum-check, and `"final"`.
* `Spartan.eval_spartan_rounds`: the same checks with the handoffs read back: one `"sum"` check
  per round with its target, the row check with `eq(τ, r_x)`, and the final check on the original
  matrix tables and witness table at the challenge points `(r_x, r_y)`.

## Implementation notes

* **The loops are `run` lines.** Each Sum-check is one `run S.sumcheck ![0, 1] n` line. The loop
  inside it is a `repeat downward` block (`Sumcheck.Summand.sumcheck`).
* **Rewriting the evaluation.** The proof of `eval_spartan` rewrites with `Choreo.eval_bind` one
  stage at a time and names each stage explicitly. The stage types agree with the types in the
  goal only up to unfolding (`Choreo.Mode.oracle.Poly` against `OraclePoly`, and the oracle bundle
  of `attachWitness` against that of the residual summand). For this reason the later steps use
  `erw`.
* **The degree of the first Sum-check** is written `2 + 1`, the degree of `eqWeighted` over a
  summand of degree `2`. In this form the protocol matches the type of the loop without a cast.
* **No casts between the stages.** The output oracles of `attachWitness` are the oracles of the
  residual summand with all row variables left, by definition. Each later stage takes the output
  statement and oracles of the stage before it as they are.

## References

* [Setty, S., *Spartan: Efficient and general-purpose zkSNARKs without trusted setup*][spartan]
-/

@[expose] public section

namespace Spartan

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp PFunctor FreeM Sumcheck
  Sumcheck.Summand
open Sumcheck.Impl.Representation (evaluate)

variable (R : Type) [CommRing R] [DecidableEq R] (pp : PublicParams)

/-! ### The protocol specs -/

/-- **The protocol spec of Spartan after step 1**: the zero-check challenge `τ`, the `ℓ_m` rounds of
the first Sum-check over a summand of degree `3`, the row values, the batching challenge `ρ`, then
the `ℓ_n` rounds of the second Sum-check over a summand of degree `2` and the final check, which has
no moves. -/
abbrev spartanAfterWitnessProtocolSpec : OracleProtocolSpec :=
  FreeM.append (eqPointProtocolSpec R pp.ℓ_m) fun _ =>
    FreeM.append (sumcheckProtocolSpec R (2 + 1) pp.ℓ_m) fun _ =>
      FreeM.append (rowValuesProtocolSpec R) fun _ =>
        FreeM.append (batchProtocolSpec R) fun _ => checkedSumcheckProtocolSpec R 2 pp.ℓ_n

/-- **The protocol spec of Spartan**: the witness table as an oracle message, then
`spartanAfterWitnessProtocolSpec`. -/
abbrev spartanProtocolSpec : OracleProtocolSpec :=
  FreeM.append
    (OracleProtocolSpec.oracle (R1CS.Witness R pp.toSizeR1CS) (witnessInterface R pp)
      OracleProtocolSpec.done)
    fun _ => spartanAfterWitnessProtocolSpec R pp

/-- **Every challenge of Spartan after step 1 is uniform**, which defines
`Choreo.uniformDraw (spartanAfterWitnessProtocolSpec R pp)`. The instance search for the whole
protocol spec exceeds the default size bound `synthInstance.maxSize`, and this instance splits it at
the first two appends. It is stated for any numbers `m` and `n` of row and column variables in place
of `pp.ℓ_m` and `pp.ℓ_n`. The general form also applies when the public parameters reduce to
numerals. -/
instance [SampleableType R] (m n : ℕ) : Choreo.HasUniformChallenges
    (FreeM.append (eqPointProtocolSpec R m) fun _ =>
      FreeM.append (sumcheckProtocolSpec R (2 + 1) m) fun _ =>
        FreeM.append (rowValuesProtocolSpec R) fun _ =>
          FreeM.append (batchProtocolSpec R) fun _ => checkedSumcheckProtocolSpec R 2 n) :=
  @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ =>
    @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => inferInstance

/-! ### The blocks -/

variable [Nontrivial R]

/-- **Spartan after step 1.** From the claim that the residual of the R1CS instance vanishes on the
row cube, with the matrix tables and the witness table as oracles: the zero-check round (step 2),
the first Sum-check (step 3), the row values (step 4), batching (step 5), the second Sum-check
(step 6) and the final check (step 7). The prover has no private state. -/
def spartanAfterWitness :
    Choreo.OracleScript (R1CS.Statement R pp.toSizeR1CS) ((residualSummand R pp).Oracle pp.ℓ_m)
      Unit OracleBundle.empty (spartanAfterWitnessProtocolSpec R pp) Unit Unit :=
  protocol
    input x
    run (residualSummand R pp).drawEqPoint pp.ℓ_m
    run (residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m
    run rowValues R pp
    run batch R pp
    run (batchedSummand R pp).sumcheck ![0, 1] pp.ℓ_n
    run (batchedFinalEval R pp).finalCheck Unit

/-- **Spartan** for R1CS. The input is the public input `x` and the index oracle `M`, the three
matrices as tables of multilinear extensions. The prover's witness is `w`.

1. The prover sends its witness table as an oracle (`Choreo.attachWitness`).
2. The verifier draws `τ` (`drawEqPoint`).
3. The first Sum-check runs for `ℓ_m` rounds over the weighted residual.
4. The prover sends the row values `v_A, v_B, v_C`, and the verifier checks them (`rowValues`).
5. The verifier draws `ρ` and batches the row values into one claim (`batch`).
6. The second Sum-check runs for `ℓ_n` rounds over the batched summand.
7. The verifier makes four queries and one check (`batchedFinalEval`). -/
def spartan :
    Choreo.OracleScript (R1CS.Statement R pp.toSizeR1CS) (matrixOracle R pp pp.ℓ_m) Unit
      OracleBundle.empty (spartanProtocolSpec R pp) (R1CS.Witness R pp.toSizeR1CS) Unit :=
  protocol
    input x
    run Choreo.attachWitness (witnessInterface R pp)
    run (residualSummand R pp).drawEqPoint pp.ℓ_m
    run (residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m
    run rowValues R pp
    run batch R pp
    run (batchedSummand R pp).sumcheck ![0, 1] pp.ℓ_n
    run (batchedFinalEval R pp).finalCheck Unit

/-! ### The expansion -/

/-- **Spartan is step 1 bound to the rest**, by definition. -/
theorem spartan_eq_bind :
    spartan R pp = fun x =>
      (Choreo.attachWitness (witnessInterface R pp) x).bind (spartanAfterWitness R pp) :=
  rfl

/-- **The stages of Spartan after step 1**, bound in order, by definition. Steps 6 and 7 are
`checkedSumcheck` over the batched summand. -/
theorem spartanAfterWitness_eq_bind :
    spartanAfterWitness R pp = fun x =>
      ((residualSummand R pp).drawEqPoint pp.ℓ_m Unit x).bind fun c =>
        ((residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m Unit c).bind fun c =>
          (rowValues R pp c).bind fun c =>
            (batch R pp c).bind
              ((batchedSummand R pp).checkedSumcheck ![0, 1] (batchedFinalEval R pp) pp.ℓ_n) :=
  rfl

/-! ### The read-back -/

variable {R pp}

omit [Nontrivial R] in
/-- **The final check of Spartan reads four oracle answers.** On the final claim
`(e, (x, ρ, cols))` of the second Sum-check, with oracle data `(P, w)`, the verifier of step 7
answers the three matrix queries `(i, Fin.elim0, r_y)` and the witness query
`Realization.witnessPoint pp r_y`, where `r_y = columnPoint cols Fin.elim0` is the point of the
column challenges. It makes the one check that `terminalValue` of these answers is `e`. -/
theorem eval_batchedFinalEval_finalCheck (W : Type) (e : R) (x : R1CS.Statement R pp.toSizeR1CS)
    (ρ : R1CS.MatrixIdx → R) (cols : {pre : List R // pre.length + 0 = pp.ℓ_n})
    (P : MatrixTables R pp 0) (w : R1CS.Witness R pp.toSizeR1CS) :
    ((batchedFinalEval R pp).finalCheck W (e, (x, ρ, cols))).eval (P, w) ⟨⟩ =
      ([⟨"final", decide (terminalValue pp x ρ (columnPoint cols.val Fin.elim0)
          (fun i => (matrixOracle R pp 0).answer P (i, Fin.elim0, columnPoint cols.val Fin.elim0))
          ((witnessOracle R pp).answer w
            (Realization.witnessPoint pp (columnPoint cols.val Fin.elim0))) = e)⟩], (), ()) :=
  rfl

/-- `Choreo.eval_bind` for oracle protocols, with projections in place of the pattern matches.
After a rewrite with it, the evaluation of the second stage is a subterm that the next rewrite in
`eval_spartan` can reach. -/
private theorem eval_bind_oracle {c : Choreo.OracleScope} {Mid Out : OracleBundle}
    {P Q W StmtMid StmtOut : Type} {p₁ p₂ : OracleProtocolSpec}
    (s₁ : Choreo .oracle c Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q W StmtOut p₂) (d : c.bundle.Data)
    (tr₁ : Generic.Transcript Choreo.Mode.oracle.roles p₁)
    (tr₂ : Generic.Transcript Choreo.Mode.oracle.roles p₂) :
    Choreo.eval (m := .oracle) (p := FreeM.append (P := OraclePoly) p₁ fun _ => p₂)
        (s₁.bind s₂) d
        (Generic.Transcript.append (P := Choreo.Mode.oracle.Poly) p₁ (fun _ => p₂) tr₁ tr₂) =
      ((s₁.eval d tr₁).1 ++ ((s₂ (s₁.eval d tr₁).2.1).eval (s₁.eval d tr₁).2.2 tr₂).1,
        ((s₂ (s₁.eval d tr₁).2.1).eval (s₁.eval d tr₁).2.2 tr₂).2) :=
  Choreo.eval_bind s₁ s₂ d tr₁ tr₂

/-- **A full transcript of Spartan from its parts**: the witness table `w`, the zero-check point
`τ`, the transcript `tr₁` of the first Sum-check, the row values `v`, the batching coefficients
`ρ` and the transcript `tr₂` of the second Sum-check. The final check has no moves. -/
def spartanTranscript (w : R1CS.Witness R pp.toSizeR1CS) (τ : Fin pp.ℓ_m → R)
    (tr₁ : OracleTranscript (sumcheckProtocolSpec R (2 + 1) pp.ℓ_m)) (v ρ : R1CS.MatrixIdx → R)
    (tr₂ : OracleTranscript (sumcheckProtocolSpec R 2 pp.ℓ_n)) :
    Generic.Transcript Choreo.Mode.oracle.roles (spartanProtocolSpec R pp) :=
  Generic.Transcript.append _ _ ⟨w, ⟨⟩⟩ <|
    Generic.Transcript.append _ _ ⟨τ, ⟨⟩⟩ <|
      Generic.Transcript.append _ _ tr₁ <|
        Generic.Transcript.append _ _ ⟨v, ⟨⟩⟩ <|
          Generic.Transcript.append _ _ ⟨ρ, ⟨⟩⟩ <|
            Generic.Transcript.append _ _ tr₂ ⟨⟩

omit [DecidableEq R] [Nontrivial R] in
/-- **The extractor of Spartan**: the witness table that the prover sends as an oracle in step 1,
read from the first message of a full transcript. It is the straight-line extractor of
`Spartan.spartan_extractAlong`. -/
def spartanExtract (tr : OracleTranscript (spartanProtocolSpec R pp)) :
    R1CS.Witness R pp.toSizeR1CS :=
  tr.1

omit [DecidableEq R] [Nontrivial R] in
/-- **The extractor reads the witness of step 1**: on `spartanTranscript w τ tr₁ v ρ tr₂` it
returns `w`. -/
@[simp]
theorem spartanExtract_spartanTranscript (w : R1CS.Witness R pp.toSizeR1CS) (τ : Fin pp.ℓ_m → R)
    (tr₁ : OracleTranscript (sumcheckProtocolSpec R (2 + 1) pp.ℓ_m)) (v ρ : R1CS.MatrixIdx → R)
    (tr₂ : OracleTranscript (sumcheckProtocolSpec R 2 pp.ℓ_n)) :
    spartanExtract (spartanTranscript w τ tr₁ v ρ tr₂) = w :=
  rfl

/-- **The verifier of Spartan on a full transcript**, in the order of the paper. On the public
input `x`, the index oracle data `M` and the transcript with parts `w, τ, tr₁, v, ρ, tr₂`
(`spartanTranscript`), the verifier

* runs the first Sum-check from the claim `(0, (x, 1, τ))` with oracle data `(M, w)`, which makes
  one `"sum"` check per round and ends in the claim `(t, (x', c, ·))`;
* checks `"row values"`: `c · (v_A · v_B - v_C) = t`;
* runs the second Sum-check from the batched claim `(batchedValue ρ v, (x', ρ, []))`, which makes
  one `"sum"` check per round and ends in the claim `(e, (x'', ρ', cols))` with oracle data
  `(P, w')`;
* checks `"final"`: `terminalValue` of the four answers at `r_y = columnPoint cols` is `e`
  (`eval_batchedFinalEval_finalCheck`).

It outputs `()` with no oracles. -/
theorem eval_spartan (x : R1CS.Statement R pp.toSizeR1CS) (M : (matrixOracle R pp pp.ℓ_m).Data)
    (w : R1CS.Witness R pp.toSizeR1CS) (τ : Fin pp.ℓ_m → R)
    (tr₁ : OracleTranscript (sumcheckProtocolSpec R (2 + 1) pp.ℓ_m)) (v ρ : R1CS.MatrixIdx → R)
    (tr₂ : OracleTranscript (sumcheckProtocolSpec R 2 pp.ℓ_n)) :
    (spartan R pp x).eval M (spartanTranscript w τ tr₁ v ρ tr₂) =
      let first := ((residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m Unit
        (0, (x, 1, τ))).eval (M, w) tr₁
      let second := ((batchedSummand R pp).sumcheck ![0, 1] pp.ℓ_n Unit
        (batchedValue ρ v, (first.2.1.2.1, ρ, ⟨[], Nat.zero_add _⟩))).eval first.2.2 tr₂
      let r_y := columnPoint second.2.1.2.2.2.val Fin.elim0
      (first.1 ++ [⟨"row values",
          decide (first.2.1.2.2.1 * (v .A * v .B - v .C) = first.2.1.1)⟩] ++ second.1 ++
        [⟨"final", decide (terminalValue pp second.2.1.2.1 second.2.1.2.2.1 r_y
          (fun i => (matrixOracle R pp 0).answer second.2.2.1 (i, Fin.elim0, r_y))
          ((witnessOracle R pp).answer second.2.2.2 (Realization.witnessPoint pp r_y)) =
            second.2.1.1)⟩], (), ()) := by
  simp only [spartan_eq_bind, spartanTranscript]
  rw [eval_bind_oracle (Choreo.attachWitness (witnessInterface R pp) x) (spartanAfterWitness R pp)
    M ⟨w, ⟨⟩⟩, Choreo.eval_attachWitness, spartanAfterWitness_eq_bind]
  dsimp only
  erw [eval_bind_oracle ((residualSummand R pp).drawEqPoint pp.ℓ_m Unit x)
    (fun c => ((residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m Unit c).bind fun c =>
      (rowValues R pp c).bind fun c => (batch R pp c).bind
        ((batchedSummand R pp).checkedSumcheck ![0, 1] (batchedFinalEval R pp) pp.ℓ_n))
    (M, w) ⟨τ, ⟨⟩⟩]
  erw [eval_drawEqPoint]
  dsimp only
  erw [eval_bind_oracle ((residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m Unit
    (0, (x, 1, τ))) (fun c => (rowValues R pp c).bind fun c => (batch R pp c).bind
        ((batchedSummand R pp).checkedSumcheck ![0, 1] (batchedFinalEval R pp) pp.ℓ_n))
    (M, w) tr₁]
  generalize ((residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m Unit
    (0, (x, 1, τ))).eval (M, w) tr₁ = first
  obtain ⟨cs₁, ⟨t, x', c, τ'⟩, o₁⟩ := first
  dsimp only
  erw [eval_bind_oracle (rowValues R pp (t, (x', c, τ'))) (fun c => (batch R pp c).bind
      ((batchedSummand R pp).checkedSumcheck ![0, 1] (batchedFinalEval R pp) pp.ℓ_n))
    o₁ ⟨v, ⟨⟩⟩, eval_rowValues]
  dsimp only
  erw [eval_bind_oracle (batch R pp (x', v))
      ((batchedSummand R pp).checkedSumcheck ![0, 1] (batchedFinalEval R pp) pp.ℓ_n)
    o₁ ⟨ρ, ⟨⟩⟩, eval_batch, checkedSumcheck_eq_bind]
  dsimp only
  erw [eval_bind_oracle ((batchedSummand R pp).sumcheck ![0, 1] pp.ℓ_n Unit
    (batchedValue ρ v, (x', ρ, ⟨[], Nat.zero_add _⟩))) ((batchedFinalEval R pp).finalCheck Unit)
    o₁ tr₂]
  generalize ((batchedSummand R pp).sumcheck ![0, 1] pp.ℓ_n Unit
    (batchedValue ρ v, (x', ρ, ⟨[], Nat.zero_add _⟩))).eval o₁ tr₂ = second
  obtain ⟨cs₂, ⟨e, x'', ρ', cols⟩, ⟨P, w'⟩⟩ := second
  dsimp only
  erw [eval_batchedFinalEval_finalCheck]
  simp only [List.nil_append, List.append_assoc, List.cons_append]

/-- **The verifier of Spartan, round by round.** This is `eval_spartan` with each handoff between
the stages read back. It lists the checks that `Choreo.eval` logs on every full transcript,
including the checks after a failed one. The compiled verifier may skip the later oracle queries
after a failed check, and it accepts exactly when every listed check holds. Let `g₁` and `r_x` be
the messages and the challenges of the first Sum-check, and `g₂` and `r_y` those of the second.
The verifier

* checks in round `i` of the first Sum-check that `g₁ᵢ(0) + g₁ᵢ(1)` is the target of round `i`:
  `0` for the first round, and `g₁ᵢ₋₁(r_xᵢ₋₁)` after it (`sumcheckRoundTargets_zero`,
  `sumcheckRoundTargets_succ`);
* checks `"row values"`: `eq(τ, r_x) · (v_A · v_B - v_C)` is the target that the first Sum-check
  ends in. That target is the last message at its own challenge (`sumcheckTarget_succ`), or `0`
  when `ℓ_m = 0` (`sumcheckTarget_zero`);
* checks in round `i` of the second Sum-check that `g₂ᵢ(0) + g₂ᵢ(1)` is the target of round `i`:
  `batchedValue ρ v` for the first round, and `g₂ᵢ₋₁(r_yᵢ₋₁)` after it;
* checks `"final"`: `terminalValue` of the original matrix tables `M` at `(r_x, r_y)` and of the
  original witness table `w` at the witness coordinates of `r_y` is the target that the second
  Sum-check ends in.

The proof rewrites the handoffs of `eval_spartan` with `eval_sumcheck_checks_boolean`,
`eval_sumcheck_target`, `eval_sumcheck_stmt`, `eval_sumcheck_data`,
`fixStmts_eqWeighted_residualSummand`, `fixStmts_batchedSummand` and the oracle answers of the
restricted tables (`matrixOracle_answer_restrictOracle`, `restrictOracle_snd`). -/
theorem eval_spartan_rounds (x : R1CS.Statement R pp.toSizeR1CS)
    (M : (matrixOracle R pp pp.ℓ_m).Data) (w : R1CS.Witness R pp.toSizeR1CS) (τ : Fin pp.ℓ_m → R)
    (tr₁ : OracleTranscript (sumcheckProtocolSpec R (2 + 1) pp.ℓ_m)) (v ρ : R1CS.MatrixIdx → R)
    (tr₂ : OracleTranscript (sumcheckProtocolSpec R 2 pp.ℓ_n)) :
    (spartan R pp x).eval M (spartanTranscript w τ tr₁ v ρ tr₂) =
      let g₁ := sumcheckMessages R (2 + 1) pp.ℓ_m tr₁
      let r_x := sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁
      let g₂ := sumcheckMessages R 2 pp.ℓ_n tr₂
      let r_y := sumcheckChallenges R 2 pp.ℓ_n tr₂
      (List.ofFn (fun i => ⟨"sum", decide
          (evaluate R (2 + 1) (g₁ i) 0 + evaluate R (2 + 1) (g₁ i) 1 =
            sumcheckRoundTargets R (2 + 1) pp.ℓ_m 0 tr₁ i)⟩) ++
        [⟨"row values", decide ((CMvPolynomial.eqPolynomial τ).eval r_x * (v .A * v .B - v .C) =
          sumcheckTarget R (2 + 1) pp.ℓ_m 0 tr₁)⟩] ++
        List.ofFn (fun i => ⟨"sum", decide
          (evaluate R 2 (g₂ i) 0 + evaluate R 2 (g₂ i) 1 =
            sumcheckRoundTargets R 2 pp.ℓ_n (batchedValue ρ v) tr₂ i)⟩) ++
        [⟨"final", decide (terminalValue pp x ρ r_y
          (fun i => (matrixOracle R pp pp.ℓ_m).answer M (i, r_x, r_y))
          ((witnessOracle R pp).answer w (Realization.witnessPoint pp r_y)) =
            sumcheckTarget R 2 pp.ℓ_n (batchedValue ρ v) tr₂)⟩], (), ()) := by
  have h₁ : ((residualSummand R pp).eqWeighted.sumcheck ![0, 1] pp.ℓ_m Unit
      (0, (x, 1, τ))).eval (M, w) tr₁ =
      (List.ofFn (fun i => ⟨"sum", decide
          (evaluate R (2 + 1) (sumcheckMessages R (2 + 1) pp.ℓ_m tr₁ i) 0 +
              evaluate R (2 + 1) (sumcheckMessages R (2 + 1) pp.ℓ_m tr₁ i) 1 =
            sumcheckRoundTargets R (2 + 1) pp.ℓ_m 0 tr₁ i)⟩),
        (sumcheckTarget R (2 + 1) pp.ℓ_m 0 tr₁,
          (x, 1 * (CMvPolynomial.eqPolynomial τ).eval (sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁),
            Fin.elim0)),
        ((residualSummand R pp).fixOracles (sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁)).f
          (M, w)) := by
    refine Prod.ext (eval_sumcheck_checks_boolean _ _ _ _ _ _) (Prod.ext (Prod.ext
      (eval_sumcheck_target _ _ _ _ _ _ _) ?_) ?_)
    · exact (eval_sumcheck_stmt _ _ _ _ _ _ _).trans (fixStmts_eqWeighted_residualSummand _ _ _ _)
    · exact (eval_sumcheck_data _ _ _ _ _ _ _).trans (congrArg (fun m => OracleMap.f m (M, w))
        (fixOracles_eqWeighted (residualSummand R pp) (sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁)))
  have h₂ : ((batchedSummand R pp).sumcheck ![0, 1] pp.ℓ_n Unit
      (batchedValue ρ v, (x, ρ, ⟨[], Nat.zero_add _⟩))).eval
        (((residualSummand R pp).fixOracles (sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁)).f
          (M, w)) tr₂ =
      (List.ofFn (fun i => ⟨"sum", decide
          (evaluate R 2 (sumcheckMessages R 2 pp.ℓ_n tr₂ i) 0 +
              evaluate R 2 (sumcheckMessages R 2 pp.ℓ_n tr₂ i) 1 =
            sumcheckRoundTargets R 2 pp.ℓ_n (batchedValue ρ v) tr₂ i)⟩),
        (sumcheckTarget R 2 pp.ℓ_n (batchedValue ρ v) tr₂,
          (x, ρ, ⟨[] ++ List.ofFn (sumcheckChallenges R 2 pp.ℓ_n tr₂), by simp⟩)),
        ((residualSummand R pp).fixOracles (sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁)).f
          (M, w)) := by
    refine Prod.ext (eval_sumcheck_checks_boolean _ _ _ _ _ _) (Prod.ext (Prod.ext
      (eval_sumcheck_target _ _ _ _ _ _ _) ?_) ?_)
    · exact (eval_sumcheck_stmt _ _ _ _ _ _ _).trans (fixStmts_batchedSummand _ _ _ _)
    · exact (eval_sumcheck_data _ _ _ _ _ _ _).trans (fixOracles_batchedSummand_f _ _)
  have hM (i : R1CS.MatrixIdx) (y : Fin pp.ℓ_n → R) :
      (matrixOracle R pp 0).answer
          (((residualSummand R pp).fixOracles (sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁)).f
            (M, w)).1 (i, Fin.elim0, y) =
        (matrixOracle R pp pp.ℓ_m).answer M (i, sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁, y) :=
    matrixOracle_answer_restrictOracle _ (M, w) i Fin.elim0 y
  have hw : (((residualSummand R pp).fixOracles (sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁)).f
      (M, w)).2 = w :=
    restrictOracle_snd _ (M, w)
  rw [eval_spartan]
  dsimp only
  rw [h₁]
  dsimp only
  rw [h₂]
  dsimp only
  simp only [List.nil_append, one_mul]
  erw [columnPoint_ofFn]
  have hM' : (fun i => (matrixOracle R pp 0).answer
      (((residualSummand R pp).fixOracles (sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁)).f (M, w)).1
        (i, Fin.elim0, sumcheckChallenges R 2 pp.ℓ_n tr₂)) =
      fun i => (matrixOracle R pp pp.ℓ_m).answer M
        (i, sumcheckChallenges R (2 + 1) pp.ℓ_m tr₁, sumcheckChallenges R 2 pp.ℓ_n tr₂) :=
    funext fun i => hM i _
  erw [hM', hw]

end Spartan
