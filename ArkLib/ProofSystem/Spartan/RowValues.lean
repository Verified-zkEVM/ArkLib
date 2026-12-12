/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Spartan.SecondSumcheck
public import ArkLib.Data.Probability.Instances
public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.ProofSystem.Batching.Generator

/-!
# The row values and the batching step of Spartan

After the first Sum-check, Spartan holds a final claim `(t, (x, c, ·))` about the weighted residual
`eq(τ, ·) · G` with no row variables left: `c · G(r_x) = t`, where `c = eq(τ, r_x)` and
`G(r_x) = (Az)(r_x) · (Bz)(r_x) - (Cz)(r_x)`. The verifier cannot compute `G(r_x)` from few
queries. Spartan therefore asks the prover for the three row values and checks them in a second
Sum-check. This file builds the two steps between the Sum-checks as protocol blocks (steps 4 and 5
of `Spartan.spartan`):

* **`Spartan.rowValues`.** The prover sends the row values `v = (v_A, v_B, v_C)`, and the
  verifier checks `c · (v_A · v_B - v_C) = t`. The block outputs `(x, v)` and keeps the oracles.
  Its output language says that `v` is the vector of true row values
  (`Spartan.rowValuesLanguage`).
* **`Spartan.batch`.** The verifier draws coefficients `ρ = (ρ_A, ρ_B, ρ_C)` and batches the three
  claims into one claim about the batched summand `Spartan.batchedSummand`: the target
  `∑ᵢ ρᵢ vᵢ` (`Spartan.batchedValue`), the public input `x`, the coefficients `ρ` and no column
  challenges.

Both blocks are perfectly complete. `rowValues` is round-by-round sound with error `0`: from a
false final claim, no message `v` passes the check and is the true vector. `batch` is a generator
batch for the independent generator `ρ ↦ ρ` (`Batching.IsGeneratorBatch`): if some claimed row
value is wrong, the output claim holds only when `ρ` is orthogonal to the difference between the
claimed and the true row values. Over a finite field this has probability `1 / |R|`, and `batch`
is round-by-round sound with this error (`Batching.IsGeneratorBatch.rbrSoundness`).

## Main definitions

* `Spartan.rowValuesProtocolSpec`, `Spartan.batchProtocolSpec`: the protocol specs of the two
  blocks, one prover message and one challenge.
* `Spartan.batchDraw`: the uniform sampler of `batchProtocolSpec`.
* `Spartan.rowValues`, `Spartan.batch`: the two blocks.
* `Spartan.rowValuesLanguage`: the claims `(x, v)` whose vector `v` is the vector of true row
  values `rowValuesAt pp x o` of the oracle data `o`.

## Main statements

* `Spartan.mem_language_zero_eqWeighted_residualSummand_iff`: the final claim of the first
  Sum-check holds exactly when `c · (v_A · v_B - v_C) = t` for the true row values `v`.
* `Spartan.eval_rowValues`, `Spartan.eval_batch`: the checks and the outputs of the two blocks on a
  transcript.
* `Spartan.rowValues_perfectlyComplete`, `Spartan.rowValues_rbrSoundness`: `rowValues` is
  perfectly complete and round-by-round sound with error `0`.
* `Spartan.isGeneratorBatch_batch`: `batch` is a generator batch for the independent generator,
  with error vector the difference between the claimed and the true row values.
* `Spartan.prob_batchedValue_eq`: for two different vectors, the batched values agree with
  probability exactly `1 / |R|`. This sharpens Spartan, Lemma 5.1, which gives `1 / |R|` as an
  upper bound.
* `Spartan.batch_perfectlyComplete`, `Spartan.batch_rbrSoundness`: `batch` is perfectly complete
  and round-by-round sound with error `1 / |R|`.

## Implementation notes

* **The honest prover reads the oracle data.** The honest row values `rowValuesAt pp x o` are the
  constant row polynomials of the matrix tables with no row variables left, contracted with the
  assignment of `x` and the witness table. Both tables are oracles of the summand, and the prover
  reads them from the oracle data. The blocks have no private prover state (`Unit`).
* **The batched target.** `batch` outputs the target `batchedValue ρ v`, the left-associated
  sum `ρ_A v_A + ρ_B v_B + ρ_C v_C`. The lemma `batchedValue_eq_sum` writes it as `∑ᵢ ρᵢ vᵢ`
  over the three matrix labels. The batched summand reads `ρ` through the same function
  `batchedValue`. For this reason the bridge `mem_language_batchedSummand_iff_rowValuesAt` needs
  no rewriting of sums.
* **The empty list of column challenges.** The output statement of `batch` holds the empty list
  `⟨[], Nat.zero_add _⟩` with all `ℓ_n` column variables left.
* **The field.** The bound of `batch` needs a finite field: a nonzero linear form over a ring with
  zero divisors can vanish on more than a `1 / |R|` fraction of the points.

## References

* [Setty, S., *Spartan: Efficient and general-purpose zkSNARKs without trusted setup*][spartan]
-/

@[expose] public section

namespace Spartan

open scoped ENNReal NNReal Interactive.Choreo.ProtocolNotation
open CPoly Interactive Interaction OracleComp Sumcheck Sumcheck.Summand

/-! ### The protocol specs -/

section Protocol

variable (R : Type)

/-- **The protocol spec of `rowValues`**: the prover sends one public message, the vector
`v : R1CS.MatrixIdx → R` of the three row values. The verifier sends nothing. -/
abbrev rowValuesProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.message (R1CS.MatrixIdx → R) fun _ => OracleProtocolSpec.done

/-- **The protocol spec of `batch`**: the verifier sends one challenge, the coefficients
`ρ : R1CS.MatrixIdx → R`. The prover sends nothing. -/
abbrev batchProtocolSpec : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (R1CS.MatrixIdx → R) OracleProtocolSpec.done

variable [SampleableType R]

/-- **The uniform sampler of `batchProtocolSpec`**: the coefficients `ρ` are drawn with
`$ᵗ (R1CS.MatrixIdx → R)`. -/
def batchDraw :
    (c : ChallengeNode oracleRoles (batchProtocolSpec R)) →
      ProbComp (challengeSpec oracleRoles (batchProtocolSpec R) c)
  | ⟨.inl _, _⟩ => $ᵗ (R1CS.MatrixIdx → R)
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The uniform sampler of `batchProtocolSpec` is `batchDraw`. -/
theorem uniformDraw_batchProtocolSpec : Choreo.uniformDraw (batchProtocolSpec R) = batchDraw R := by
  funext c
  match c with
  | ⟨.inl _, _⟩ => rfl
  | ⟨.inr ⟨_, c⟩, _⟩ => exact nomatch c

end Protocol

/-! ### The row values -/

section Blocks

variable (R : Type) [CommRing R] [DecidableEq R] (pp : PublicParams)

/-- **Step 4 of Spartan: the row values.** On the final claim `(t, (x, c, ·))` of the first
Sum-check, about the weighted residual with no row variables left, the prover sends the vector
`v = rowValuesAt pp x o` of the three row values `(Az)(r_x)`, `(Bz)(r_x)` and `(Cz)(r_x)`, which it
computes from the oracle data `o`. The verifier checks `c · (v_A · v_B - v_C) = t` under the name
`"row values"` and outputs `(x, v)`. The oracles pass through unchanged. -/
def rowValues :
    Choreo.OracleScript (R × (residualSummand R pp).eqWeighted.Stmt 0)
      ((residualSummand R pp).eqWeighted.Oracle 0)
      (R1CS.Statement R pp.toSizeR1CS × (R1CS.MatrixIdx → R))
      ((residualSummand R pp).eqWeighted.Oracle 0) (rowValuesProtocolSpec R) Unit Unit :=
  protocol
    input (t, (x, c, _)), oracles o
    prover sends v : R1CS.MatrixIdx → R := rowValuesAt pp x o
    verifier checks "row values" : c * (v .A * v .B - v .C) = t
    output (x, v), oracles o

/-- **The claims of true row values**: the pairs `(x, v)` with oracle data `o` such that `v` is the
vector `rowValuesAt pp x o` of the true row values of `o`. -/
def rowValuesLanguage :
    Set ((R1CS.Statement R pp.toSizeR1CS × (R1CS.MatrixIdx → R)) ×
      ((residualSummand R pp).eqWeighted.Oracle 0).Data) :=
  {q | q.1.2 = rowValuesAt pp q.1.1 q.2}

/-- **Step 5 of Spartan: batching.** On the claim `(x, v)`, the verifier draws the coefficients
`ρ : R1CS.MatrixIdx → R` and outputs the claim about the batched summand with target
`batchedValue ρ v = ∑ᵢ ρᵢ vᵢ`, the public input `x`, the coefficients `ρ` and the empty list of
column challenges. The oracles pass through unchanged: they are the oracles of
`batchedSummand R pp` (`batchedSummand_oracle`). -/
def batch :
    Choreo.OracleScript (R1CS.Statement R pp.toSizeR1CS × (R1CS.MatrixIdx → R))
      ((residualSummand R pp).eqWeighted.Oracle 0) (R × (batchedSummand R pp).Stmt pp.ℓ_n)
      ((batchedSummand R pp).Oracle pp.ℓ_n) (batchProtocolSpec R) Unit Unit :=
  protocol
    input (x, v), oracles o
    verifier sends challenge ρ : R1CS.MatrixIdx → R
    output (batchedValue ρ v, (x, ρ, ⟨[], Nat.zero_add _⟩)), oracles o

variable {R pp}

/-- On the message `v`, `rowValues` makes the one check `c · (v_A · v_B - v_C) = t` and outputs
`(x, v)` with the input oracle data. -/
@[simp]
theorem eval_rowValues (t : R) (x : R1CS.Statement R pp.toSizeR1CS) (c : R) (τ : Fin 0 → R)
    (o : ((residualSummand R pp).eqWeighted.Oracle 0).Data) (v : R1CS.MatrixIdx → R) :
    (rowValues R pp (t, (x, c, τ))).eval o ⟨v, ⟨⟩⟩ =
      ([⟨"row values", decide (c * (v .A * v .B - v .C) = t)⟩], (x, v), o) :=
  rfl

/-- On the challenge `ρ`, `batch` makes no check and outputs the claim with target
`batchedValue ρ v` about the input oracle data. -/
@[simp]
theorem eval_batch (x : R1CS.Statement R pp.toSizeR1CS) (v : R1CS.MatrixIdx → R)
    (o : ((residualSummand R pp).eqWeighted.Oracle 0).Data) (ρ : R1CS.MatrixIdx → R) :
    (batch R pp (x, v)).eval o ⟨ρ, ⟨⟩⟩ =
      ([], (batchedValue ρ v, (x, ρ, ⟨[], Nat.zero_add _⟩)), o) :=
  rfl

/-- **The final claim of the first Sum-check, by the row values.** With no row variables left, the
claim `((t, (x, c, τ)), o)` about the weighted residual holds exactly when
`c · (v_A · v_B - v_C) = t` for the true row values `v = rowValuesAt pp x o`. The weight
`eq(τ, ·)` with no variables is `1`, and the residual is `v_A · v_B - v_C`. -/
theorem mem_language_zero_eqWeighted_residualSummand_iff (t : R)
    (x : R1CS.Statement R pp.toSizeR1CS) (c : R) (τ : Fin 0 → R)
    (o : ((residualSummand R pp).eqWeighted.Oracle 0).Data) :
    ((t, (x, c, τ)), o) ∈ (residualSummand R pp).eqWeighted.language ![0, 1] 0 ↔
      c * (rowValuesAt pp x o .A * rowValuesAt pp x o .B - rowValuesAt pp x o .C) = t := by
  refine ((residualSummand R pp).mem_eqWeighted_language ![0, 1] t x c τ o).trans ?_
  rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  have hpt : (![0, 1] : Fin 2 → R) ∘ (default : Fin 0 → Fin 2) = Fin.elim0 :=
    Subsingleton.elim _ _
  change c * (residualPoly o.1 (R1CS.𝕫 x o.2)).eval
    ((![0, 1] : Fin 2 → R) ∘ (default : Fin 0 → Fin 2)) = t ↔ _
  rw [hpt]
  change c * (mulVecPoly (o.1 .A) (R1CS.𝕫 x o.2) * mulVecPoly (o.1 .B) (R1CS.𝕫 x o.2) -
    mulVecPoly (o.1 .C) (R1CS.𝕫 x o.2)).eval Fin.elim0 = t ↔ _
  rw [CMvPolynomial.eval_sub, CMvPolynomial.eval_mul]
  rfl

/-- **Perfect completeness of `rowValues`.** From a true final claim of the first Sum-check, the
honest message `rowValuesAt pp x o` passes the check
(`mem_language_zero_eqWeighted_residualSummand_iff`), and the output claim holds by definition. -/
theorem rowValues_perfectlyComplete :
    Choreo.PerfectlyComplete (rowValues R pp)
      {q | q.1 ∈ (residualSummand R pp).eqWeighted.language ![0, 1] 0}
      {q | q.1 ∈ rowValuesLanguage R pp} := by
  rintro ⟨⟨t, x, c, τ⟩, o⟩ ⟨⟩ hrel obs hobs
  have hcheck := (mem_language_zero_eqWeighted_residualSummand_iff t x c τ o).mp hrel
  simp only [Choreo.jointRun, rowValues, Choreo.withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_pure, pure_bind, support_pure,
    Set.mem_singleton_iff] at hobs
  subst hobs
  dsimp only [OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply]
  simp only [Choreo.VerifierComp.eval_monadBind, Choreo.VerifierComp.eval_check,
    Choreo.VerifierComp.eval_monadPure]
  simp only [hcheck, decide_true, List.append_nil, List.all_cons, List.all_nil, Bool.and_true,
    ite_true]
  exact ⟨trivial, rfl⟩

/-- **Round-by-round soundness of `rowValues`**, with error `0`. The block has no challenge. On a
false final claim of the first Sum-check, a message `v` that passes the check
`c · (v_A · v_B - v_C) = t` is not the vector of true row values
(`mem_language_zero_eqWeighted_residualSummand_iff`), and the output claim is false. -/
theorem rowValues_rbrSoundness :
    (Choreo.oracleVerifier (rowValues R pp)).rbrSoundness
      ((residualSummand R pp).eqWeighted.language ![0, 1] 0) (rowValuesLanguage R pp)
      ⟨Choreo.uniformDraw (rowValuesProtocolSpec R)⟩ (fun _ => 0) := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundness _ _ _ _ _
    fun ⟨⟨t, x, c, τ⟩, o⟩ hfalse => ?_
  refine .messageKeep fun v => .done fun _ hacc => hfalse ?_
  rw [Choreo.oracleVerifier_validAcceptance_iff] at hacc
  refine (mem_language_zero_eqWeighted_residualSummand_iff t x c τ o).mpr ?_
  rw [← show v = rowValuesAt pp x o from hacc.2]
  exact of_decide_eq_true (hacc.1 _ List.mem_cons_self)

/-- **Perfect completeness of `batch`.** From a claim `(x, v)` whose vector `v` is the vector of
true row values, the output claim about the batched summand holds for every `ρ`
(`mem_language_batchedSummand_iff_rowValuesAt`). -/
theorem batch_perfectlyComplete :
    Choreo.PerfectlyComplete (batch R pp) {q | q.1 ∈ rowValuesLanguage R pp}
      {q | q.1 ∈ (batchedSummand R pp).language ![0, 1] pp.ℓ_n} := by
  rintro ⟨⟨x, v⟩, o⟩ ⟨⟩ hrel obs hobs
  simp only [Choreo.jointRun, batch, Choreo.withInputOracles, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_finish, pure_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, Choreo.VerifierComp.eval_monadPure]
    at hobs
  obtain ⟨ρ, -, rfl⟩ := hobs
  refine ⟨rfl, ?_⟩
  exact (mem_language_batchedSummand_iff_rowValuesAt _ x ρ o).mpr
    (congrArg (batchedValue ρ) (show v = rowValuesAt pp x o from hrel).symm)

end Blocks

/-! ### Soundness of `batch` -/

section BatchSoundness

/-- **`batch` is a generator batch** for the independent generator `ρ ↦ ρ`
(`CoreDefinitions.independentGenerator`). Take a claim `(x, v)` whose vector `v` is not the vector
`u = rowValuesAt pp x o` of true row values. Its error vector is the nonzero difference `v - u`.
The output claim at `ρ` holds only when `batchedValue ρ u = batchedValue ρ v`
(`mem_language_batchedSummand_iff_rowValuesAt`), that is, when `ρ ⬝ᵥ (v - u) = 0`. -/
theorem isGeneratorBatch_batch {R : Type} [CommRing R] [DecidableEq R] {pp : PublicParams} :
    Batching.IsGeneratorBatch (CoreDefinitions.independentGenerator R1CS.MatrixIdx R)
      (batch R pp) (rowValuesLanguage R pp) ((batchedSummand R pp).language ![0, 1] pp.ℓ_n) := by
  rintro ⟨⟨x, v⟩, o⟩ hfalse
  refine ⟨v - rowValuesAt pp x o, sub_ne_zero.mpr hfalse, fun ρ hρ => ?_⟩
  have h := (mem_language_batchedSummand_iff_rowValuesAt _ x ρ o).mp hρ
  rw [batchedValue_eq_sum, batchedValue_eq_sum] at h
  simp only [CoreDefinitions.independentGenerator, dotProduct, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, h, sub_self]

/-- **The batching probability**, a sharpening of Spartan, Lemma 5.1. For two different vectors
`u ≠ v` of row values, uniform coefficients `ρ` give the same batched value with probability
exactly `1 / |R|`, when `R` is a finite field. The paper states `1 / |R|` as an upper bound. The
two batched values agree exactly when `ρ ⬝ᵥ (v - u) = 0` (`batchedValue_eq_sum`), and the
independent generator fails at the nonzero vector `v - u` with this probability
(`CoreDefinitions.prob_dotProduct_independentGenerator_eq_zero`). -/
theorem prob_batchedValue_eq {R : Type} [Field R] [Fintype R] [SampleableType R]
    {u v : R1CS.MatrixIdx → R} (h : v ≠ u) :
    Pr{let ρ ← $ᵗ (R1CS.MatrixIdx → R)}[batchedValue ρ u = batchedValue ρ v] =
      (((1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  have hevent (ρ : R1CS.MatrixIdx → R) : batchedValue ρ u = batchedValue ρ v ↔
      CoreDefinitions.independentGenerator R1CS.MatrixIdx R ρ ⬝ᵥ (v - u) = 0 := by
    simp only [batchedValue_eq_sum, CoreDefinitions.independentGenerator, dotProduct,
      Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact eq_comm
  simp_rw [hevent]
  rw [ENNReal.coe_div (by simp), ENNReal.coe_one, ENNReal.coe_natCast]
  exact CoreDefinitions.prob_dotProduct_independentGenerator_eq_zero (v - u) (sub_ne_zero.mpr h)

variable (R : Type) [Field R] [DecidableEq R] [Fintype R] [SampleableType R] (pp : PublicParams)

/-- **Round-by-round soundness of `batch`**, with error `1 / |R|` at its challenge, when `R` is a
finite field and `ρ` is uniform (`batchDraw`). The block is a generator batch for the independent
generator (`isGeneratorBatch_batch`). From a claim `(x, v)` with a wrong row value, the output claim
holds only when `ρ` is orthogonal to the nonzero error vector, which has probability exactly
`1 / |R|` (`CoreDefinitions.prob_dotProduct_independentGenerator_eq_zero`). The shared lemma
`Batching.IsGeneratorBatch.rbrSoundness` makes this bound the error of the challenge. -/
theorem batch_rbrSoundness :
    (Choreo.oracleVerifier (batch R pp)).rbrSoundness (rowValuesLanguage R pp)
      ((batchedSummand R pp).language ![0, 1] pp.ℓ_n) ⟨batchDraw R⟩
      (fun _ => (((1 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  rw [← uniformDraw_batchProtocolSpec]
  refine isGeneratorBatch_batch.rbrSoundness fun v hv => ?_
  rw [ENNReal.coe_div (by simp), ENNReal.coe_one, ENNReal.coe_natCast]
  exact (CoreDefinitions.prob_dotProduct_independentGenerator_eq_zero v hv).le

end BatchSoundness

end Spartan
