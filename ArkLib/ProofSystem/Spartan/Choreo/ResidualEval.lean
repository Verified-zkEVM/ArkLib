/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Spartan.Choreo.FirstSumcheck
public import ArkLib.ProofSystem.Sumcheck.Relative.FinalEval
public import CompPoly.Multilinear.Unique

/-!
# Spartan's first stage with a direct final check

Spartan's first stage `Spartan.firstSumcheck` reduces the R1CS claim to a claim about
`eq(τ, r_x) · G(r_x)` at one row point `r_x`, where `G = Az · Bz - Cz` is the residual summand
`Spartan.residualSummand`, and does not check that claim. This file checks it directly by queries.
With no row variables left, the residual is `(∑ j, z j · a j) · (∑ j, z j · b j) - ∑ j, z j · c j`,
where `a j`, `b j` and `c j` are the column slices of the three matrix tables at `r_x` and
`z = R1CS.𝕫 x w`. The verifier reads every entry of these slices and of the witness table: it
queries each matrix table at the empty row point and at every vertex of the column cube
`{0, 1}^ℓ_n`, and the witness table at every vertex of `{0, 1}^ℓ_w`. The vertex with index `j` is
CompPoly's little-endian `CompPoly.CMlPolynomialEval.vertex j`, where a table evaluates to its
entry `j` (`CompPoly.CMlPolynomialEval.eval_vertex`). The query program is
`Spartan.residualFinalEval`, an instance of `Sumcheck.Relative.Summand.FinalEval`.

The zero-check over the residual followed by this check, `Spartan.checkedFirstSumcheck`, is a
complete interactive oracle proof for the indexed R1CS relation: Spartan without the second
Sum-check. The verifier makes `3 · 2 ^ ℓ_n + 2 ^ ℓ_w` queries in the final check, so this is not
Spartan's succinct verifier. Spartan proper replaces the final check with the evaluation step,
batching, the second Sum-check and the terminal check of design record D14 (section 6, item 4).

**The input obligation** is that of `Spartan.firstSumcheck_soundness_encodeMatrices`: the matrix
tables are those of the index `M`, `encodeMatrices M`, and the witness table is fixed before `τ`
is drawn. `Spartan.checkedFirstSumcheck_soundness_encodeMatrices` states soundness for the index
`M` through the R1CS relation for `M`.

## Main definitions

* `Spartan.residualFinalEval`: the query program that computes the residual at the row point of a
  final claim.
* `Spartan.checkedFirstSumcheck`, `Spartan.checkedFirstSumcheckProvers`: Spartan's first stage
  followed by the final check, and its honest provers.

## Main results

* `Spartan.checkedFirstSumcheck_completeness`: perfect completeness from the R1CS relation.
* `Spartan.checkedFirstSumcheck_rbrSoundness`, `Spartan.checkedFirstSumcheck_soundness`:
  round-by-round soundness, and soundness with error `ℓ_m / |R| + ℓ_m · 3 / |R|` over a finite
  integral domain with uniform challenges, for acceptance.
* `Spartan.checkedFirstSumcheck_soundness_encodeMatrices`: the same error for the R1CS instance
  of an index `M` whose tables are `encodeMatrices M`.

## References

* [Setty, S., *Spartan: Efficient and general-purpose zkSNARKs without trusted setup*][spartan]
-/

@[expose] public section

namespace Spartan

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp Sumcheck.Relative Sumcheck.Relative.Summand
  Choreo

variable (R : Type) [CommRing R] [DecidableEq R] (pp : PublicParams)

/-! ### The query program -/

/-- **The column slices of matrix `i` at the row point of a final claim**, read by `2 ^ ℓ_n`
queries: for each column `j`, the query `(i, e, y_j)` to the matrix tables with no row variables
left, where `e` is the empty row point and `y_j` is the vertex of the column cube with index `j`
(`CompPoly.CMlPolynomialEval.vertex`).
The answer is the value of column slice `j` (`eval_matrixColumns`). -/
def matrixColumns (i : R1CS.MatrixIdx) :
    VerifierComp (.base ((residualSummand R pp).Oracle 0)) (Fin (2 ^ pp.ℓ_n) → R) :=
  VerifierComp.ofFn (2 ^ pp.ℓ_n) fun j =>
    VerifierComp.query (c₀ := .base ((residualSummand R pp).Oracle 0))
      (o := ⟨MatrixTables R pp 0, (matrixOracle R pp 0).toInterface⟩)
      (OracleMap.fst (matrixOracle R pp 0) (witnessOracle R pp))
      (i, Fin.elim0, (CompPoly.CMlPolynomialEval.vertex j).get)

/-- **The witness table**, read by `2 ^ ℓ_w` queries: for each index `j`, the query at the vertex of
the cube `{0, 1}^ℓ_w` with index `j` (`CompPoly.CMlPolynomialEval.vertex`). The answer is the entry
`w j` (`eval_witnessEntries`). -/
def witnessEntries :
    VerifierComp (.base ((residualSummand R pp).Oracle 0)) (R1CS.Witness R pp.toSizeR1CS) :=
  VerifierComp.ofFn (2 ^ pp.ℓ_w) fun j =>
    VerifierComp.query (c₀ := .base ((residualSummand R pp).Oracle 0))
      (o := ⟨R1CS.Witness R pp.toSizeR1CS, (witnessOracle R pp).toInterface⟩)
      (OracleMap.snd (matrixOracle R pp 0) (witnessOracle R pp))
      (CompPoly.CMlPolynomialEval.vertex j).get

variable {R pp}

/-- `matrixColumns R pp i` makes no checks and returns the values of the column slices of matrix
`i` at the empty row point. -/
theorem eval_matrixColumns (i : R1CS.MatrixIdx) (o : ((residualSummand R pp).Oracle 0).Data) :
    (matrixColumns R pp i).eval (c := .base ((residualSummand R pp).Oracle 0)) o =
      ([], fun j => (o.1 i j).val.eval Fin.elim0) :=
  (VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl).trans <|
    Prod.ext rfl <| funext fun j => by
      change CompPoly.CMlPolynomialEval.eval (Vector.ofFn fun j' => (o.1 i j').val.eval Fin.elim0)
        (Vector.ofFn (CompPoly.CMlPolynomialEval.vertex j).get) = _
      simp only [Vector.ofFn_get, CompPoly.CMlPolynomialEval.eval_vertex, Fin.getElem_fin,
        Vector.getElem_ofFn]

/-- `witnessEntries R pp` makes no checks and returns the witness table. -/
theorem eval_witnessEntries (o : ((residualSummand R pp).Oracle 0).Data) :
    (witnessEntries R pp).eval (c := .base ((residualSummand R pp).Oracle 0)) o = ([], o.2) :=
  (VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl).trans <|
    Prod.ext rfl <| funext fun j => by
      change CompPoly.CMlPolynomialEval.eval (Vector.ofFn (o.2 : Fin (2 ^ pp.ℓ_w) → R))
        (Vector.ofFn (CompPoly.CMlPolynomialEval.vertex j).get) = _
      rw [Vector.ofFn_get, CompPoly.CMlPolynomialEval.eval_vertex, Fin.getElem_fin]
      exact Vector.getElem_ofFn _

variable (R pp)

/-- **The query program of the residual** (design record D14, section 6, item 3). On a final claim
with public input `x`, it reads the witness table `w` and the column slices `a`, `b`, `c` of the
three matrix tables at the empty row point (`witnessEntries`, `matrixColumns`), and returns
`(∑ j, z j · a j) · (∑ j, z j · b j) - ∑ j, z j · c j` with `z = R1CS.𝕫 x w`. This is the
residual `residualPoly` at the empty row point (`eval_mulVecPoly`). The program makes
`3 · 2 ^ ℓ_n + 2 ^ ℓ_w` queries. -/
def residualFinalEval : (residualSummand R pp).FinalEval where
  eval x := do
    let w ← witnessEntries R pp
    let a ← matrixColumns R pp .A
    let b ← matrixColumns R pp .B
    let c ← matrixColumns R pp .C
    let z := R1CS.𝕫 x w
    pure ((∑ j, z j * a j) * (∑ j, z j * b j) - ∑ j, z j * c j)
  eval_eq x o := by
    refine (VerifierComp.eval_monadBind (c := .base ((residualSummand R pp).Oracle 0)) o _ _).trans
      ?_
    rw [eval_witnessEntries]
    dsimp only
    rw [VerifierComp.eval_monadBind, eval_matrixColumns]
    dsimp only
    rw [VerifierComp.eval_monadBind, eval_matrixColumns]
    dsimp only
    rw [VerifierComp.eval_monadBind, eval_matrixColumns]
    refine Prod.ext rfl ?_
    change _ = (residualPoly o.1 (R1CS.𝕫 x o.2)).eval Fin.elim0
    simp only [residualPoly, CMvPolynomial.eval_sub, CMvPolynomial.eval_mul]
    exact (congrArg₂ (· - ·) (congrArg₂ (· * ·) (eval_mulVecPoly _ _ _) (eval_mulVecPoly _ _ _))
      (eval_mulVecPoly _ _ _)).symm

/-! ### The first stage with the final check -/

section Chain

variable [Nontrivial R] [SampleableType R]

/-- **Spartan's first stage with the final check**: the zero-check over the residual
`firstSumcheck R pp`, then the final check with the program `residualFinalEval`
(`FinalEval.checkedZeroCheckChain`). It goes from the claim `(x, (P, w))` with all `ℓ_m` row
variables left to acceptance. -/
abbrev checkedFirstSumcheck :
    StageChain.Composed (R1CS.Statement R pp.toSizeR1CS) ((residualSummand R pp).Oracle pp.ℓ_m)
      Unit OracleBundle.empty :=
  (residualFinalEval R pp).checkedZeroCheckChain pp.ℓ_m

/-- **The honest provers of `checkedFirstSumcheck`**, with no private prover state: the provers
`firstSumcheckProvers R pp`, then the prover of the final check. -/
abbrev checkedFirstSumcheckProvers :=
  (residualFinalEval R pp).checkedZeroCheckProvers (⊤ : (k : ℕ) → (residualSummand R pp).Stmt k →
    ((residualSummand R pp).Oracle k).Data → Unit → Prop) pp.ℓ_m

/-- **Perfect completeness of Spartan's first stage with the final check**, for every stateless
challenge implementation. From a public input `x` and oracle data `(P, w)` whose witness table
satisfies the R1CS instance of `x` and `decodeMatrices P`, the honest provers make the verifier of
`checkedFirstSumcheck` accept with probability one. For the tables `encodeMatrices M` of the
index `M`, the hypothesis is the R1CS relation for `M` (`mem_zeroCheckLanguage_encodeMatrices`). -/
theorem checkedFirstSumcheck_completeness
    (challenges :
      QueryImpl (challengeSpec oracleRoles (checkedFirstSumcheck R pp).chain.protocol) ProbComp) :
    ((checkedFirstSumcheckProvers R pp).reduction
      (checkedFirstSumcheck R pp).compatibility).completeness
      (.ofStateless challenges) {q | q.1 ∈ r1csLanguage R pp} Set.univ 0 := by
  have hrel : (residualSummand R pp).zeroCheckRelation (⊤ : (k : ℕ) →
      (residualSummand R pp).Stmt k → ((residualSummand R pp).Oracle k).Data → Unit → Prop)
        pp.ℓ_m = {q | q.1 ∈ r1csLanguage R pp} :=
    Set.ext fun q => (and_iff_left trivial).trans <| by
      rw [zeroCheckLanguage_residualSummand]
      rfl
  have h := (residualFinalEval R pp).checkedZeroCheckChain_completeness
    (IsFixInvariant.top (W := Unit)) pp.ℓ_m challenges
  convert h using 1
  exact hrel.symm

end Chain

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- **Round-by-round soundness of Spartan's first stage with the final check**, when `R` is a
finite integral domain and every challenge is drawn uniformly. The error is that of the zero-check
certificate: `ℓ_m / |R|` at the challenge `τ`, at most `3 / |R|` at each challenge of Sum-check,
and none in the final check. The input language `r1csLanguage R pp` reads the matrices from the
tables (see `checkedFirstSumcheck_soundness_encodeMatrices`). -/
theorem checkedFirstSumcheck_rbrSoundness :
    (checkedFirstSumcheck R pp).verifier.rbrSoundness (r1csLanguage R pp) Set.univ
      ⟨(checkedFirstSumcheck R pp).chain.draw⟩
      ((residualFinalEval R pp).checkedZeroCheckRbrStages pp.ℓ_m).error := by
  rw [← zeroCheckLanguage_residualSummand]
  exact (residualFinalEval R pp).checkedZeroCheckChain_rbrSoundness pp.ℓ_m

/-- **Soundness of Spartan's first stage with the final check**, when `R` is a finite integral
domain and every challenge is drawn uniformly. Let the witness table `w` of the oracle data
`(P, w)` not satisfy the R1CS instance with public input `x` and the matrices `decodeMatrices P`.
Then every prover makes the verifier of `checkedFirstSumcheck` accept with probability at most
`ℓ_m / |R| + ℓ_m · 3 / |R|`, the error of `firstSumcheck_soundness`: the final check rejects every
false final claim and adds no error. The bound concerns the R1CS instance of an index `M` only
under the input obligation of `checkedFirstSumcheck_soundness_encodeMatrices`. -/
theorem checkedFirstSumcheck_soundness :
    (checkedFirstSumcheck R pp).verifier.soundness
      (.ofStateless ⟨(checkedFirstSumcheck R pp).chain.draw⟩) (r1csLanguage R pp) Set.univ
      ((((pp.ℓ_m : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (pp.ℓ_m : ℝ≥0∞) * (((3 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  rw [← zeroCheckLanguage_residualSummand]
  have h := (residualFinalEval R pp).checkedZeroCheckChain_soundness pp.ℓ_m
  rwa [show ((2 + 1 : ℕ) : ℝ≥0) = 3 by norm_num] at h

/-- **Soundness of Spartan's first stage with the final check for an indexed instance**, stated
through the R1CS relation for the index `M`. Let the matrix tables be `encodeMatrices M`, fixed by
the index, and let the witness table `w`, fixed before `τ` is drawn, not satisfy the R1CS instance
with public input `x` and matrices `M`. Then every prover makes the verifier of
`checkedFirstSumcheck` accept with probability at most `ℓ_m / |R| + ℓ_m · 3 / |R|`. The input
language holds every claim whose matrix tables are not `encodeMatrices M`: the theorem makes no
statement about them, and a caller that lets the prover choose the matrix tables gets no soundness
from it. -/
theorem checkedFirstSumcheck_soundness_encodeMatrices
    (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i) :
    (checkedFirstSumcheck R pp).verifier.soundness
      (.ofStateless ⟨(checkedFirstSumcheck R pp).chain.draw⟩)
      {q | q.2.1 = encodeMatrices M → R1CS.relation R pp.toSizeR1CS q.1 M q.2.2} Set.univ
      ((((pp.ℓ_m : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (pp.ℓ_m : ℝ≥0∞) * (((3 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  have h := checkedFirstSumcheck_soundness R pp
  rw [OracleVerifier.soundness_iff] at h ⊢
  intro ProverOut q hq prover
  refine h ProverOut q (fun hmem => hq fun hP => ?_) prover
  change R1CS.relation R pp.toSizeR1CS q.1 (decodeMatrices q.2.1) q.2.2 at hmem
  rwa [hP, decodeMatrices_encodeMatrices] at hmem

end Soundness

end Spartan
