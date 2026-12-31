/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Plonk.Index
public import ArkLib.ProofSystem.Plonk.Assembly.Data
public import ArkLib.ProofSystem.VanishingCheck.Univariate.GeneratorBatch

/-!
# The residuals of PLONK and their batch

This file defines the three residual polynomials of PLONK (GWZC19, Section 8.3, round 3) and
their batch with the powers of `α`, together with the verifier's program that evaluates the batch
at a point `ζ` from five oracle queries.

Let `a₀, a₁, a₂` be the wire polynomials, `Z` the accumulator and `(β, γ)` the challenges of
round 2. Write `k_c` for the coset multipliers, `S_σc` for the permutation polynomials and
`q_M, q_L, q_R, q_O, q_C` for the selectors of the prepared circuit, `PI(x)` for the public-input
polynomial and `L₀` for the Lagrange polynomial of the first row. The residuals are

* the gate residual `gate = q_M a₀ a₁ + q_L a₀ + q_R a₁ + q_O a₂ + q_C + PI(x)`;
* the permutation residual `perm = Z · N_βγ - Z(ωX) · Q_βγ`, with `N_βγ = ∏_c (a_c + β k_c X + γ)`
  and `Q_βγ = ∏_c (a_c + β S_σc + γ)`;
* the boundary residual `bnd = L₀ · (Z - 1)`.

Each has degree at most `4 (N - 1)`. The permutation residual has the paper's orientation. It is
the negation of the generic recurrence residual `Z(ωX) · Q - Z · N` of
`CyclicAccumulator.recurrenceResidual`, and both vanish on `H` together.

The batch is `B = gate + α · perm + α² · bnd`. Its evaluator `Plonk.plonkEval` queries the three
wires at `ζ` and the accumulator at `ζ` and `ωζ`, once each, evaluates the fixed polynomials itself
and combines the answers with `Plonk.gateValue`, `Plonk.permValue` and `Plonk.boundaryValue`.

## Main definitions

* `Plonk.FingerprintStmt ix`, `Plonk.PlonkBatchStmt ix`: the statements after round 2 and after
  the challenge `α`.
* `Plonk.gateResidual ix`: the gate residual with the public input.
* `Plonk.permResidual ix`: the permutation residual in the paper's orientation.
* `Plonk.plonkResiduals ix`: the family `![gate, perm, bnd]` read from a statement and the oracles.
* `Plonk.gateValue`, `Plonk.permValue`, `Plonk.boundaryValue`: the three terms at `ζ` from the
  oracle answers.
* `Plonk.plonkEval ix`: the verifier's program for the batch at `ζ`.
* `Plonk.plonkBatch ix`: the batch as a `VanishingCheck.Univariate.Residual`.

## Main statements

* `Plonk.gateResidual_toPoly`, `Plonk.permResidual_toPoly`: the Mathlib views of the gate and
  permutation residuals, the latter as the negation of the generic recurrence residual.
* `Plonk.eval_permResidual`: the value of `perm` at `ζ`, from `Z(ζ)`, `Z(ωζ)` and the wires.
* `Plonk.eval_plonkEval`: the program makes no checks and returns the three terms at the answers.
* `Plonk.eval_plonkBatch_poly`: the batch at `ζ` is the same combination of the residuals' values.
* `Plonk.plonkBatch_toPoly`: the batch is the power batch of the three residuals.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Section 8.3.
-/

@[expose] public section

namespace Plonk

open CompPoly Interactive Interactive.Choreo

section Statements

variable {F : Type} [Field F] (ix : Index F)

/-- **The statement after round 2**: the public input `x` and the challenges `(β, γ)`. -/
abbrev FingerprintStmt : Type := (Fin ix.ℓ → F) × (F × F)

/-- **The statement after the challenge `α`**: `((x, (β, γ)), α)`. -/
abbrev PlonkBatchStmt : Type := FingerprintStmt ix × F

end Statements

variable {F : Type} [Field F] [DecidableEq F] (ix : Index F)

/-- **The gate residual** of the wire table `a` with public input `x`:
`q_M a₀ a₁ + q_L a₀ + q_R a₁ + q_O a₂ + q_C + PI(x)`, with the selectors of the prepared circuit.
Its degree is at most `3 (N - 1)`, which is within the common bound `4 (N - 1)`. -/
def gateResidual (x : Fin ix.ℓ → F) (a : Wires ix) : CPolynomial.DegreeLT F (4 * (ix.N - 1) + 1) :=
  Plonk.GrandProduct.gate ix.ω ix.hω ix.prepared
    (Plonk.Assembly.publicInputPolynomial ix.domain x) a

/-- **The permutation residual** in the paper's orientation, `Z · N_βγ - Z(ωX) · Q_βγ`. It is the
negation of the legacy recurrence residual `Plonk.GrandProduct.recurrence`, which has the generic
orientation `Z(ωX) · Q_βγ - Z · N_βγ`. Its degree is at most `4 (N - 1)`. -/
def permResidual (β γ : F) (a : Wires ix) (Z : CPolynomial.DegreeLT F ix.N) :
    CPolynomial.DegreeLT F (4 * (ix.N - 1) + 1) :=
  let recurrence :=
    Plonk.GrandProduct.recurrence ix.ω ix.hω ix.two_le ix.prepared ix.labels a β γ Z
  ⟨-recurrence.val, CPolynomial.neg_mem_degreeLT recurrence.property⟩

/-- **The three residuals of PLONK** at the statement `(x, (β, γ))` and the oracles `((), a)` and
`Z`, in the paper's order: the gate residual with public input `x`, the permutation residual and
the boundary residual `L₀ · (Z - 1)`. -/
def plonkResiduals : Fin 3 → FingerprintStmt ix → (AccBundle ix).Data →
    CPolynomial.DegreeLT F (4 * (ix.N - 1) + 1) :=
  ![fun s o => gateResidual ix s.1 o.1.2,
    fun s o => permResidual ix s.2.1 s.2.2 o.1.2 o.2,
    fun _ o => Plonk.GrandProduct.boundary ix.ω ix.hω ix.two_le o.2]

/-- **The gate term at `ζ`** from the wire values `a = (a₀(ζ), a₁(ζ), a₂(ζ))`:
`q_M(ζ) a₀ a₁ + q_L(ζ) a₀ + q_R(ζ) a₁ + q_O(ζ) a₂ + q_C(ζ) + PI(x)(ζ)`. The verifier evaluates the
selectors of the prepared circuit and the public-input polynomial itself. -/
def gateValue (x : Fin ix.ℓ → F) (ζ : F) (a : Fin 3 → F) : F :=
  let q := Plonk.Computable.selectorPolynomials ix.domain ix.prepared
  q.qM.eval ζ * a 0 * a 1 + q.qL.eval ζ * a 0 + q.qR.eval ζ * a 1 + q.qO.eval ζ * a 2 +
    q.qC.eval ζ + (Plonk.Computable.publicInputPolynomial ix.domain x).eval ζ

/-- **The permutation term at `ζ`** from the wire values `a`, the value `z = Z(ζ)` and the value
`zω = Z(ωζ)`: `z ∏_c (a_c + β k_c ζ + γ) - zω ∏_c (a_c + β S_σc(ζ) + γ)`. The verifier evaluates
the permutation polynomials of the prepared circuit itself. -/
def permValue (β γ ζ : F) (a : Fin 3 → F) (z zω : F) : F :=
  let S := Plonk.Computable.permutationPolynomials ix.domain ix.prepared ix.labels.label
  z * ∏ c, (a c + β * ix.labels.multiplier c * ζ + γ) - zω * ∏ c, (a c + β * (S c).eval ζ + γ)

/-- **The boundary term at `ζ`** from the value `z = Z(ζ)`: `L₀(ζ) (z - 1)`, where `L₀` is the
Lagrange polynomial of the first row, which the verifier evaluates itself. -/
def boundaryValue (ζ z : F) : F :=
  (EvaluationDomain.Computable.interpolate ix.domain
    fun i => if i = ⟨0, ix.N_pos⟩ then 1 else 0).eval ζ * (z - 1)

/-- **The verifier's program for the batch at `ζ`.** On the statement `((x, (β, γ)), α)` it
queries the three wires at `ζ`, then the accumulator at `ζ` and at `ωζ`, and returns
`gate + α · perm + α² · bnd` at `ζ`, computed from the five answers. It makes no checks. -/
def plonkEval (s : PlonkBatchStmt ix) (ζ : F) : VerifierComp (.base (AccBundle ix)) F := do
  let a₀ ← VerifierComp.query (wiresHandle ix) ⟨0, ζ⟩
  let a₁ ← VerifierComp.query (wiresHandle ix) ⟨1, ζ⟩
  let a₂ ← VerifierComp.query (wiresHandle ix) ⟨2, ζ⟩
  let z ← VerifierComp.query (accHandle ix) ζ
  let zω ← VerifierComp.query (accHandle ix) (ix.ω * ζ)
  pure (gateValue ix s.1.1 ζ ![a₀, a₁, a₂] +
    s.2 * permValue ix s.1.2.1 s.1.2.2 ζ ![a₀, a₁, a₂] z zω +
    s.2 ^ 2 * boundaryValue ix ζ z)

variable {ix}

/-- The first residual is the gate residual with the public input of the statement. -/
@[simp]
theorem plonkResiduals_zero (s : FingerprintStmt ix) (o : (AccBundle ix).Data) :
    plonkResiduals ix 0 s o = gateResidual ix s.1 o.1.2 :=
  rfl

/-- The second residual is the permutation residual at the challenges of the statement. -/
@[simp]
theorem plonkResiduals_one (s : FingerprintStmt ix) (o : (AccBundle ix).Data) :
    plonkResiduals ix 1 s o = permResidual ix s.2.1 s.2.2 o.1.2 o.2 :=
  rfl

/-- The third residual is the boundary residual `L₀ · (Z - 1)`. -/
@[simp]
theorem plonkResiduals_two (s : FingerprintStmt ix) (o : (AccBundle ix).Data) :
    plonkResiduals ix 2 s o = Plonk.GrandProduct.boundary ix.ω ix.hω ix.two_le o.2 :=
  rfl

/-- **The program `plonkEval` on oracle data.** On the oracles `((), a)` and `Z` it makes no
checks and returns `gate + α · perm + α² · bnd` at the answers `a_c(ζ)`, `Z(ζ)` and `Z(ωζ)`. -/
theorem eval_plonkEval (s : PlonkBatchStmt ix) (o : (AccBundle ix).Data) (ζ : F) :
    (plonkEval ix s ζ).eval (c := .base (AccBundle ix)) o =
      ([], gateValue ix s.1.1 ζ (fun c => (o.1.2 c).val.eval ζ) +
        s.2 * permValue ix s.1.2.1 s.1.2.2 ζ (fun c => (o.1.2 c).val.eval ζ) (o.2.val.eval ζ)
          (o.2.val.eval (ix.ω * ζ)) +
        s.2 ^ 2 * boundaryValue ix ζ (o.2.val.eval ζ)) := by
  simp only [plonkEval, VerifierComp.eval_monadBind, VerifierComp.eval_query,
    VerifierComp.eval_monadPure, ← CPolynomial.eval_horner_eq_eval]
  rfl

/-- The family `Plonk.GrandProduct.wires a`, the view of a wire table `a` that the lemmas of
`Plonk/GrandProduct/Data.lean` use, is the family of the Mathlib views of its polynomials. -/
theorem GrandProduct.wires_eq_toPoly (a : Wires ix) :
    Plonk.GrandProduct.wires a = fun c => (a c).toPoly :=
  funext fun c => Subtype.ext (CPolynomial.DegreeLT.coe_toPoly (a c)).symm

/-- **The Mathlib view of the gate residual** is the prepared gate polynomial of the Mathlib views
of the wires, with public input `x`: the polynomial whose vanishing on `H` is the gate half of
`Plonk.wireRelation`. -/
theorem gateResidual_toPoly (x : Fin ix.ℓ → F) (a : Wires ix) :
    (gateResidual ix x a).val.toPoly =
      preparedGatePolynomial ix.domain ix.cs ix.hℓ x fun c => (a c).toPoly := by
  rw [gateResidual, Plonk.GrandProduct.gate_toPoly, GrandProduct.wires_eq_toPoly,
    preparedGatePolynomial]
  congr 1
  exact Subtype.ext (Plonk.Assembly.publicInputPolynomial_toPoly ix.domain x)

/-- **The Mathlib view of the permutation residual** is the negation of the generic recurrence
residual `Z(ωX) · Q_βγ - Z · N_βγ`, with the products of the Mathlib views of the wires. -/
theorem permResidual_toPoly (β γ : F) (a : Wires ix) (Z : CPolynomial.DegreeLT F ix.N) :
    (permResidual ix β γ a Z).val.toPoly =
      -CyclicAccumulator.recurrenceResidual ix.ω
        (accumulatorNumerator (fun c => (a c).toPoly) ix.labels.multiplier β γ)
        (accumulatorDenominator (fun c => (a c).toPoly)
          (Plonk.permutationPolynomials ix.domain ix.prepared ix.labels.label) β γ)
        Z.val.toPoly := by
  rw [permResidual, CPolynomial.toPoly_neg, Plonk.GrandProduct.recurrence_toPoly,
    GrandProduct.wires_eq_toPoly]

/-- **The permutation residual at `ζ`** is the permutation term at the values of the wires and of
the accumulator at `ζ` and `ωζ`. -/
theorem eval_permResidual (β γ : F) (a : Wires ix) (Z : CPolynomial.DegreeLT F ix.N) (ζ : F) :
    (permResidual ix β γ a Z).val.eval ζ =
      permValue ix β γ ζ (fun c => (a c).val.eval ζ) (Z.val.eval ζ) (Z.val.eval (ix.ω * ζ)) := by
  simp only [permResidual, CPolynomial.eval_neg]
  simp only [permValue, ← CPolynomial.eval_horner_eq_eval, Plonk.GrandProduct.eval_recurrence,
    Plonk.GrandProduct.eval_numerator, Plonk.GrandProduct.eval_denominator]
  ring

/-- **The batch polynomial at `ζ`.** At the statement `(s, α)`, the batch of `plonkResiduals ix`
with the powers of `α` has the value `gate + α · perm + α² · bnd` at `ζ`, computed from the values
of the wires and of the accumulator. -/
theorem eval_plonkBatch_poly (s : FingerprintStmt ix) (α : F) (o : (AccBundle ix).Data) (ζ : F) :
    (GeneratorBatch.batchLT (CoreDefinitions.powerBatchGenerator F 3 α)
        fun i => plonkResiduals ix i s o).val.eval ζ =
      gateValue ix s.1 ζ (fun c => (o.1.2 c).val.eval ζ) +
        α * permValue ix s.2.1 s.2.2 ζ (fun c => (o.1.2 c).val.eval ζ) (o.2.val.eval ζ)
          (o.2.val.eval (ix.ω * ζ)) +
        α ^ 2 * boundaryValue ix ζ (o.2.val.eval ζ) := by
  rw [CPolynomial.eval_toPoly, GeneratorBatch.batchLT_toPoly, Polynomial.generatorBatch_eval]
  simp only [← CPolynomial.eval_toPoly, Fin.sum_univ_three, plonkResiduals_zero,
    plonkResiduals_one, plonkResiduals_two, eval_permResidual, gateResidual]
  simp only [← CPolynomial.eval_horner_eq_eval, Plonk.GrandProduct.eval_gate,
    Plonk.GrandProduct.eval_boundary, gateValue, boundaryValue,
    Plonk.Assembly.publicInputPolynomial, CoreDefinitions.powerBatchGenerator,
    CoreDefinitions.univariatePowersGenerator, Fin.val_castSucc, Fin.val_zero, Fin.val_one,
    Fin.val_two, pow_zero, pow_one, one_mul]
  ring

variable (ix)

/-- **The batch of PLONK** as a residual: at the statement `(s, α)`, the polynomial
`gate + α · perm + α² · bnd`, computed in `F<(4 (N - 1) + 1)` by `GeneratorBatch.batchLT` with
the powers `1, α, α²`, and its evaluator `plonkEval ix`, which queries each oracle value once. -/
def plonkBatch : VanishingCheck.Univariate.Residual F (PlonkBatchStmt ix) (AccBundle ix)
    (4 * (ix.N - 1)) where
  poly q o :=
    GeneratorBatch.batchLT (CoreDefinitions.powerBatchGenerator F 3 q.2)
      fun i => plonkResiduals ix i q.1 o
  evalAt := plonkEval ix
  eval_evalAt q o ζ := by
    rw [eval_plonkEval, eval_plonkBatch_poly]

/-- **The batch is the power batch of the three residuals**: at `(s, α)` its polynomial is
`∑ i, α ^ i • plonkResiduals ix i s o`. This is the hypothesis `hB` of
`VanishingCheck.Univariate.powerBatch`. -/
theorem plonkBatch_toPoly (s : FingerprintStmt ix) (α : F) (o : (AccBundle ix).Data) :
    ((plonkBatch ix).poly (s, α) o).val.toPoly =
      ∑ i, CoreDefinitions.powerBatchGenerator F 3 α i • (plonkResiduals ix i s o).val.toPoly :=
  GeneratorBatch.batchLT_toPoly _ _

end Plonk
