/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.AttachWitness
public import ArkLib.ProofSystem.Plonk.Fingerprint
public import ArkLib.ProofSystem.VanishingCheck.Univariate.ZeroTest

/-!
# PLONK as a protocol block

This file writes the polynomial IOP of PLONK (GWZC19, Sections 5 to 8, without blinding,
commitments, linearisation and the opening round) as one `protocol` block, `Plonk.plonk`. The
input is the public input `x`, with no input oracle. The prover's witness is the wire table `a`.
The block has five lines, one per stage:

1. `Choreo.attachWitness`: the prover sends the wire polynomials `a₀, a₁, a₂` as one oracle
   (round 1).
2. `Plonk.copyFingerprint`: the verifier draws `(β, γ)` (round 2).
3. The grand product of `Plonk.accumulatorFactors`: the prover sends the accumulator `Z`
   (round 2).
4. The power batch of `Plonk.plonkResiduals`: the verifier draws `α` (round 3).
5. The zero test of `Plonk.plonkBatch` on `H`: the prover sends the quotient `t` (round 3), the
   verifier draws `ζ` (round 4), queries `a₀(ζ), a₁(ζ), a₂(ζ), Z(ζ), Z(ωζ), t(ζ)` and checks

   `gate(ζ) + α · perm(ζ) + α² · bnd(ζ) = t(ζ) · (ζ ^ N - 1)`.

Unfolded, the block reads

```
input x, witness a
prover sends oracle a : Fin 3 → F<N
verifier sends challenge (β, γ) : F × F
prover sends oracle Z : F<N := honest accumulator
verifier sends challenge α : F
prover sends oracle t := B /ₘ (X ^ N - 1)
verifier sends challenge ζ : F
verifier queries a₀(ζ), a₁(ζ), a₂(ζ), Z(ζ), Z(ωζ), t(ζ)
verifier checks "quotient"
```

## Main definitions

* `Plonk.plonkAfterWitnessProtocolSpec ix`, `Plonk.plonkProtocolSpec ix`: the protocol specs of the
  block after line 1 and of the whole block.
* `Plonk.plonkAfterWitness ix`: lines 2 to 5, from the claim after round 1.
* `Plonk.plonk ix`: the whole block.
* `Plonk.plonkTranscript`: a full transcript from its messages `a, (β, γ), Z, α, t, ζ`.

## Main statements

* `Plonk.plonk_eq_bind`, `Plonk.plonkAfterWitness_eq_bind`: the expansion of the blocks into
  `Choreo.bind` of the stages, by `rfl`.
* `Plonk.eval_plonk`: the verifier on a full transcript makes the single check `"quotient"`, with
  the gate term, `α` times the permutation term and `α²` times the boundary term at the oracle
  answers, in the paper's order and sign. It outputs `()`.
* `Plonk.eval_plonk_residuals`: the same check, stated with the Mathlib polynomials of the gate,
  permutation and boundary residuals.

## Implementation notes

* **The query schedule.** `Choreo.eval` does not record the number or the order of the queries.
  The test `ArkLibTest.ProofSystem.Plonk.Protocol` runs the compiled decision program and checks
  that the verifier makes six queries in the order `a₀(ζ), a₁(ζ), a₂(ζ), Z(ζ), Z(ωζ), t(ζ)`.
* **The degree of the quotient** is less than `4 (N - 1) - |H| + 1`: the zero test gives the
  quotient the type `CPolynomial.DegreeLT F (4 (N - 1) - |H| + 1)`. Since `|H| = N`, the quotient
  has degree less than `3 (N - 1)`.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Section 8.3.
-/

@[expose] public section

namespace Plonk

open scoped Interactive.Choreo.ProtocolNotation
open CompPoly Interactive Interactive.Choreo Interaction PFunctor FreeM

variable {F : Type} [Field F] [DecidableEq F] (ix : Index F)

/-! ### The protocol specs -/

/-- **The quotient oracle** of PLONK: a polynomial of degree less than `4 (N - 1) - |H| + 1`,
the type of the zero test's oracle for a batch of degree at most `4 (N - 1)` on `H`. -/
abbrev QuotientPoly : Type :=
  CPolynomial.DegreeLT F (4 * (ix.N - 1) - ix.subgroupDomain.points.card + 1)

/-- **The protocol spec of PLONK after round 1**: the challenge `(β, γ)`, the accumulator oracle
`Z`, the challenge `α`, then the quotient oracle `t` and the challenge `ζ`. -/
abbrev plonkAfterWitnessProtocolSpec : OracleProtocolSpec :=
  FreeM.append (OracleProtocolSpec.challenge (F × F) .done) fun _ =>
    FreeM.append (VanishingCheck.Univariate.grandProductProtocolSpec F ix.N) fun _ =>
      FreeM.append (OracleProtocolSpec.challenge F .done) fun _ =>
        VanishingCheck.Univariate.zeroTestProtocolSpec F ix.subgroupDomain (4 * (ix.N - 1))

/-- **The protocol spec of PLONK**: the wire table as an oracle message, then
`plonkAfterWitnessProtocolSpec ix`. -/
abbrev plonkProtocolSpec : OracleProtocolSpec :=
  FreeM.append (OracleProtocolSpec.oracle (Wires ix)
    (wireInterface ix) OracleProtocolSpec.done) fun _ =>
    plonkAfterWitnessProtocolSpec ix

/-! ### The blocks -/

/-- **PLONK after round 1.** From the public input `x` with the wire table as oracle: the copy
fingerprint draws `(β, γ)`, the grand product sends the accumulator `Z`, the power batch draws `α`,
and the zero test sends the quotient `t`, draws `ζ` and makes the check `"quotient"`. -/
def plonkAfterWitness :
    OracleScript (Fin ix.ℓ → F) (WireBundle ix) Unit OracleBundle.empty
      (plonkAfterWitnessProtocolSpec ix) :=
  protocol
    input x
    run copyFingerprint ix
    run (accumulatorFactors ix).grandProduct ix.ω ix.hω
    run VanishingCheck.Univariate.powerBatch (plonkResiduals ix) (plonkBatch ix)
      (plonkBatch_toPoly ix)
    run VanishingCheck.Univariate.zeroTest (plonkBatch ix) ix.subgroupDomain

/-- **PLONK** on the common preprocessed input `ix`. The input is the public input `x`, with no
input oracle, and the prover's witness is the wire table `a`.

1. The prover sends the wire table `a` as an oracle (`Choreo.attachWitness`).
2. The verifier draws `(β, γ)` (`Plonk.copyFingerprint`).
3. The prover sends the accumulator `Z` (the grand product of `Plonk.accumulatorFactors`).
4. The verifier draws `α` (the power batch of `Plonk.plonkResiduals`).
5. The prover sends the quotient `t`, the verifier draws `ζ`, makes six queries and checks the
   batched identity at `ζ` (the zero test of `Plonk.plonkBatch` on `H`). -/
def plonk :
    OracleScript (Fin ix.ℓ → F) OracleBundle.empty Unit OracleBundle.empty (plonkProtocolSpec ix)
      (Wires ix) Unit :=
  protocol
    input x
    run Choreo.attachWitness (wireInterface ix)
    run copyFingerprint ix
    run (accumulatorFactors ix).grandProduct ix.ω ix.hω
    run VanishingCheck.Univariate.powerBatch (plonkResiduals ix) (plonkBatch ix)
      (plonkBatch_toPoly ix)
    run VanishingCheck.Univariate.zeroTest (plonkBatch ix) ix.subgroupDomain

/-! ### The expansion -/

/-- **PLONK is round 1 bound to the rest**, by definition. -/
theorem plonk_eq_bind :
    plonk ix = fun x => (Choreo.attachWitness (wireInterface ix) x).bind (plonkAfterWitness ix) :=
  rfl

/-- **The stages of PLONK after round 1**, bound in order, by definition. -/
theorem plonkAfterWitness_eq_bind :
    plonkAfterWitness ix = fun x =>
      (copyFingerprint ix x).bind fun s =>
        ((accumulatorFactors ix).grandProduct ix.ω ix.hω s).bind fun s =>
          (VanishingCheck.Univariate.powerBatch (plonkResiduals ix) (plonkBatch ix)
            (plonkBatch_toPoly ix) s).bind
            (VanishingCheck.Univariate.zeroTest (plonkBatch ix) ix.subgroupDomain) :=
  rfl

/-! ### The read-back -/

/-- **A full transcript of PLONK from its messages**: the wire table `a`, the challenges
`βγ = (β, γ)`, the accumulator `Z`, the challenge `α`, the quotient `t` and the point `ζ`. -/
def plonkTranscript (a : Wires ix) (βγ : F × F) (Z : CPolynomial.DegreeLT F ix.N) (α : F)
    (t : QuotientPoly ix) (ζ : F) :
    Generic.Transcript Choreo.Mode.oracle.roles (plonkProtocolSpec ix) :=
  Generic.Transcript.append _ _ ⟨a, ⟨⟩⟩ <|
    Generic.Transcript.append _ _ ⟨βγ, ⟨⟩⟩ <|
      Generic.Transcript.append _ _ ⟨Z, ⟨⟩⟩ <|
        Generic.Transcript.append _ _ ⟨α, ⟨⟩⟩ ⟨t, ζ, ⟨⟩⟩

variable {ix}

/-- `Choreo.eval_bind` for oracle protocols, with projections in place of the pattern matches.
After a rewrite with it, the evaluation of the second stage is a subterm that the next rewrite in
`eval_plonk_batch` can reach. -/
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

/-- The verifier of PLONK on a full transcript checks the batch polynomial at `ζ` against
`t(ζ) · (ζ ^ N - 1)`. The two public read-backs restate the batch. -/
private theorem eval_plonk_batch (x : Fin ix.ℓ → F) (a : Wires ix) (βγ : F × F)
    (Z : CPolynomial.DegreeLT F ix.N) (α : F) (t : QuotientPoly ix) (ζ : F) :
    (plonk ix x).eval () (plonkTranscript ix a βγ Z α t ζ) =
      ([⟨"quotient", decide (((plonkBatch ix).poly ((x, βγ), α) (((), a), Z)).val.eval ζ =
        t.val.eval ζ * (ζ ^ ix.N - 1))⟩], (), ()) := by
  simp only [plonk_eq_bind, plonkTranscript]
  rw [eval_bind_oracle (Choreo.attachWitness (wireInterface ix) x) (plonkAfterWitness ix) ()
    ⟨a, ⟨⟩⟩, Choreo.eval_attachWitness, plonkAfterWitness_eq_bind]
  dsimp only
  erw [eval_bind_oracle (copyFingerprint ix x)
    (fun s => ((accumulatorFactors ix).grandProduct ix.ω ix.hω s).bind fun s =>
      (VanishingCheck.Univariate.powerBatch (plonkResiduals ix) (plonkBatch ix)
        (plonkBatch_toPoly ix) s).bind
        (VanishingCheck.Univariate.zeroTest (plonkBatch ix) ix.subgroupDomain))
    ((), a) ⟨βγ, ⟨⟩⟩, eval_copyFingerprint]
  dsimp only
  erw [eval_bind_oracle ((accumulatorFactors ix).grandProduct ix.ω ix.hω (x, βγ))
    (fun s => (VanishingCheck.Univariate.powerBatch (plonkResiduals ix) (plonkBatch ix)
        (plonkBatch_toPoly ix) s).bind
        (VanishingCheck.Univariate.zeroTest (plonkBatch ix) ix.subgroupDomain))
    ((), a) ⟨Z, ⟨⟩⟩, VanishingCheck.Univariate.eval_grandProduct]
  dsimp only
  erw [eval_bind_oracle (VanishingCheck.Univariate.powerBatch (plonkResiduals ix) (plonkBatch ix)
      (plonkBatch_toPoly ix) (x, βγ))
    (VanishingCheck.Univariate.zeroTest (plonkBatch ix) ix.subgroupDomain)
    (((), a), Z) ⟨α, ⟨⟩⟩, VanishingCheck.Univariate.eval_generatorBatch]
  dsimp only
  erw [VanishingCheck.Univariate.eval_zeroTest]
  rfl

/-- **The verifier of PLONK on a full transcript**, in the paper's order and sign. On the public
input `x` and the transcript with messages `a, (β, γ), Z, α, t, ζ` (`plonkTranscript`), the
verifier makes the single check `"quotient"`:

`gate(ζ) + α · perm(ζ) + α² · bnd(ζ) = t(ζ) · (ζ ^ N - 1)`,

where the gate term `gateValue`, the permutation term `permValue` and the boundary term
`boundaryValue` take the oracle answers `a_c(ζ)`, `Z(ζ)` and `Z(ωζ)`, and the verifier evaluates
the fixed polynomials itself. It outputs `()` with no oracles. -/
theorem eval_plonk (x : Fin ix.ℓ → F) (a : Wires ix) (β γ : F)
    (Z : CPolynomial.DegreeLT F ix.N) (α : F) (t : QuotientPoly ix) (ζ : F) :
    (plonk ix x).eval () (plonkTranscript ix a (β, γ) Z α t ζ) =
      ([⟨"quotient", decide (
        gateValue ix x ζ (fun c => (a c).val.eval ζ) +
          α * permValue ix β γ ζ (fun c => (a c).val.eval ζ) (Z.val.eval ζ)
            (Z.val.eval (ix.ω * ζ)) +
          α ^ 2 * boundaryValue ix ζ (Z.val.eval ζ) =
        t.val.eval ζ * (ζ ^ ix.N - 1))⟩], (), ()) := by
  rw [eval_plonk_batch]
  erw [eval_plonkBatch_poly]

/-- **The check of PLONK with the Mathlib residuals.** Write `a'` for the Mathlib views of the
wire polynomials. On a full transcript, the verifier's check `"quotient"` holds exactly when

`(gate + α • perm + α² • bnd)(ζ) = t(ζ) · (ζ ^ N - 1)`,

where `gate` is the prepared gate polynomial of `a'` with public input `x`, `perm` is the
negation of the recurrence residual `Z(ωX) · Q_βγ - Z · N_βγ`, and `bnd = L₀ · (Z - 1)` is the
boundary residual. -/
theorem eval_plonk_residuals (x : Fin ix.ℓ → F) (a : Wires ix) (β γ : F)
    (Z : CPolynomial.DegreeLT F ix.N) (α : F) (t : QuotientPoly ix) (ζ : F) :
    let a' := fun c => (a c).toPoly
    let gate := preparedGatePolynomial ix.domain ix.cs ix.hℓ x a'
    let perm := -CyclicAccumulator.recurrenceResidual ix.ω
      (accumulatorNumerator a' ix.labels.multiplier β γ)
      (accumulatorDenominator a'
        (Plonk.permutationPolynomials ix.domain ix.prepared ix.labels.label) β γ)
      Z.val.toPoly
    let bnd := CyclicAccumulator.boundaryResidual ix.domain ix.N_pos Z.val.toPoly
    (plonk ix x).eval () (plonkTranscript ix a (β, γ) Z α t ζ) =
      ([⟨"quotient", decide ((gate + α • perm + α ^ 2 • bnd).eval ζ =
        t.val.toPoly.eval ζ * (ζ ^ ix.N - 1))⟩], (), ()) := by
  intro a' gate perm bnd
  rw [eval_plonk_batch, CPolynomial.eval_toPoly, CPolynomial.eval_toPoly, plonkBatch_toPoly]
  simp only [Fin.sum_univ_three, plonkResiduals_zero, plonkResiduals_one, plonkResiduals_two,
    gateResidual_toPoly, permResidual_toPoly, Plonk.GrandProduct.boundary_toPoly,
    CoreDefinitions.powerBatchGenerator, CoreDefinitions.univariatePowersGenerator,
    Fin.val_castSucc, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul]
  rfl

end Plonk
