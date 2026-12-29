/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Plonk.Residuals
public import ArkLib.ProofSystem.VanishingCheck.Univariate.GrandProduct

/-!
# The copy fingerprint of PLONK

This file defines the challenge stage of round 2 of PLONK (GWZC19, Section 8.3) and the
grand-product data that the accumulator of round 2 checks. After the prover sends the wire table
`a`, the verifier draws `(β, γ)`. The copy constraints of the circuit then reduce to the equality
of two products over the subgroup `H`:

`∏_{h ∈ H} N_βγ(h) = ∏_{h ∈ H} Q_βγ(h)`,

where `N_βγ = ∏_c (a_c + β k_c X + γ)` labels each wire position by its identity label `k_c ω ^ i`,
and `Q_βγ = ∏_c (a_c + β S_σc + γ)` labels it by the label of its image under the wiring
permutation (GWZC19, Section 5). The stage itself only draws the challenges. It keeps the
statement `x`, adds `(β, γ)` to it, and passes the wire table on.

In `protocol` notation the stage reads

```
input x, oracles a
verifier sends challenge βγ : F × F
output (x, βγ), oracles a
```

## Main definitions

* `Plonk.copyFingerprint ix`: the stage that draws `(β, γ)`.
* `Plonk.accumulatorFactors ix`: the numerator `N_βγ`, the denominator `Q_βγ` and the frame claim
  "the gate residual vanishes on `H`", as data of the generic grand product
  `VanishingCheck.Univariate.GrandProduct`.
* `Plonk.fingerprintLanguage ix`: the claims after the stage, stated in PLONK's terms.

## Main statements

* `Plonk.eval_copyFingerprint`: the verifier makes no checks and outputs `(x, (β, γ))` with the
  wire table.
* `Plonk.copyFingerprint_outLanguage`: the claims after the stage are the input claims of the
  grand product of `accumulatorFactors ix` on `H`, by definition.

## References

* [Gabizon, A., Williamson, Z. J., and Ciobotaru, O., *PLONK: Permutations over Lagrange-bases
  for Oecumenical Noninteractive arguments of Knowledge*][GWZC19], Sections 5 and 8.3.
-/

@[expose] public section

namespace Plonk

open CompPoly Interactive Interactive.Choreo
open scoped Interactive.Choreo.ProtocolNotation

section Stage

variable {F : Type} [Field F] (ix : Index F)

/-- **The copy fingerprint**, round 2 of PLONK before the accumulator. On the public input `x`
with the wire table `a` as oracle, the verifier draws `(β, γ) : F × F`. The stage makes no checks
and outputs the statement `(x, (β, γ))` with the wire table unchanged. -/
def copyFingerprint :
    OracleScript (Fin ix.ℓ → F) (WireBundle ix) (FingerprintStmt ix) (WireBundle ix)
      (OracleProtocolSpec.challenge (F × F) .done) :=
  protocol
    input x, oracles a
    verifier sends challenge βγ : F × F
    output (x, βγ), oracles a

/-- **The verifier of the copy fingerprint.** On the public input `x`, the wire oracle data `a`
and the challenges `βγ = (β, γ)`, it makes no checks and outputs `(x, βγ)` with the oracle data
`a`. -/
@[simp]
theorem eval_copyFingerprint (x : Fin ix.ℓ → F) (a : (WireBundle ix).Data) (βγ : F × F) :
    (copyFingerprint ix x).eval a ⟨βγ, ⟨⟩⟩ = ([], (x, βγ), a) :=
  rfl

end Stage

variable {F : Type} [Field F] [DecidableEq F] (ix : Index F)

/-- **The factors of the accumulator** as data of the generic grand product. At the statement
`(x, (β, γ))` with the wire table `a`:

* the numerator is `N_βγ = ∏_c (a_c + β k_c X + γ)`, with the coset multipliers `k_c`;
* the denominator is `Q_βγ = ∏_c (a_c + β S_σc + γ)`, with the permutation polynomials `S_σc` of
  the prepared circuit;
* the frame is the claim that the gate residual with public input `x` vanishes on `H`.

Both products have degree at most `3 (N - 1)`. The grand product passes the frame on unchanged. -/
def accumulatorFactors :
    VanishingCheck.Univariate.GrandProduct F (FingerprintStmt ix) (WireBundle ix)
      (3 * (ix.N - 1)) (3 * (ix.N - 1)) where
  num s o := ⟨Plonk.GrandProduct.numerator ix.ω ix.hω ix.labels o.2 s.2.1 s.2.2, by
    rw [CPolynomial.degreeLT_toPoly, Polynomial.mem_degreeLT, Plonk.GrandProduct.numerator_toPoly]
    exact (degree_accumulatorNumerator_le ix.two_le _ _ _ _).trans_lt
      (by exact_mod_cast Nat.lt_succ_self _)⟩
  den s o := ⟨Plonk.GrandProduct.denominator ix.ω ix.hω ix.prepared ix.labels o.2 s.2.1 s.2.2, by
    rw [CPolynomial.degreeLT_toPoly, Polynomial.mem_degreeLT,
      Plonk.GrandProduct.denominator_toPoly]
    exact (degree_accumulatorDenominator_le _ _ _ _).trans_lt
      (by exact_mod_cast Nat.lt_succ_self _)⟩
  frame := {q | Polynomial.ZeroOn ix.points (gateResidual ix q.1.1 q.2.2).val.toPoly}

/-- **The claims after the copy fingerprint.** A claim is a statement `(x, (β, γ))` with the wire
oracle data `((), a)`. It lies in the language when the gate residual with public input `x`
vanishes on `H` and the two fingerprint products agree on `H`:
`∏_{h ∈ H} N_βγ(h) = ∏_{h ∈ H} Q_βγ(h)`. -/
def fingerprintLanguage : Set (FingerprintStmt ix × (WireBundle ix).Data) :=
  {q | Polynomial.ZeroOn ix.points (gateResidual ix q.1.1 q.2.2).val.toPoly ∧
    ∏ h ∈ ix.points,
        (Plonk.GrandProduct.numerator ix.ω ix.hω ix.labels q.2.2 q.1.2.1 q.1.2.2).toPoly.eval h =
      ∏ h ∈ ix.points,
        (Plonk.GrandProduct.denominator ix.ω ix.hω ix.prepared ix.labels q.2.2 q.1.2.1
          q.1.2.2).toPoly.eval h}

/-- **The seam after the copy fingerprint.** The claims after the stage are exactly the input
claims of the grand product of `accumulatorFactors ix` on `H`, by definition. -/
theorem copyFingerprint_outLanguage :
    fingerprintLanguage ix = (accumulatorFactors ix).inLanguage ix.points :=
  rfl

end Plonk
