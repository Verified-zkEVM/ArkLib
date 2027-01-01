/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas
-/
module

public import ArkLib.Commitments.Functional.Hachi.Legacy.Concrete
public import ArkLib.Commitments.Functional.Hachi.Params
public import ArkLib.Commitments.Functional.Hachi.Legacy.QuadEval.Soundness

/-!
# The `ℓ = 30` Hachi parameters: legacy profile statements

The parameter values, their arithmetic, and the native profile statements live in
`Hachi/Params.lean`. This file adds the profile statements that need the legacy reduction layer,
at the same `τ = 5`.

## Main statements

* `quadEvalLink_perfectCompleteness_atProfile{,_paperRelOut}` — the legacy `QuadEval` reduction's
  bounded-`z` perfect completeness at the profile, in the ball-relaxed and the paper-exact
  Eq.-(20) readings.
* `packageAtProfile` — Lemma 8's escape-aware CWSS certificate at the same `τ`, with
  `packageAtProfile_relOut` and `relInMsgShort_atProfile_subset_packageAtProfile_relIn` coupling
  its relations to the completeness side.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter.HachiParams

open ArkLib.Lattices.Ajtai ArkLib.Lattices.CyclotomicModulus

/-! ## The profile instantiated: both security directions, at one `τ`

* `quadEvalLink_perfectCompleteness_atProfile{,_paperRelOut}` — `QuadEval`'s bounded-`z` perfect
  completeness at the profile, in both readings: ArkLib's ball-relaxed `relOut` and the paper's
  exact Eq.-(20) box `paperRelOut`. Every hypothesis is discharged from the arithmetic above, and
  none of them is `q ≤ b ^ τ`, which is false here.
* `packageAtProfile` — Lemma 8's escape-aware CWSS certificate at the profile, with
  `packageAtProfile_relOut` and `relInMsgShort_atProfile_subset_packageAtProfile_relIn` identifying
  its relations with the completeness side's. Both statements are typed in `zDigits`, so the two
  security directions cannot be read at two different `τ`.
  The `τ`-dependent dimensions (`mu0`, `liftKeyWidth`, `sumcheckWidthAtProfile`) and
  `sq_two_omega_lt_q` live in the native `Hachi/Params.lean`. -/

section Instantiated

open ArkLib.Lattices.Ajtai.InnerOuter
open OracleComp OracleSpec ProtocolSpec CoordinateWise

variable {innerRows outerRows dRows : ℕ}
variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}

/-! ### Completeness, both readings -/

/-- **Perfect completeness of Hachi's polynomial-evaluation link at this file's profile** — the
[NOZ26] Figure 9 `ℓ = 30` parameters (`q = 4294967197`, `b = 16`, `δ = 8`, `r = m = 10`, `ω = 16`,
`α = 10`) at `τ = 5` — ball-relaxed reading at the chain's `γ = params.γ = 15`, error `0`.

Every hypothesis is discharged from this file's arithmetic: the message side by
`q_le_sixteen_pow_delta`, the `z` side by `honestZBound_le_capacity` (capacity `489335 ≥ 131072`)
and `params_hzb`, and the anti-wraparound by `hachiB_le_half`. No
`q ≤ 16 ^ 5` appears anywhere; it is false (`sixteen_pow_tau_lt_q`). -/
theorem quadEvalLink_perfectCompleteness_atProfile
    [∀ i, SampleableType
      ((CoordinateWise.SingleRound.pSpec
          (CarrierCom 𝓜(hachiQ, hachiAlpha) dRows)
          (ShortChallenge 𝓜(hachiQ, hachiAlpha) hachiOmega) hachiR).Challenge i)]
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : Hachi.PublicParamsD 𝓜(hachiQ, hachiAlpha) innerRows (2 ^ hachiM) hachiDelta outerRows
      (2 ^ hachiR) hachiDelta dRows)
    {βSq κ : ℕ} :
    (quadEvalReduction (oSpec := oSpec) (zDigits := hachiTau) (ω := hachiOmega)
        𝓜(hachiQ, hachiAlpha) pp
        (balancedZmodDigitDecomposition hachiB hachiDelta one_lt_hachiB q_le_sixteen_pow_delta)
        (boundedBalancedZmodDigitDecomposition hachiB hachiTau honestZBound
          honestZBound_le_capacity)).perfectCompleteness init impl
      (relInMsgShort 𝓜(hachiQ, hachiAlpha) pp (hachiB : ZMod hachiQ)
        βSq params.γ κ (hachiB / 2))
      (relOut (zDigits := hachiTau) 𝓜(hachiQ, hachiAlpha) pp (hachiB : ZMod hachiQ)
        hachiOmega params.γ) :=
  quadEvalReduction_perfectCompleteness
    𝓜(hachiQ, hachiAlpha) init impl pp _ _
    (powTwoCyclotomic_hasMulLInftyBound hachiAlpha)
    params_hzb
    (fun x e => le_trans
      (balancedZmodDigit_natAbs_le one_lt_hachiB q_le_sixteen_pow_delta x e)
      params.hbγ)
    (fun x e => le_trans
      (boundedBalancedZmodDigit_natAbs_le one_lt_hachiB hachiB_le_half x e) params.hbγ)

/-- **Paper-exact perfect completeness at this file's profile** — the Figure 3 *verifier* verbatim
(Eq. (20)'s balanced-digit box `S₁₆ = [-8, 7]`, not the enclosing `ℓ∞` ball), at `τ = 5`,
error `0`. "Paper-exact" here qualifies the verifier, not the digit count: `τ = 5` is what §4.4's
rule gives, while Figure 9's table says `4`.

Same discharge as the ball-relaxed reading, with the box range steps in place of the ball ones:
`boundedBalancedZmodDigit_valMinAbs_mem` puts the honest `ẑ` digits exactly in `S₁₆`, and does so
unconditionally, so the paper-exact reading costs nothing extra at these parameters. The input
relation is `relInBoxMsgShort` (see `relInBox` for why the input opening's own box shortness is part
of the relation). -/
theorem quadEvalLink_perfectCompleteness_atProfile_paperRelOut
    [∀ i, SampleableType
      ((CoordinateWise.SingleRound.pSpec
          (CarrierCom 𝓜(hachiQ, hachiAlpha) dRows)
          (ShortChallenge 𝓜(hachiQ, hachiAlpha) hachiOmega) hachiR).Challenge i)]
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : Hachi.PublicParamsD 𝓜(hachiQ, hachiAlpha) innerRows (2 ^ hachiM) hachiDelta outerRows
      (2 ^ hachiR) hachiDelta dRows)
    {βSq γ κ : ℕ} :
    (quadEvalReduction (oSpec := oSpec) (zDigits := hachiTau) (ω := hachiOmega)
        𝓜(hachiQ, hachiAlpha) pp
        (balancedZmodDigitDecomposition hachiB hachiDelta one_lt_hachiB q_le_sixteen_pow_delta)
        (boundedBalancedZmodDigitDecomposition hachiB hachiTau honestZBound
          honestZBound_le_capacity)).perfectCompleteness init impl
      (relInBoxMsgShort 𝓜(hachiQ, hachiAlpha) pp (hachiB : ZMod hachiQ) βSq γ κ hachiB
        (hachiB / 2))
      (paperRelOut (zDigits := hachiTau) 𝓜(hachiQ, hachiAlpha) pp (hachiB : ZMod hachiQ)
        hachiOmega hachiB) :=
  quadEvalReduction_perfectCompleteness_boundedBalancedDigits_paperRelOut
    𝓜(hachiQ, hachiAlpha) init impl pp
    (powTwoCyclotomic_hasMulLInftyBound hachiAlpha)
    one_lt_hachiB q_le_sixteen_pow_delta honestZBound_le_capacity hachiB_le_half
    params_hzb

/-! ### Soundness at the same `τ`, and the coupling -/

/-- **Hachi Lemma 8's escape-aware CWSS certificate at this file's profile**, at the same
`zDigits = τ = 5` the correctness chain uses and at the chain's own ball radius `γ = params.γ = 15`
(soundness is parametric in `γ`; the correctness chain pins it to `bZero − 1`).

When `innerRows = hachiN = 1`, the inner-SIS target of the subsequent weak-binding reduction
is trivially solvable at this profile (`innerSISSolutionAtProfile_valid`), so that reduction
gives no concrete binding guarantee here. This CWSS certificate, its relation inclusions,
and its extraction statements are unaffected. A concrete binding claim needs a tighter norm
analysis or revised parameters. -/
def packageAtProfile
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : Hachi.PublicParamsD 𝓜(hachiQ, hachiAlpha) innerRows (2 ^ hachiM) hachiDelta outerRows
      (2 ^ hachiR) hachiDelta dRows) :=
  quadEvalPackage (zDigits := hachiTau) (b := hachiB) (ω := hachiOmega) (γ := params.γ)
    init impl hachiQ_mod_eight sq_two_omega_lt_q pp

/-- **Coupling, output side.** The soundness certificate's output relation is the relation the
completeness theorems land in, at `γ = params.γ`. Holds by `rfl`; note it could not be *stated* at
two different `zDigits`, since `relOut`'s witnesses are `QuadEvalResponse … zDigits`. -/
theorem packageAtProfile_relOut
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : Hachi.PublicParamsD 𝓜(hachiQ, hachiAlpha) innerRows (2 ^ hachiM) hachiDelta outerRows
      (2 ^ hachiR) hachiDelta dRows) :
    (packageAtProfile (oSpec := oSpec) init impl pp).relOut
      = relOut (zDigits := hachiTau) 𝓜(hachiQ, hachiAlpha) pp (hachiB : ZMod hachiQ)
          hachiOmega params.γ :=
  rfl

/-- **Coupling, input side.** The correctness-side input relation at the profile —
`relInMsgShort` at the certificate's own `βSq = betaSq` and `κ = 2ω` — lands inside the package's
`relIn`. So the `βSq` the extractor produces and the `βSq` the honest chain is stated at are the
same value, computed from the same `τ`. -/
theorem relInMsgShort_atProfile_subset_packageAtProfile_relIn
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : Hachi.PublicParamsD 𝓜(hachiQ, hachiAlpha) innerRows (2 ^ hachiM) hachiDelta outerRows
      (2 ^ hachiR) hachiDelta dRows) :
    relInMsgShort 𝓜(hachiQ, hachiAlpha) pp (hachiB : ZMod hachiQ) betaSq params.γ
        (2 * hachiOmega) (hachiB / 2)
      ⊆ (packageAtProfile (oSpec := oSpec) init impl pp).relIn :=
  relInMsgShort_subset_relIn 𝓜(hachiQ, hachiAlpha) pp (hachiB : ZMod hachiQ) betaSq params.γ
    (2 * hachiOmega) (hachiB / 2)

/-! ### The scheme-level hypotheses, collected

`hachiNonrecursiveConcrete_perfectCorrectness` is parametric in `τ`/`zBound`, and each of its
profile-side hypotheses is one of the facts above: `hcap` = `params_hcap`, `hzb` = `params_hzb`,
`hd` = `ringDim_pos`, `hbZero` = `params_bZero_pos`,
`hZeroγ` = `params_hZeroγ`, `hμn` = `sumcheckWidthAtProfile` at `M = 25`. The substituted instance
is not written out as a declaration: its *type* alone carries `Nat.clog params.b 4294967197` inside
`Fin (2¹⁰)`-indexed matrices, a `μ₀ = 57344` column count and a 26-deep `ProtocolSpec` append tower,
which exhausts the elaborator's `isDefEq` budget. The `τ` agreement between the two security
directions is pinned one layer down instead, at `QuadEval`, where `τ` enters both. -/

end Instantiated

end ArkLib.Lattices.Ajtai.InnerOuter.HachiParams
