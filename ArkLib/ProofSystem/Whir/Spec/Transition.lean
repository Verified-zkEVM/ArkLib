/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.Domain.CosetFftDomain.Subdomain
public import ArkLib.Data.MvPolynomial.RestrictDegree
public import ArkLib.ProofSystem.Whir.Spec.Data
public import ArkLib.ProofSystem.Whir.Spec.Utils

/-! # WHIR: statement transitions

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open MvPolynomial LinearMvExtension

variable {F : Type} [Field F] [DecidableEq F]
  {logOrder : ℕ}
  {numVars degZ degX : ℕ}

namespace Witness

omit [DecidableEq F] in
noncomputable def composePolynomials
  {F : Type} [Field F]
  {numVars degZ degX : ℕ}
  (f : F⦃≤ 1⦄[X Fin numVars])
  (w : WeightPolynomial F numVars degZ degX) :
  F⦃≤ degZ + degX⦄[X Fin numVars] :=
  ⟨
    w.val.eval₂ MvPolynomial.C (Fin.cases f.val MvPolynomial.X),
    by exact Utils.composePolynomials_degree f w
  ⟩

end Witness

/-- `pow(z, m)`. -/
def powPoint (m : ℕ) (z : F) : Fin m → F :=
  fun j ↦ z ^ 2 ^ j.val

omit [DecidableEq F] in
/-- The encoding of `f̂` on `L`. -/
noncomputable def encode
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (fHat : F⦃≤ 1⦄[X Fin numVars]) :
    Fin (2 ^ logOrder) → F :=
  ReedSolomon.evalOnPoints (domain : Fin (2 ^ logOrder) ↪ F) (powAlgHom fHat.val)

omit [DecidableEq F] in
/-- The honest state after `k` sumcheck rounds: the word is the encoding of `f̂` and
`∑_b ŵ(f̂(α, b), α, b) = σ`. -/
def IsHonest
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    (k : Fin (numVars + 1))
    (statement : Statement F numVars degZ degX)
    (target : F)
    (challenges : Fin k → F)
    (f : Fin (2 ^ logOrder) → F)
    (fHat : F⦃≤ 1⦄[X Fin numVars]) :
    Prop :=
  f = encode domain fHat ∧
  ReedSolomon.weightConstraint (fixPrefix _ k fHat challenges).val
    (Utils.foldWeight statement.weightPolynomial.val challenges) target

omit [DecidableEq F] in
/-- `ŵ(Z, α, X)`. -/
noncomputable def WeightPolynomial.fold
    {k : ℕ}
    (weight : WeightPolynomial F numVars degZ degX)
    (challenges : Fin k → F) :
    WeightPolynomial F (numVars - k) degZ degX :=
  ⟨Utils.foldWeight weight.val challenges, Utils.foldWeight_degreeOf_le weight.property challenges⟩

/-- The statement after a code switch: `ŵ + Z · ∑ⱼ γ^(j+1) · eq(zⱼ, X)` with target
`σ + γ · y₀ + ∑ⱼ γ^(j+2) · valsⱼ`. -/
noncomputable def nextStatement
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    {t : ℕ}
    (weight : WeightPolynomial F numVars degZ degX)
    (target : F)
    (z0 y0 : F)
    (shiftPoints : Fin t → Fin (2 ^ logOrder))
    (γ : F)
    (vals : Fin t → F) :
    Statement F numVars degZ degX :=
  let zs : Fin (t + 1) → F := Fin.cases z0 (domain ∘ shiftPoints)
  {
    target := target + γ * y0 + ∑ j : Fin t, γ ^ (j.val + 2) * vals j
    weightPolynomial :=
      ⟨
        weight.val +
        X 0 * ∑ i : Fin (t + 1), C γ ^ (i.val + 1) *
          rename Fin.succ (eqPolynomial (powPoint numVars (zs i))),
        Utils.whirWeightPolynomial_mem_restrictDegree weight.property
          (fun i ↦ powPoint numVars (zs i)) γ
      ⟩
  }

/-- The final checks: `f̂(pow(zₗ)) = valsₗ` and `∑_b ŵ(f̂(b), b) = σ`. -/
def finalCheck
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    {t : ℕ}
    (weight : WeightPolynomial F numVars degZ degX)
    (target : F)
    (fHat : F⦃≤ 1⦄[X Fin numVars])
    (rs : Fin t → Fin (2 ^ logOrder))
    (vals : Fin t → F) :
    Prop :=
  (∀ ℓ, (powAlgHom fHat.val).eval (domain (rs ℓ)) = vals ℓ) ∧
  ReedSolomon.weightConstraint fHat.val weight.val target

noncomputable instance
    (domain : Domain.SmoothCosetFftDomain logOrder F)
    {t : ℕ}
    (weight : WeightPolynomial F numVars degZ degX)
    (target : F)
    (fHat : F⦃≤ 1⦄[X Fin numVars])
    (rs : Fin t → Fin (2 ^ logOrder))
    (vals : Fin t → F) :
    Decidable (finalCheck domain weight target fHat rs vals) := by
  unfold finalCheck ReedSolomon.weightConstraint
  infer_instance

end Spec

end Whir

end
