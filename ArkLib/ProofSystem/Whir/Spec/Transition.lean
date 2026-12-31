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

/-! # WHIR: statement transitions -/

@[expose]
public section

namespace Whir

namespace Spec

open MvPolynomial LinearMvExtension

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

namespace Witness

omit [DecidableEq F] in
noncomputable def composePolynomials
  {F : Type} [Field F]
  {num_vars degZ degX : ℕ}
  (f : F⦃≤ 1⦄[X Fin num_vars])
  (w : WeightPolynomial F num_vars degZ degX) :
  F⦃≤ degZ + degX⦄[X Fin num_vars] :=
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
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars]) :
    Fin (2 ^ log_order) → F :=
  ReedSolomon.evalOnPoints (domain : Fin (2 ^ log_order) ↪ F) (powAlgHom f_hat.val)

omit [DecidableEq F] in
/-- The honest state after `k` sumcheck rounds: the word is the encoding of `f̂` and
`∑_b ŵ(f̂(α, b), α, b) = σ`. -/
def IsHonest
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (statement : Statement F num_vars degZ degX)
    (target : F)
    (challenges : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars]) :
    Prop :=
  f = encode domain f_hat ∧
  ReedSolomon.weightConstraint (fixPrefix _ k f_hat challenges).val
    (Utils.foldWeight statement.weightPolynomial.val challenges) target

omit [DecidableEq F] in
/-- `ŵ(Z, α, X)`. -/
noncomputable def WeightPolynomial.fold
    {k : ℕ}
    (weight : WeightPolynomial F num_vars degZ degX)
    (challenges : Fin k → F) :
    WeightPolynomial F (num_vars - k) degZ degX :=
  ⟨Utils.foldWeight weight.val challenges, Utils.foldWeight_degreeOf_le weight.property challenges⟩

/-- The statement after a code switch: `ŵ + Z · ∑ⱼ γ^(j+1) · eq(zⱼ, X)` with target
`σ + γ · y₀ + ∑ⱼ γ^(j+2) · valsⱼ`. -/
noncomputable def nextStatement
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {t : ℕ}
    (weight : WeightPolynomial F num_vars degZ degX)
    (target : F)
    (z0 y0 : F)
    (shiftPoints : Fin t → Fin (2 ^ log_order))
    (γ : F)
    (vals : Fin t → F) :
    Statement F num_vars degZ degX :=
  let zs : Fin (t + 1) → F := Fin.cases z0 (domain ∘ shiftPoints)
  {
    target := target + γ * y0 + ∑ j : Fin t, γ ^ (j.val + 2) * vals j
    weightPolynomial :=
      ⟨
        weight.val +
        X 0 * ∑ i : Fin (t + 1), C γ ^ (i.val + 1) *
          rename Fin.succ (eqPolynomial (powPoint num_vars (zs i))),
        Utils.whirWeightPolynomial_mem_restrictDegree weight.property
          (fun i ↦ powPoint num_vars (zs i)) γ
      ⟩
  }

/-- The final checks: `f̂(pow(zₗ)) = valsₗ` and `∑_b ŵ(f̂(b), b) = σ`. -/
def finalCheck
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {t : ℕ}
    (weight : WeightPolynomial F num_vars degZ degX)
    (target : F)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars])
    (rs : Fin t → Fin (2 ^ log_order))
    (vals : Fin t → F) :
    Prop :=
  (∀ ℓ, (powAlgHom f_hat.val).eval (domain (rs ℓ)) = vals ℓ) ∧
  ReedSolomon.weightConstraint f_hat.val weight.val target

noncomputable instance
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {t : ℕ}
    (weight : WeightPolynomial F num_vars degZ degX)
    (target : F)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars])
    (rs : Fin t → Fin (2 ^ log_order))
    (vals : Fin t → F) :
    Decidable (finalCheck domain weight target f_hat rs vals) := by
  unfold finalCheck ReedSolomon.weightConstraint
  infer_instance

end Spec

end Whir

end
