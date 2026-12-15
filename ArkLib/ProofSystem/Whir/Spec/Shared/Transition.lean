/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.Domain.CosetFftDomain.Subdomain
public import ArkLib.ProofSystem.Whir.Spec.Shared.Data
public import ArkLib.ProofSystem.Whir.Spec.Shared.Utils

/-! # WHIR: statement transitions -/

@[expose]
public section

namespace Whir

namespace Spec

open MvPolynomial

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
/-- The encoding of `f̂` on `L`: `f̂(pow(x, m))` for `x ∈ L`. -/
def encode
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars]) :
    Fin (2 ^ log_order) → F :=
  fun i ↦ f_hat.val.eval (powPoint num_vars (domain i))

omit [DecidableEq F] in
/-- The honest state after `k` sumcheck rounds: the word is the encoding of `f̂` and
`∑_b ŵ(f̂(α, b), α, b) = σ`. -/
def IsHonest
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : ℕ)
    (statement : Statement F num_vars degZ degX)
    (target : F)
    (challenges : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars]) :
    Prop :=
  f = encode domain f_hat ∧
  ∑ b : Fin (num_vars - k) → Fin 2,
    statement.weightPolynomial.val.eval
      (Fin.cases
        (f_hat.val.eval fun v ↦
          if h : v.val < k then challenges ⟨v.val, h⟩ else ((b ⟨v.val - k, by omega⟩).val : F))
        (fun v : Fin num_vars ↦
          if h : v.val < k then challenges ⟨v.val, h⟩ else ((b ⟨v.val - k, by omega⟩).val : F))) =
    target

omit [DecidableEq F] in
/-- `f̂(α, X)`. -/
noncomputable def foldMle
    (k : Fin (num_vars + 1))
    (f_hat : F⦃≤ 1⦄[X Fin num_vars])
    (α : Fin k → F) :
    F⦃≤ 1⦄[X Fin (num_vars - k)] :=
  haveI h : num_vars = k.val + (num_vars - k) := by omega
  ⟨
    f_hat.val.eval₂ C fun i ↦ Fin.vappend (C ∘ α) (fun j ↦ X j) (Fin.cast h i),
    Utils.eval₂_vappend_C_X_mem_restrictDegree_one h (C ∘ α) (fun _ ↦ ⟨_, rfl⟩) f_hat.val f_hat.2
  ⟩

/-- The statement after a fold: `ŵ(Z, α, X) + Z · ∑ⱼ γ^(j+1) · eq(zⱼ, X)` with target
`σ + γ · y₀ + ∑ⱼ γ^(j+2) · valsⱼ`. -/
noncomputable def nextStatement
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (target : F)
    (challenges : Fin k → F)
    (z0 y0 : F)
    (shiftPoints : Fin t → Fin (2 ^ (log_order - k)))
    (γ : F)
    (vals : Fin t → F) :
    Statement F (num_vars - k) degZ degX :=
  let zs : Fin (t + 1) → F := Fin.cases z0 (domain.subdomain k ∘ shiftPoints)
  {
    target := target + γ * y0 + ∑ j : Fin t, γ ^ (j.1 + 2) * vals j
    weightPolynomial :=
      ⟨
        Utils.foldWeight statement.weightPolynomial.val challenges +
        X 0 * ∑ i : Fin (t + 1), C γ ^ (i.val + 1) *
          ∏ j : Fin (num_vars - k),
            (C (zs i ^ 2 ^ j.val) * X j.succ + (1 - C (zs i ^ 2 ^ j.val)) * (1 - X j.succ)),
        Utils.whirWeightPolynomial_mem_restrictDegree statement.weightPolynomial.2
          challenges (fun i j ↦ zs i ^ 2 ^ j.val) γ
      ⟩
  }

/-- The final checks: `f̂(pow(zₗ)) = valsₗ` and `∑_b ŵ(f̂(b), α, b) = σ`. -/
def finalCheck
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (target : F)
    (challenges : Fin k → F)
    (f_hat : F⦃≤ 1⦄[X Fin (num_vars - k)])
    (rs : Fin t → Fin (2 ^ (log_order - k)))
    (vals : Fin t → F) :
    Prop :=
  (∀ ℓ, f_hat.val.eval (powPoint (num_vars - k) (domain.subdomain k (rs ℓ))) = vals ℓ) ∧
  ∑ b : Fin (num_vars - k) → Fin 2,
    statement.weightPolynomial.val.eval
      (Fin.cases (f_hat.val.eval fun j ↦ ((b j).val : F)) (fun v : Fin num_vars ↦
        if h : v.val < k
        then challenges ⟨v.val, h⟩
        else ((b ⟨v.val - k, by omega⟩).val : F))) = target

instance
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (target : F)
    (challenges : Fin k → F)
    (f_hat : F⦃≤ 1⦄[X Fin (num_vars - k)])
    (rs : Fin t → Fin (2 ^ (log_order - k)))
    (vals : Fin t → F) :
    Decidable (finalCheck domain k statement target challenges f_hat rs vals) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Spec

end Whir

end
