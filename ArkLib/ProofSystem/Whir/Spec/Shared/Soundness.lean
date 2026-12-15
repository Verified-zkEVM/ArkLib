/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ListDecodability
public import ArkLib.Data.CodingTheory.ProximityGenerator.Basic
public import ArkLib.ProofSystem.Whir.Spec.Shared.Transition

/-! # WHIR: the bad events and errors of Theorem 5.2 of [ACFY24b] -/

@[expose]
public section

namespace Whir

namespace Spec

open LinearMvExtension
open scoped NNReal

variable {F : Type} [Field F]
  {log_order : ℕ}

/-- `û`. -/
noncomputable def codewordMle
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (m : ℕ)
    (u : Fin (2 ^ log_order) → F) :
    MvPolynomial (Fin m) F :=
  haveI := Classical.propDecidable
  if h : u ∈ ReedSolomon.code (domain : Fin (2 ^ log_order) ↪ F) (2 ^ m)
  then linearMvExtension (ReedSolomon.toPolynomialLT ⟨u, h⟩)
  else 0

/-- There are distinct `u, u' ∈ Λ(RS[F, L, m], f, δ)` with `û(pow(z, m)) = û'(pow(z, m))`. -/
def OodCollision
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (m : ℕ)
    (f : Fin (2 ^ log_order) → F)
    (δ : ℝ≥0)
    (z : F) :
    Prop :=
  ∃ u ∈ Code.closeCodewordsRel
      (ReedSolomon.code (domain : Fin (2 ^ log_order) ↪ F) (2 ^ m) :
        Set (Fin (2 ^ log_order) → F)) f δ,
    ∃ u' ∈ Code.closeCodewordsRel
      (ReedSolomon.code (domain : Fin (2 ^ log_order) ↪ F) (2 ^ m) :
        Set (Fin (2 ^ log_order) → F)) f δ,
    u ≠ u' ∧
    (codewordMle domain m u).eval (powPoint m z) = (codewordMle domain m u').eval (powPoint m z)

/-- `ε^fold`. -/
noncomputable def sumcheckError (F : Type) [Fintype F] (degZ degX : ℕ) (ℓ err : ℝ≥0) : ℝ≥0 :=
  (degZ + degX + 1 : ℕ) * ℓ / Fintype.card F + err

/-- `ε^out`. -/
noncomputable def outOfDomainError (F : Type) [Fintype F] (m : ℕ) (ℓ : ℝ≥0) : ℝ≥0 :=
  2 ^ m * ℓ ^ 2 / (2 * Fintype.card F)

/-- `ε^shift`. -/
noncomputable def shiftError (F : Type) [Fintype F] (t : ℕ) (δ ℓ : ℝ≥0) : ℝ≥0 :=
  (1 - δ) ^ t + ℓ * (t + 1) / Fintype.card F

/-- `ε^fin`. -/
def finalError (t : ℕ) (δ : ℝ≥0) : ℝ≥0 :=
  (1 - δ) ^ t

end Spec

end Whir

end
