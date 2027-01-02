/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.Binius.FRIBinius.Prelude
public import ArkLib.ProofSystem.Binius.BinaryBasefold.ErrorBound

/-!
# The knowledge errors of FRI-Binius in closed form

FRI-Binius comes in two forms. The unrolled form (DP24 Construction 5.1) runs the tensor batching
head, then the Binary Basefold opening of its product claim, whose sum-check-and-fold loop runs the
ring-switching sum-check itself. The modular form runs the ring-switching reduction with its own
sum-check, then a separate Binary Basefold opening. This file states their closed-form knowledge
errors and compares them.

## Main definitions

* `Binius.FRIBinius.Unrolled.concreteError`: the bound of [DP24] equation (42),
  `(κ + 2ℓ')/|L| + (ϑ/(2^ϑ - 1)) · 2^(ℓ'+R)/|L| + (1/2 + 1/(2·2^R))^γ`.
* `Binius.FRIBinius.RingSwitch.concreteError`: the bound of the modular form, the batching loss
  `κ/|L|`, the separate sum-check loss `2ℓ'/|L|` and the Binary Basefold bound.

## Main statements

* `Binius.FRIBinius.Unrolled.concreteError_eq`: the bound of equation (42) is the batching loss
  plus the Binary Basefold bound.
* `Binius.FRIBinius.Unrolled.concreteError_add_eq`: the modular form pays `2ℓ'/|L|` more than the
  unrolled form.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Proposition 4.23 and §5.2, equation (42).
-/

@[expose] public section

namespace Binius.FRIBinius.RingSwitch

noncomputable section

open Module
open scoped NNReal

variable (κ : ℕ) {L : Type} [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
  (K : Type) [Field K] [Algebra K L] (β : Basis (Fin (2 ^ κ)) K L)
variable {𝔽₂ : Type} [Field 𝔽₂] [Fintype 𝔽₂] [Fact (Fintype.card 𝔽₂ = 2)]
  [Algebra 𝔽₂ L] {r : ℕ} [NeZero r] (b : Basis (Fin r) 𝔽₂ L)
variable {ℓ ℓ' R ϑ : ℕ} [NeZero ℓ'] [NeZero R] [NeZero ϑ] [Fact (ϑ ∣ ℓ')]
  (h_rate : ℓ' + R < r) (h_dim : ℓ = ℓ' + κ)
variable [DecidableEq 𝔽₂]
variable [Fact (b 0 = 1)]

/-- The batching loss `κ/|L|`, the separate sum-check loss `2ℓ'/|L|`, and the Binary Basefold
bound with folding coefficient `ϑ / (2^ϑ - 1)`. -/
def concreteError (γ : ℕ) : ℝ≥0 :=
  (κ : ℝ≥0) / Fintype.card L + (ℓ' : ℝ≥0) * (2 / Fintype.card L) +
    BinaryBasefold.FullBinaryBasefold.concreteBinaryBasefoldKnowledgeError L ℓ' R ϑ γ

end

end Binius.FRIBinius.RingSwitch

namespace Binius.FRIBinius.Unrolled

open Module
open scoped NNReal

variable (κ : ℕ) {L : Type} [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
variable (K : Type) [Field K] [Algebra K L]
variable (β : Basis (Fin (2 ^ κ)) K L)
variable {𝔽₂ : Type} [Field 𝔽₂] [Fintype 𝔽₂] [Fact (Fintype.card 𝔽₂ = 2)]
  [Algebra 𝔽₂ L] {r : ℕ} [NeZero r] (b : Basis (Fin r) 𝔽₂ L)
variable {ℓ' R ϑ : ℕ} [NeZero ℓ'] [NeZero R] [NeZero ϑ] [Fact (ϑ ∣ ℓ')]
variable (h_rate : ℓ' + R < r)

/-- The closed-form bound with block-size coefficient `ϑ / (2^ϑ - 1)`. -/
noncomputable def concreteError (γ : ℕ) : ℝ≥0 :=
  ((κ : ℝ≥0) + 2 * ℓ') / Fintype.card L +
    BinaryBasefold.CoreInteraction.foldingBlockFactor ϑ *
      ((2 ^ (ℓ' + R) : ℝ≥0) / Fintype.card L) +
    ((1 / 2 : ℝ≥0) + 1 / (2 * 2 ^ R)) ^ γ

omit [Field L] [DecidableEq L] [SampleableType L] [NeZero ℓ'] [NeZero R] [NeZero ϑ]
  [Fact (ϑ ∣ ℓ')] in
/-- The closed-form bound is the batching loss plus the Binary Basefold bound. -/
theorem concreteError_eq (γ : ℕ) :
    concreteError κ (L := L) (ℓ' := ℓ') (R := R) (ϑ := ϑ) γ =
      (κ : ℝ≥0) / Fintype.card L +
        BinaryBasefold.FullBinaryBasefold.concreteBinaryBasefoldKnowledgeError L ℓ' R ϑ γ := by
  simp only [concreteError,
    BinaryBasefold.FullBinaryBasefold.concreteBinaryBasefoldKnowledgeError, add_div]
  ring

omit [Field L] [DecidableEq L] [SampleableType L] [NeZero ℓ'] [NeZero R] [NeZero ϑ]
  [Fact (ϑ ∣ ℓ')] in
/-- At the same block size, the modular bound pays for one additional sum-check. -/
theorem concreteError_add_eq (γ : ℕ) :
    concreteError κ (L := L) (ℓ' := ℓ') (R := R) (ϑ := ϑ) γ +
        (ℓ' : ℝ≥0) * (2 / Fintype.card L) =
      FRIBinius.RingSwitch.concreteError κ (L := L) (ℓ' := ℓ') (R := R) (ϑ := ϑ) γ := by
  rw [concreteError_eq, FRIBinius.RingSwitch.concreteError]
  ring

end Binius.FRIBinius.Unrolled
