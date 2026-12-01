/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Basic.ENNReal.Operations

/-!
# Subtraction from one in `ℝ≥0∞`

## Main statements

* `ENNReal.one_sub_add_le_mul`: `1 - (ε₁ + ε₂) ≤ (1 - ε₁) * (1 - ε₂)`. When a first step
  succeeds with probability at least `1 - ε₁`, and after any success a second step succeeds with
  probability at least `1 - ε₂`, both succeed with probability at least `(1 - ε₁) (1 - ε₂)`, and
  so at least `1 - (ε₁ + ε₂)`.
-/

@[expose] public section

open scoped ENNReal

namespace ENNReal

/-- Two failure probabilities add: `1 - (ε₁ + ε₂) ≤ (1 - ε₁) (1 - ε₂)`. -/
theorem one_sub_add_le_mul (ε₁ ε₂ : ℝ≥0∞) : 1 - (ε₁ + ε₂) ≤ (1 - ε₁) * (1 - ε₂) := by
  have hfin : 1 - ε₁ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [ENNReal.mul_sub (fun _ _ => hfin), mul_one, tsub_add_eq_tsub_tsub]
  exact tsub_le_tsub_left (mul_le_of_le_one_left' tsub_le_self) _

end ENNReal
