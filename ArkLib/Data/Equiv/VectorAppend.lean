/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Equiv.Defs

/-! # Splitting a fixed-length vector -/

@[expose] public section

/-- Concatenation is a bijection between a pair of fixed-length vectors and their combined word. -/
def Vector.appendEquiv {α : Type*} (a b : ℕ) : Vector α a × Vector α b ≃ Vector α (a + b) where
  toFun pair := pair.1 ++ pair.2
  invFun v := ((v.take a).cast (by omega), (v.drop a).cast (by omega))
  left_inv := by
    intro pair
    apply Prod.ext <;> apply Vector.toList_inj.mp
    · simp only [Vector.toList_cast, Vector.toList_take, Vector.toList_append]
      simp
    · simp only [Vector.toList_cast, Vector.toList_drop, Vector.toList_append]
      simp
  right_inv := by
    intro v
    apply Vector.toList_inj.mp
    simp only [Vector.toList_append, Vector.toList_cast, Vector.toList_take,
      Vector.toList_drop, List.take_append_drop]
