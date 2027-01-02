/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adwaiya Srivastav
-/
import ArkLib.ProofSystem.Whir.Hiding
import Mathlib.Algebra.Field.ZMod

/-! Small-field checks of query hiding for the monomial Reed–Solomon encoding, over
`ZMod 17`. Parts of this file were produced with Claude Code (Anthropic). -/

namespace WhirHidingTest

open Whir

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The field of the checks. -/
abbrev F := ZMod 17

/-- A domain of three points, none of which is `0`. -/
def dom : Fin 3 ↪ F :=
  ⟨![1, 2, 3], by decide⟩

/-- The domain avoids `0`. -/
theorem dom_ne_zero : ∀ x, dom x ≠ 0 := by decide

/-! ## The theorem at small parameters -/

/-- A window of two seed coefficients starting at `2`. -/
example : (ProductEncoding.monomial dom 2).toEvaluableCode.QueryHiding (windowSeed 2 2 2) 2 :=
  ProductEncoding.monomial_queryHiding dom 2 2 2 (by norm_num) (Or.inr dom_ne_zero)

/-- A window of two seed coefficients starting at `0`. -/
example : (ProductEncoding.monomial dom 2).toEvaluableCode.QueryHiding (windowSeed 2 0 2) 2 :=
  ProductEncoding.monomial_queryHiding dom 2 0 2 (by norm_num) (Or.inl rfl)

/-! ## Rejected cases -/

/-- A domain that contains `0`. -/
def dom0 : Fin 3 ↪ F :=
  ⟨![0, 1, 2], by decide⟩

/-- With `0` in the domain, the window `{2, 3}` is not hiding at `0`: the value at `0` is the
constant coefficient, which the seed does not reach. -/
example : ¬ (ProductEncoding.monomial dom0 2).toEvaluableCode.QueryHiding (windowSeed 2 2 2) 1 := by
  intro h
  obtain ⟨r, hr, hv⟩ := h {0} (by simp) (fun _ => 1)
  have h0 : r 0 = 0 := hr 0 (by simp [windowSeed])
  have h1 := hv 0 (by simp)
  rw [ProductEncoding.monomial_enc_apply] at h1
  have hd : dom0 0 = 0 := rfl
  rw [Finset.sum_eq_single (0 : Fin (2 ^ 2))] at h1
  · simp [hd, h0] at h1
  · intro w _ hw
    have : (w : ℕ) ≠ 0 := fun h => hw (Fin.ext h)
    simp [hd, this]
  · simp

/-! ## An explicit translation -/

/-- The codeword of a message of length `2 ^ 2` at position `x`, written out. -/
def encM (m : Fin (2 ^ 2) → F) (x : Fin 3) : F := ∑ w : Fin (2 ^ 2), m w * dom x ^ (w : ℕ)

/-- The codeword formula is the monomial encoding. -/
example (m : Fin (2 ^ 2) → F) (x : Fin 3) :
    (ProductEncoding.monomial dom 2).toEvaluableCode.enc m x = encM m x :=
  ProductEncoding.monomial_enc_apply dom m x

/-- A message. -/
def m₁ : Fin (2 ^ 2) → F := ![3, 1, 4, 1]

/-- A message that differs from `m₁` on the seed window `{2, 3}` and off it. -/
def m₂ : Fin (2 ^ 2) → F := ![5, 7, 2, 9]

/-- A seed-supported vector on the window `{2, 3}`. -/
def r : Fin (2 ^ 2) → F := ![0, 0, 2, 12]

/-- `m₁ + r` and `m₂` agree on the first two positions. -/
example : ∀ x : Fin 3, x.val < 2 → encM (m₁ + r) x = encM m₂ x := by decide

/-- They differ on the third position. -/
example : encM (m₁ + r) 2 ≠ encM m₂ 2 := by decide

end WhirHidingTest
