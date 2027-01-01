/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.Data.Probability.Uniform
import ArkLib.ProofSystem.RingSwitching.Residue.Soundness
import Mathlib.FieldTheory.Finite.Basic

/-!
# A sharp mixed-dimension residual check

Over $\mathbb F_{17}$, the dimension-two residual is zero and the dimension-four residual
is $X^3 + X$. The shared check passes at zero and at both roots of the smaller modulus.

Exactly three of the four points $0, 1, 4, 13$ pass. Placing the two residuals in the
slots of one batching coordinate gives a batch that is zero with probability at most $4/17$.
At $-1$, the cubic evaluates to $-2$. A batching challenge of $-1$ gives its slot weight $-1$
and a batch value of $2$.

The two-variable table lists $1, 2, 3, 7$ in lexicographic order. Its multilinear
extension $1 + 2x + y + 3xy$ evaluates to $9$ at $(2, 3)$ modulo $17$.

Parts of this file were produced with OpenAI Codex.
-/

namespace RingSwitching.Residue.Test

open ArkLib.Lattices.CyclotomicModulus CompPoly.CPolynomial
open scoped ENNReal ProbabilityTheory

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def α : Bool → ℕ
  | false => 1
  | true => 2

private def rows : ∀ i, Rq (powTwoCyclotomic (R := ZMod 17) (α i))
  | false => 0
  | true => ⟨X ^ 3 + X, by
      apply reduce_eq_self_of_degree_lt
      apply lt_of_lt_of_le _ (Rq.phi_natDegree_le_degree _)
      rw [toPoly_add, toPoly_pow, X_toPoly, powTwoCyclotomic_natDegree]
      apply lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      rw [Polynomial.degree_X_pow, Polynomial.degree_X]
      decide⟩

private theorem eval_cubic (a : ZMod 17) :
    evalAt (RingHom.id _) a (rows true).val.toPoly = a ^ 3 + a := by
  simp [rows, toPoly_add, toPoly_pow, X_toPoly, evalAt_apply]

private theorem rejects_one : ¬ Vanishes (RingHom.id _) rows 1 := by
  intro h
  have h₁ := h true
  rw [eval_cubic] at h₁
  exact absurd h₁ (by decide)

private theorem false_row : ∃ i, rows i ≠ 0 := by
  by_contra! h
  exact rejects_one (vanishes_of_eq_zero h 1)

private theorem dimensions : ∀ i, 2 ^ α i ≤ 4 := by decide

open Classical in
example : (Finset.univ.filter (Vanishes (RingHom.id _) rows)).card = 3 := by
  apply le_antisymm
  · exact card_le_of_vanishes dimensions false_row (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
  · have hc : ({0, 4, 13} : Finset (ZMod 17)).card = 3 := by decide
    rw [← hc]
    apply Finset.card_le_card
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro (_ | _)
    · simp [rows, toPoly_zero]
    · rw [eval_cubic]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> decide

private def points : Finset (ZMod 17) := {0, 1, 4, 13}

local instance : Nonempty ↥points := ⟨⟨0, by decide⟩⟩

example : Pr{let a ← $ᵗ ↥points}[Vanishes (RingHom.id _) rows a] = (3 : ℝ≥0∞) / 4 := by
  calc
    _ = Pr{let a ← $ᵗ ↥points}[(a.val ^ 3 + a.val) = 0] := by
      apply prEvent_congr
      intro a
      constructor
      · intro h
        rw [← eval_cubic]
        exact h true
      · rintro h (_ | _)
        · simp [rows, toPoly_zero]
        · rwa [eval_cubic]
    _ = _ := by
      have hc : (Finset.univ.filter (fun a : ↥points ↦ a.val ^ 3 + a.val = 0)).card = 3 := by
        decide
      rw [SampleableType.prEvent_uniformSample, hc, Fintype.card_coe,
        show points.card = 4 by decide]
      norm_num

private def mixedTable (a : ZMod 17) (j : Fin 1 → Fin 2) : ZMod 17 :=
  if j 0 = 0 then 0 else a ^ 3 + a

example :
    Pr{let y ← batch mixedTable}[y = 0] ≤ (4 : ℝ≥0∞) / 17 ∧ (4 : ℝ≥0∞) / 17 < 1 := by
  constructor
  · have h := prEvent_batch_eq_zero_le_of_mixed (RingHom.id _) rows dimensions false_row
      mixedTable (fun i _ ↦ if i then 1 else 0) (by
        rintro a (_ | _)
        · simp [mixedTable, rows, toPoly_zero]
        · simp [mixedTable, eval_cubic])
    norm_num [ZMod.card] at h ⊢
    exact h
  · exact (ENNReal.div_lt_iff (by norm_num) (by simp)).mpr (by norm_num)

/-- info: 2 -/
#guard_msgs in
#eval (batchValue (mixedTable (-1)) ![-1]).val

/-- info: 7 -/
#guard_msgs in
#eval (batchValue (fun _ ↦ (7 : ZMod 8)) ![]).val

/-- info: 9 -/
#guard_msgs in
#eval (batchValue (F := ZMod 17) (fun j ↦ ![![1, 2], ![3, 7]] (j 0) (j 1)) ![2, 3]).val

end RingSwitching.Residue.Test
