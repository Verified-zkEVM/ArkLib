/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.ProofSystem.VanishingCheck.DigitRange
import Mathlib.Algebra.Field.ZMod

/-!
# Balanced digit range check examples

The boundary examples use the alphabet from $-2$ through $1$ over the field of order eleven.
The two challenge labels in the interpolation test lie outside the Boolean cube.
The probability statement uses the noncomputable uniform sampler `SampleableType.ofFintype`.

Parts of this file were produced with OpenAI Codex.
-/

open VanishingCheck.DigitRange Probability ProbabilityTheory
open scoped NNReal ENNReal

example : Base.b4.tree.degrees = [2, 0] := rfl
example : Base.b8.tree.degrees = [4, 0] := rfl
example : Base.b16.tree.degrees = [2, 4, 0] := rfl
example : Base.b32.tree.degrees = [4, 4, 0] := rfl
example : Base.b64.tree.degrees = [2, 4, 4, 0] := rfl

private abbrev F := ZMod 11

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

example : residual .b4 (-2 : F) = 0 := by decide
example : residual .b4 (1 : F) = 0 := by decide
example : residual .b4 (2 : F) = 2 := by decide
example : residual .b4 (-3 : F) = 2 := by decide
example : residual .b64 (32 : ZMod 67) ≠ 0 := by decide

private def edges (x : Fin 1 → Fin 2) : F := if x 0 = 0 then -2 else 1

private def outside (x : Fin 1 → Fin 2) : F := if x 0 = 0 then -2 else 2

example : rangeSum .b4 edges (fun _ => 3) = 0 := by decide
example : rangeSum .b4 edges (fun _ => 3) ≠ residual .b4 ((1 - 3 : F) * (-2) + 3 * 1) := by
  decide
example : rangeSum .b4 outside (fun _ => 3) = 6 := by decide

example (τ : Fin 1 → F) : rangeSum .b4 edges τ = 0 := by
  apply rangeSum_eq_zero
  intro x
  rw [← residual_eq_zero_iff]
  unfold edges
  split <;> decide

example : ∀ x, Balanced .b4 (edges x) := by
  let tree : NestedEvaluationTree F 1 (fun _ => 2) :=
    .node (fun i => if i = 0 then 2 else 3) (fun _ => .leaf)
  apply balanced_of_vanishes .b4 edges tree
  · exact ⟨by decide, fun _ => trivial⟩
  · intro i
    fin_cases i <;> rw [NestedEvaluationTree.Vanishes] <;> decide

private theorem outside_invalid : ¬ Balanced .b4 (outside (fun _ => 1)) := by
  rw [← residual_eq_zero_iff]
  decide

noncomputable local instance : SampleableType F := SampleableType.ofFintype _

example : Pr{let τ ← $ᵗ (Fin 1 → F)}[rangeSum .b4 outside τ = 0] < 1 := by
  refine (pr_rangeSum_eq_zero_le .b4 outside ⟨fun _ => 1, outside_invalid⟩).trans_lt ?_
  rw [ENNReal.coe_lt_one_iff, ZMod.card]
  norm_num

/-- info: [0, 6] -/
#guard_msgs in
#eval [edges, outside].map fun w => (rangeSum .b4 w (fun _ => 3)).val
