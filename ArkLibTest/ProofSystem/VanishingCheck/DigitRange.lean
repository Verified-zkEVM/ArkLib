/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.ProofSystem.VanishingCheck.DigitRange
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Balanced digit range check examples

The boundary examples use the alphabet from $-2$ through $1$ over the field of order eleven.
The two challenge labels in the interpolation test lie outside the Boolean cube.
At challenge $3$, the weighted residuals of the invalid table are $0$ and $6$,
so $6X$ represents them on the Boolean cube.
The probability statement uses the noncomputable uniform sampler `SampleableType.ofFintype`.

Parts of this file were produced with OpenAI Codex.
-/

open CPoly MvPolynomial VanishingCheck.DigitRange Probability ProbabilityTheory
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

private def tree : NestedEvaluationTree F 1 (fun _ ↦ 2) :=
  .node (fun i ↦ if i = 0 then 2 else 3) (fun _ ↦ .leaf)

private theorem distinct : tree.IsDistinct := ⟨by decide, fun _ ↦ trivial⟩

private theorem vanishes : tree.Vanishes (rangeSum .b4 edges) := by
  intro i
  fin_cases i <;> rw [NestedEvaluationTree.Vanishes] <;> decide

example : ∀ x, Balanced .b4 (edges x) :=
  balanced_of_vanishes .b4 edges tree distinct vanishes

example : ∀ u : Fin 2, ∀ _ : Fin 3, (edges (fun _ ↦ u)).valMinAbs.natAbs ≤ 2 :=
  valMinAbs_natAbs_le_of_vanishes .b4 edges (fun ua _ ↦ ua.fst) tree distinct vanishes

example : Balanced .b4 (algebraMap F (GaloisField 11 2) (-2)) := by
  let φ := algebraMap F (GaloisField 11 2)
  apply (Balanced.map_iff .b4 φ φ.injective (-2)).mpr
  rw [← residual_eq_zero_iff]
  decide

example (table : (Fin 1 → Fin 2) → F)
    (t : NestedEvaluationTree (GaloisField 11 2) 1 (fun _ ↦ 2)) (hd : t.IsDistinct)
    (hv : t.Vanishes (rangeSum .b4 (algebraMap F (GaloisField 11 2) ∘ table))) :
    ∀ u : Fin 2, ∀ _ : Fin 3, (table (fun _ ↦ u)).valMinAbs.natAbs ≤ 2 :=
  valMinAbs_natAbs_le_of_vanishes_map .b4 (algebraMap F (GaloisField 11 2)) table
    (fun ua _ ↦ ua.fst) t hd hv

example : (edges (fun _ ↦ 0)).valMinAbs = -2 ∧ (edges (fun _ ↦ 1)).valMinAbs = 1 := by
  decide

example : (-2 : ZMod 3) = 1 ∧ (-2 : ZMod 3).valMinAbs.natAbs ≤ Base.b4.size / 2 := by
  refine ⟨by decide, Balanced.valMinAbs_natAbs_le ?_⟩
  exact ⟨1, by decide, Or.inr (by decide)⟩

private def zeroInput : Sumcheck.Input F 0 1 := ⟨0, by decide +kernel⟩

example (τ : Fin 1 → F) :
    (0, zeroInput) ∈ Sumcheck.sumcheckLang 0 (fun i : Fin 2 ↦ (i : F)) 1 := by
  have h := balanced_of_vanishes .b4 edges tree distinct vanishes
  refine (mem_sumcheckLang_iff_rangeSum_eq .b4 edges τ zeroInput ?_ 0).mpr
    (rangeSum_eq_zero .b4 edges h τ)
  intro x
  rw [(residual_eq_zero_iff _ _).mpr (h x), mul_zero]
  simp [zeroInput]

private def outsideInput : Sumcheck.Input F 1 1 :=
  ⟨CMvPolynomial.C 6 * CMvPolynomial.X 0, by decide +kernel⟩

private theorem outside_claim (t : F) :
    (t, outsideInput) ∈ Sumcheck.sumcheckLang 1 (fun i : Fin 2 ↦ (i : F)) 1 ↔
      rangeSum .b4 outside (fun _ ↦ 3) = t := by
  apply mem_sumcheckLang_iff_rangeSum_eq
  simp only [eqTilde_eq_prod]
  decide +kernel

example : (6, outsideInput) ∈ Sumcheck.sumcheckLang 1 (fun i : Fin 2 ↦ (i : F)) 1 :=
  (outside_claim 6).mpr (by decide)

example : (0, outsideInput) ∉ Sumcheck.sumcheckLang 1 (fun i : Fin 2 ↦ (i : F)) 1 :=
  mt (outside_claim 0).mp (by decide)

private theorem outside_invalid : ¬ Balanced .b4 (outside (fun _ => 1)) := by
  rw [← residual_eq_zero_iff]
  decide

example :
    let repeated : NestedEvaluationTree F 1 (fun _ ↦ 2) :=
      .node (fun _ ↦ 0) (fun _ ↦ .leaf)
    repeated.Vanishes (rangeSum .b4 outside) ∧ ¬ repeated.IsDistinct ∧
      ¬ Balanced .b4 (outside (fun _ ↦ 1)) := by
  refine ⟨?_, ?_, outside_invalid⟩
  · intro i
    fin_cases i <;> rw [NestedEvaluationTree.Vanishes] <;> decide
  · rintro ⟨hinj, _⟩
    exact (by decide : (0 : Fin 2) ≠ 1) (hinj rfl)

noncomputable local instance : SampleableType F := SampleableType.ofFintype _

example : Pr{let τ ← $ᵗ (Fin 1 → F)}[rangeSum .b4 outside τ = 0] < 1 := by
  refine (pr_rangeSum_eq_zero_le .b4 outside ⟨fun _ => 1, outside_invalid⟩).trans_lt ?_
  rw [ENNReal.coe_lt_one_iff, ZMod.card]
  norm_num

/-- info: [0, 6] -/
#guard_msgs in
#eval [edges, outside].map fun w => (rangeSum .b4 w (fun _ => 3)).val
