/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Polynomial.EvaluationDomain
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Tactic.FinCases

/-! # Wire labels for Plonk

Plonk labels the `3n` wire positions of a circuit with `n` rows by three disjoint scaled copies
`H`, `k₁H` and `k₂H` of the evaluation domain `H` (`EvaluationDomain`). The label of the row-`i`
position in column `c` is `k_c · node i`, with `k₀ = 1`. Disjointness of the three copies makes
the labels distinct (`Plonk.CosetLabels.label_injective`), which the permutation argument needs.
-/

@[expose] public section

namespace Plonk

/-- Nonzero multipliers whose three node sets `H`, `k₁H`, and `k₂H` are disjoint. -/
structure CosetLabels {F : Type} [Field F] {n : ℕ} (D : EvaluationDomain F n) where
  /-- Multiplier for the right-wire labels. -/
  k₁ : F
  /-- Multiplier for the output-wire labels. -/
  k₂ : F
  /-- The right-wire multiplier is nonzero. -/
  k₁_ne_zero : k₁ ≠ 0
  /-- The output-wire multiplier is nonzero. -/
  k₂_ne_zero : k₂ ≠ 0
  /-- Left and right labels lie in disjoint cosets. -/
  disjoint_left_right : Disjoint (D.scaledNodes 1) (D.scaledNodes k₁)
  /-- Left and output labels lie in disjoint cosets. -/
  disjoint_left_output : Disjoint (D.scaledNodes 1) (D.scaledNodes k₂)
  /-- Right and output labels lie in disjoint cosets. -/
  disjoint_right_output : Disjoint (D.scaledNodes k₁) (D.scaledNodes k₂)

namespace CosetLabels

variable {F : Type} [Field F] {n : ℕ} {D : EvaluationDomain F n}

/-- The multiplier `1`, `k₁`, or `k₂` of a wire column. -/
def multiplier (L : CosetLabels D) (c : Fin 3) : F :=
  if c = 0 then 1 else if c = 1 then L.k₁ else L.k₂

/-- The label of a row in a given wire column. -/
def columnLabel (L : CosetLabels D) (c : Fin 3) (i : Fin n) : F :=
  L.multiplier c * D.node i

/-- The label of a wire position in column-major order. -/
def label (L : CosetLabels D) (p : Fin (3 * n)) : F :=
  let ci := finProdFinEquiv.symm p
  L.columnLabel ci.1 ci.2

@[simp]
theorem label_column (L : CosetLabels D) (c : Fin 3) (i : Fin n) :
    L.label (finProdFinEquiv (c, i)) = L.columnLabel c i := by
  simp [label]

/-- Every column multiplier is nonzero. -/
theorem multiplier_ne_zero (L : CosetLabels D) (c : Fin 3) : L.multiplier c ≠ 0 := by
  fin_cases c <;> simp [multiplier, L.k₁_ne_zero, L.k₂_ne_zero]

/-- Each column has distinct labels. -/
theorem columnLabel_injective (L : CosetLabels D) (c : Fin 3) :
    Function.Injective (L.columnLabel c) := by
  intro i j hij
  exact D.injective ((mul_left_cancel₀ (L.multiplier_ne_zero c)) hij)

/-- The three columns have pairwise disjoint label sets. -/
theorem columnLabel_disjoint (L : CosetLabels D) {c d : Fin 3} (hcd : c ≠ d) :
    Disjoint (Set.range (L.columnLabel c)) (Set.range (L.columnLabel d)) := by
  fin_cases c <;> fin_cases d
  all_goals simp only [ne_eq, not_true_eq_false] at hcd
  · exact L.disjoint_left_right
  · exact L.disjoint_left_output
  · exact L.disjoint_left_right.symm
  · exact L.disjoint_right_output
  · exact L.disjoint_left_output.symm
  · exact L.disjoint_right_output.symm

/-- Coset disjointness gives distinct labels for all `3n` positions. -/
theorem label_injective (L : CosetLabels D) : Function.Injective L.label := by
  intro p q hpq
  obtain ⟨⟨c, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨d, j⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [label_column] at hpq
  have hcd : c = d := by
    by_contra hcd
    exact Set.disjoint_range_iff.mp (L.columnLabel_disjoint hcd) i j hpq
  subst d
  exact congrArg (fun i => finProdFinEquiv (c, i)) (L.columnLabel_injective c hpq)

end CosetLabels

end Plonk
