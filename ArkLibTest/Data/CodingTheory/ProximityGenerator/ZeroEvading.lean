/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
import Mathlib.Algebra.Field.ZMod

/-!
# The independent and eq generators over `ZMod 5`

These checks run the independent generator and the eq generator over the field `ZMod 5` and count,
over every seed, how often the weights are orthogonal to a fixed nonzero vector. The zero-evasion
bounds of `ProximityGenerator/ZeroEvading.lean` control these counts.

* **The independent generator** on `Fin 3`. The weights `ρ` are orthogonal to `v = (1, 2, 3)` at
  `25` of the `125` seeds, the exact probability `1 / 5`
  (`CoreDefinitions.prob_dotProduct_independentGenerator_eq_zero`).
* **The eq generator** on `{0, 1}^2`. On the cube, `eq(·, y)` is the indicator of `y`. The weights
  `eq(τ, ·)` are orthogonal to the indicator of `(1, 1)` exactly when `τ₀ τ₁ = 0`, at `9` of the
  `25` seeds. This is below the bound `2 / 5`, which is `10` seeds
  (`CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le`). For the table `1 + 2 y₀ + y₁`, the
  batch is the multilinear extension `1 + 2 τ₀ + τ₁` of the table at `τ`
  (`CoreDefinitions.dotProduct_eqGenerator`), which vanishes at `5` seeds.
-/

namespace CoreDefinitions.ZeroEvadingTest

/-- The test field `ZMod 5`. -/
abbrev F := ZMod 5

/-- `5` is prime, which gives `ZMod 5` its field structure. -/
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The uniform sampler of `ZMod 5`, the one of `Fin 5`. -/
instance : SampleableType F := inferInstanceAs (SampleableType (Fin 5))

/-- The `5` field elements. -/
def elements : List F := (List.finRange 5).map fun a => (a.val : F)

/-- The `4` points of the cube `{0, 1}^2`. -/
def cube : List (Fin 2 → Fin 2) :=
  [![0, 0], ![0, 1], ![1, 0], ![1, 1]]

/-- The cube point `y`, as a point of `F^2`. -/
def cubePoint (y : Fin 2 → Fin 2) : Fin 2 → F := fun i => (y i : F)

/-! ### The independent generator -/

/-- All `125` seeds `ρ : Fin 3 → F`. -/
def seeds₃ : List (Fin 3 → F) :=
  elements.flatMap fun a => elements.flatMap fun b => elements.map fun c => ![a, b, c]

-- The weights `ρ` are orthogonal to `(1, 2, 3)` at exactly `25` of the `125` seeds.
/-- info: 25 -/
#guard_msgs in
#eval (seeds₃.filter fun ρ => independentGenerator (Fin 3) F ρ ⬝ᵥ ![1, 2, 3] = 0).length

example : IsZeroEvadingGenerator (independentGenerator (Fin 3) F)
    (cappedError (1 / Fintype.card F : NNReal)) :=
  isZeroEvadingGenerator_independentGenerator (Fin 3)

/-! ### The eq generator -/

/-- All `25` seeds `τ : Fin 2 → F`. -/
def seeds₂ : List (Fin 2 → F) :=
  elements.flatMap fun a => elements.map fun b => ![a, b]

-- On the cube, `eq(·, y)` is the indicator of `y`.
/-- info: true -/
#guard_msgs in
#eval cube.all fun x => cube.all fun y =>
  eqGenerator F 2 (cubePoint x) y == if x = y then 1 else 0

/-- The indicator of the cube point `(1, 1)`. -/
def indicatorOneOne : (Fin 2 → Fin 2) → F := fun y => if y = ![1, 1] then 1 else 0

-- The batch with the indicator of `(1, 1)` is `τ₀ τ₁`, which vanishes at `9` of the `25` seeds.
/-- info: 9 -/
#guard_msgs in
#eval (seeds₂.filter fun τ => eqGenerator F 2 τ ⬝ᵥ indicatorOneOne = 0).length

/-- A table on the cube with no zero entry. -/
def table : (Fin 2 → Fin 2) → F := fun y => 1 + 2 * (y 0 : F) + (y 1 : F)

-- The batch `eq(τ, ·) ⬝ᵥ table` is the multilinear extension `1 + 2 τ₀ + τ₁` of the table at
-- `τ`, at every seed.
/-- info: true -/
#guard_msgs in
#eval seeds₂.all fun τ => eqGenerator F 2 τ ⬝ᵥ table == 1 + 2 * τ 0 + τ 1

-- The batch of the table vanishes at the `5` seeds with `τ₁ = -1 - 2 τ₀`.
/-- info: 5 -/
#guard_msgs in
#eval (seeds₂.filter fun τ => eqGenerator F 2 τ ⬝ᵥ table = 0).length

example : IsZeroEvadingGenerator (eqGenerator F 2) (cappedError (2 / Fintype.card F : NNReal)) :=
  isZeroEvadingGenerator_eqGenerator 2

-- The zero-evasion theorems rest on the standard axioms only.
run_cmd do
  for decl in [``CoreDefinitions.prob_dotProduct_polynomialGenerator_eq_zero_le,
      ``CoreDefinitions.prob_dotProduct_independentGenerator_eq_zero,
      ``CoreDefinitions.isZeroEvadingGenerator_independentGenerator,
      ``CoreDefinitions.dotProduct_eqGenerator,
      ``CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le,
      ``CoreDefinitions.isZeroEvadingGenerator_eqGenerator,
      ``CoreDefinitions.isZeroEvadingGenerator_multilinearGenerator] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end CoreDefinitions.ZeroEvadingTest
