/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ToCompPoly.LinearAlgebra.GaussJordan
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of Gauss–Jordan elimination with several right-hand sides

Checks of `ArkLib.ToCompPoly.LinearAlgebra.GaussJordan` over `ZMod 17`. A row swap, two
right-hand sides, a singular system, an empty system and a larger triangular system test the
solver. The measured program on the two-by-two system uses two inversions, three comparisons,
sixteen multiplications, eight subtractions and thirty-six metadata ticks, against the budget
`solveLinearMultiCost 2 2`.
-/

namespace GaussJordanTest

open CompPoly

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The test field. -/
abbrev F17 := ZMod 17

private def A : Fin 2 → Fin 2 → F17 := ![![0, 2], ![3, 1]]
private def B : Fin 2 → Fin 2 → F17 := ![![4, 5], ![8, 13]]
private def X : Fin 2 → Fin 2 → F17 := ![![1, 2], ![3, 4]]
private def singular : Fin 2 → Fin 2 → F17 := ![![1, 2], ![2, 4]]

-- The first pivot requires a row swap.
/-- info: true -/
#guard_msgs in
#eval solveLinearMulti A B == some X

-- The second pivot is missing, even for a consistent system.
/-- info: true -/
#guard_msgs in
#eval solveLinearMulti singular (0 : Fin 2 → Fin 2 → F17) == none

-- The budget covers every coordinate. Both right-hand sides share two inversions.
/-- info: true -/
#guard_msgs in
#eval
  let P := solveLinearMultiBudgetedProgram F17 2 2
  let cost := (profileArithmetic (solveLinearMultiProgram A B)).2
  P.program.run (A, B) == solveLinearMulti A B &&
    P.program.run (singular, B) == none && cost .inv == 2 &&
    decide (∀ q, cost q ≤ P.budget q ∧ P.budget q = solveLinearMultiCost 2 2 q)

-- The counts of inversions, comparisons, multiplications, subtractions and metadata ticks.
-- Only the comparisons stay below the budget: the first column needs a row swap and the
-- second pivot search visits one row.
/-- info: ((2, 3, 16, 8, 36), 2, 4, 16, 8, 36) -/
#guard_msgs in
#eval
  let cost := (profileArithmetic (solveLinearMultiProgram A B)).2
  let budget := solveLinearMultiCost 2 2
  ((cost .inv, cost .eq, cost .mul, cost .sub, cost .metadata),
    (budget .inv, budget .eq, budget .mul, budget .sub, budget .metadata))

/-- info: true -/
#guard_msgs in
#eval solveLinearMulti (0 : Fin 0 → Fin 0 → F17) (0 : Fin 2 → Fin 0 → F17) == some 0

-- A larger triangular system exercises reuse of the materialized columns across pivots.
/-- info: true -/
#guard_msgs in
#eval
  let L := fun i j : Fin 32 => if j ≤ i then (1 : F17) else 0
  let sums := fun (_ : Fin 3) (i : Fin 32) => (i.val : F17) + 1
  solveLinearMulti L sums == some (fun _ _ => 1)

end GaussJordanTest

/-- info: 'CompPoly.solveLinearMulti_eq_some_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompPoly.solveLinearMulti_eq_some_iff

/-- info: 'CompPoly.solveLinearMulti_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompPoly.solveLinearMulti_spec

/-- info: 'CompPoly.solveLinearMulti_of_singular' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompPoly.solveLinearMulti_of_singular

/-- info: 'CompPoly.profileArithmetic_solveLinearMultiProgram_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompPoly.profileArithmetic_solveLinearMultiProgram_le

/-- info: 'CompPoly.solveLinearMultiBudgetedProgram' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompPoly.solveLinearMultiBudgetedProgram

/-- info: 'CompPoly.solveLinearMultiBudgetedProgram_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompPoly.solveLinearMultiBudgetedProgram_budget
