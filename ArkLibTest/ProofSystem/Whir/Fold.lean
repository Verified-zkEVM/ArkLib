/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/

import ArkLib.ProofSystem.Whir.Spec.Interaction.Rounds
import Mathlib.Algebra.Field.ZMod

/-!
# WHIR: the fold at a point

The fixture is the eight-point coset `3 * ⟨2⟩` of `ZMod 17`, which is not a subgroup, and the word
of `X ^ 3 + 2 * X + 5` on it.

1. At `k = 1` the fold is the word of `5 + α₀ * (Y + 2)` on the squared coset.
2. At `k = 2` and at `k = 3 = log |L|` the fold is the constant `5 + 2 * α₀ + α₁ * α₀`.
3. The fold reads the `2 ^ k` points of one block: two, four and all eight points.
4. A query to the virtual oracle `foldMap`, answered by reading the word, returns the fold.
-/

namespace Whir.Spec.FoldTest

open Domain

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private def root : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩

private def domain : SmoothCosetFftDomain 3 (ZMod 17) where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := ⟨3, 6, by decide, by decide⟩

private def word : Fin (2 ^ 3) → ZMod 17 := fun i ↦ domain i ^ 3 + 2 * domain i + 5

/-- info: (true, true, true) -/
#guard_msgs in
#eval
  (decide (∀ j, Id.run (foldAtPointRec (m := Id) domain word ![3] (by decide) j) =
      5 + 3 * (domain.subdomain 1 j + 2)),
    decide (∀ j, Id.run (foldAtPointRec (m := Id) domain word ![3, 7] (by decide) j) =
      5 + 2 * 3 + 7 * 3),
    decide (∀ j, Id.run (foldAtPointRec (m := Id) domain word ![3, 7, 11] (by decide) j) =
      5 + 2 * 3 + 7 * 3))

example : ∀ j : Fin (2 ^ (3 - 1)),
    foldIndices 1 (by decide) j = [j.castLE (by decide), j.castLE (by decide) + 4] := by
  decide

example : foldIndices (logOrder := 3) 2 (by decide) 1 = [1, 5, 3, 7] := by decide

example : foldIndices (logOrder := 3) 3 (by decide) 0 = [0, 4, 2, 6, 1, 5, 3, 7] := by decide

example (j : Fin (2 ^ (3 - 2))) :
    ((foldAtPointRec (m := StateM (List (Fin (2 ^ 3)))) domain
      (fun i ↦ modifyGet fun l ↦ (word i, l ++ [i])) ![3, 7] (by decide) j).run []).2 =
      foldIndices 2 (by decide) j := by
  rw [foldAtPointRec_reads, List.nil_append]

/-- info: true -/
#guard_msgs in
#eval decide (∀ j : Fin (2 ^ (3 - 2)),
  (Id.run (simulateQ ((wordSlot (ZMod 17) 3).bundle.answer word)
    ((foldMap domain ![3, 7] (by decide)).impl j)) : ZMod 17) = 5 + 2 * 3 + 7 * 3)

end Whir.Spec.FoldTest
