/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.TupleList
import Mathlib.Algebra.Field.ZMod

/-!
# Tuple-list acceptance cases

This file tests the results of `ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.TupleList`,
ported from leanVM.

On the four points `0, 1, 2, 3` of `ZMod 5`, the examples evaluate the Johnson count and apply
the pair-list bound at degree `0`, where the tuples are constants, and at degree `1`. Two
membership examples with one row check the common agreement set: the zero pair agrees with
`(f, f)` on two points and with `(f, g)` on none.
-/

open Polynomial ReedSolomon

namespace TupleListTest

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The evaluation points `0, 1, 2, 3` of `ZMod 5`. -/
def dom : Fin 4 ↪ ZMod 5 := ⟨fun i ↦ (i.val : ZMod 5), by decide⟩

-- Degree `0`, threshold `2`: `⌊4 · 2 / 4⌋ = 2`.
/-- info: 2 -/
#guard_msgs in
#eval Code.pairwiseJohnsonListBound 4 0 2

-- Degree `1`, threshold `3`: `⌊4 · 2 / (9 - 4)⌋ = 1`.
/-- info: 1 -/
#guard_msgs in
#eval Code.pairwiseJohnsonListBound 4 1 3

/-- **Degree zero.** At most two pairs of constant tuples agree with `(f, g)` on a common set of
two of the four points. -/
example (f g : Fin 2 → Fin 4 → ZMod 5) : (pairList dom f g 2 0).card ≤ 2 :=
  card_pairList_le_pairwiseJohnson dom f g 2 0 (by decide)

/-- At degree `1` and threshold `3`, at most one pair agrees on a common set of three points. -/
example (f g : Fin 2 → Fin 4 → ZMod 5) : (pairList dom f g 3 1).card ≤ 1 :=
  card_pairList_le_pairwiseJohnson dom f g 3 1 (by decide)

/-- The zero tuple is in the tuple list of the zero word at every threshold up to `4`. -/
example {a : ℕ} (ha : a ≤ 4) : (0 : Fin 2 → (ZMod 5)[X]) ∈ tupleList dom 0 a 0 := by
  rw [mem_tupleList]
  refine ⟨fun r ↦ by simp, ?_⟩
  have : evalTuple dom (0 : Fin 2 → (ZMod 5)[X]) = 0 := by
    funext i r
    simp
  rw [this, Code.agree_self, Fintype.card_fin]
  exact ha

/-- The one-row word `[0, 0, 1, 1]`. -/
def f : Fin 1 → Fin 4 → ZMod 5 := fun _ ↦ ![0, 0, 1, 1]

/-- The one-row word `[1, 1, 0, 0]`. -/
def g : Fin 1 → Fin 4 → ZMod 5 := fun _ ↦ ![1, 1, 0, 0]

/-- **A member.** At degree `0` and threshold `2`, the zero pair agrees with `(f, f)` on the
common set `{0, 1}` and is in the pair list. -/
example : ((0, 0) : (Fin 1 → (ZMod 5)[X]) × (Fin 1 → (ZMod 5)[X])) ∈ pairList dom f f 2 0 := by
  rw [mem_pairList]
  refine ⟨fun r ↦ by simp, fun r ↦ by simp, ?_⟩
  simp only [interleavedCommonAgreementSet, Pi.zero_apply, eval_zero]
  decide

/-- **A nonmember.** At degree `0` and threshold `2`, the zero pair has no common agreement with
`(f, g)`, since `f` and `g` are never both zero, so it is not in the pair list. -/
example : ((0, 0) : (Fin 1 → (ZMod 5)[X]) × (Fin 1 → (ZMod 5)[X])) ∉ pairList dom f g 2 0 := by
  rw [mem_pairList]
  simp only [interleavedCommonAgreementSet, Pi.zero_apply, eval_zero, not_and]
  intro _ _
  decide

end TupleListTest
