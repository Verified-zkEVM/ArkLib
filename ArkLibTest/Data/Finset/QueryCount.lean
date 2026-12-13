/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.Finset.QueryCount
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the query and union-bound counts

This file tests `ArkLib.Data.Finset.QueryCount`. It computes the number of query maps landing in a
set, with zero queries, an empty set and repeated queries, and compares it with the count the
statements give. It computes a union of bad sets that meets the union bound with equality, and one
with overlapping bad sets that stays below it.
-/

open Finset

/-! ### Query counts -/

-- Two queries into `Fin 4`, landing in `{0, 1}`: `2 ^ 2 = 4` maps, including the repeated
-- queries `(0, 0)` and `(1, 1)`.
/-- info: 4 -/
#guard_msgs in
#eval (univ.filter fun x : Fin 2 → Fin 4 ↦ ∀ q, x q ∈ ({0, 1} : Finset (Fin 4))).card

example : (univ.filter fun x : Fin 2 → Fin 4 ↦ ∀ q, x q ∈ ({0, 1} : Finset (Fin 4))).card = 4 := by
  rw [card_filter_forall_mem_fin]
  rfl

-- An arbitrary finite query type: three queries indexed by `Fin 3` into `Fin 3`, landing in
-- `{0, 2}`, give `2 ^ 3 = 8` maps.
/-- info: 8 -/
#guard_msgs in
#eval (univ.filter fun x : Fin 3 → Fin 3 ↦ ∀ q, x q ∈ ({0, 2} : Finset (Fin 3))).card

example : (univ.filter fun x : Fin 3 → Fin 3 ↦ ∀ q, x q ∈ ({0, 2} : Finset (Fin 3))).card = 8 := by
  rw [card_filter_forall_mem]
  rfl

-- Zero queries: the empty query vector lands in every set, even the empty one, so the count is
-- `|A| ^ 0 = 1`.
/-- info: 1 -/
#guard_msgs in
#eval (univ.filter fun x : Fin 0 → Fin 3 ↦ ∀ q, x q ∈ (∅ : Finset (Fin 3))).card

example : (univ.filter fun x : Fin 0 → Fin 3 ↦ ∀ q, x q ∈ (∅ : Finset (Fin 3))).card = 1 := by
  rw [card_filter_forall_mem_fin]
  rfl

-- One query into the empty set: no map lands.
example : (univ.filter fun x : Fin 1 → Fin 3 ↦ ∀ q, x q ∈ (∅ : Finset (Fin 3))).card = 0 := by
  rw [card_filter_forall_mem_fin]
  rfl

/-! ### The union bound -/

/-- The challenges `s : Fin 6` with `s / 2 = U`: the pairs `{0, 1}`, `{2, 3}` and `{4, 5}`. -/
private def halfBad (U : Fin 3) (s : Fin 6) : Prop := s.val / 2 = U.val

private instance (U : Fin 3) : DecidablePred (halfBad U) := fun s ↦
  inferInstanceAs (Decidable (s.val / 2 = U.val))

-- Disjoint bad sets of size `2` for the two members `0` and `2`: the union has `2 * 2 = 4`
-- challenges, the union bound with equality.
/-- info: 4 -/
#guard_msgs in
#eval (univ.filter fun s : Fin 6 ↦ ∃ U ∈ ({0, 2} : Finset (Fin 3)), halfBad U s).card

example : (univ.filter fun s : Fin 6 ↦ ∃ U ∈ ({0, 2} : Finset (Fin 3)), halfBad U s).card ≤
    2 * 2 :=
  card_filter_exists_le {0, 2} halfBad fun U _ ↦ by fin_cases U <;> decide

/-- The challenges `s : Fin 6` with `s ≤ U + 1`: nested sets of sizes `2`, `3` and `4`. -/
private def prefixBad (U : Fin 3) (s : Fin 6) : Prop := s.val ≤ U.val + 1

private instance (U : Fin 3) : DecidablePred (prefixBad U) := fun s ↦
  inferInstanceAs (Decidable (s.val ≤ U.val + 1))

-- Nested bad sets overlap: all three members together have `4` bad challenges, below the union
-- bound `3 * 4 = 12`.
/-- info: 4 -/
#guard_msgs in
#eval (univ.filter fun s : Fin 6 ↦ ∃ U ∈ (univ : Finset (Fin 3)), prefixBad U s).card

example : (univ.filter fun s : Fin 6 ↦ ∃ U ∈ (univ : Finset (Fin 3)), prefixBad U s).card ≤
    3 * 4 :=
  card_filter_exists_le univ prefixBad fun U _ ↦ by fin_cases U <;> decide

-- An empty list has no bad challenges, whatever the bound `N` on each member.
example : (univ.filter fun s : Fin 6 ↦ ∃ U ∈ (∅ : Finset (Fin 3)), prefixBad U s).card ≤
    (∅ : Finset (Fin 3)).card * 0 :=
  card_filter_exists_le ∅ prefixBad (by simp)
