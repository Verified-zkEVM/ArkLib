/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pdezk
-/

import ArkLib.Data.Probability.SharedPool

/-!
# Acceptance tests for shared rejection sampling
-/

open Probability.SharedPool

example : scan 0 ([] : List (Option ℕ)) = some [] := by decide
example : scan 1 ([] : List (Option ℕ)) = none := by decide
example : scan 2 [some 0] = none := by decide
example : scan 2 [none, some 1, some 1] = some [1, 1] := by decide
example : scan 2 [some 1, some 0, some 1] = some [1, 0] := by decide
example : reads 2 [some 1, some 0, some 1] = 2 := by decide

private def pool : List (Option ℕ) := [none, some 0, some 1]

-- Seven of the 27 tapes fail. Each of the four ordered pairs occurs five times.
example : mass pool 3 (fail 2) = 7 := by decide
example : mass pool 3 (reads 2) = 69 := by decide
example : [[0, 0], [0, 1], [1, 0], [1, 1]].map (fun ys ↦ mass pool 3 (returns ys)) =
    [5, 5, 5, 5] := by decide

example : (mass pool 3 (returns [1, 1]) : ℚ) /
    ↑(pool.length ^ 3 - mass pool 3 (fail 2)) = 1 / 4 := by
  exact (conditional_uniform pool 3 [1, 1] (m := 1)
    (by simp [pool]) (by simp [pool]) (by decide)).trans (by decide +kernel)

-- With four blocks available, the mean number of reads is at most three.
example : mass pool 4 (reads 2) ≤ 3 * 3 ^ 4 :=
  Nat.le_of_mul_le_mul_left (hits_mul_mass_reads_le pool 4 2) (by decide)

-- Each hit value now has two labels. Of 125 tapes, 112 succeed and 28 return [1, 1].
private def paired : List (Option ℕ) := [none, some 0, some 0, some 1, some 1]

example : mass paired 3 (returns [1, 1]) = 28 := by decide +kernel
example : (mass paired 3 (returns [1, 1]) : ℚ) /
    ↑(paired.length ^ 3 - mass paired 3 (fail 2)) = 1 / 4 := by
  exact (conditional_uniform paired 3 [1, 1] (m := 2)
    (by simp [paired]) (by simp [paired]) (by decide +kernel)).trans (by decide +kernel)

-- Replacing the true hit rate 2/3 by 1/2 raises the failure bound.
example : 2 ^ 3 * shortfall 3 2 1 2 ≤ 3 ^ 3 * shortfall 3 1 1 2 :=
  shortfall_le_of_rate_le 3 2 2 3 1 1 (by decide) (by decide)
example : 2 ^ 3 * shortfall 3 2 1 2 < 3 ^ 3 * shortfall 3 1 1 2 := by decide

-- Unequal label counts change the joint distribution even if every tape succeeds.
private def skew : List (Option ℕ) := [some 0, some 0, some 1]

example : mass skew 2 (returns [0, 0]) = 4 := by decide
example : mass skew 2 (returns [1, 1]) = 1 := by decide

-- The abstract scan returns the empty tuple for a request of zero, even with unequal counts.
example : mass skew 2 (returns []) = 9 := by decide
