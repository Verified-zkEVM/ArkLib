/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adwaiya Srivastav
-/
import ArkLib.ProofSystem.Whir.MaskWeight
import Mathlib.Algebra.Field.ZMod

/-! Small-field checks of the mask weights `ones`, `bitSum`, `atEntry` and `maskWeight`, over
`ZMod 17`. Parts of this file were produced with Claude Code (Anthropic). -/

namespace WhirMaskWeightTest

open Whir

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The field of the checks. -/
abbrev F := ZMod 17

-- The all-ones weight evaluates to `1` everywhere.
/-- info: 1 -/
#guard_msgs in
#eval (EvaluableWeight.ones F 2).eval ![3, 5]

-- The bit-sum weight evaluates to `3 + 5 = 8`.
/-- info: 8 -/
#guard_msgs in
#eval (EvaluableWeight.bitSum F 2).eval ![3, 5]

-- The bit counts of `0, 1, 2, 3` are `0, 1, 1, 2`.
/-- info: [0, 1, 1, 2] -/
#guard_msgs in
#eval List.ofFn (EvaluableWeight.bitSum F 2).table

-- The inner product with the message `![3, 1, 4, 1]`: `0 * 3 + 1 * 1 + 1 * 4 + 2 * 1 = 7`.
/-- info: 7 -/
#guard_msgs in
#eval (EvaluableWeight.bitSum F 2).inner ![3, 1, 4, 1]

-- The mask weight with `k = 1`, `c = 1`, `j₀ = 0`, `j₁ = 1` on the message `![3, 1, 4, 1]`:
-- the rows are `[3, 4]` and `[1, 1]`, so the value is `(3 + 0 * 4) + (1 + 1 * 1) = 5`.
/-- info: 5 -/
#guard_msgs in
#eval (maskWeight F 1 (c := 1) 0 1).inner ![3, 1, 4, 1]

-- The inner product of `atEntry 1` of the all-ones row weight sums entry `1` of both rows
-- `[3, 4]` and `[1, 1]`, so it is `4 + 1 = 5`.
/-- info: 5 -/
#guard_msgs in
#eval ((EvaluableWeight.ones F 1).atEntry (c := 1) 1).inner ![3, 1, 4, 1]

-- The evaluator of `maskWeight F 1 0 1` at `![r₀, e]` is `(1 - e) + r₀ * e`. At `r₀ = 2`,
-- `e = 3` it is `-2 + 6 = 4`.
/-- info: 4 -/
#guard_msgs in
#eval (maskWeight F 1 (c := 1) 0 1).eval ![2, 3]

end WhirMaskWeightTest
