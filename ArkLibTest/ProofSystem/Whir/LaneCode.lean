/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.ProductEncoding
import Mathlib.Algebra.Field.ZMod

/-! Small-field checks of WHIR's lane codes, product encodings and equality weights over
`ZMod 17`, on the domain of powers of `2`, which has order `8`. -/

namespace WhirTest

open Whir

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The field of the checks. -/
abbrev F := ZMod 17

/-- The powers `2 ^ i` for `i < 8`: the subgroup of order `8` of the units of `F`. -/
def dom : Fin 8 ↪ F := ⟨fun i => (2 : F) ^ (i : ℕ), by decide⟩

/-- A message of length `2 ^ 2`. -/
def msg : Fin (2 ^ 2) → F := ![3, 1, 4, 1]

/-- A message of length `2 ^ (1 + 2)`: two lanes of length `4`, the lane given by the lowest
bit of the index. -/
def bigMsg : Fin (2 ^ (1 + 2)) → F := ![5, 9, 2, 6, 5, 3, 5, 8]

/-- One folding challenge. -/
def chal : Fin 1 → F := ![7]

/-! ## The encoders agree with direct polynomial evaluation -/

-- `powMonomial` evaluates `3 + X + 4 X ^ 2 + X ^ 3` on the domain.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  (ProductEncoding.powMonomial dom 2).toLaneCode.enc msg x =
    3 + dom x + 4 * dom x ^ 2 + dom x ^ 3)

-- At `dom 0 = 1`, `powMonomial` sums the message: `3 + 1 + 4 + 1 = 9`.
/-- info: 9 -/
#guard_msgs in
#eval (ProductEncoding.powMonomial dom 2).toLaneCode.enc msg 0

-- `powLagrange` evaluates the multilinear extension of the message at `(X, X ^ 2)`, where bit
-- `0` of the index is the first variable.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  (ProductEncoding.powLagrange dom 2).toLaneCode.enc msg x =
    3 * (1 - dom x) * (1 - dom x ^ 2) + 1 * dom x * (1 - dom x ^ 2) +
      4 * (1 - dom x) * dom x ^ 2 + 1 * dom x * dom x ^ 2)

-- At `dom 0 = 1`, the power point is `(1, 1)`, so `powLagrange` reads `msg 3 = 1`.
/-- info: 1 -/
#guard_msgs in
#eval (ProductEncoding.powLagrange dom 2).toLaneCode.enc msg 0

-- `powLagrange` at an out-of-domain point is the inner product with the power equality weight.
/-- info: true -/
#guard_msgs in
#eval decide ((ProductEncoding.powLagrange dom 2).evalAt msg 3 =
  (EvaluableWeight.powEq (3 : F)).inner msg)

/-! ## Folding a column of the level word encodes the folded message -/

-- The lanes of `bigMsg` are its even and its odd entries.
/-- info: [5, 2, 5, 5] -/
#guard_msgs in
#eval (List.finRange 4).map (lanes 1 bigMsg 0)

/-- info: [9, 6, 3, 8] -/
#guard_msgs in
#eval (List.finRange 4).map (lanes 1 bigMsg 1)

-- Folding by `7` combines the lanes as `(1 - 7) * even + 7 * odd`:
-- `-30 + 63 = 33`, `-12 + 42 = 30`, `-30 + 21 = -9`, `-30 + 56 = 26`, reduced mod `17`.
/-- info: [16, 13, 8, 9] -/
#guard_msgs in
#eval (List.finRange 4).map (foldLanes chal bigMsg)

/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  foldColumn chal ((ProductEncoding.powLagrange dom 2).toLaneCode.levelWord 1 bigMsg x) =
    (ProductEncoding.powLagrange dom 2).toLaneCode.enc (foldLanes chal bigMsg) x)

/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  foldColumn chal ((ProductEncoding.powMonomial dom 2).toLaneCode.levelWord 1 bigMsg x) =
    (ProductEncoding.powMonomial dom 2).toLaneCode.enc (foldLanes chal bigMsg) x)

/-! ## The fast evaluators agree with the table sums -/

/-- A point of `F ^ 3`. -/
def z : Fin 3 → F := ![2, 11, 5]

/-- Another point of `F ^ 3`. -/
def z' : Fin 3 → F := ![4, 0, 13]

/-- info: true -/
#guard_msgs in
#eval decide ((EvaluableWeight.eq z).eval z' = tableEval (EvaluableWeight.eq z).table z')

/-- info: true -/
#guard_msgs in
#eval decide (((ProductEncoding.powLagrange dom 3).pointWeight 6).eval z' =
  tableEval ((ProductEncoding.powLagrange dom 3).pointWeight 6).table z')

/-- info: true -/
#guard_msgs in
#eval decide (((ProductEncoding.powMonomial dom 3).pointWeight 6).eval z' =
  tableEval ((ProductEncoding.powMonomial dom 3).pointWeight 6).table z')

end WhirTest
