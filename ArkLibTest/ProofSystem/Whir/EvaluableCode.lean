/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.ProductEncoding
import Mathlib.Algebra.Field.ZMod

/-! Small-field checks of WHIR's evaluable codes, product encodings and equality weights over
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

/-- A message of length `2 ^ (1 + 2)`: two rows of length `4`, the row given by the lowest
bit of the index. -/
def bigMsg : Fin (2 ^ (1 + 2)) → F := ![5, 9, 2, 6, 5, 3, 5, 8]

/-- One folding challenge. -/
def chal : Fin 1 → F := ![7]

/-! ## The encoders agree with direct polynomial evaluation -/

-- `monomial` evaluates `3 + X + 4 X ^ 2 + X ^ 3` on the domain.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  (ProductEncoding.monomial dom 2).toEvaluableCode.enc msg x =
    3 + dom x + 4 * dom x ^ 2 + dom x ^ 3)

-- At `dom 0 = 1`, `monomial` sums the message: `3 + 1 + 4 + 1 = 9`.
/-- info: 9 -/
#guard_msgs in
#eval (ProductEncoding.monomial dom 2).toEvaluableCode.enc msg 0

-- `powMultilinear` evaluates the multilinear extension of the message at `(X, X ^ 2)`, where bit
-- `0` of the index is the first variable.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  (ProductEncoding.powMultilinear dom 2).toEvaluableCode.enc msg x =
    3 * (1 - dom x) * (1 - dom x ^ 2) + 1 * dom x * (1 - dom x ^ 2) +
      4 * (1 - dom x) * dom x ^ 2 + 1 * dom x * dom x ^ 2)

-- At `dom 0 = 1`, the power point is `(1, 1)`, so `powMultilinear` reads `msg 3 = 1`.
/-- info: 1 -/
#guard_msgs in
#eval (ProductEncoding.powMultilinear dom 2).toEvaluableCode.enc msg 0

-- `powMultilinear` at an out-of-domain point is the inner product with the power equality weight.
/-- info: true -/
#guard_msgs in
#eval decide ((ProductEncoding.powMultilinear dom 2).evalAt msg 3 =
  (EvaluableWeight.powEq (3 : F)).inner msg)

/-! ## Folding a column of the interleaved word encodes the folded message -/

-- The rows of `bigMsg` are its even and its odd entries.
/-- info: [5, 2, 5, 5] -/
#guard_msgs in
#eval (List.finRange 4).map (rows 1 bigMsg 0)

/-- info: [9, 6, 3, 8] -/
#guard_msgs in
#eval (List.finRange 4).map (rows 1 bigMsg 1)

-- Folding by `7` combines the rows as `(1 - 7) * even + 7 * odd`:
-- `-30 + 63 = 33`, `-12 + 42 = 30`, `-30 + 21 = -9`, `-30 + 56 = 26`, reduced mod `17`.
/-- info: [16, 13, 8, 9] -/
#guard_msgs in
#eval (List.finRange 4).map (foldRows chal bigMsg)

/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  foldColumn chal
    ((ProductEncoding.powMultilinear dom 2).toEvaluableCode.interleavedWord 1 bigMsg x) =
    (ProductEncoding.powMultilinear dom 2).toEvaluableCode.enc (foldRows chal bigMsg) x)

/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  foldColumn chal ((ProductEncoding.monomial dom 2).toEvaluableCode.interleavedWord 1 bigMsg x) =
    (ProductEncoding.monomial dom 2).toEvaluableCode.enc (foldRows chal bigMsg) x)

/-! ## Folding by two challenges -/

/-- `bigMsg` read as a message with two row bits and one message bit. -/
def bigMsg2 : Fin (2 ^ (2 + 1)) → F := bigMsg

-- With two row bits, row `u` holds the entries `u` and `u + 4`. Folding by `(7, 2)` fixes the
-- lowest bit to `7` and then the next bit to `2`:
-- `[5, 9, 2, 6] ↦ [16, 13] ↦ -16 + 2 * 13 = 10` and `[5, 3, 5, 8] ↦ [8, 9] ↦ -8 + 2 * 9 = 10`.
/-- info: [10, 10] -/
#guard_msgs in
#eval (List.finRange 2).map (foldRows ![7, 2] bigMsg2)

-- The order of the challenges matters: folding by `(2, 7)` gives a different message.
/-- info: [9, 3] -/
#guard_msgs in
#eval (List.finRange 2).map (foldRows ![2, 7] bigMsg2)

-- `foldRows_succ`: folding by `(7, 2)` is fixing the lowest variable to `7` and folding the
-- result by `2`.
/-- info: true -/
#guard_msgs in
#eval decide (∀ w : Fin 2, foldRows ![7, 2] bigMsg2 w =
  foldRows (c := 1) ![2] (partialEvalLow (7 : F) (n := 2) bigMsg) w)

/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  foldColumn ![7, 2]
    ((ProductEncoding.powMultilinear dom 1).toEvaluableCode.interleavedWord 2 bigMsg2 x) =
    (ProductEncoding.powMultilinear dom 1).toEvaluableCode.enc (foldRows ![7, 2] bigMsg2) x)

/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  foldColumn ![2, 7]
    ((ProductEncoding.monomial dom 1).toEvaluableCode.interleavedWord 2 bigMsg2 x) =
    (ProductEncoding.monomial dom 1).toEvaluableCode.enc (foldRows ![2, 7] bigMsg2) x)

/-! ## Restricting the lowest variable -/

-- On tables: entry `j` is `(1 - 7) * msg (2 j) + 7 * msg (2 j + 1)`, so
-- `-18 + 7 = -11 = 6` and `-24 + 7 = -17 = 0`.
/-- info: [6, 0] -/
#guard_msgs in
#eval (List.finRange 2).map (partialEvalLow (7 : F) (n := 1) msg)

/-- info: true -/
#guard_msgs in
#eval decide (∀ r : F,
  tableEval (partialEvalLow (7 : F) (n := 1) msg) ![r] = tableEval msg ![7, r])

/-- The dense weight of `bigMsg` with its lowest variable fixed to `7`. -/
def restricted : EvaluableWeight F 2 := (EvaluableWeight.dense (n := 3) bigMsg).partialEvalLow 7

-- On weights: the table is `bigMsg` restricted at `7`, the same as the fold by `7` above.
/-- info: [16, 13, 8, 9] -/
#guard_msgs in
#eval (List.finRange 4).map restricted.table

-- At the cube point `(1, 0)` the evaluator reads entry `1` of the table.
/-- info: 13 -/
#guard_msgs in
#eval restricted.eval ![1, 0]

/-- info: true -/
#guard_msgs in
#eval decide (restricted.eval ![4, 13] = tableEval restricted.table ![4, 13] ∧
  restricted.eval ![4, 0] = tableEval bigMsg ![7, 4, 0])

/-! ## The novel basis with nonconstant factors -/

/-- A basis of the novel polynomials: `β 0 = 1` and `β 1 = 2`. -/
def β : ℕ → F := fun i => (i : F) + 1

/-- The subset sums `0, 1` of `β 0` avoid `β 1`, and `0` avoids `β 0`. -/
theorem hβ : AdditiveNTT.Coset.Independent β 2 := by
  unfold AdditiveNTT.Coset.Independent AdditiveNTT.Coset.point β
  decide

-- The normalized subspace polynomials are `Ŵ_0 = X / β 0 = X` and
-- `Ŵ_1 = X (X - β 0) / (β 1 (β 1 - β 0)) = X (X - 1) / 2`, so the codeword is
-- `3 + Ŵ_0 + 4 Ŵ_1 + Ŵ_0 Ŵ_1`.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x : Fin 8,
  (ProductEncoding.novelBasis dom 2 β hβ).toEvaluableCode.enc msg x =
    3 + dom x + 4 * (dom x * (dom x - 1) / 2) + dom x * (dom x * (dom x - 1) / 2))

-- At `dom 1 = 2`: `Ŵ_0 = 2` and `Ŵ_1 = 1`, so the codeword is `3 + 2 + 4 + 2 = 11`.
/-- info: 11 -/
#guard_msgs in
#eval (ProductEncoding.novelBasis dom 2 β hβ).toEvaluableCode.enc msg 1

-- The weight at a point off the domain agrees with its table sum.
/-- info: true -/
#guard_msgs in
#eval decide (((ProductEncoding.novelBasis dom 2 β hβ).pointWeight 3).eval ![4, 13] =
  tableEval ((ProductEncoding.novelBasis dom 2 β hβ).pointWeight 3).table ![4, 13])

/-! ## The evaluators agree with the table sums -/

/-- A point of `F ^ 3`. -/
def z : Fin 3 → F := ![2, 11, 5]

/-- Another point of `F ^ 3`. -/
def z' : Fin 3 → F := ![4, 0, 13]

/-- info: true -/
#guard_msgs in
#eval decide ((EvaluableWeight.eq z).eval z' = tableEval (EvaluableWeight.eq z).table z')

/-- info: true -/
#guard_msgs in
#eval decide (((ProductEncoding.powMultilinear dom 3).pointWeight 6).eval z' =
  tableEval ((ProductEncoding.powMultilinear dom 3).pointWeight 6).table z')

/-- info: true -/
#guard_msgs in
#eval decide (((ProductEncoding.monomial dom 3).pointWeight 6).eval z' =
  tableEval ((ProductEncoding.monomial dom 3).pointWeight 6).table z')

end WhirTest
