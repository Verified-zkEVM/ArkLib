/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Spartan.Choreo.SecondSumcheck
import ArkLib.ProofSystem.Sumcheck.Relative.Checked
import ArkLibTest.ProofSystem.Spartan.Choreo.FirstSumcheck

/-!
# Spartan's batched summand and its final check on four constraints

These checks evaluate the batched summand `Spartan.batchedSummand` over `ZMod 17` and run checked
Sum-check over it with the final check `Spartan.batchedFinalEval`. The instance is the one of
`ArkLibTest/ProofSystem/Spartan/Choreo/FirstSumcheck.lean`: four constraints, `ℓ_m = ℓ_n = 2`,
`ℓ_w = 1`, the public input `x = (2, 6)` and the satisfying witness `w = (3, 9)`, which give the
assignment `z = (2, 6, 3, 9)`. The column with index `j` is the point `(j mod 2, j / 2)` of the
column cube. The oracles are the tables of the matrices `M` restricted to the row point
`r_x = (2, 7)`. The coefficients are `ρ = (2, 3, 5)`, and the two rounds draw the column challenges
`r_y = (4, 7)`.

* **The row values.** The first stage's tests give the true row values `Az(r_x) = 16`,
  `Bz(r_x) = 12` and `Cz(r_x) = 15`. The batched target is `2 · 16 + 3 · 12 + 5 · 15 = 143 = 7`.
* **The summand on the cube.** Rows `r_x` of the matrices are `A = (12, 0, 3, 0)`,
  `B = (0, 0, 8, 10)` and `C = (0, 12, 10, 13)`, and the batched columns `2A + 3B + 5C` are
  `(24, 60, 80, 95) = (7, 9, 12, 10)`. The summand on the cube is their product with `z`:
  `(7 · 2, 9 · 6, 12 · 3, 10 · 9) = (14, 54, 36, 90)`, with sum `194 = 7`, the batched target.
* **The summand at the column point `y = (4, 7)`.** The column weights `eq(b, y)` are
  `(1, 10, 13, 11)`. The first stage's tests give `Ã(r_x, y) = 0`, `B̃(r_x, y) = 10` and
  `C̃(r_x, y) = 2`, which batch to `2 · 0 + 3 · 10 + 5 · 2 = 40 = 6`. The batched columns give the
  same value: `7 · 1 + 9 · 10 + 12 · 13 + 10 · 11 = 363 = 6`. The assignment gives
  `Z̃(y) = 2 · 1 + 6 · 10 + 3 · 13 + 9 · 11 = 200 = 13`, and the summand is `6 · 13 = 78 = 10`.
* **The terminal value.** The witness table answers the query `4`, the first coordinate of `r_y`,
  with `(1 - 4) · 3 + 4 · 9 = 27 = 10`. The public entries `x₀`, `x₁` sit at the columns `0`, `1`,
  with weights `1` and `10`, and contribute `2 + 60 = 62 = 11`. The high coordinate of `r_y` is
  `7`, and the assignment value is `11 + 7 · 10 = 81 = 13`, which is `Z̃(r_y)`. The terminal value
  is `6 · 13 = 10`. The program of `batchedFinalEval` computes it with four queries, and its final
  check accepts the final claim `10` and rejects `9`.
* **Checked Sum-check.** With the target `7`, checked Sum-check over the batched summand accepts.
  With the wrong row value `v_A = 15` in place of `16`, the target is `2 · 15 + 36 + 75 = 141 = 5`,
  and it rejects.
* **Malformed statements.** A statement with `k` column variables left lists `2 - k` column
  challenges. A statement with both variables left and the list `[0, 0]` cannot be written, and no
  statement has three variables left.

The values are computed by hand in `ZMod 17`. The kernel checks the claims with the targets `7`
and `5` and the final claim with the target `10`.
-/

namespace Spartan.SecondSumcheckTest

open scoped ENNReal NNReal Matrix
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand
open Spartan.FirstSumcheckTest (F pp M x good)

/-- The second summand of the instance. -/
abbrev H : Summand F 2 := batchedSummand F pp

/-- The row point `r_x = (2, 7)`. -/
def r_x : Fin 2 → F := ![2, 7]

/-- The batching coefficients `ρ = (2, 3, 5)`. -/
def ρ : R1CS.MatrixIdx → F := matrixValues 2 3 5

/-- The true row values `(Az(r_x), Bz(r_x), Cz(r_x)) = (16, 12, 15)`. -/
def trueValues : R1CS.MatrixIdx → F := matrixValues 16 12 15

/-- The row values with the wrong value `v_A = 15`. -/
def wrongValues : R1CS.MatrixIdx → F := matrixValues 15 12 15

/-- The statement at the start: the public input `x`, the coefficients `ρ`, and the empty list of
column challenges with both column variables left. -/
def start : H.Stmt 2 := (x, ρ, ⟨[], rfl⟩)

/-- The oracles of the second stage: the tables of `M` restricted to `r_x`, and the witness
table. -/
def restricted : (H.Oracle 2).Data :=
  (restrictOracle F pp r_x).f (encodeMatrices M, good)

/-- The weight `eq(t, a)` of the point of the cube with index `a`, for a point `t` of `F²`. -/
def eqWeight (t : Fin 2 → F) (a : Fin 4) : F :=
  (if a.val % 2 = 1 then t 0 else 1 - t 0) * (if a.val / 2 = 1 then t 1 else 1 - t 1)

/-- `M̃_i(r_x, y)`, computed directly from the entries of matrix `i`. -/
def matrixDirect (i : R1CS.MatrixIdx) (y : Fin 2 → F) : F :=
  let Mi : Matrix (Fin 4) (Fin 4) F := M i
  ∑ a, ∑ b, eqWeight r_x a * eqWeight y b * Mi a b

/-- `Z̃(y)`, computed directly from the assignment `z = (2, 6, 3, 9)`. -/
def assignmentDirect (y : Fin 2 → F) : F :=
  ∑ b, eqWeight y b * R1CS.𝕫 x good b

/-! ### The summand against the direct computation -/

-- The batched target of the true row values is `7`, and with the wrong `v_A` it is `5`. The
-- true row values are `rowValuesAt` of the restricted oracles.
/-- info: true -/
#guard_msgs in
#eval batchedValue ρ trueValues == 7 && batchedValue ρ wrongValues == 5 &&
  List.map (rowValuesAt pp x restricted) [.A, .B, .C] == [16, 12, 15]

-- On the cube, the summand is `(14, 54, 36, 90) = (14, 3, 2, 5)`, with sum `7`.
/-- info: true -/
#guard_msgs in
#eval
  let cube : List F := List.ofFn fun j : Fin 4 =>
    (H.poly start restricted).val.eval
      ((![0, 1] : Fin 2 → F) ∘ (finFunctionFinEquiv (m := 2) (n := 2)).symm j)
  cube == [14, 3, 2, 5] && cube.sum == 7

-- At the column point `(4, 7)`, the summand is `(2 Ã + 3 B̃ + 5 C̃)(r_x, y) · Z̃(y) = 6 · 13 = 10`,
-- and the direct sums over the entries give the same factors. With the first column variable
-- fixed to `4`, the summand at `7` is the same value.
/-- info: true -/
#guard_msgs in
#eval
  let y : Fin 2 → F := ![4, 7]
  matrixDirect .A y == 0 && matrixDirect .B y == 10 && matrixDirect .C y == 2 &&
    assignmentDirect y == 13 &&
    (H.poly start restricted).val.eval y ==
      batchedValue ρ (fun i => matrixDirect i y) * assignmentDirect y &&
    (H.poly start restricted).val.eval y == 10 &&
    (H.poly (k := 1) (x, ρ, ⟨[4], rfl⟩) restricted).val.eval ![7] == 10

/-! ### The final claim -/

-- At `r_y = (4, 7)`, the four answers are `0`, `10`, `2` and the witness answer `10`. The public
-- part of `Z̃(r_y)` is `11`, the assignment value is `13`, and the terminal value is `10`, the
-- constant summand with the column challenges `[4, 7]`.
/-- info: true -/
#guard_msgs in
#eval
  let r_y : Fin 2 → F := columnPoint [4, 7] Fin.elim0
  let values (i : R1CS.MatrixIdx) : F :=
    (matrixOracle F pp 0).answer restricted.1 (i, Fin.elim0, r_y)
  let wValue : F := (witnessOracle F pp).answer restricted.2 (Realization.witnessPoint pp r_y)
  r_y 0 == 4 && r_y 1 == 7 &&
    values .A == 0 && values .B == 10 && values .C == 2 && wValue == 10 &&
    Realization.assignmentEval pp x r_y 0 == 11 &&
    Realization.assignmentEval pp x r_y wValue == 13 &&
    terminalValue pp x ρ r_y values wValue == 10 &&
    (H.poly (k := 0) (x, ρ, ⟨[4, 7], rfl⟩) restricted).val.eval Fin.elim0 == 10

-- The final check of `batchedFinalEval` makes its four queries to the restricted oracles. It
-- accepts the final claim `10` with the column challenges `[4, 7]` and rejects `9`.
/-- info: true -/
#guard_msgs in
#eval
  let check (t : F) : Bool :=
    ((Choreo.oracleVerifier (batchedFinalEval F pp).finalCheck).decisionOn
      ((t, (x, ρ, ⟨[4, 7], rfl⟩)), restricted) ⟨⟩).isSome
  check 10 && !check 9

/-- The final claim `((10, (x, ρ, [4, 7])), restricted)` holds: its terminal value is `10`. -/
example : ((10, (x, ρ, ⟨[4, 7], rfl⟩)), restricted) ∈ H.language ![0, 1] 0 :=
  (mem_language_zero_batchedSummand_iff 10 x ρ ⟨[4, 7], rfl⟩ restricted.1 restricted.2).mpr
    (by decide +kernel)

/-! ### Checked Sum-check over the batched summand -/

/-- The challenge handler of one Sum-check round with degree bound `2`, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocolSpec F 2)) :
    Id (challengeSpec oracleRoles (roundProtocolSpec F 2) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of checked Sum-check with two rounds of degree bound `2`, which answers
`4` and then `7`. The final check draws no challenge. -/
def challenges : QueryImpl (challengeSpec oracleRoles (checkedSumcheckProtocolSpec F 2 2)) Id where
  toFun := combineDraw oracleRoles (sumcheckProtocolSpec F 2 2) _
    (combineDraw oracleRoles (roundProtocolSpec F 2) _ (roundChallenge 4) fun _ =>
      combineDraw oracleRoles (roundProtocolSpec F 2) _ (roundChallenge 7) fun _ c => nomatch c.val)
    fun _ c => c.val.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of checked Sum-check over the batched summand against its verifier on
the claim with target `t` about the restricted oracles. The result is `true` when the verifier
accepts. -/
def run (t : F) : Bool :=
  (simulateQ (coins + challenges)
    ((Choreo.oracleReduction (H.checkedSumcheck ![0, 1] (batchedFinalEval F pp) 2)).runOutcome
      (t, start) restricted ())).2.2.isSome

-- With the true row values the target is `7`, and checked Sum-check accepts. With the wrong
-- value `v_A = 15` the target is `5`, and it rejects.
/-- info: true -/
#guard_msgs in
#eval run (batchedValue ρ trueValues) && !run (batchedValue ρ wrongValues)

/-! ### Claims at the start and malformed statements -/

/-- The claim with the hand-computed target `7` holds: the kernel sums the summand over the cube. -/
example : ((7, start), restricted) ∈ H.language ![0, 1] 2 :=
  (H.mem_language ![0, 1] 7 start restricted).mpr (by decide +kernel)

/-- The claim with target `5` does not hold: the sum of the summand over the cube is `7`. -/
example : ((5, start), restricted) ∉ H.language ![0, 1] 2 := fun h =>
  absurd ((H.mem_language ![0, 1] 5 start restricted).mp h) (by decide +kernel)

/-- The malformed input `[0, 0]` with both column variables left is not a statement: with two
variables left, the list of column challenges is empty. -/
example (s : H.Stmt 2) : s.2.2.1 ≠ [0, 0] := fun h => by
  have hlen := s.2.2.2
  rw [h] at hlen
  exact absurd hlen (by decide)

/-- No statement has more than `ℓ_n = 2` column variables left. -/
example : IsEmpty (H.Stmt 3) :=
  ⟨fun s => by
    have hlen := s.2.2.2
    change _ + 3 = 2 at hlen
    omega⟩

end Spartan.SecondSumcheckTest
