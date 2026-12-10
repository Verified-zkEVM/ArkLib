/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Spartan.Choreo.SecondSumcheck
import ArkLibTest.ProofSystem.Spartan.Choreo.FirstSumcheck

/-!
# Spartan's second stage on four constraints

These checks run the honest provers of `Spartan.secondSumcheck` against its verifier over
`ZMod 17`, on the instance of `ArkLibTest.ProofSystem.Spartan.Choreo.FirstSumcheck`: four
constraints, `ℓ_m = ℓ_n = 2`, `ℓ_w = 1`, the public input `x = (2, 6)` and the satisfying witness
`w = (3, 9)`, which give the assignment `z = (2, 6, 3, 9)`. The column with index `j` is the point
`(j mod 2, j / 2)` of the column cube. The oracles are the tables of the matrices `M` restricted
to the row point `r_x = (2, 7)`, the row challenges of the accepting run of the first stage. The
coefficients are `ρ = (2, 3, 5)`, and the two rounds draw the column challenges `r_y = (4, 7)`.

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
* **An accepting run.** With the target `7` the chain accepts. Its final statement lists the
  column challenges `[4, 7]`, and its final claim is the summand at `r_y = (4, 7)`, `10`.
* **The terminal value.** The witness table answers the query `4`, the first coordinate of `r_y`,
  with `(1 - 4) · 3 + 4 · 9 = 27 = 10`. The public entries `x₀`, `x₁` sit at the columns `0`, `1`,
  with weights `1` and `10`, and contribute `2 + 60 = 62 = 11`. The high coordinate of `r_y` is
  `7`, and the assignment value is `11 + 7 · 10 = 81 = 13`, which is `Z̃(r_y)`. The terminal value
  is `6 · 13 = 10`, the final claim.
* **A wrong row value.** With `v_A = 15` in place of `16`, the target is
  `2 · 15 + 36 + 75 = 141 = 5`. The honest round polynomial sums to `7` over `{0, 1}`, the first
  check fails, and the chain rejects.
* **Malformed statements.** A statement with `k` column variables left lists `2 - k` column
  challenges. The input of the chain with the list `[0, 0]` and both variables left, which an
  earlier statement type admitted and the chain accepted with target `5`, cannot be written, and
  no statement has three variables left.

The values are computed by hand in `ZMod 17`. The kernel checks the claims with the targets `7`
and `5` and the final claim with the target `10`. The last check specializes soundness: with
`ℓ_n = 2`, the soundness error `ℓ_n · 2 / |F|` is `4 / 17`.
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
def ρ : R1CS.MatrixIdx → F
  | .A => 2
  | .B => 3
  | .C => 5

/-- The true row values `(Az(r_x), Bz(r_x), Cz(r_x)) = (16, 12, 15)`. -/
def rowValues : R1CS.MatrixIdx → F
  | .A => 16
  | .B => 12
  | .C => 15

/-- The row values with the wrong value `v_A = 15`. -/
def wrongValues : R1CS.MatrixIdx → F
  | .A => 15
  | .B => 12
  | .C => 15

/-- The statement at the start: the public input `x`, the coefficients `ρ`, and the empty list of
column challenges with both column variables left. -/
def start : H.Stmt 2 := (x, ρ, ⟨[], rfl⟩)

/-- The oracles of the second stage: the tables of `M` restricted to `r_x`, and the witness
table. -/
def restricted : (H.Oracle 2).Data :=
  (restrictOracle F pp r_x).f (encodeMatrices M, good)

/-- The challenge handler of one Sum-check round with degree bound `2`, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocol F 2)) :
    Id (challengeSpec oracleRoles (roundProtocol F 2) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the second stage, which answers `4` and then `7`. -/
def challenges :
    QueryImpl (challengeSpec oracleRoles (secondSumcheck F pp).chain.protocol) Id where
  toFun := combineDraw oracleRoles (roundProtocol F 2) _ (roundChallenge 4) fun _ =>
    combineDraw oracleRoles (roundProtocol F 2) _ (roundChallenge 7) fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest provers of the second stage against its verifier on the claim with target `t`,
the public input `x`, the coefficients `ρ` and no column challenges, about the restricted
oracles. -/
def run (t : F) :=
  simulateQ (coins + challenges)
    (((secondSumcheckProvers F pp).reduction (secondSumcheck F pp).compatibility).runOutcome
      (t, start) restricted ())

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

-- The batched target of the true row values is `7`, and with the wrong `v_A` it is `5`.
/-- info: true -/
#guard_msgs in
#eval batchedValue ρ rowValues == 7 && batchedValue ρ wrongValues == 5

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

/-! ### Runs -/

-- With the true row values the chain accepts. The final statement lists the column challenges
-- `[4, 7]`, the final claim is `10`, and the final oracles are the restricted tables.
/-- info: true -/
#guard_msgs in
#eval
  match (run (batchedValue ρ rowValues)).2.2 with
  | some ((claim, (_, _, pre)), final) =>
    let bValue : F := (matrixOracle F pp 0).answer final.1 (.B, Fin.elim0, ![4, 7])
    let wValue : F := (witnessOracle F pp).answer final.2 ![4]
    pre.1 == [4, 7] && claim == 10 && (H.poly (x, ρ, pre) final).val.eval Fin.elim0 == 10 &&
      bValue == 10 && wValue == 10
  | none => false

-- With the wrong value `v_A = 15`, the target is `5`, the honest round polynomial sums to `7`, and
-- the chain rejects.
/-- info: true -/
#guard_msgs in
#eval (run (batchedValue ρ wrongValues)).2.2.isNone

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
  let wValue : F := (witnessOracle F pp).answer restricted.2 (witnessPoint pp r_y)
  r_y 0 == 4 && r_y 1 == 7 &&
    values .A == 0 && values .B == 10 && values .C == 2 && wValue == 10 &&
    assignmentValue pp x r_y 0 == 11 && assignmentValue pp x r_y wValue == 13 &&
    terminalValue pp x ρ r_y values wValue == 10 &&
    (H.poly (k := 0) (x, ρ, ⟨[4, 7], rfl⟩) restricted).val.eval Fin.elim0 == 10

/-- The final claim `((10, (x, ρ, [4, 7])), restricted)` holds: its terminal value is `10`. -/
example : ((10, (x, ρ, ⟨[4, 7], rfl⟩)), restricted) ∈ H.language ![0, 1] 0 :=
  (mem_language_zero_batchedSummand_iff 10 x ρ ⟨[4, 7], rfl⟩ restricted.1 restricted.2).mpr
    (by decide +kernel)

/-! ### Claims at the start and malformed statements -/

/-- The batched target of the true row values is `7`. -/
example : batchedValue ρ rowValues = 7 := by decide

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

/-! ### Security -/

/-- **Soundness of the second stage** with error `2 · 2 / 17 = 4 / 17`. -/
theorem secondSumcheck_soundness_four_div :
    (secondSumcheck F pp).verifier.soundness (.ofStateless ⟨(secondSumcheck F pp).chain.draw⟩)
      (H.language ![0, 1] 2) (H.language ![0, 1] 0) ((4 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := secondSumcheck_soundness F pp
  rwa [ZMod.card, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    show ((pp.ℓ_n : ℕ) : ℝ≥0) * ((2 : ℝ≥0) / ((17 : ℕ) : ℝ≥0)) = 4 / 17 by norm_num] at h

end Spartan.SecondSumcheckTest
