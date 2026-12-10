/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Spartan.Choreo.ResidualEval
import Mathlib.Algebra.Field.ZMod

/-!
# Spartan's first stage with the final check on four constraints

These checks run the honest provers of `Spartan.checkedFirstSumcheck` against its verifier over
`ZMod 17`, on the instance of the tests of `Spartan.firstSumcheck`: `ℓ_m = 2` row variables,
`ℓ_n = 2` column variables, `ℓ_w = 1`, the assignment `z = (x₀, x₁, w₀, w₁)` with the public input
`x = (2, 6)`, and the four constraints

* row `0`: `w₀ · w₀ = w₁`;
* row `1`: `x₀ · w₀ = x₁`;
* row `2`: `x₀ · w₁ = x₁ + w₀ + w₁`;
* row `3`: `(x₀ + w₀) · w₀ = x₁ + w₁`.

The row with index `a` is the point `(a mod 2, a / 2)` of the row cube. The Sum-check rounds draw
the row challenges `r = (2, 7)`.

* **A satisfying witness.** With `w = (3, 9)` and `τ = (3, 5)`, the chain accepts. The final
  check reads the witness table, `(3, 9)`, and the four column slices of each matrix table at
  `r`. These are row `r` of the matrices: `(12, 0, 3, 0)` for `A`, `(0, 0, 8, 10)` for `B` and
  `(0, 12, 10, 13)` for `C`, as the tests of `Spartan.firstSumcheck` compute from the row weights
  `eq(y, r) = (6, 5, 10, 14)`. With `z = (2, 6, 3, 9)` this gives
  `Az(r) = 24 + 9 = 33 = 16`, `Bz(r) = 24 + 90 = 114 = 12` and
  `Cz(r) = 72 + 30 + 117 = 219 = 15`, and the program of the residual returns
  `G(r) = 16 · 12 - 15 = 177 = 7`. The program of the `eq`-weighted summand returns
  `eq(τ, r) · G(r) = 13 · 7 = 91 = 6`, the final claim. The final check rejects the target `5`.
* **A witness that fails** at a non-root `τ`. With `w = (3, 8)` the residual on the cube is
  `G = (1, 0, 16, 1)`, and with `τ = (3, 5)` the Sum-check claim is
  `∑ y, eq(τ, y) G(y) = 16`, not `0`. The chain rejects.
* **The bad event of `τ`.** With the same failing witness and `τ = (1, 0)`, the weights `eq(τ, y)`
  are `(0, 1, 0, 0)`, and the Sum-check claim is `G(1, 0) = 0`. The chain accepts: the final claim
  is true, and the final check cannot catch a root of the zero-check round.

The program of the residual makes `3 · 2 ^ ℓ_n + 2 ^ ℓ_w = 3 · 4 + 2 = 14` queries. The values are
computed by hand in `ZMod 17`. The last checks instantiate completeness and soundness. With
`ℓ_m = 2`, the soundness error `ℓ_m / |F| + ℓ_m · 3 / |F|` is `2 / 17 + 6 / 17 = 8 / 17`, that of
`Spartan.firstSumcheck_soundness`: the final check adds no error.
-/

namespace Spartan.ResidualEvalTest

open scoped ENNReal NNReal Matrix
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand

/-- The test field `ZMod 17`. -/
abbrev F := ZMod 17

/-- `17` is prime, which gives `ZMod 17` its field structure. -/
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Four constraints, four columns and two witness variables: `ℓ_m = 2`, `ℓ_n = 2`, `ℓ_w = 1`. -/
abbrev pp : PublicParams := ⟨2, 2, 1, by decide⟩

/-- The three matrices, with the columns `(x₀, x₁, w₀, w₁)`. -/
def M : ∀ i, R1CS.OracleStatement F pp.toSizeR1CS i
  | .A => !![0, 0, 1, 0; 1, 0, 0, 0; 1, 0, 0, 0; 1, 0, 1, 0]
  | .B => !![0, 0, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 1, 0]
  | .C => !![0, 0, 0, 1; 0, 1, 0, 0; 0, 1, 1, 1; 0, 1, 0, 1]

/-- The public input `x = (2, 6)`. -/
def x : R1CS.Statement F pp.toSizeR1CS := ![2, 6]

/-- The satisfying witness `w = (3, 9)`. -/
def good : R1CS.Witness F pp.toSizeR1CS := ![3, 9]

/-- The witness `w = (3, 8)`, which fails rows `0`, `2` and `3`. -/
def bad : R1CS.Witness F pp.toSizeR1CS := ![3, 8]

example : R1CS.relation F pp.toSizeR1CS x M good := by decide

example : ¬ R1CS.relation F pp.toSizeR1CS x M bad := by decide

/-- The challenge handler of the zero-check round, which answers `τ`. -/
def tauChallenge (τ : Fin 2 → F) (c : ChallengeNode oracleRoles (zeroCheckProtocol F 2)) :
    Id (challengeSpec oracleRoles (zeroCheckProtocol F 2) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure τ
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The challenge handler of one Sum-check round with degree bound `3`, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocol F 3)) :
    Id (challengeSpec oracleRoles (roundProtocol F 3) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the first stage with the final check, which answers `τ`, then `2` and
then `7`. The final check draws no challenge. -/
def challenges (τ : Fin 2 → F) :
    QueryImpl (challengeSpec oracleRoles (checkedFirstSumcheck F pp).chain.protocol) Id where
  toFun := combineDraw oracleRoles (firstSumcheck F pp).chain.protocol _
    (combineDraw oracleRoles (zeroCheckProtocol F 2) _ (tauChallenge τ) fun _ =>
      combineDraw oracleRoles (roundProtocol F 3) _ (roundChallenge 2) fun _ =>
        combineDraw oracleRoles (roundProtocol F 3) _ (roundChallenge 7) fun _ c => nomatch c.val)
    fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest provers of the first stage with the final check against its verifier on the
claim about the public input `x`, the tables of `M` and the witness `w`, with the point `τ` and the
row challenges `2` and `7`. -/
def run (w : R1CS.Witness F pp.toSizeR1CS) (τ : Fin 2 → F) :=
  simulateQ (coins + challenges τ)
    (((checkedFirstSumcheckProvers F pp).reduction
      (checkedFirstSumcheck F pp).compatibility).runOutcome x (encodeMatrices M, w) ())

/-- The oracles of the final claim of the accepting run: the tables of `M` with the row variables
fixed to `r = (2, 7)`, and the witness table `(3, 9)`. -/
def final : ((residualSummand F pp).Oracle 0).Data :=
  (restrictOracle F pp ![2, 7]).f (encodeMatrices M, good)

/-! ### The query program -/

-- The program reads the witness table and the column slices of the three matrix tables at `r`,
-- and makes no checks.
/-- info: true -/
#guard_msgs in
#eval
  let read {α : Type} (prog : Choreo.VerifierComp (.base ((residualSummand F pp).Oracle 0)) α) :=
    Choreo.VerifierComp.eval (c := .base ((residualSummand F pp).Oracle 0)) final prog
  let w := read (witnessEntries F pp)
  let col (i : R1CS.MatrixIdx) := read (matrixColumns F pp i)
  w.1.isEmpty && List.ofFn w.2 == [3, 9] &&
    (col .A).1.isEmpty && List.ofFn (col .A).2 == [12, 0, 3, 0] &&
    (col .B).1.isEmpty && List.ofFn (col .B).2 == [0, 0, 8, 10] &&
    (col .C).1.isEmpty && List.ofFn (col .C).2 == [0, 12, 10, 13]

-- The program of the residual returns `G(r) = 16 · 12 - 15 = 7`, and that of the `eq`-weighted
-- summand returns `13 · 7 = 6` with the final scalar `eq(τ, r) = 13`. Both agree with the
-- summands, and neither makes a check.
/-- info: true -/
#guard_msgs in
#eval
  let out := Choreo.VerifierComp.eval (c := .base ((residualSummand F pp).Oracle 0)) final
    ((residualFinalEval F pp).eval x)
  let outEq := Choreo.VerifierComp.eval (c := .base ((residualSummand F pp).Oracle 0)) final
    ((residualFinalEval F pp).eqWeighted.eval (x, 13, Fin.elim0))
  out.1.isEmpty && out.2 == 7 &&
    out.2 == ((residualSummand F pp).poly x final).val.eval Fin.elim0 &&
    outEq.1.isEmpty && outEq.2 == 6

-- The final check accepts the true final claim `6` and rejects `5`.
/-- info: true -/
#guard_msgs in
#eval
  let V := Choreo.oracleVerifier (residualFinalEval F pp).eqWeighted.finalCheck
  (V.decisionOn ((6, (x, 13, Fin.elim0)), final) ⟨⟩).isSome &&
    (V.decisionOn ((5, (x, 13, Fin.elim0)), final) ⟨⟩).isNone

/-! ### Runs -/

-- With the satisfying witness, the chain accepts.
/-- info: true -/
#guard_msgs in
#eval (run good ![3, 5]).2.2.isSome

-- With the failing witness and the non-root `τ = (3, 5)`, the chain rejects. With the root
-- `τ = (1, 0)` of the zero-check round, it accepts.
/-- info: true -/
#guard_msgs in
#eval (run bad ![3, 5]).2.2.isNone && (run bad ![1, 0]).2.2.isSome

/-! ### Security -/

/-- Perfect completeness of the first stage with the final check. -/
example (chs : QueryImpl (challengeSpec oracleRoles (checkedFirstSumcheck F pp).chain.protocol)
    ProbComp) :
    ((checkedFirstSumcheckProvers F pp).reduction
      (checkedFirstSumcheck F pp).compatibility).completeness
      (.ofStateless chs) {q | q.1 ∈ r1csLanguage F pp} Set.univ 0 :=
  checkedFirstSumcheck_completeness F pp chs

/-- Round-by-round soundness of the first stage with the final check. -/
example :
    (checkedFirstSumcheck F pp).verifier.rbrSoundness (r1csLanguage F pp) Set.univ
      ⟨(checkedFirstSumcheck F pp).chain.draw⟩
      ((residualFinalEval F pp).checkedZeroCheckRbrStages 2).error :=
  checkedFirstSumcheck_rbrSoundness F pp

/-- Soundness of the first stage with the final check for the indexed matrices `M`, through the
R1CS relation for `M`. -/
example :
    (checkedFirstSumcheck F pp).verifier.soundness
      (.ofStateless ⟨(checkedFirstSumcheck F pp).chain.draw⟩)
      {q | q.2.1 = encodeMatrices M → R1CS.relation F pp.toSizeR1CS q.1 M q.2.2} Set.univ
      ((((pp.ℓ_m : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) +
        (pp.ℓ_m : ℝ≥0∞) * (((3 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) :=
  checkedFirstSumcheck_soundness_encodeMatrices F pp M

/-- **Soundness of the first stage with the final check** with error
`2 / 17 + 2 · 3 / 17 = 8 / 17`. -/
theorem checkedFirstSumcheck_soundness_eight_div :
    (checkedFirstSumcheck F pp).verifier.soundness
      (.ofStateless ⟨(checkedFirstSumcheck F pp).chain.draw⟩) (r1csLanguage F pp) Set.univ
      ((8 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := checkedFirstSumcheck_soundness F pp
  rwa [ZMod.card, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    show ((pp.ℓ_m : ℕ) : ℝ≥0) / ((17 : ℕ) : ℝ≥0) + ((pp.ℓ_m : ℕ) : ℝ≥0) * ((3 : ℝ≥0) /
      ((17 : ℕ) : ℝ≥0)) = 8 / 17 by norm_num] at h

end Spartan.ResidualEvalTest
