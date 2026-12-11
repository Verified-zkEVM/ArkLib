/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Spartan.Algebra.Computable
import ArkLib.ProofSystem.Spartan.Choreo.FirstSumcheck
import Mathlib.Algebra.Field.ZMod

/-!
# Spartan's residual summand on four constraints

These checks evaluate the residual summand `Spartan.residualSummand` and its oracles over
`ZMod 17`, with `ℓ_m = 2` row variables, `ℓ_n = 2` column variables and `ℓ_w = 1`. The assignment
is `z = (x₀, x₁, w₀, w₁)`, and the four constraints are

* row `0`: `w₀ · w₀ = w₁`;
* row `1`: `x₀ · w₀ = x₁`;
* row `2`: `x₀ · w₁ = x₁ + w₀ + w₁`;
* row `3`: `(x₀ + w₀) · w₀ = x₁ + w₁`.

The row with index `a` is the point `(a mod 2, a / 2)` of the row cube. The public input is
`x = (2, 6)`. The tests of `Spartan.spartan` (`ArkLibTest/ProofSystem/Spartan/Choreo/Spartan.lean`)
run the whole protocol on this instance, with the point `τ = (3, 5)` and the row challenges
`r = (2, 7)`.

* **A satisfying witness.** With `w = (3, 9)` the rows give `Az = (3, 2, 2, 5)`,
  `Bz = (3, 3, 9, 3)` and `Cz = (9, 6, 18, 15) = (9, 6, 1, 15)`, and `Az ∘ Bz = Cz`. At
  `r = (2, 7)` the weights `eq(y, r)` of the four rows are `(6, 5, 10, 14)`, which gives
  `Az(r) = 118 = 16`, `Bz(r) = 165 = 12`, `Cz(r) = 304 = 15` and `G(r) = 16 · 12 - 15 = 177 = 7`.
  The computable first virtual polynomial
  `Spartan.Computable.firstVirtual M z τ = eq(τ, ·) · (Az · Bz - Cz)` of this assignment is
  `eq(τ, r) · G(r) = 13 · 7 = 6` at `r`, where
  `eq(τ, r) = (3 · 2 + (1 - 3)(1 - 2)) · (5 · 7 + (1 - 5)(1 - 7)) = 8 · 59 = 8 · 8 = 64 = 13`.
* **A witness that fails.** With `w = (3, 8)` the rows give `Az = (3, 2, 2, 5)`,
  `Bz = (3, 3, 8, 3)` and `Cz = (8, 6, 17, 14) = (8, 6, 0, 14)`. The residual on the cube is
  `G = (1, 0, 16, 1)`: rows `0`, `2` and `3` fail. The Sum-check claim after the zero-check round
  is `∑ y, eq(τ, y) G(y) = (1 - 3)(1 - 5) · 1 + (1 - 3) · 5 · 16 + 3 · 5 · 1 = 8 - 160 + 15 = 16`,
  not the target `0`.
* **The handoff.** After the row variables are fixed to `r = (2, 7)`, the matrix tables answer a
  query at the column point `y = (4, 7)` with `M̃_i(r, y)`. The weights `eq(b, y)` of the four
  columns are `((1 - 4)(1 - 7), 4 (1 - 7), (1 - 4) 7, 4 · 7) = (18, -24, -21, 28)`, which is
  `(1, 10, 13, 11)`.
  With the row weights `(6, 5, 10, 14)`, row `r` of `A` is `(5 + 10 + 14, 0, 6 + 14, 0) =
  (12, 0, 3, 0)`, row `r` of `B` is `(0, 0, 6 + 5 + 14, 10) = (0, 0, 8, 10)` and row `r` of `C` is
  `(0, 5 + 10 + 14, 10, 6 + 10 + 14) = (0, 12, 10, 13)`. Hence `Ã(r, y) = 12 + 3 · 13 = 51 = 0`,
  `B̃(r, y) = 8 · 13 + 10 · 11 = 214 = 10` and `C̃(r, y) = 12 · 10 + 10 · 13 + 13 · 11 = 393 = 2`.
  The witness table answers the query `4` with `(1 - 4) · 3 + 4 · 9 = 27 = 10`.

The values are computed by hand in `ZMod 17`. The last checks instantiate the bridge to R1CS and
the scalar lemma.
-/

namespace Spartan.FirstSumcheckTest

open scoped ENNReal NNReal Matrix
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand

/-- The test field `ZMod 17`. -/
abbrev F := ZMod 17

/-- `17` is prime, which gives `ZMod 17` its field structure. -/
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Four constraints, four columns and two witness variables: `ℓ_m = 2`, `ℓ_n = 2`, `ℓ_w = 1`. -/
abbrev pp : PublicParams := ⟨2, 2, 1, by decide⟩

/-- The summand `G = Az · Bz - Cz` of the instance. -/
abbrev G : Summand F 2 := residualSummand F pp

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

/-- The residual table `(A *ᵥ z) ∘ (B *ᵥ z) - C *ᵥ z`, computed directly from the matrices. -/
def residualTable (w : R1CS.Witness F pp.toSizeR1CS) : Fin 4 → F :=
  let z := R1CS.𝕫 x w
  fun a => (M .A *ᵥ z) a * (M .B *ᵥ z) a - (M .C *ᵥ z) a

/-! ### The summand against the direct computation -/

-- On the row cube, the summand is the residual table of the matrices: `0` for the satisfying
-- witness and `(1, 0, 16, 1)` for the other.
/-- info: true -/
#guard_msgs in
#eval
  let cube (w : R1CS.Witness F pp.toSizeR1CS) : List F := List.ofFn fun a : Fin 4 =>
    (G.poly x (encodeMatrices M, w)).val.eval
      ((![0, 1] : Fin 2 → F) ∘ (finFunctionFinEquiv (m := 2) (n := 2)).symm a)
  cube good == [0, 0, 0, 0] && cube good == List.ofFn (residualTable good) &&
    cube bad == [1, 0, 16, 1] && cube bad == List.ofFn (residualTable bad)

-- At the row point `r = (2, 7)`, the summand is `Az(r) · Bz(r) - Cz(r)` for the multilinear
-- extensions of the three row tables: `16 · 12 - 15 = 7`.
/-- info: true -/
#guard_msgs in
#eval
  let z := R1CS.𝕫 x good
  let ext (v : Fin 4 → F) : F :=
    CompPoly.CMlPolynomialEval.eval (n := 2) (Vector.ofFn v) (Vector.ofFn ![2, 7])
  ext (M .A *ᵥ z) == 16 && ext (M .B *ᵥ z) == 12 && ext (M .C *ᵥ z) == 15 &&
    (G.poly x (encodeMatrices M, good)).val.eval ![2, 7] ==
      ext (M .A *ᵥ z) * ext (M .B *ᵥ z) - ext (M .C *ᵥ z) &&
    (G.poly x (encodeMatrices M, good)).val.eval ![2, 7] == 7

-- With the failing witness, the Sum-check claim `∑ y, eq(τ, y) G(y)` after the zero-check round
-- with `τ = (3, 5)` is `16`, not `0`.
/-- info: true -/
#guard_msgs in
#eval
  let sum : F := ∑ y : Fin 2 → Fin 2,
    (CMvPolynomial.eqPolynomial (![3, 5] : Fin 2 → F)).eval (![0, 1] ∘ y) *
      (G.poly x (encodeMatrices M, bad)).val.eval (![0, 1] ∘ y)
  sum == 16

-- At Boolean points the matrix tables answer a query with an entry of the matrix. The row point
-- `(1, 0)` and the column point `(0, 1)` have the indices `1` and `2`, where `C` has the entry `0`.
-- The row point `(0, 1)` and the column point `(1, 0)` have the indices `2` and `1`, where `C` has
-- the entry `1`.
/-- info: true -/
#guard_msgs in
#eval
  let answer (q : R1CS.MatrixIdx × (Fin 2 → F) × (Fin 2 → F)) : F :=
    (matrixOracle F pp 2).answer (encodeMatrices M) q
  let C : Matrix (Fin 4) (Fin 4) F := M .C
  answer (.C, ![1, 0], ![0, 1]) == C 1 2 && C 1 2 == 0 &&
    answer (.C, ![0, 1], ![1, 0]) == C 2 1 && C 2 1 == 1

/-! ### The handoff -/

-- After the row variables are fixed to `r = (2, 7)` (`restrictOracle`), the matrix tables answer
-- the column point `(4, 7)` with `Ã(r, y) = 0`, `B̃(r, y) = 10` and `C̃(r, y) = 2`, and the witness
-- table answers `4` with `10`. The direct sums over the entries, with the weights
-- `eq(a, r) eq(b, y)`, give the same values.
/-- info: true -/
#guard_msgs in
#eval
  let y : Fin 2 → F := ![4, 7]
  let eqWeight (t : Fin 2 → F) (a : Fin 4) : F :=
    (if a.val % 2 = 1 then t 0 else 1 - t 0) * (if a.val / 2 = 1 then t 1 else 1 - t 1)
  let direct (i : R1CS.MatrixIdx) : F :=
    let Mi : Matrix (Fin 4) (Fin 4) F := M i
    ∑ a, ∑ b, eqWeight ![2, 7] a * eqWeight y b * Mi a b
  let answer (P : MatrixTables F pp 0) (i : R1CS.MatrixIdx) : F :=
    (matrixOracle F pp 0).answer P (i, Fin.elim0, y)
  let witness (w : R1CS.Witness F pp.toSizeR1CS) : F := (witnessOracle F pp).answer w ![4]
  let restricted := (restrictOracle F pp ![2, 7]).f (encodeMatrices M, good)
  direct .A == 0 && direct .B == 10 && direct .C == 2 &&
    answer restricted.1 .A == 0 && answer restricted.1 .B == 10 &&
    answer restricted.1 .C == 2 && witness restricted.2 == 10

-- The computable first virtual polynomial `eq(τ, ·) · (Az · Bz - Cz)` of the satisfying
-- assignment, with `τ = (3, 5)`, is `eq(τ, r) · G(r) = 13 · 7 = 6` at `r = (2, 7)`.
/-- info: true -/
#guard_msgs in
#eval (Spartan.Computable.firstVirtual M (R1CS.𝕫 x good) ![3, 5]).eval ![2, 7] == 6 &&
  (CMvPolynomial.eqPolynomial (![3, 5] : Fin 2 → F)).eval ![2, 7] == 13

/-- After the two rounds fix the row variables to `r`, the statement of `eq(τ, ·) · G` that
started from the scalar `1` holds `x` and the scalar `eq(τ, r)`. -/
example (τ r : Fin 2 → F) :
    G.eqWeighted.fixStmts r (x, 1, τ) =
      (x, 1 * (CMvPolynomial.eqPolynomial τ).eval r, Fin.elim0) :=
  fixStmts_eqWeighted_residualSummand r x 1 τ

/-! ### The bridge to R1CS -/

/-- The claim with the satisfying witness is in the zero-check's input language. -/
example : (x, (encodeMatrices M, good)) ∈ G.zeroCheckLanguage 2 :=
  (mem_zeroCheckLanguage_encodeMatrices F pp x M good).mpr (by decide)

/-- The claim with the failing witness is not in the zero-check's input language. -/
example : (x, (encodeMatrices M, bad)) ∉ G.zeroCheckLanguage 2 := fun h =>
  absurd ((mem_zeroCheckLanguage_encodeMatrices F pp x M bad).mp h) (by decide)

/-- The zero-check's input language over the residual is the R1CS language. -/
example : G.zeroCheckLanguage 2 = r1csLanguage F pp :=
  zeroCheckLanguage_residualSummand F pp

end Spartan.FirstSumcheckTest
