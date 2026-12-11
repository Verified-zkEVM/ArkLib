/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.ZeroCheck
import Mathlib.Algebra.Field.ZMod

/-!
# The zero-check round on two variables

These checks run the honest prover of `Sumcheck.Relative.Summand.zeroCheckRound` against its
verifier over `ZMod 17`, for plain Sum-check with degree bound `2` (`oracleSummand F 2`), with two
variables. The zero-check round draws the point `τ`. Two rounds of Sum-check over `G.eqWeighted`
then run on its output claim, one after the other, with the challenges `r = (2, 7)`.

* `g = x₀ (1 - x₀) + x₁ (x₁ - 1)` vanishes on the cube `{0, 1}²` and is not zero. With
  `τ = (3, 5)` the zero-check round outputs the claim with target `0`, scalar `1` and point `τ`,
  and the two rounds accept it. The final scalar is
  `eq(τ, r) = (3 · 2 + (1 - 3)(1 - 2)) · (5 · 7 + (1 - 5)(1 - 7)) = 8 · 59 = 8 · 8 = 13`, the
  final oracle holds `g(2, 7) = 2 - 4 + 49 - 7 = 40 = 6`, and the final claim is `13 · 6 = 10`.
  At `r`, `fixStmts` and `fixOracles` give the same scalar and oracle.
* `h = x₀ x₁` is nonzero at the one cube point `(1, 1)`, where it is `1`. The Sum-check claim of
  the zero-check round is `∑ y, eq(τ, y) h(y) = eq(τ, (1, 1)) = τ₀ τ₁`. With `τ = (3, 5)` this is
  `15`, not the target `0`, and the first Sum-check round rejects. With the root `τ = (0, 5)` it is
  `0`: this is the bad event of the zero-check round, and the rounds accept a false input claim.
  The final scalar is then `eq((0, 5), (2, 7)) = (0 · 2 + 1 · (1 - 2)) · 8 = -8 = 9`, and the final
  claim is `9 · h(2, 7) = 9 · 14 = 126 = 7`.

The values are computed by hand in `ZMod 17`. The last checks instantiate completeness and
round-by-round soundness of the zero-check round. With `k = 2`, the round's error `k / |F|` is
`2 / 17`.
-/

namespace Sumcheck.RelativeZeroCheckTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand

/-- The test field `ZMod 17`. -/
abbrev F := ZMod 17

/-- `17` is prime, which gives `ZMod 17` its field structure. -/
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The Boolean domain `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- Plain Sum-check over `F` with degree bound `2`: the oracle holds the summand. -/
abbrev G : Summand F 2 := oracleSummand F 2

/-- `g = x₀ (1 - x₀) + x₁ (x₁ - 1)`, which vanishes on `{0, 1}²` and is not zero. -/
def g : Input F 2 2 :=
  ⟨CMvPolynomial.X 0 * (1 - CMvPolynomial.X 0) + CMvPolynomial.X 1 * (CMvPolynomial.X 1 - 1),
    by decide +kernel⟩

/-- `h = x₀ x₁`, which is `1` at `(1, 1)` and `0` at the other points of `{0, 1}²`. -/
def h : Input F 2 2 :=
  ⟨CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of the zero-check round, which answers `τ`. -/
def tauChallenge (τ : Fin 2 → F) (c : ChallengeNode oracleRoles (zeroCheckProtocol F 2)) :
    Id (challengeSpec oracleRoles (zeroCheckProtocol F 2) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure τ
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The challenge handler of one Sum-check round over `G.eqWeighted`, with degree bound `3`,
which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocol F 3)) :
    Id (challengeSpec oracleRoles (roundProtocol F 3) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of the zero-check round against its verifier on the claim about the
oracle polynomial `p`, with the point `τ`. The result is the output claim about `G.eqWeighted`. -/
def runZeroCheckRound (p : Input F 2 2) (τ : Fin 2 → F) :
    Option ((F × G.eqWeighted.Stmt 2) × (G.eqWeighted.Oracle 2).Data) :=
  (simulateQ (coins + (⟨tauChallenge τ⟩ :
      QueryImpl (challengeSpec oracleRoles (zeroCheckProtocol F 2)) Id))
    ((Choreo.oracleReduction (G.zeroCheckRound 2)).runOutcome () p ())).2.2

/-- Run the honest prover of one Sum-check round over `G.eqWeighted` against its verifier on the
claim `(t, x)` with oracle data `o`, with challenge `r`. -/
def runRound (k : ℕ) (t : F) (x : G.eqWeighted.Stmt (k + 1))
    (o : (G.eqWeighted.Oracle (k + 1)).Data) (r : F) :
    Option ((F × G.eqWeighted.Stmt k) × (G.eqWeighted.Oracle k).Data) :=
  (simulateQ (coins + (⟨roundChallenge r⟩ :
      QueryImpl (challengeSpec oracleRoles (roundProtocol F 3)) Id))
    ((Choreo.oracleReduction (G.eqWeighted.round ![0, 1] k)).runOutcome (t, x) o ())).2.2

/-- Run the zero-check round with the point `τ`, then two Sum-check rounds over `G.eqWeighted`
on its output claim, with the challenges `2` and `7`. -/
def run (p : Input F 2 2) (τ : Fin 2 → F) :
    Option ((F × G.eqWeighted.Stmt 0) × (G.eqWeighted.Oracle 0).Data) :=
  match runZeroCheckRound p τ with
  | some ((t, x), o) =>
    match runRound 1 t x o 2 with
    | some ((t', x'), o') => runRound 0 t' x' o' 7
    | none => none
  | none => none

/-! ### A summand that vanishes on the cube -/

-- `g` vanishes at the four points of the cube and is `6` at `(2, 7)`.
/-- info: true -/
#guard_msgs in
#eval (List.all [![0, 0], ![1, 0], ![0, 1], ![1, 1]] fun y : Fin 2 → F => g.val.eval y == 0) &&
  g.val.eval ![2, 7] == 6

-- The zero-check round outputs the claim with target `0`, scalar `1` and point `τ = (3, 5)`, about
-- the input oracle.
/-- info: true -/
#guard_msgs in
#eval
  match runZeroCheckRound g ![3, 5] with
  | some ((t, ((), c, τ)), o) =>
    t == 0 && c == 1 && List.ofFn τ == [3, 5] && o.val.eval ![2, 7] == 6
  | none => false

-- The Sum-check rounds accept. The final scalar is `eq(τ, (2, 7)) = 13`, the final oracle holds
-- `g(2, 7) = 6`, and the final claim is `13 · 6 = 10`. At the challenges `(2, 7)`, `fixStmts`
-- gives the same scalar and `fixOracles` the same oracle value.
/-- info: true -/
#guard_msgs in
#eval
  let r : Fin 2 → F := ![2, 7]
  match run g ![3, 5] with
  | some ((claim, ((), c, _)), final) =>
    c == 13 && c == (CMvPolynomial.eqPolynomial (![3, 5] : Fin 2 → F)).eval r &&
      (G.eqWeighted.fixStmts r ((), 1, ![3, 5])).2.1 == c &&
      final.val.eval Fin.elim0 == 6 && ((G.fixOracles r).f g).val.eval Fin.elim0 == 6 &&
      claim == 10 && claim == c * g.val.eval r
  | none => false

/-! ### A summand that is nonzero at one point of the cube -/

-- The Sum-check claim `∑ y, eq(τ, y) h(y) = τ₀ τ₁` is `15` for `τ = (3, 5)` and `0` for the root
-- `τ = (0, 5)`.
/-- info: true -/
#guard_msgs in
#eval
  let sum (τ : Fin 2 → F) : F := ∑ y : Fin 2 → Fin 2,
    (CMvPolynomial.eqPolynomial τ).eval (D ∘ y) * h.val.eval (D ∘ y)
  sum ![3, 5] == 15 && sum ![0, 5] == 0

-- With `τ = (3, 5)` the zero-check round accepts, since it makes no check, and the first Sum-check
-- round rejects its output claim.
/-- info: true -/
#guard_msgs in
#eval (runZeroCheckRound h ![3, 5]).isSome && (run h ![3, 5]).isNone

-- With the root `τ = (0, 5)` the rounds accept the false input claim. The final scalar is
-- `eq((0, 5), (2, 7)) = 9`, and the final claim `9 · h(2, 7) = 7` is true.
/-- info: true -/
#guard_msgs in
#eval
  match run h ![0, 5] with
  | some ((claim, ((), c, _)), final) =>
    c == 9 && final.val.eval Fin.elim0 == 14 && claim == 7
  | none => false

/-! ### Security -/

/-- Perfect completeness of the zero-check round over `G`, with no prover state. -/
example (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (zeroCheckProtocol F 2))) :
    (Choreo.oracleReduction (G.zeroCheckRound 2)).completeness oracle
      (G.zeroCheckRelation (⊤ : (k : ℕ) → G.Stmt k → (G.Oracle k).Data → Unit → Prop) 2)
      (G.eqWeighted.relation ![0, 1] (fun k x o w => (⊤ : (k : ℕ) → G.Stmt k →
        (G.Oracle k).Data → Unit → Prop) k x.1 o w) 2) 0 :=
  G.zeroCheckRound_completeness 2 ⊤ oracle

/-- **Round-by-round soundness of the zero-check round over `G`** with error `2 / 17`. -/
theorem zeroCheckRound_rbrSoundness_two_div :
    (Choreo.oracleVerifier (G.zeroCheckRound 2)).rbrSoundness (G.zeroCheckLanguage 2)
      (G.eqWeighted.language ![0, 1] 2) ⟨zeroCheckDraw F 2⟩
      (fun _ => ((2 / 17 : ℝ≥0) : ℝ≥0∞)) := by
  have h := G.zeroCheckRound_rbrSoundness 2
  simp only [ZMod.card, Nat.cast_ofNat] at h
  exact h

end Sumcheck.RelativeZeroCheckTest
