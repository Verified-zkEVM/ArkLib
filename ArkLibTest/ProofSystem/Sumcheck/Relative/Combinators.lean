/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.Chain
import Mathlib.Algebra.Field.ZMod

/-!
# The `eq`-weighted and product summands

These checks run the honest provers of `Sumcheck.Relative.Summand.chain` against its verifier over
`ZMod 17` and the Boolean domain `{0, 1}`, for two summands built from plain Sum-check
(`oracleSummand F 1`):

* `Seq = (oracleSummand F 1).eqWeighted`, the summand `c · eq(τ, ·) · f` with the multilinear
  polynomial `f = 1 + 2x₀ + 3x₁ + x₀x₁` in the oracle, the scalar `c = 1` and the point
  `τ = (3, 5)`. Since `f` is multilinear, the sum `∑ y ∈ {0, 1}², eq(τ, y) f(y)` is `f(3, 5) = 3`.
  The chain accepts this target and rejects `4`. With the challenges `2` and `7`, the honest round
  messages have degree `2 = 1 + 1`, the degree bound of `Seq`. The final scalar is
  `eq(τ, (2, 7)) = 8 · 8 = 13`, which pins the scalar update of `fixStmt`, and the final claim is
  `13 · f(2, 7) = 13 · 6 = 10`. The view of the accepting run lists the challenges `(2, 7)`
  (`chainChallenges`), and at these challenges `fixStmts` and `fixOracles` give the run's output
  statement, with scalar `13`, and its output oracle, which holds `6`, as
  `output_chain_of_verifyWith_eq_some` states.
* `Smul = (oracleSummand F 1).mul (oracleSummand F 1)`, the product `f · h` of two oracles with
  `h = 2 + x₀ + 4x₁`. The sum of `f · h` over `{0, 1}²` is `16`. The chain accepts `16` and rejects
  `15`, and with the challenges `2` and `7` the final claim is `f(2, 7) · h(2, 7) = 6 · 15 = 5`.

The values come from the polynomials by hand, in `ZMod 17`. On the cube, `f` takes the values
`1, 3, 4, 7` and `h` the values `2, 3, 6, 7` at `(0, 0), (1, 0), (0, 1), (1, 1)`. The weights are
`eq(τ, (2, 7)) = (3 · 2 + (1 - 3)(1 - 2)) · (5 · 7 + (1 - 5)(1 - 7)) = 8 · 59 = 8 · 8`.
-/

namespace Sumcheck.RelativeCombinatorsTest

open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand

/-- The test field `ZMod 17`. -/
abbrev F := ZMod 17

/-- `17` is prime, which gives `ZMod 17` its field structure. -/
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The Boolean domain `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- The multilinear polynomial `f = 1 + 2x₀ + 3x₁ + x₀x₁`. -/
def f : Input F 1 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The multilinear polynomial `h = 2 + x₀ + 4x₁`. -/
def h : Input F 1 2 :=
  ⟨CMvPolynomial.C 2 + CMvPolynomial.X 0 + CMvPolynomial.C 4 * CMvPolynomial.X 1,
    by decide +kernel⟩

/-- The challenge handler of one round with degree bound `2`, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocol F 2)) :
    Id (challengeSpec oracleRoles (roundProtocol F 2) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-! ### The `eq`-weighted summand -/

/-- Plain Sum-check over `F` weighted by `c · eq(τ, ·)`, with degree bound `1 + 1`. -/
abbrev Seq : Summand F 2 := (oracleSummand F 1).eqWeighted

/-- The point `τ = (3, 5)`. -/
def τ : Fin 2 → F := ![3, 5]

/-- The challenge handler of the two-round chain over `Seq`, which answers `2` and then `7`. -/
def eqChallenges : QueryImpl (challengeSpec oracleRoles (Seq.chain D 2).chain.protocol) Id where
  toFun := combineDraw oracleRoles (roundProtocol F 2) _ (roundChallenge 2) fun _ =>
    combineDraw oracleRoles (roundProtocol F 2) _ (roundChallenge 7) fun _ c => nomatch c.val

/-- Run the honest provers of the two-round chain over `Seq` against its verifier on the claim
with target `t`, scalar `1`, point `τ` and oracle polynomial `f`, with challenges `2` and `7`. -/
def runEq (t : F) :=
  simulateQ (coins + eqChallenges)
    (((Seq.provers D ⊤ 2).reduction (Seq.chain D 2).compatibility).runOutcome
      (t, ((), 1, τ)) f ())

/-- The target `∑ y ∈ {0, 1}², eq(τ, y) f(y)`, computed from `CMvPolynomial.eqPolynomial`. -/
def eqTarget : F :=
  ∑ y : Fin 2 → Fin 2, (CMvPolynomial.eqPolynomial τ).eval (D ∘ y) * f.val.eval (D ∘ y)

-- The target is `f(τ) = f(3, 5) = 3`, since `f` is multilinear.
/-- info: true -/
#guard_msgs in
#eval eqTarget == 3 && eqTarget == f.val.eval τ

-- The chain accepts the target `3`. The final scalar is `eq(τ, (2, 7)) = 13`, the product of the
-- factors `τ i * r i + (1 - τ i) * (1 - r i)`, and the final claim is `13 · f(2, 7) = 10`.
/-- info: true -/
#guard_msgs in
#eval
  match (runEq eqTarget).2.2 with
  | some ((claim, ((), c, _)), final) =>
    c == 13 && c == (CMvPolynomial.eqPolynomial τ).eval ![2, 7] &&
      c == ∏ i, (τ i * ![2, 7] i + (1 - τ i) * (1 - ![2, 7] i)) &&
      final.val.eval Fin.elim0 == 6 && claim == 10 && claim == c * f.val.eval ![2, 7]
  | none => false

-- The view of the accepting run lists the challenges `(2, 7)` in draw order
-- (`chainChallenges`). At these challenges, `fixStmts` gives the run's output statement, with the
-- scalar `eq(τ, (2, 7)) = 13`, and `fixOracles` gives its output oracle, which holds `f(2, 7) = 6`.
/-- info: true -/
#guard_msgs in
#eval
  let run := runEq eqTarget
  let r := Seq.chainChallenges D 2 (toView _ run.1)
  List.ofFn r == [2, 7] &&
    match run.2.2 with
    | some ((_, ((), c, _)), final) =>
      let ((), c', _) := Seq.fixStmts r ((), 1, τ)
      c == 13 && c' == 13 &&
        final.val.eval Fin.elim0 == 6 &&
        ((Seq.fixOracles r).f f).val.eval Fin.elim0 == 6
    | none => false

-- The chain rejects the wrong target `4`.
/-- info: true -/
#guard_msgs in
#eval (runEq 4).2.2.isNone

-- Both honest round messages have degree `2`: the product of `eq(τ, ·)` and `f` has degree
-- `1 + 1` in each variable, which `Message F 2` admits and `Message F 1` does not.
/-- info: true -/
#guard_msgs in
#eval
  let x₀ : Seq.Stmt 2 := ((), 1, τ)
  let m₀ := roundMessage 2 D (Seq.poly x₀ f)
  let m₁ := roundMessage 2 D (Seq.poly (Seq.fixStmt 2 x₀) ((Seq.fixOracle 2).f f))
  m₀.val.natDegree == 2 && m₁.val.natDegree == 2

-- This example pins an elaboration contract: the chain theorem and the `eqWeighted` scalar
-- theorem compose at the abbreviation `Seq`, where a direct `rw` does not find its pattern.
/-- **The output scalar of the chain over `Seq`.** On every accepted run from the scalar `1` and
the point `τ`, the output scalar is `eq(τ, r)` for the challenges `r` of the view
(`output_chain_of_verifyWith_eq_some`, `eqWeighted_fixStmts_eq_eval`). -/
example {t : F} {v : ViewTranscript (Seq.chain D 2).chain.protocol}
    {data : (pathBundle (Seq.Oracle 2) (Seq.chain D 2).chain.protocol v.path).Data}
    {out : F × Seq.Stmt 0}
    (h : (Seq.chain D 2).verifier.verifyWith (t, ((), 1, τ)) v data = some out) :
    out.2.2.1 = (CMvPolynomial.eqPolynomial τ).eval (Seq.chainChallenges D 2 v) := by
  have hout := congrArg (fun o => o.1.2.2.1) (Seq.output_chain_of_verifyWith_eq_some D h)
  exact hout.trans ((congrArg (fun y => y.2.1)
    (eqWeighted_fixStmts_eq_eval (oracleSummand F 1) _ () 1 τ)).trans (one_mul _))

/-! ### The product summand -/

/-- The product of two plain Sum-check summands with independent oracles. -/
abbrev Smul : Summand F 2 := (oracleSummand F 1).mul (oracleSummand F 1)

/-- The challenge handler of the two-round chain over `Smul`, which answers `2` and then `7`. -/
def mulChallenges : QueryImpl (challengeSpec oracleRoles (Smul.chain D 2).chain.protocol) Id where
  toFun := combineDraw oracleRoles (roundProtocol F 2) _ (roundChallenge 2) fun _ =>
    combineDraw oracleRoles (roundProtocol F 2) _ (roundChallenge 7) fun _ c => nomatch c.val

/-- Run the honest provers of the two-round chain over `Smul` against its verifier on the claim
with target `t` about the oracles `f` and `h`, with challenges `2` and `7`. -/
def runMul (t : F) :=
  simulateQ (coins + mulChallenges)
    (((Smul.provers D ⊤ 2).reduction (Smul.chain D 2).compatibility).runOutcome
      (t, ((), ())) (f, h) ())

-- The chain accepts the target `16`, and the final claim is `f(2, 7) · h(2, 7) = 6 · 15 = 5`. The
-- final oracles hold the two constants `6` and `15`.
/-- info: true -/
#guard_msgs in
#eval
  match (runMul 16).2.2 with
  | some ((claim, _), (f', h')) =>
    claim == 5 && f'.val.eval Fin.elim0 == 6 && h'.val.eval Fin.elim0 == 15
  | none => false

-- The chain rejects the wrong target `15`.
/-- info: true -/
#guard_msgs in
#eval (runMul 15).2.2.isNone

-- The honest first message has degree `2 = 1 + 1`.
/-- info: true -/
#guard_msgs in
#eval (roundMessage 2 D (Smul.poly ((), ()) (f, h))).val.natDegree == 2

end Sumcheck.RelativeCombinatorsTest
