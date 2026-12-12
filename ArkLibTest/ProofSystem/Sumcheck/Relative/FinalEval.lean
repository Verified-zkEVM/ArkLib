/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.FinalEval
import ArkLib.ProofSystem.Sumcheck.Relative.ZeroCheck
import Mathlib.Algebra.Field.ZMod

/-!
# The final check of relative Sum-check

These checks run two rounds of `Sumcheck.Relative.Summand.round`, one after the other, and then
the final check `Sumcheck.Relative.Summand.FinalEval.finalCheck` on the output claim, over
`ZMod 17` and the Boolean domain `{0, 1}`. They also run the verifiers on the transcript of a
cheating prover. The polynomials are those of the combinator tests: `f = 1 + 2x₀ + 3x₁ + x₀x₁`
takes the values `1, 3, 4, 7` and `h = 2 + x₀ + 4x₁` the values `2, 3, 6, 7` at
`(0, 0), (1, 0), (0, 1), (1, 1)`.

* **Plain Sum-check** (`oracleSummand F 1` with the program `FinalEval.oracleSummand 1`). The sum
  of `f` is `1 + 3 + 4 + 7 = 15`. With the challenges `2` and `7`, the honest messages are
  `f(X, 0) + f(X, 1) = 5 + 5X` and `f(2, X) = 5 + 5X`, and the final claim is
  `f(2, 7) = 1 + 4 + 21 + 14 = 40 = 6`. The rounds with the final check accept `15` and reject
  `14`.
* **A cheating prover.** For the false claim `16`, the prover sends `p₁ = 14 + 5X`, which sums to
  `14 + 19 = 33 = 16` over `{0, 1}`. At the challenge `2` the claim becomes `p₁(2) = 24 = 7`. The
  prover then sends `p₂ = 1 + 5X`, which sums to `1 + 6 = 7`. At the challenge `7` the final claim
  is `p₂(7) = 36 = 2`, while the final oracle holds `f(2, 7) = 6`. Both round checks pass, and the
  final check rejects the false final claim `2`.
* **The product summand** (`FinalEval.mul`). The sum of `f · h` is
  `1 · 2 + 3 · 3 + 4 · 6 + 7 · 7 = 84 = 16`, and the final check multiplies the two oracle values
  `f(2, 7) = 6` and `h(2, 7) = 2 + 2 + 28 = 32 = 15`. The rounds with the final check accept `16`
  and reject `15`. A logged run of the final check's verifier makes exactly two queries, one to
  each oracle, at the empty point.
* **The zero-check with its final check** (`FinalEval.eqWeighted` over `oracleSummand F 2`), with
  the polynomials of the zero-check tests: `g = x₀ (1 - x₀) + x₁ (x₁ - 1)` vanishes on the cube, and
  `x₀ x₁` is `1` at `(1, 1)`. With `τ = (3, 5)` and the challenges `2` and `7`, `drawEqPoint`,
  the two rounds and the final check accept `g`: the final check computes
  `eq(τ, (2, 7)) · g(2, 7) = 13 · 6 = 10`, the final claim. They reject `x₀ x₁`. With
  `τ = (0, 5)`, a root of the multilinear extension `τ₀ τ₁` of the cube values of `x₀ x₁`, they
  accept `x₀ x₁`: the final claim `9 · 14 = 7` is true,
  and the final check cannot catch the bad event of `τ`.

The values are computed by hand in `ZMod 17`. The last checks instantiate completeness and
soundness of the final check, with error `0`.
-/

namespace Sumcheck.RelativeFinalEvalTest

open scoped ENNReal NNReal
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

/-- The challenge handler of one round with degree bound `deg`, which answers `r`. -/
def roundChallenge (deg : ℕ) (r : F) (c : ChallengeNode oracleRoles (roundProtocolSpec F deg)) :
    Id (challengeSpec oracleRoles (roundProtocolSpec F deg) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of one round over `S` against its verifier on the claim `(t, x)` with
oracle data `o`, with challenge `r`. The result is the output claim, or `none` on rejection. -/
def runRound {deg : ℕ} (S : Summand F deg) (k : ℕ) (t : F) (x : S.Stmt (k + 1))
    (o : (S.Oracle (k + 1)).Data) (r : F) : Option ((F × S.Stmt k) × (S.Oracle k).Data) :=
  (simulateQ (coins + (⟨roundChallenge deg r⟩ :
      QueryImpl (challengeSpec oracleRoles (roundProtocolSpec F deg)) Id))
    ((Choreo.oracleReduction (S.round D k)).runOutcome (t, x) o ())).2.2

/-- Run the honest prover of the final check of `E` against its verifier on the final claim
`(t, x)` with oracle data `o`. The result is `true` when the verifier accepts. -/
def runFinalCheck {deg : ℕ} {S : Summand F deg} (E : S.FinalEval) (t : F) (x : S.Stmt 0)
    (o : (S.Oracle 0).Data) : Bool :=
  (simulateQ (coins + (⟨fun c => c.val.elim⟩ :
      QueryImpl (challengeSpec oracleRoles OracleProtocolSpec.done) Id))
    ((Choreo.oracleReduction E.finalCheck).runOutcome (t, x) o ())).2.2.isSome

/-- Run two rounds over `S` from the claim `(t, x)` with oracle data `o`, with the challenges `2`
and `7`, and then the final check of `E` on the output claim. -/
def runChecked {deg : ℕ} {S : Summand F deg} (E : S.FinalEval) (t : F) (x : S.Stmt 2)
    (o : (S.Oracle 2).Data) : Bool :=
  match runRound S 1 t x o 2 with
  | some ((t', x'), o') =>
    match runRound S 0 t' x' o' 7 with
    | some ((t'', x''), o'') => runFinalCheck E t'' x'' o''
    | none => false
  | none => false

/-! ### Plain Sum-check -/

/-- Plain Sum-check over `F` with degree bound `1`: the oracle holds the summand. -/
abbrev S : Summand F 1 := oracleSummand F 1

/-- The final check of plain Sum-check: one query to the oracle at the empty point. -/
abbrev E : S.FinalEval := FinalEval.oracleSummand 1

-- The rounds with the final check accept the sum `15` and reject `14`.
/-- info: true -/
#guard_msgs in
#eval runChecked E 15 () f && !runChecked E 14 () f

-- The final check alone accepts a final claim exactly when the oracle holds the target:
-- `decisionOn_finalCheck` with the constant `6`.
/-- info: true -/
#guard_msgs in
#eval
  let six : Input F 1 0 := ⟨CMvPolynomial.C 6, by decide +kernel⟩
  ((Choreo.oracleVerifier E.finalCheck).decisionOn ((6, ()), six) ⟨⟩).isSome &&
    ((Choreo.oracleVerifier E.finalCheck).decisionOn ((5, ()), six) ⟨⟩).isNone

/-- The honest first message `5 + 5X`. -/
def honest₁ : Sumcheck.Impl.Representation.Message F 1 :=
  ⟨CompPoly.CPolynomial.C 5 + CompPoly.CPolynomial.C 5 * CompPoly.CPolynomial.X,
    by decide +kernel⟩

/-- The cheating first message `14 + 5X`, which sums to the false claim `16` over `{0, 1}`. -/
def cheat₁ : Sumcheck.Impl.Representation.Message F 1 :=
  ⟨CompPoly.CPolynomial.C 14 + CompPoly.CPolynomial.C 5 * CompPoly.CPolynomial.X,
    by decide +kernel⟩

/-- The cheating second message `1 + 5X`, which sums to `p₁(2) = 7` over `{0, 1}`. -/
def cheat₂ : Sumcheck.Impl.Representation.Message F 1 :=
  ⟨CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.C 5 * CompPoly.CPolynomial.X,
    by decide +kernel⟩

-- The honest messages are `5 + 5X` in both rounds, and the cheating messages take the values
-- computed by hand: `p₁(0) + p₁(1) = 16`, `p₁(2) = 7`, `p₂(0) + p₂(1) = 7` and `p₂(7) = 2`.
/-- info: true -/
#guard_msgs in
#eval
  let m₀ := roundMessage 1 D f
  let m₁ := roundMessage 1 D ((fixFirstVar (2 : F)).f f)
  let agree (p q : Sumcheck.Impl.Representation.Message F 1) : Bool :=
    p.val.eval 0 == q.val.eval 0 && p.val.eval 1 == q.val.eval 1
  agree m₀ honest₁ && agree m₁ honest₁ &&
    cheat₁.val.eval 0 + cheat₁.val.eval 1 == 16 && cheat₁.val.eval 2 == 7 &&
    cheat₂.val.eval 0 + cheat₂.val.eval 1 == 7 && cheat₂.val.eval 7 == 2

-- The verifiers of the two rounds accept the cheating transcript for the false claim `16`. Its
-- final claim is `2`, and the final oracle holds `f(2, 7) = 6`: the final claim is false, and the
-- final check rejects it.
/-- info: true -/
#guard_msgs in
#eval
  match (Choreo.oracleVerifier (S.round D 1)).decisionOn ((16, ()), f) ⟨cheat₁, (2 : F), ⟨⟩⟩ with
  | some ((t₁, ()), f₁) =>
    match (Choreo.oracleVerifier (S.round D 0)).decisionOn ((t₁, ()), f₁)
        ⟨cheat₂, (7 : F), ⟨⟩⟩ with
    | some ((claim, ()), final) =>
      t₁ == 7 && claim == 2 && final.val.eval Fin.elim0 == 6 &&
        ((Choreo.oracleVerifier E.finalCheck).decisionOn ((claim, ()), final) ⟨⟩).isNone
    | none => false
  | none => false

/-! ### The product summand -/

/-- The product of two plain Sum-check summands with independent oracles. -/
abbrev Smul : Summand F 2 := S.mul S

/-- The final check of the product: one query to each oracle, and the product of the answers. -/
abbrev Emul : Smul.FinalEval := E.mul E

-- The rounds over `f · h` with the final check accept the sum `16` and reject `15`.
/-- info: true -/
#guard_msgs in
#eval runChecked Emul 16 ((), ()) (f, h) && !runChecked Emul 15 ((), ()) (f, h)

/-- The final oracles of the rounds over `f · h` with the challenges `2` and `7`. -/
def mulFinal : (Smul.Oracle 0).Data :=
  ((fixFirstVar (7 : F)).f ((fixFirstVar (2 : F)).f f),
    (fixFirstVar (7 : F)).f ((fixFirstVar (2 : F)).f h))

-- The program of the product returns `f(2, 7) · h(2, 7) = 6 · 15 = 5` on the final oracles, with
-- no checks.
/-- info: true -/
#guard_msgs in
#eval
  let out := Choreo.VerifierComp.eval (c := .base (Smul.Oracle 0)) mulFinal (Emul.eval ((), ()))
  out.1.isEmpty && out.2 == 5

/-- Run the verifier of the final check of the product on the final claim `5` about `mulFinal`,
and log every query it makes to the input oracles: `.inl` for a query to the first oracle and
`.inr` for a query to the second. The path bundle has no other oracles, since the protocol has no
moves. -/
def mulQueryLog : Option Unit × List (Unit ⊕ Unit) :=
  let tr : OracleTranscript OracleProtocolSpec.done := ⟨⟩
  let data : (pathBundle (Smul.Oracle 0) OracleProtocolSpec.done (toView _ tr).path).Data :=
    (mulFinal, viewMessages _ tr)
  let log : QueryImpl (pathBundle (Smul.Oracle 0) OracleProtocolSpec.done (toView _ tr).path).spec
      (StateM (List (Unit ⊕ Unit))) := ⟨fun q => do
    match q with
    | .inl (.inl _) => modify (· ++ [.inl ()])
    | .inl (.inr _) => modify (· ++ [.inr ()])
    | .inr q => nomatch q
    pure (OracleBundle.answer _ data q)⟩
  (simulateQ log
    ((Choreo.oracleVerifier Emul.finalCheck).verify (5, ((), ())) (toView _ tr)).run).run []

-- The verifier accepts with two queries, one to each oracle.
/-- info: true -/
#guard_msgs in
#eval mulQueryLog.1.isSome && mulQueryLog.2 == [.inl (), .inr ()]

/-! ### The zero-check with its final check -/

/-- Plain Sum-check over `F` with degree bound `2`. -/
abbrev G : Summand F 2 := oracleSummand F 2

/-- The final check of plain Sum-check with degree bound `2`. -/
abbrev EG : G.FinalEval := FinalEval.oracleSummand 2

/-- `g = x₀ (1 - x₀) + x₁ (x₁ - 1)`, which vanishes on `{0, 1}²` and is not zero. -/
def g : Input F 2 2 :=
  ⟨CMvPolynomial.X 0 * (1 - CMvPolynomial.X 0) + CMvPolynomial.X 1 * (CMvPolynomial.X 1 - 1),
    by decide +kernel⟩

/-- `x₀ x₁`, which is `1` at `(1, 1)` and `0` at the other points of `{0, 1}²`. -/
def corner : Input F 2 2 :=
  ⟨CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of `drawEqPoint`, which answers `τ`. -/
def tauChallenge (τ : Fin 2 → F) (c : ChallengeNode oracleRoles (eqPointProtocolSpec F 2)) :
    Id (challengeSpec oracleRoles (eqPointProtocolSpec F 2) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure τ
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- Run `drawEqPoint` on the claim about the oracle polynomial `p` with the point `τ`, then
two Sum-check rounds over `G.eqWeighted` with the challenges `2` and `7`, and then the final check
of `EG.eqWeighted`. -/
def runZeroCheck (p : Input F 2 2) (τ : Fin 2 → F) : Bool :=
  match (simulateQ (coins + (⟨tauChallenge τ⟩ :
      QueryImpl (challengeSpec oracleRoles (eqPointProtocolSpec F 2)) Id))
    ((Choreo.oracleReduction (G.drawEqPoint 2)).runOutcome () p ())).2.2 with
  | some ((t, x), o) => runChecked EG.eqWeighted t x o
  | none => false

-- The checked zero-check accepts `g` with `τ = (3, 5)` and rejects `x₀ x₁`. With the root
-- `τ = (0, 5)` it accepts `x₀ x₁`.
/-- info: true -/
#guard_msgs in
#eval runZeroCheck g ![3, 5] && !runZeroCheck corner ![3, 5] && runZeroCheck corner ![0, 5]

-- The program of `G.eqWeighted` returns `c · g(2, 7) = 13 · 6 = 10` on the final claim of the
-- accepting run, with the scalar `c = eq(τ, (2, 7)) = 13`, and makes no checks.
/-- info: true -/
#guard_msgs in
#eval
  let final : Input F 2 0 := (fixFirstVar (7 : F)).f ((fixFirstVar (2 : F)).f g)
  let out := Choreo.VerifierComp.eval (c := .base (G.Oracle 0)) final
    (EG.eqWeighted.eval ((), 13, Fin.elim0))
  out.1.isEmpty && out.2 == 10

/-! ### Security -/

/-- Perfect completeness of the final check of plain Sum-check, with no prover state. -/
example (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles OracleProtocolSpec.done)) :
    (Choreo.oracleReduction E.finalCheck).completeness oracle
      (S.relation D (⊤ : (k : ℕ) → S.Stmt k → (S.Oracle k).Data → Unit → Prop) 0) Set.univ 0 :=
  E.finalCheck_completeness D ⊤ oracle

/-- Soundness of the final check of plain Sum-check, with error `0`. -/
example :
    (Choreo.oracleVerifier E.finalCheck).soundness (.ofStateless ⟨FinalEval.finalCheckDraw⟩)
      (S.language D 0) Set.univ 0 :=
  E.finalCheck_soundness D

end Sumcheck.RelativeFinalEvalTest
