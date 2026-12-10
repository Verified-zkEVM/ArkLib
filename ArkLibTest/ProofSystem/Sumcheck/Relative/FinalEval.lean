/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.FinalEval
import Mathlib.Algebra.Field.ZMod

/-!
# Relative Sum-check with the final check

These checks run the honest provers of `Sumcheck.Relative.Summand.FinalEval.checkedChain` and
`FinalEval.checkedZeroCheckChain` against their verifiers over `ZMod 17` and the Boolean domain
`{0, 1}`, with two variables, and run the verifier of `checkedChain` on a transcript of a cheating
prover. The polynomials are those of the combinator tests: `f = 1 + 2x₀ + 3x₁ + x₀x₁` takes the
values `1, 3, 4, 7` and `h = 2 + x₀ + 4x₁` the values `2, 3, 6, 7` at
`(0, 0), (1, 0), (0, 1), (1, 1)`.

* **Plain Sum-check** (`oracleSummand F 1` with the program `FinalEval.oracleSummand 1`). The sum
  of `f` is `1 + 3 + 4 + 7 = 15`. With the challenges `2` and `7`, the honest messages are
  `f(X, 0) + f(X, 1) = 5 + 5X` and `f(2, X) = 5 + 5X`, and the final claim is
  `f(2, 7) = 1 + 4 + 21 + 14 = 40 = 6`. The checked chain accepts `15` and rejects `14`.
* **A cheating prover.** For the false claim `16`, the prover sends `p₁ = 14 + 5X`, which sums to
  `14 + 19 = 33 = 16` over `{0, 1}`. At the challenge `2` the claim becomes `p₁(2) = 24 = 7`. The
  prover then sends `p₂ = 1 + 5X`, which sums to `1 + 6 = 7`. At the challenge `7` the final claim
  is `p₂(7) = 36 = 2`, while the final oracle holds `f(2, 7) = 6`. Both round checks pass: the chain
  without the final check accepts with the false final claim `2`, and the final check rejects it.
* **The product summand** (`FinalEval.mul`). The sum of `f · h` is
  `1 · 2 + 3 · 3 + 4 · 6 + 7 · 7 = 84 = 16`, and the final check multiplies the two oracle values
  `f(2, 7) = 6` and `h(2, 7) = 2 + 2 + 28 = 32 = 15`. The checked chain accepts `16` and rejects
  `15`.
* **A framed summand** (`FinalEval.frame`): plain Sum-check over `f` with the extra oracle `h`.
  The checked chain accepts `15` and rejects `14`. A logged run of its verifier on the honest
  transcript makes exactly one query, to `f` at the challenges `(2, 7)`, and no query to
  `h`.
* **The zero-check reduction** (`FinalEval.eqWeighted` over `oracleSummand F 2`), with the
  polynomials of the zero-check tests: `g = x₀ (1 - x₀) + x₁ (x₁ - 1)` vanishes on the cube, and
  `x₀ x₁` is `1` at `(1, 1)`. With `τ = (3, 5)` and the challenges `2` and `7`, the checked chain
  accepts `g`: the final check computes `eq(τ, (2, 7)) · g(2, 7) = 13 · 6 = 10`, the final claim.
  It rejects `x₀ x₁`. With the root `τ = (0, 5)` of the zero-check round, it accepts `x₀ x₁`: the
  final claim `9 · 14 = 7` is true, and the final check cannot catch the bad event of `τ`.

The values are computed by hand in `ZMod 17`. The last checks instantiate soundness. The soundness
error of the checked chain is `k · deg / |F| = 2 · 1 / 17 = 2 / 17`, and that of the checked
zero-check reduction is `2 / 17 + 2 · 3 / 17 = 8 / 17`, the errors without the final check.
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
def roundChallenge (deg : ℕ) (r : F) (c : ChallengeNode oracleRoles (roundProtocol F deg)) :
    Id (challengeSpec oracleRoles (roundProtocol F deg) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round chain over `S` followed by the final check, which
answers `2` and then `7`. The final check draws no challenge. -/
def checkedChallenges {deg : ℕ} (S : Summand F deg) (E : S.FinalEval) :
    QueryImpl (challengeSpec oracleRoles (E.checkedChain D 2).chain.protocol) Id where
  toFun := combineDraw oracleRoles (S.chain D 2).chain.protocol _
    (combineDraw oracleRoles (roundProtocol F deg) _ (roundChallenge deg 2) fun _ =>
      combineDraw oracleRoles (roundProtocol F deg) _ (roundChallenge deg 7) fun _ c =>
        nomatch c.val)
    fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest provers of the two-round chain over `S` followed by the final check against
their verifier on the claim with target `t`, statement `x` and oracle data `o`, with the
challenges `2` and `7`. -/
def runChecked {deg : ℕ} (S : Summand F deg) (E : S.FinalEval) (t : F) (x : S.Stmt 2)
    (o : (S.Oracle 2).Data) :=
  simulateQ (coins + checkedChallenges S E)
    (((E.checkedProvers D ⊤ 2).reduction (E.checkedChain D 2).compatibility).runOutcome
      (t, x) o ())

/-! ### Plain Sum-check -/

/-- Plain Sum-check over `F` with degree bound `1`: the oracle holds the summand. -/
abbrev S : Summand F 1 := oracleSummand F 1

/-- The final check of plain Sum-check: one query to the oracle at the empty point. -/
abbrev E : S.FinalEval := FinalEval.oracleSummand 1

-- The checked chain accepts the sum `15` and rejects `14`.
/-- info: true -/
#guard_msgs in
#eval (runChecked S E 15 () f).2.2.isSome && (runChecked S E 14 () f).2.2.isNone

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

-- Without the final check, the verifier accepts the cheating transcript for the false claim `16`.
-- Its final claim is `2`, and the final oracle holds `f(2, 7) = 6`: the final claim is false.
/-- info: true -/
#guard_msgs in
#eval
  match (S.chain D 2).verifier.decisionOn ((16, ()), f) ⟨cheat₁, (2 : F), cheat₂, (7 : F), ⟨⟩⟩ with
  | some ((claim, ()), final) => claim == 2 && final.val.eval Fin.elim0 == 6
  | none => false

-- With the final check, the verifier rejects the cheating transcript and accepts the honest
-- transcript for the true claim `15`.
/-- info: true -/
#guard_msgs in
#eval
  ((E.checkedChain D 2).verifier.decisionOn ((16, ()), f)
      ⟨cheat₁, (2 : F), cheat₂, (7 : F), ⟨⟩⟩).isNone &&
    ((E.checkedChain D 2).verifier.decisionOn ((15, ()), f)
      ⟨roundMessage 1 D f, (2 : F), roundMessage 1 D ((fixFirstVar (2 : F)).f f), (7 : F),
        ⟨⟩⟩).isSome

/-! ### The product and framed summands -/

/-- The product of two plain Sum-check summands with independent oracles. -/
abbrev Smul : Summand F 2 := S.mul S

/-- The final check of the product: one query to each oracle, and the product of the answers. -/
abbrev Emul : Smul.FinalEval := E.mul E

-- The checked chain over `f · h` accepts the sum `16` and rejects `15`.
/-- info: true -/
#guard_msgs in
#eval (runChecked Smul Emul 16 ((), ()) (f, h)).2.2.isSome &&
  (runChecked Smul Emul 15 ((), ()) (f, h)).2.2.isNone

-- The program of the product returns `f(2, 7) · h(2, 7) = 6 · 15 = 5` on the final oracles, with
-- no checks.
/-- info: true -/
#guard_msgs in
#eval
  let o : (Smul.Oracle 0).Data := ((fixFirstVar (7 : F)).f ((fixFirstVar (2 : F)).f f),
    (fixFirstVar (7 : F)).f ((fixFirstVar (2 : F)).f h))
  let out := Choreo.VerifierComp.eval (c := .base (Smul.Oracle 0)) o (Emul.eval ((), ()))
  out.1.isEmpty && out.2 == 5

/-- Plain Sum-check over `f` with the extra oracle `h`, which the summand does not read. -/
abbrev Sframe : Summand F 1 := S.frame Unit (input F 1 2)

/-- The final check of the framed summand: the query of `E` to the oracle of `S`. -/
abbrev Eframe : Sframe.FinalEval := E.frame Unit (input F 1 2)

-- The checked chain over the framed summand accepts the sum `15` of `f` and rejects `14`.
/-- info: true -/
#guard_msgs in
#eval (runChecked Sframe Eframe 15 ((), ()) (f, h)).2.2.isSome &&
  (runChecked Sframe Eframe 14 ((), ()) (f, h)).2.2.isNone

/-- The honest transcript of the checked chain over the framed summand on `f`, with challenges `2`
and `7`. The round messages are those of plain Sum-check, since the summand reads only `f`. -/
def framedTranscript : OracleTranscript (Eframe.checkedChain D 2).chain.protocol :=
  ⟨roundMessage 1 D f, (2 : F), roundMessage 1 D ((fixFirstVar (2 : F)).f f), (7 : F), ⟨⟩⟩

/-- Run the verifier of the checked chain over the framed summand on the claim `15` about `f` and
`h`, and log every query it makes to the input oracles: `.inl` for a query to `f` and `.inr` for a
query to the frame oracle `h`. The path bundle has no other oracles, since the round messages
are public. -/
def framedQueryLog : Option Unit × List ((F × F) ⊕ (F × F)) :=
  let tr := framedTranscript
  let data : (pathBundle (Sframe.Oracle 2) (Eframe.checkedChain D 2).chain.protocol
      (toView _ tr).path).Data :=
    ((f, h), viewMessages _ tr)
  let log : QueryImpl
      (pathBundle (Sframe.Oracle 2) (Eframe.checkedChain D 2).chain.protocol
        (toView _ tr).path).spec
      (StateM (List ((F × F) ⊕ (F × F)))) := ⟨fun q => do
    match q with
    | .inl (.inl x) => modify (· ++ [.inl (x 0, x 1)])
    | .inl (.inr x) => modify (· ++ [.inr (x 0, x 1)])
    | .inr q => nomatch q
    pure (OracleBundle.answer _ data q)⟩
  (simulateQ log ((Eframe.checkedChain D 2).verifier.verify (15, ((), ())) (toView _ tr)).run).run
    []

-- The verifier accepts with one query, to `f` at the challenges `(2, 7)`. It never reads the frame
-- oracle `h`.
/-- info: true -/
#guard_msgs in
#eval framedQueryLog.1.isSome && framedQueryLog.2 == [.inl (2, 7)]

/-! ### The zero-check reduction -/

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

/-- The challenge handler of the zero-check round, which answers `τ`. -/
def tauChallenge (τ : Fin 2 → F) (c : ChallengeNode oracleRoles (zeroCheckProtocol F 2)) :
    Id (challengeSpec oracleRoles (zeroCheckProtocol F 2) c) :=
  match c with
  | ⟨.inl _, _⟩ => pure τ
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The challenge handler of the zero-check chain followed by the final check, which answers `τ`,
then `2` and then `7`. -/
def zeroCheckChallenges (τ : Fin 2 → F) :
    QueryImpl (challengeSpec oracleRoles (EG.checkedZeroCheckChain 2).chain.protocol) Id where
  toFun := combineDraw oracleRoles (G.zeroCheckChain 2).chain.protocol _
    (combineDraw oracleRoles (zeroCheckProtocol F 2) _ (tauChallenge τ) fun _ =>
      combineDraw oracleRoles (roundProtocol F 3) _ (roundChallenge 3 2) fun _ =>
        combineDraw oracleRoles (roundProtocol F 3) _ (roundChallenge 3 7) fun _ c =>
          nomatch c.val)
    fun _ c => nomatch c.val

/-- Run the honest provers of the zero-check chain followed by the final check against their
verifier on the claim about the oracle polynomial `p`, with the point `τ` and the challenges `2`
and `7`. -/
def runZeroCheck (p : Input F 2 2) (τ : Fin 2 → F) :=
  simulateQ (coins + zeroCheckChallenges τ)
    (((EG.checkedZeroCheckProvers ⊤ 2).reduction
      (EG.checkedZeroCheckChain 2).compatibility).runOutcome () p ())

-- The checked zero-check accepts `g` with `τ = (3, 5)` and rejects `x₀ x₁`. With the root
-- `τ = (0, 5)` it accepts `x₀ x₁`.
/-- info: true -/
#guard_msgs in
#eval (runZeroCheck g ![3, 5]).2.2.isSome && (runZeroCheck corner ![3, 5]).2.2.isNone &&
  (runZeroCheck corner ![0, 5]).2.2.isSome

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

/-- **Soundness of plain Sum-check with the final check** with error `2 · 1 / 17 = 2 / 17`. -/
theorem checkedChain_soundness_two_div :
    (E.checkedChain D 2).verifier.soundness (.ofStateless ⟨(E.checkedChain D 2).chain.draw⟩)
      (S.language D 2) Set.univ ((2 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := E.checkedChain_soundness D 2
  rwa [ZMod.card, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    show ((2 : ℕ) : ℝ≥0) * (((1 : ℕ) : ℝ≥0) / ((17 : ℕ) : ℝ≥0)) = 2 / 17 by norm_num] at h

/-- **Soundness of the zero-check reduction with the final check** with error
`2 / 17 + 2 · 3 / 17 = 8 / 17`. -/
theorem checkedZeroCheckChain_soundness_eight_div :
    (EG.checkedZeroCheckChain 2).verifier.soundness
      (.ofStateless ⟨(EG.checkedZeroCheckChain 2).chain.draw⟩) (G.zeroCheckLanguage 2) Set.univ
      ((8 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := EG.checkedZeroCheckChain_soundness 2
  rwa [ZMod.card, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    show ((2 : ℕ) : ℝ≥0) / ((17 : ℕ) : ℝ≥0) + ((2 : ℕ) : ℝ≥0) * (((2 + 1 : ℕ) : ℝ≥0) /
      ((17 : ℕ) : ℝ≥0)) = 8 / 17 by norm_num] at h

end Sumcheck.RelativeFinalEvalTest
