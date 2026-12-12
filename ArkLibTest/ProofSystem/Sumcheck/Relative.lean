/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.Loop
import ArkLibTest.ProofSystem.Sumcheck.Relative.BindingOrder
import ArkLibTest.ProofSystem.Sumcheck.Relative.Challenge
import ArkLibTest.ProofSystem.Sumcheck.Relative.CodecEvals
import ArkLibTest.ProofSystem.Sumcheck.Relative.Weighted
import Mathlib.Algebra.Field.ZMod

/-!
# Relative Sum-check on a two-variable polynomial

These checks run the honest provers of `Sumcheck.Relative.Summand.round` and
`Sumcheck.Relative.Summand.sumcheck` over the oracle summand `oracleSummand` against their verifiers
over `ZMod 7`, on `f = 1 + 2x₀ + 3x₁ + x₀x₁` and the domain `{0, 1}`, where `∑ f = 1`. With the
challenges `3` and `5`, the honest messages are `5 + 5X` and `6X`, and the final claim is
`f(3, 5) = 2`. The rounds send these messages in the clear, and the verifier evaluates them itself.
A query to the final oracle of the loop makes one query to `f`, at `(3, 5)`. Over
`(oracleSummand F 1).recordChallenges`, the final statement lists the challenges `[3, 5]`. Over a
summand whose statement is the public polynomial `f`, the final statement is the constant `2`.

A mixed summand reads both inputs: its statement is a public scale `s`, its oracle holds `f`, and
its polynomial is `s · f`. With `s = 2` the claim `2 · 1 = 2` holds, and the final claim is
`2 · f(3, 5) = 4`. The same target `2` fails with the scale `1` or with the zero oracle polynomial.

A second group of checks uses the domain `[0, 0]`, which lists the point `0` twice. The constant
`1` then sums to `2`, and the honest round accepts `2` and rejects `1`. A cheating prover with the
false claim `2` about the zero polynomial sends `X + 1`, which passes the round's check. The loop
does not check its final claim: it returns the claim `r + 1` about the zero constant for every
challenge `r`, and that claim is true only at `r = 6`, one challenge in seven.
-/

namespace Sumcheck.RelativeTest

open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The evaluation domain `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- Plain Sum-check over `F` with degree bound `1`: the oracle holds the summand. -/
abbrev S : Summand F 1 := oracleSummand F 1

/-- The polynomial `1 + 2x₀ + 3x₁ + x₀x₁`, with sum `1` over `{0, 1}²`. -/
def f : Input F 1 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of one round, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocolSpec F 1)) :
    Id (challengeSpec oracleRoles (roundProtocolSpec F 1) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round loop, which answers `r₀` and then `r₁`. -/
def loopChallenges (r₀ r₁ : F) :
    QueryImpl (challengeSpec oracleRoles (sumcheckProtocolSpec F 1 2)) Id where
  toFun := combineDraw oracleRoles (roundProtocolSpec F 1) _ (roundChallenge r₀) fun _ =>
    combineDraw oracleRoles (roundProtocolSpec F 1) _ (roundChallenge r₁) fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of one round against its verifier on the claim `t` about `f`, with
challenge `r`. -/
def runRound (t r : F) :=
  simulateQ (coins + (⟨roundChallenge r⟩ :
      QueryImpl (challengeSpec oracleRoles (roundProtocolSpec F 1)) Id))
    ((Choreo.oracleReduction (S.round D 1)).runOutcome (t, ()) f ())

/-- Run the honest prover of the two-round loop against its verifier on the claim `t` about `f`,
with challenges `3` and `5`. -/
def runLoop (t : F) :=
  simulateQ (coins + loopChallenges 3 5)
    ((Choreo.oracleReduction (S.sumcheck D 2)).runOutcome (t, ()) f ())

/-! ### One round -/

-- The honest prover sends `5 + 5X` and the round accepts with the claim `6` about
-- `f(3, ·)`, whose sum over `{0, 1}` is `6`.
/-- info: true -/
#guard_msgs in
#eval
  match (runRound 1 3).2.2 with
  | some ((claim, ()), next) =>
    claim == 6 && (∑ y : Fin 2, next.val.eval ![D y]) == claim
  | none => false

-- The round rejects the wrong claim `2`.
/-- info: true -/
#guard_msgs in
#eval (runRound 2 3).2.2.isNone

/-! ### Two rounds -/

-- The loop accepts, and the final claim is `f(3, 5) = 2`, the value of the final oracle.
/-- info: true -/
#guard_msgs in
#eval
  match (runLoop 1).2.2 with
  | some ((claim, ()), final) =>
    claim == 2 && claim == f.val.eval ![3, 5] && final.val.eval Fin.elim0 == claim
  | none => false

-- The loop rejects the wrong claim `2`.
/-- info: true -/
#guard_msgs in
#eval (runLoop 2).2.2.isNone

-- The loop rejects a second message whose sum over `{0, 1}` is not the first round's claim.
/-- info: true -/
#guard_msgs in
#eval ((Choreo.oracleVerifier (S.sumcheck D 2)).decisionOn ((1, ()), f)
  ⟨roundMessage 1 D f, (3 : F), roundMessage 1 D f, (5 : F), ⟨⟩⟩).isNone

/-! ### Queries of the final oracle -/

/-- The honest transcript of the two-round loop on `f`, with challenges `3` and `5`. -/
def honestTranscript : OracleTranscript (sumcheckProtocolSpec F 1 2) :=
  ⟨roundMessage 1 D f, (3 : F), roundMessage 1 D ((fixFirstVar (3 : F)).f f), (5 : F), ⟨⟩⟩

/-- Answer one query to the final oracle of the loop from `f`, and log every query it makes to
the input oracle. Since the round messages are public, the path bundle has no other oracles. -/
def finalQueryLog : F × List (F × F) :=
  let tr := honestTranscript
  let data : (pathBundle (input F 1 2) (sumcheckProtocolSpec F 1 2) (toView _ tr).path).Data :=
    (f, viewMessages _ tr)
  let log : QueryImpl
      (pathBundle (input F 1 2) (sumcheckProtocolSpec F 1 2) (toView _ tr).path).spec
      (StateM (List (F × F))) := ⟨fun q => do
    match q with
    | .inl x => modify (· ++ [(x 0, x 1)])
    | .inr q => nomatch q
    pure (OracleBundle.answer _ data q)⟩
  (simulateQ log
    (((Choreo.oracleVerifier (S.sumcheck D 2)).outputMap (1, ()) (toView _ tr)).impl Fin.elim0)).run
    []

-- The final oracle answers `f(3, 5) = 2` with one query, to the input oracle at `(3, 5)`.
/-- info: true -/
#guard_msgs in
#eval finalQueryLog == (2, [(3, 5)])

/-! ### Recorded challenges -/

/-- Plain Sum-check with the challenges recorded in the statement. -/
abbrev Srec : Summand F 1 := S.recordChallenges

/-- The challenge handler of the two-round loop over `Srec`, which answers `3` and then `5`. -/
def recChallenges : QueryImpl (challengeSpec oracleRoles (sumcheckProtocolSpec F 1 2)) Id where
  toFun := combineDraw oracleRoles (roundProtocolSpec F 1) _ (roundChallenge 3) fun _ =>
    combineDraw oracleRoles (roundProtocolSpec F 1) _ (roundChallenge 5) fun _ c => nomatch c.val

-- Starting from the empty list, the final statement lists the challenges `[3, 5]` in the order
-- they were drawn, and the final claim is `f(3, 5) = 2`.
/-- info: true -/
#guard_msgs in
#eval
  match (simulateQ (coins + recChallenges)
      ((Choreo.oracleReduction (Srec.sumcheck D 2)).runOutcome (1, ((), [])) f ())).2.2 with
  | some ((claim, (), point), _) => claim == 2 && point == [3, 5]
  | none => false

/-! ### A public summand -/

/-- Sum-check over a public polynomial: the statement holds the summand, which the verifier reads
in the clear, and there are no oracles. Fixing the first variable changes the statement and leaves
the oracles alone. The honest round polynomial therefore depends on the statement. -/
def publicSummand : Summand F 1 where
  Stmt k := Input F 1 k
  Oracle _ := OracleBundle.empty
  poly p _ := p
  fixStmt r p := (fixFirstVar r).f p
  fixOracle _ := OracleMap.id _
  poly_fix _ _ _ := rfl

/-- The challenge handler of the two-round loop over `publicSummand`, which answers `3` and then
`5`. -/
def pubChallenges : QueryImpl (challengeSpec oracleRoles (sumcheckProtocolSpec F 1 2)) Id where
  toFun := combineDraw oracleRoles (roundProtocolSpec F 1) _ (roundChallenge 3) fun _ =>
    combineDraw oracleRoles (roundProtocolSpec F 1) _ (roundChallenge 5) fun _ c => nomatch c.val

-- With `f` public, the final statement is the constant polynomial `f(3, 5) = 2`, and the final
-- claim is `2`.
/-- info: true -/
#guard_msgs in
#eval
  match (simulateQ (coins + pubChallenges)
      ((Choreo.oracleReduction (publicSummand.sumcheck D 2)).runOutcome (1, f) () ())).2.2 with
  | some ((claim, last), ()) => claim == 2 && last.val.eval Fin.elim0 == 2
  | none => false

/-! ### A summand that reads the statement and the oracle -/

/-- The move to Mathlib polynomials sends `C s * p` to `C s * p`. -/
theorem fromCMvPolynomial_C_mul {k : ℕ} (s : F) (p : CMvPolynomial k F) :
    CPoly.fromCMvPolynomial (CMvPolynomial.C s * p) =
      MvPolynomial.C s * CPoly.fromCMvPolynomial p := by
  have h : CPoly.fromCMvPolynomial (CMvPolynomial.C s * p) =
      CPoly.fromCMvPolynomial (CMvPolynomial.C s) * CPoly.fromCMvPolynomial p :=
    _root_.map_mul CPoly.polyRingEquiv _ _
  rw [h, CMvPolynomial.fromCMvPolynomial_C]

/-- The polynomial `p` multiplied by the scalar `s`. Multiplying by a constant does not raise the
degree in any variable, which `MvPolynomial.degreeOf_C_mul_le` shows after the move to Mathlib
polynomials. -/
def scale {k : ℕ} (s : F) (p : Input F 1 k) : Input F 1 k :=
  ⟨CMvPolynomial.C s * p.val, fun j => by
    rw [congrFun (degreeOf_equiv (S := F) (p := CMvPolynomial.C s * p.val)) j,
      fromCMvPolynomial_C_mul]
    exact (MvPolynomial.degreeOf_C_mul_le _ j _).trans
      ((congrFun (degreeOf_equiv (S := F) (p := p.val)) j).symm.trans_le (p.property j))⟩

/-- Sum-check over `s · f`, where the statement is the public scale `s` and the oracle holds the
polynomial `f`. The verifier reads `s` in the clear and only queries `f`. Fixing the first
variable keeps `s` and fixes the first variable of `f` (`fixFirstVar`). The honest round
polynomial depends on both inputs. -/
abbrev mixedSummand : Summand F 1 where
  Stmt _ := F
  Oracle := input F 1
  poly := scale
  fixStmt _ := id
  fixOracle := fixFirstVar
  poly_fix r s p := by
    change CMvPolynomial.C s * CMvPolynomial.partialEvalFirst r p.val =
      CMvPolynomial.partialEvalFirst r (CMvPolynomial.C s * p.val)
    apply fromCMvPolynomial_injective
    simp only [CMvPolynomial.partialEvalFirst, CMvPolynomial.fromCMvPolynomial_bind₁,
      fromCMvPolynomial_C_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]

/-- The challenge handler of the two-round loop over `mixedSummand`, which answers `3` and then
`5`. -/
def mixedChallenges : QueryImpl (challengeSpec oracleRoles (sumcheckProtocolSpec F 1 2)) Id where
  toFun := combineDraw oracleRoles (roundProtocolSpec F 1) _ (roundChallenge 3) fun _ =>
    combineDraw oracleRoles (roundProtocolSpec F 1) _ (roundChallenge 5) fun _ c => nomatch c.val

/-- Run the honest prover of the two-round loop over `mixedSummand` against its verifier on the
claim with target `t`, scale `s` and oracle polynomial `p`, with challenges `3` and `5`. -/
def runMixed (t s : F) (p : Input F 1 2) :=
  simulateQ (coins + mixedChallenges)
    ((Choreo.oracleReduction (mixedSummand.sumcheck D 2)).runOutcome (t, s) p ())

-- The sum of `2 · f` over `{0, 1}²` is `2 · 1 = 2`, and the loop accepts. The final claim is
-- `2 · f(3, 5) = 2 · 2 = 4`: the scale stays `2`, and the final oracle holds `f(3, 5) = 2`.
-- The values of `f` come from `1 + 2x₀ + 3x₁ + x₀x₁` by hand: `f(0, 0) + f(1, 0) + f(0, 1) +
-- f(1, 1) = 1 + 3 + 4 + 7 = 15 = 1` and `f(3, 5) = 1 + 6 + 15 + 15 = 37 = 2` in `ZMod 7`.
/-- info: true -/
#guard_msgs in
#eval
  match (runMixed 2 2 f).2.2 with
  | some ((claim, c), last) => claim == 4 && c == 2 && last.val.eval Fin.elim0 == 2
  | none => false

-- With the scale `1`, the sum is `1 · 1 = 1`, and the loop rejects the target `2`.
/-- info: true -/
#guard_msgs in
#eval (runMixed 2 1 f).2.2.isNone

-- With the zero oracle polynomial, the sum is `0`, and the loop rejects the target `2`.
/-- info: true -/
#guard_msgs in
#eval (runMixed 2 2 ⟨0, by decide +kernel⟩).2.2.isNone

/-! ### Repeated domain points -/

/-- The domain `[0, 0]`, which lists the point `0` twice. -/
def Drep : Fin 2 → F := ![0, 0]

/-- The constant polynomial `1` in one variable. Its sum over `[0, 0]` is `2`. -/
def one : Input F 1 1 := ⟨1, by decide +kernel⟩

/-- The zero polynomial in one variable. Its sum over `[0, 0]` is `0`. -/
def zero : Input F 1 1 := ⟨0, by decide +kernel⟩

/-- The cheating message `X + 1`. It sums to `2` over `[0, 0]` and therefore passes the check for
the false claim `2` about `zero`. -/
def cheat : Sumcheck.Impl.Representation.Message F 1 :=
  ⟨CompPoly.CPolynomial.X + 1, by decide +kernel⟩

/-- Run the honest prover of one round over `[0, 0]` on the claim `t` about `one`, with challenge
`r`. -/
def runRepeated (t r : F) :=
  simulateQ (coins + (⟨roundChallenge r⟩ :
      QueryImpl (challengeSpec oracleRoles (roundProtocolSpec F 1)) Id))
    ((Choreo.oracleReduction (S.round Drep 0)).runOutcome (t, ()) one ())

-- The honest round accepts `2`, the sum of `1` with the point `0` counted twice.
/-- info: true -/
#guard_msgs in
#eval (runRepeated 2 3).2.2.isSome

-- The honest round rejects `1`, the sum over the set `{0}`.
/-- info: true -/
#guard_msgs in
#eval (runRepeated 1 3).2.2.isNone

/-- For each challenge `r`, whether the one-round loop over `[0, 0]` accepts the cheating message
`X + 1` for the false claim `2` about `zero`, and if so whether its output claim is true. -/
def cheatOutcomes : List (Option Bool) :=
  (List.finRange 7).map fun r =>
    ((Choreo.oracleVerifier (S.sumcheck Drep 1)).decisionOn ((2, ()), zero)
        ⟨cheat, (r : F), ⟨⟩⟩).map
      fun out => out.2.val.eval Fin.elim0 == out.1.1

-- The loop accepts the cheating message at every challenge. Its output claim `r + 1` about the
-- zero constant is true only at `r = 6`.
/-- info: true -/
#guard_msgs in
#eval cheatOutcomes ==
  [some false, some false, some false, some false, some false, some false, some true]

end Sumcheck.RelativeTest
