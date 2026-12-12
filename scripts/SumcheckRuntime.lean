/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.Loop
import Mathlib.Algebra.Field.ZMod

/-!
# Compiled checks of the relative Sum-check

This executable compiles and runs the two-round relative Sum-check
`Sumcheck.Relative.Summand.sumcheck` over plain Sum-check (`oracleSummand`) on a small instance
over `ZMod 17`. The honest prover of the loop runs against its verifier, and deterministic
challenge handlers answer every challenge with a fixed value and log it. The handlers are test
fixtures, not randomness generators.

The instance is the quadratic `q = x² + 3xy + 2y² + 5` on the domain `{0, 1, 2}`. Its sum over the
grid is `117 = 15` in `ZMod 17`. The honest first message is `g = 3X² + 9X + 8`. With the challenges
`4` and `4`, the first round outputs the claim `g(4) = 7`, and the loop outputs the final claim
`q(4, 4) = 101 = 16`. With the distinct challenges `4` and `5`, the loop outputs
`q(4, 5) = 131 = 12`, while the swapped point gives `q(5, 4) = 122 = 3`, so a run that reused the
first challenge or swapped the coordinates would fail the check.

## Main definitions

* `SumcheckRuntime.runLoop`: run the honest prover of the loop against its verifier from a
  target, with both challenges answered by fixed values, and log the challenges.
* `SumcheckRuntime.readRun`: run the loop once and read the verdict and the challenge log of that
  run.
* `SumcheckRuntime.runChecks`: the compiled checks.

## Implementation notes

The checks compute the expected values (the grid sum, the honest message at a point, the final
value) directly from `quadratic` with `CPoly.CMvPolynomial.eval`, independently of the protocol.
The degree bound of `quadratic` is a compile-time proof (`decide +kernel`). The cheating checks
run the loop verifier's decision (`OracleVerifier.decisionOn`) on a transcript with a cheating
message, because the honest prover reads the same oracle data as the verifier and never cheats.
`ArkLibTest/ProofSystem/Sumcheck/Runtime.lean` proves that the initial claim is true; the compiled
checks here verify the concrete runs. `sumcheck_completeness` holds for every challenge oracle,
stateful or stateless (`StatefulOracle`), and a deterministic handler that keeps a log can be
written as such an oracle. No theorem instantiates it at these handlers or relates these logged
runs to its completeness experiment.
-/

namespace SumcheckRuntime

open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand
open Sumcheck.Impl.Representation (Message evaluate)

/-- The test field `ZMod 17`. -/
abbrev F := ZMod 17

/-- `17` is prime, so `F` is a field. -/
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Construct the message `a X + b` of degree at most `1` from a two-coefficient array, which
`CompPoly.CPolynomial.ofArray` trims when `a = 0`. -/
def affine (a b : F) : Message F 1 :=
  ⟨CompPoly.CPolynomial.ofArray #[b, a], by
    have hsize := CompPoly.CPolynomial.Raw.Trim.size_le_size (#[b, a] : Array F)
    change (CompPoly.CPolynomial.ofArray #[b, a]).val.size ≤ 2 at hsize
    generalize h : (CompPoly.CPolynomial.ofArray #[b, a]).val.size = size at *
    cases size with
    | zero => simp [CompPoly.CPolynomial.degree, h]
    | succ size =>
        simp only [CompPoly.CPolynomial.degree, h]
        exact_mod_cast (show size ≤ 1 by omega)⟩

/-- The evaluation domain `{0, 1, 2}`. -/
def D : Fin 3 → F := ![0, 1, 2]

/-- Plain Sum-check over `F` with degree bound `2`: the oracle holds the summand. -/
abbrev S : Summand F 2 := oracleSummand F 2

/-- The quadratic `x² + 3xy + 2y² + 5`, with degree at most `2` in each variable. -/
def quadratic : Input F 2 2 :=
  ⟨CMvPolynomial.X 0 ^ 2 + CMvPolynomial.C 3 * CMvPolynomial.X 0 * CMvPolynomial.X 1 +
    CMvPolynomial.C 2 * CMvPolynomial.X 1 ^ 2 + CMvPolynomial.C 5, by decide +kernel⟩

/-- The challenge handler of one round. It answers `r` and appends `r` to the log. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocolSpec F 2)) :
    StateM (List F) (challengeSpec oracleRoles (roundProtocolSpec F 2) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => do
      modify (· ++ [r])
      pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round loop. It answers `r₀` and then `r₁`, and logs both. -/
def loopChallenges (r₀ r₁ : F) :
    QueryImpl (challengeSpec oracleRoles (sumcheckProtocolSpec F 2 2)) (StateM (List F)) where
  toFun := combineDraw oracleRoles (roundProtocolSpec F 2) _ (roundChallenge r₀) fun _ =>
    combineDraw oracleRoles (roundProtocolSpec F 2) _ (roundChallenge r₁) fun _ c => nomatch c.val

/-- The private coin handler of the prover. The honest prover draws no private coins and never
calls it. -/
def coins : QueryImpl unifSpec (StateM (List F)) where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of the two-round loop against its verifier on the claim `t` about
`quadratic`, with challenges `r₀` and `r₁`. The result is the transcript, the prover's output and
the verifier's verdict, together with the log of the challenges in the order they were drawn. -/
def runLoop (t r₀ r₁ : F) :=
  (simulateQ (coins + loopChallenges r₀ r₁)
    ((Choreo.oracleReduction (S.sumcheck D 2)).runOutcome (t, ()) quadratic ())).run []

/-- Run the loop once, as `runLoop` does, and read the verdict and the challenge log of that one
run. The verdict is the target of the verifier's final claim and the value of its final oracle, or
`none` if the verifier rejects. -/
def readRun (t r₀ r₁ : F) : Option (F × F) × List F :=
  let run := runLoop t r₀ r₁
  (run.1.2.2.map fun ((claim, ()), final) => (claim, final.val.eval Fin.elim0), run.2)

/-- The honest message of the first round: the honest round polynomial of `quadratic`. -/
def honestFirst : Message F 2 := roundMessage 2 D quadratic

/-- The honest message of the second round after the challenge `r`. -/
def honestSecond (r : F) : Message F 2 := roundMessage 2 D ((fixFirstVar r).f quadratic)

/-- The cheating first message `3X² + 10X + 7`, which is `g + (X - 1)` for the honest first message
`g = 3X² + 9X + 8`. Since `(0 - 1) + (1 - 1) + (2 - 1) = 0`, it has the same sum `15` over
`{0, 1, 2}` as `g` and passes the first check. At the challenge `4` it takes the value `10`, while
`g(4) = 7`. -/
def cheatFirst : Message F 2 :=
  ⟨CompPoly.CPolynomial.ofArray #[7, 10, 3], by decide +kernel⟩

/-- The loop verifier's decision on the claim `t` about `quadratic` and the transcript with the
messages `g₀`, `g₁` and the challenges `4`, `4`. -/
def decision (t : F) (g₀ g₁ : Message F 2) : Option (F × F) :=
  ((Choreo.oracleVerifier (S.sumcheck D 2)).decisionOn ((t, ()), quadratic)
      ⟨g₀, (4 : F), g₁, (4 : F), ⟨⟩⟩).map
    fun ((claim, ()), final) => (claim, final.val.eval Fin.elim0)

/-- Run a named check, failing with an error if it returns `false`. -/
def check (label : String) (ok : Unit → Bool) : IO Unit := do
  unless ok () do throw (IO.userError s!"Sum-check runtime check failed: {label}")
  IO.println s!"ok: {label}"

/-- The compiled checks of the relative Sum-check on `quadratic`. -/
def runChecks : IO Unit := do
  check "Horner evaluation, including a trimmed zero leading coefficient" fun _ =>
    evaluate F 1 (affine 7 1) 3 == 5 && evaluate F 1 (affine 0 4) 9 == 4
  check "direct evaluation: grid sum 15 and final value q(4, 4) = 16" fun _ =>
    (∑ x : Fin 2 → Fin 3, quadratic.val.eval (D ∘ x)) == 15 &&
      quadratic.val.eval ![4, 4] == 16
  check "the honest first message is 3X² + 9X + 8" fun _ =>
    evaluate F 2 honestFirst 0 == 8 && evaluate F 2 honestFirst 1 == 3 &&
      evaluate F 2 honestFirst 2 == 4 && evaluate F 2 honestFirst 4 == 7
  check "an honest run accepts with final claim q(4, 4) = 16 after drawing 4, then 4" fun _ =>
    readRun 15 4 4 == (some (16, 16), [4, 4])
  check "an honest run with challenges 4, then 5 ends at q(4, 5) = 12, not q(5, 4) = 3" fun _ =>
    quadratic.val.eval ![4, 5] == 12 && quadratic.val.eval ![5, 4] == 3 &&
      readRun 15 4 5 == (some (12, 12), [4, 5])
  check "an honest run rejects the false claim 14 after drawing both challenges" fun _ =>
    readRun 14 4 4 == (none, [4, 4])
  check "the decision accepts the honest transcript" fun _ =>
    decision 15 honestFirst (honestSecond 4) == some (16, 16)
  check "a cheating first message passes the first check and fails the second" fun _ =>
    (∑ i, evaluate F 2 cheatFirst (D i)) == 15 &&
      decision 15 cheatFirst (honestSecond 4) == none
  check "a changed second message fails the second check" fun _ =>
    decision 15 honestFirst (honestSecond 5) == none

end SumcheckRuntime

/-- Run every compiled Sum-check check. -/
def main : IO Unit :=
  SumcheckRuntime.runChecks
