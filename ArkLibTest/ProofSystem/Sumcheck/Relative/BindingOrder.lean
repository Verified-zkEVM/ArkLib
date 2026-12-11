/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Relative.BindingOrder
import ArkLib.ProofSystem.Sumcheck.Relative.Checked
import Mathlib.Algebra.Field.ZMod

/-!
# Binding order and point order of relative Sum-check

These checks run the honest prover of the two-round loop `Sumcheck.Relative.Summand.sumcheck`
against its verifier over `ZMod 7` and the Boolean domain `{0, 1}`, on the polynomial
`f = 1 + 2x₀ + 3x₁ + x₀x₁` of `ArkLibTest/ProofSystem/Sumcheck/Relative.lean`, with sum `1` and
the challenges `3` and then `5`.

* **Forward binding** (`oracleSummand F 1`). The first round binds `x₀`, and the final claim is
  `f(3, 5) = 1 + 6 + 15 + 15 = 37 = 2`.
* **Reverse binding** (`oracleSummandRev F 1`). The first round binds `x₁`. Its honest message is
  `f(0, X) + f(1, X) = (1 + 3X) + (3 + 4X) = 4 + 7X = 4`, whose sum over `{0, 1}` is `8 = 1` and
  whose value at `3` is `4`. The second message is `f(X, 3) = 10 + 5X = 3 + 5X`, which sums to
  `3 + 8 = 11 = 4` and takes the value `3 + 25 = 28 = 0` at `5`. The final claim is
  `f(5, 3) = 1 + 10 + 9 + 15 = 35 = 0`, and the final oracle holds `0`. The loop rejects the
  false claim `2`, and with the final check (`checkedSumcheck` with
  `FinalEval.oracleSummandRev`) it accepts `1` and rejects `2`.
* **Recorded points.** From the empty list, `recordChallenges` records `[3, 5]` and
  `recordChallengesRev` records `[5, 3]`, over either summand. Over `oracleSummandRev`, the list
  `[5, 3]` is the point `(5, 3)` of `f` in the order of its variables.

## Main definitions

* `f`, `loopChallenges`, `coins`: the polynomial, the challenge handler of the loop with
  challenges `3` and `5`, and the public coins.
* `runLoop`: a run of the honest prover of the loop over a summand whose oracle is the input
  oracle.

## Main results

* `#guard`s of the final claims, the final oracle values and the recorded lists.
* `example`s that instantiate the read-back theorems of the four combinations of binding order and
  record, the language theorem, and soundness of the reversed loop with error `2 · 1 / 7`.
-/

namespace Sumcheck.RelativeBindingOrderTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck.Relative
  Sumcheck.Relative.Summand

/-- The test field `ZMod 7`. -/
abbrev F := ZMod 7

/-- `7` is prime, which gives `ZMod 7` its field structure. -/
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The Boolean domain `{0, 1}`. -/
def D : Fin 2 → F := ![0, 1]

/-- The polynomial `1 + 2x₀ + 3x₁ + x₀x₁`, with sum `1` over `{0, 1}²`. -/
def f : Input F 1 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of one round, which answers `r`. -/
def roundChallenge (r : F) (c : ChallengeNode oracleRoles (roundProtocol F 1)) :
    Id (challengeSpec oracleRoles (roundProtocol F 1) c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round loop, which answers `3` and then `5`. -/
def loopChallenges : QueryImpl (challengeSpec oracleRoles (sumcheckProtocol F 1 2)) Id where
  toFun := combineDraw oracleRoles (roundProtocol F 1) _ (roundChallenge 3) fun _ =>
    combineDraw oracleRoles (roundProtocol F 1) _ (roundChallenge 5) fun _ c => nomatch c.val

/-- The public coins, which the honest prover never reads. -/
def coins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- Run the honest prover of the two-round loop over `S`, whose oracle is the input oracle,
against its verifier on the claim `(t, x)` about `f`, with challenges `3` and `5`. The result is
the final claim and the final oracle data, or `none` on rejection. -/
def runLoop (S : Summand F 1) (hS : S.Oracle = input F 1) (t : F) (x : S.Stmt 2) :
    Option ((F × S.Stmt 0) × (S.Oracle 0).Data) :=
  (simulateQ (coins + loopChallenges)
    ((Choreo.oracleReduction (S.sumcheck D 2)).runOutcome (t, x) (hS ▸ f) ())).2.2

/-- The reversed summand. -/
abbrev Srev : Summand F 1 := oracleSummandRev F 1

/-! ### The loop on the reversed summand -/

-- The honest messages of the reversed loop: `4` in the first round, which sums to `1` over
-- `{0, 1}` and takes the value `4` at `3`, and `3 + 5X` in the second, which sums to `4` and takes
-- the value `0` at `5`.
/-- info: true -/
#guard_msgs in
#eval
  let m₀ := roundMessage 1 D (reverseVars f)
  let m₁ := roundMessage 1 D (reverseVars ((fixLastVar (3 : F)).f f))
  m₀.val.eval 0 == 4 && m₀.val.eval 1 == 4 && m₀.val.eval 3 == 4 &&
    m₁.val.eval 0 == 3 && m₁.val.eval 1 == 1 && m₁.val.eval 5 == 0

-- The reversed loop accepts `1`. The final claim is `f(5, 3) = 0`, the value of the final oracle,
-- and differs from `f(3, 5) = 2`.
/-- info: true -/
#guard_msgs in
#eval
  match runLoop Srev rfl 1 () with
  | some ((claim, ()), final) =>
    claim == 0 && claim == f.val.eval ![5, 3] && final.val.eval Fin.elim0 == claim &&
      f.val.eval ![3, 5] == 2
  | none => false

-- The forward loop accepts `1`, with the final claim `f(3, 5) = 2`.
/-- info: true -/
#guard_msgs in
#eval
  match runLoop (oracleSummand F 1) rfl 1 () with
  | some ((claim, ()), final) => claim == 2 && final.val.eval Fin.elim0 == 2
  | none => false

-- The reversed loop rejects the false claim `2`.
/-- info: true -/
#guard_msgs in
#eval (runLoop Srev rfl 2 ()).isNone

-- The virtual oracle `fixLastVar 3` holds `f(·, 3) = 10 + 5x₀ = 3 + 5x₀`, which is `3` at `0`
-- and `1` at `1`, and it answers a query by one query to `f` at the point with `3` appended.
/-- info: true -/
#guard_msgs in
#eval
  let g := (fixLastVar (deg := 1) (3 : F)).f f
  g.val.eval ![0] == 3 && g.val.eval ![1] == 1 && g.val.eval ![4] == f.val.eval ![4, 3]

/-! ### The final check of the reversed summand -/

/-- The final check of the reversed summand: one query to the oracle at the empty point. -/
abbrev Erev : Srev.FinalEval := FinalEval.oracleSummandRev 1

/-- The challenge handler of the two-round loop followed by the final check, which answers `3`
and then `5`. -/
def checkedChallenges :
    QueryImpl (challengeSpec oracleRoles (checkedSumcheckProtocol F 1 2)) Id where
  toFun := combineDraw oracleRoles (sumcheckProtocol F 1 2) _ loopChallenges fun _ c =>
    c.val.elim

/-- Run the honest prover of the reversed loop with its final check on the claim `t` about `f`. The
result is `true` when the verifier accepts. -/
def runChecked (t : F) : Bool :=
  (simulateQ (coins + checkedChallenges)
    ((Choreo.oracleReduction (Srev.checkedSumcheck D Erev 2)).runOutcome (t, ()) f ())).2.2.isSome

-- The reversed loop with the final check accepts `1` and rejects `2`.
/-- info: true -/
#guard_msgs in
#eval runChecked 1 && !runChecked 2

/-! ### Recorded points -/

-- Over the forward summand, `recordChallenges` records `[3, 5]`, the point of `f`, and
-- `recordChallengesRev` records `[5, 3]`.
/-- info: true -/
#guard_msgs in
#eval
  match runLoop (oracleSummand F 1).recordChallenges rfl 1 ((), []),
      runLoop (oracleSummand F 1).recordChallengesRev rfl 1 ((), []) with
  | some ((c₁, (), p₁), _), some ((c₂, (), p₂), _) =>
    c₁ == 2 && c₂ == 2 && p₁ == [3, 5] && p₂ == [5, 3]
  | _, _ => false

-- Over the reversed summand, `recordChallenges` records `[3, 5]`, and `recordChallengesRev`
-- records `[5, 3]`, the point `(5, 3)` at which the final claim evaluates `f`.
/-- info: true -/
#guard_msgs in
#eval
  match runLoop Srev.recordChallenges rfl 1 ((), []),
      runLoop Srev.recordChallengesRev rfl 1 ((), []) with
  | some ((c₁, (), p₁), _), some ((c₂, (), p₂), _) =>
    c₁ == 0 && c₂ == 0 && p₁ == [3, 5] && p₂ == [5, 3] &&
      c₂ == f.val.eval (fun i => p₂.getD i.val 0)
  | _, _ => false

-- A nonempty starting list: `recordChallenges` appends after it and `recordChallengesRev`
-- prepends before it.
/-- info: true -/
#guard_msgs in
#eval
  match runLoop Srev.recordChallenges rfl 1 ((), [6]),
      runLoop Srev.recordChallengesRev rfl 1 ((), [6]) with
  | some ((_, (), p₁), _), some ((_, (), p₂), _) => p₁ == [6, 3, 5] && p₂ == [5, 3, 6]
  | _, _ => false

/-! ### Read-back statements -/

/-- The transcript of the reversed loop on `f` with challenges `3` and `5`. -/
def revTranscript : OracleTranscript (sumcheckProtocol F 1 2) :=
  ⟨roundMessage 1 D (reverseVars f), (3 : F),
    roundMessage 1 D (reverseVars ((fixLastVar (3 : F)).f f)), (5 : F), ⟨⟩⟩

-- The challenges of this transcript in draw order are `[3, 5]`, and the point of `f` that the
-- reversed loop reaches lists them latest first.
/-- info: true -/
#guard_msgs in
#eval List.ofFn (sumcheckChallenges F 1 2 revTranscript) == [3, 5] &&
  List.ofFn (sumcheckChallenges F 1 2 revTranscript ∘ Fin.rev) == [5, 3]

/-- Reverse binding with the point recorded latest first: the final oracle holds `f(p)` and the
recorded list is `p`, for `p` the challenges latest first. -/
example (t : F) (tr : OracleTranscript (sumcheckProtocol F 1 2)) :
    (((oracleSummandRev F 1).recordChallengesRev.sumcheck D 2 Unit (t, ((), []))).eval f
        tr).2.2.val.eval Fin.elim0 = f.val.eval (sumcheckChallenges F 1 2 tr ∘ Fin.rev) ∧
      (((oracleSummandRev F 1).recordChallengesRev.sumcheck D 2 Unit (t, ((), []))).eval f
        tr).2.1.2.2 = List.ofFn (sumcheckChallenges F 1 2 tr ∘ Fin.rev) :=
  eval_sumcheck_oracleSummandRev_recordChallengesRev D 2 Unit t f tr

/-- Forward binding with the point recorded in draw order: the final oracle holds `f(r)` and the
recorded list is `r`. -/
example (t : F) (tr : OracleTranscript (sumcheckProtocol F 1 2)) :
    (((oracleSummand F 1).recordChallenges.sumcheck D 2 Unit (t, ((), []))).eval f
        tr).2.2.val.eval Fin.elim0 = f.val.eval (sumcheckChallenges F 1 2 tr) ∧
      (((oracleSummand F 1).recordChallenges.sumcheck D 2 Unit (t, ((), []))).eval f
        tr).2.1.2.2 = List.ofFn (sumcheckChallenges F 1 2 tr) :=
  eval_sumcheck_oracleSummand_recordChallenges D 2 Unit t f tr

/-- The claims about the reversed summand are those of plain Sum-check. -/
example (k : ℕ) : (oracleSummandRev F 1).language D k = (oracleSummand F 1).language D k :=
  language_oracleSummandRev D k

/-- Soundness of the reversed two-round loop for the language of plain Sum-check, with error
`2 · 1 / 7`. -/
example :
    (Choreo.oracleVerifier ((oracleSummandRev F 1).sumcheck D 2)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (sumcheckProtocol F 1 2)⟩)
      ((oracleSummand F 1).language D 2) ((oracleSummand F 1).language D 0)
      ((2 : ℝ≥0∞) * (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact_mod_cast oracleSummandRev_sumcheck_soundness (R := F) (deg := 1) D 2

end Sumcheck.RelativeBindingOrderTest
