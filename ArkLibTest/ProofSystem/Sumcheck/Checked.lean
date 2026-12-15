/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.Checked
import ArkLibTest.ProofSystem.Sumcheck.FinalEval

/-!
# The Sum-check loop, checked Sum-check and the zero-check as protocol blocks

These checks run the protocol blocks of `ArkLib/ProofSystem/Sumcheck/Loop.lean` and
`Checked.lean` over `ZMod 17` and the Boolean domain `{0, 1}`, on the instances of
`ArkLibTest/ProofSystem/Sumcheck/FinalEval.lean`. There, the same checks run the rounds
and the final check one after the other by hand. Here, one honest prover runs one block against
its verifier, and the expected verdicts are the same:

* `S.checkedSumcheck D E 2` over plain Sum-check accepts the sum `15` of `f` and rejects `14`,
  with the challenges `2` and `7`. Its verifier rejects the cheating transcript for the false
  claim `16`, whose round checks pass and whose final claim is false.
* `Smul.checkedSumcheck D Emul 2` over the product `f · h` accepts `16` and rejects `15`.
* `G.zeroCheckReduction 2` outputs, on `g` with `τ = (3, 5)`, the final claim with target `10`
  and scalar `eq(τ, (2, 7)) = 13`, the claim that the rounds reach by hand.
* `G.zeroCheck EG 2` accepts `g`, which vanishes on the cube, with `τ = (3, 5)`, and rejects
  `x₀ x₁`. With `τ = (0, 5)`, a root of the multilinear extension `τ₀ τ₁` of the cube values of
  `x₀ x₁`, it accepts `x₀ x₁`.

The first checks confirm by `rfl` that the loop is the `repeatDown` iteration of the round and
that it unfolds one round at a time. The next checks read the output claim of the loop on the
honest transcript, also with prover state `Bool`. The last checks instantiate the security
theorems of the three blocks at these instances and pin the round-by-round error of the zero-check
at each of its challenges.
-/

namespace Sumcheck.CheckedTest

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp OracleSpec Sumcheck
  Sumcheck.Summand Sumcheck.FinalEvalTest

/-! ### The loop by definition -/

-- The loop is `Choreo.repeatDown` over the round, with the pass-through block as its tail.
example : S.sumcheck D 2 Unit =
    Choreo.repeatDown (T := fun k => F × S.Stmt k) (B := S.Oracle) (W := fun _ => Unit)
      (p := fun _ => roundProtocolSpec F 1) 2 (fun k => S.round D k Unit) (S.sumcheck D 0 Unit) :=
  rfl

-- The loop with two rounds is the round with two variables left, then the loop with one round.
example : S.sumcheck D 2 Unit = fun c => (S.round D 1 Unit c).bind (S.sumcheck D 1 Unit) :=
  rfl

/-! ### The output of the loop -/

/-- The honest transcript of the loop with two rounds over plain Sum-check from the sum `15` of
`f`, with the challenges `2` and `7`. -/
def honestLoopTranscript : OracleTranscript (sumcheckProtocolSpec F 1 2) :=
  ⟨roundMessage 1 D f, (2 : F), roundMessage 1 D ((fixFirstVar (2 : F)).f f), (7 : F), ⟨⟩⟩

-- The target of the final claim is `f(2, 7) = 6`: `sumcheckTarget` on the transcript, the target
-- that the loop outputs, and the target that its verifier accepts with prover state `Bool` agree.
/-- info: (6, 6, some 6) -/
#guard_msgs in
#eval (sumcheckTarget F 1 2 15 honestLoopTranscript,
  ((S.sumcheck D 2 Unit (15, ())).eval f honestLoopTranscript).2.1.1,
  ((Choreo.oracleVerifier (S.sumcheck D 2 Bool)).verifyWith (15, ())
    (toView _ honestLoopTranscript) (f, viewMessages _ honestLoopTranscript)).map (·.1))

/-- On the honest transcript, the target of the output claim is the second message evaluated at
the second challenge `7` (`eval_sumcheck_succ_target`), for every type of prover state. -/
example (W : Type) :
    ((S.sumcheck D 2 W (15, ())).eval f honestLoopTranscript).2.1.1 =
      Sumcheck.Impl.Representation.evaluate F 1
        (roundMessage 1 D ((fixFirstVar (2 : F)).f f)) 7 :=
  S.eval_sumcheck_succ_target D 1 W _ _ _

/-- The verifier of the loop with prover state `Bool` outputs the claim `(6, ())` whenever it
accepts the honest transcript (`output_sumcheck_eq_of_verifyWith_eq_some`). -/
example {out : F × S.Stmt 0}
    (h : (Choreo.oracleVerifier (S.sumcheck D 2 Bool)).verifyWith (15, ())
      (toView _ honestLoopTranscript) (f, viewMessages _ honestLoopTranscript) = some out) :
    out = (6, ()) := by
  rw [S.output_sumcheck_eq_of_verifyWith_eq_some D h]
  exact Prod.ext (by decide +kernel) rfl

/-- Soundness of the loop with prover state `Bool`, from the theorem for `Unit` through
`oracleVerifier_sumcheck`. -/
example :
    (Choreo.oracleVerifier (S.sumcheck D 2 Bool)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (sumcheckProtocolSpec F 1 2)⟩) (S.language D 2)
      (S.language D 0) ((2 : ℝ≥0∞) * (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  rw [S.oracleVerifier_sumcheck D 2 Bool]
  exact_mod_cast S.sumcheck_nonAdaptiveSoundness D 2

/-! ### Checked Sum-check -/

/-- The challenge handler of the loop with two rounds of degree bound `deg`, which answers `r₀`
and then `r₁`. -/
def loopChallenges (deg : ℕ) (r₀ r₁ : F) :
    QueryImpl (challengeSpec oracleRoles (sumcheckProtocolSpec F deg 2)) Id where
  toFun := combineDraw oracleRoles (roundProtocolSpec F deg) _ (roundChallenge deg r₀) fun _ =>
    combineDraw oracleRoles (roundProtocolSpec F deg) _ (roundChallenge deg r₁) fun _ c =>
      nomatch c.val

/-- The challenge handler of checked Sum-check with two rounds, which answers `2` and then `7`.
The final check draws no challenge. -/
def checkedChallenges (deg : ℕ) :
    QueryImpl (challengeSpec oracleRoles (checkedSumcheckProtocolSpec F deg 2)) Id where
  toFun := combineDraw oracleRoles (sumcheckProtocolSpec F deg 2) _ (loopChallenges deg 2 7)
    fun _ c => c.val.elim

/-- Run the honest prover of `S'.checkedSumcheck D E' 2` against its verifier on the claim
`(t, x)` with oracle data `o`. The result is `true` when the verifier accepts. -/
def runCheckedBlock {deg : ℕ} {S' : Summand F deg} (E' : S'.FinalEval) (t : F) (x : S'.Stmt 2)
    (o : (S'.Oracle 2).Data) : Bool :=
  (simulateQ (coins + checkedChallenges deg)
    ((Choreo.oracleReduction (S'.checkedSumcheck D E' 2)).runOutcome (t, x) o ())).2.2.isSome

-- Checked Sum-check over plain Sum-check accepts the sum `15` and rejects `14`.
/-- info: true -/
#guard_msgs in
#eval runCheckedBlock E 15 () f && !runCheckedBlock E 14 () f

-- Its verifier rejects the cheating transcript for the false claim `16`: both round checks pass,
-- and the final check rejects the false final claim `2`.
/-- info: true -/
#guard_msgs in
#eval ((Choreo.oracleVerifier (S.checkedSumcheck D E 2)).decisionOn ((16, ()), f)
  ⟨cheat₁, (2 : F), cheat₂, (7 : F), ⟨⟩⟩).isNone

-- Its verifier accepts the honest transcript for the claim `15`.
/-- info: true -/
#guard_msgs in
#eval ((Choreo.oracleVerifier (S.checkedSumcheck D E 2)).decisionOn ((15, ()), f)
  ⟨roundMessage 1 D f, (2 : F), roundMessage 1 D ((fixFirstVar (2 : F)).f f), (7 : F),
    ⟨⟩⟩).isSome

-- Checked Sum-check over the product `f · h` accepts `16` and rejects `15`.
/-- info: true -/
#guard_msgs in
#eval runCheckedBlock Emul 16 ((), ()) (f, h) && !runCheckedBlock Emul 15 ((), ()) (f, h)

/-! ### The zero-check -/

/-- The challenge handler of the zero-check reduction with two variables, which answers `τ`, then
`2` and `7` in the loop over `G.eqWeighted`. -/
def zeroCheckReductionChallenges (τ : Fin 2 → F) :
    QueryImpl (challengeSpec oracleRoles (zeroCheckReductionProtocolSpec F 2 2)) Id where
  toFun := combineDraw oracleRoles (eqPointProtocolSpec F 2) _ (tauChallenge τ) fun _ =>
    loopChallenges 3 2 7

/-- The challenge handler of the zero-check with two variables: that of the zero-check reduction.
The final check draws no challenge. -/
def zeroCheckChallenges (τ : Fin 2 → F) :
    QueryImpl (challengeSpec oracleRoles (zeroCheckProtocolSpec F 2 2)) Id where
  toFun := combineDraw oracleRoles (zeroCheckReductionProtocolSpec F 2 2) _
    (zeroCheckReductionChallenges τ) fun _ c => c.val.elim

-- The zero-check reduction on `g` with `τ = (3, 5)` outputs the final claim that the parts reach
-- one after the other: target `10`, scalar `eq(τ, (2, 7)) = 13`, and the final oracle holds
-- `g(2, 7) = 6`.
/-- info: true -/
#guard_msgs in
#eval
  match (simulateQ (coins + zeroCheckReductionChallenges ![3, 5])
      ((Choreo.oracleReduction (G.zeroCheckReduction 2)).runOutcome () g ())).2.2 with
  | some ((t, ((), c, _)), o) => t == 10 && c == 13 && o.val.eval Fin.elim0 == 6
  | none => false

/-- Run the honest prover of `G.zeroCheck EG 2` against its verifier on the claim that the oracle
polynomial `p` vanishes on the cube, with the point `τ`. The result is `true` when the verifier
accepts. -/
def runZeroCheckBlock (p : Input F 2 2) (τ : Fin 2 → F) : Bool :=
  (simulateQ (coins + zeroCheckChallenges τ)
    ((Choreo.oracleReduction (G.zeroCheck EG 2)).runOutcome () p ())).2.2.isSome

-- The zero-check accepts `g` with `τ = (3, 5)` and rejects `x₀ x₁`. With `τ = (0, 5)`, a root
-- of the multilinear extension `τ₀ τ₁` of the cube values of `x₀ x₁`, it accepts `x₀ x₁`.
/-- info: true -/
#guard_msgs in
#eval runZeroCheckBlock g ![3, 5] && !runZeroCheckBlock corner ![3, 5] &&
  runZeroCheckBlock corner ![0, 5]

/-! ### Security -/

/-- Perfect completeness of the loop with two rounds over plain Sum-check. -/
example (oracle : StatefulOracle unifSpec
    (challengeSpec oracleRoles (sumcheckProtocolSpec F 1 2))) :
    (Choreo.oracleReduction (S.sumcheck D 2)).completeness oracle
      {q | q.1 ∈ S.language D 2} {q | q.1 ∈ S.language D 0} 0 :=
  S.sumcheck_completeness_top D 2 oracle

/-- Soundness of the loop with two rounds over plain Sum-check, with error `2 * (1 / 17)`. -/
example :
    (Choreo.oracleVerifier (S.sumcheck D 2)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (sumcheckProtocolSpec F 1 2)⟩) (S.language D 2)
      (S.language D 0) ((2 : ℝ≥0∞) * (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact_mod_cast S.sumcheck_nonAdaptiveSoundness D 2

/-- Round-by-round knowledge soundness of the loop with two rounds, with `Unit` witnesses. -/
example :
    (Choreo.oracleVerifier (S.sumcheck D 2)).rbrKnowledgeSoundness
      (fun c (_ : Unit) => c ∈ S.language D 2) (fun _ _ out (_ : Unit) => out ∈ S.language D 0)
      (sumcheckRbrError F 1 2) :=
  S.sumcheck_rbrKnowledgeSoundness D 2

/-- Perfect completeness of checked Sum-check with two rounds over plain Sum-check. -/
example (oracle :
    StatefulOracle unifSpec (challengeSpec oracleRoles (checkedSumcheckProtocolSpec F 1 2))) :
    (Choreo.oracleReduction (S.checkedSumcheck D E 2)).completeness oracle
      {q | q.1 ∈ S.language D 2} Set.univ 0 :=
  S.checkedSumcheck_completeness D E 2 oracle

/-- Soundness of checked Sum-check with two rounds over plain Sum-check, with error
`2 * (1 / 17)`. -/
example :
    (Choreo.oracleVerifier (S.checkedSumcheck D E 2)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (checkedSumcheckProtocolSpec F 1 2)⟩) (S.language D 2)
      Set.univ ((2 : ℝ≥0∞) * (((1 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact_mod_cast S.checkedSumcheck_nonAdaptiveSoundness D E 2

/-- Round-by-round knowledge soundness of checked Sum-check with two rounds. -/
example :
    (Choreo.oracleVerifier (S.checkedSumcheck D E 2)).rbrKnowledgeSoundness
      (fun c (_ : Unit) => c ∈ S.language D 2) (fun _ _ out (_ : Unit) => out ∈ Set.univ)
      (checkedSumcheckRbrError F 1 2) :=
  S.checkedSumcheck_rbrKnowledgeSoundness D E 2

/-- Perfect completeness of the zero-check with two variables. -/
example (oracle :
    StatefulOracle unifSpec (challengeSpec oracleRoles (zeroCheckProtocolSpec F 2 2))) :
    (Choreo.oracleReduction (G.zeroCheck EG 2)).completeness oracle
      {q | q.1 ∈ G.zeroCheckLanguage 2} Set.univ 0 :=
  G.zeroCheck_completeness EG 2 oracle

/-- Soundness of the zero-check with two variables, with error `2 / 17 + 2 * (3 / 17)`. -/
example :
    (Choreo.oracleVerifier (G.zeroCheck EG 2)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (zeroCheckProtocolSpec F 2 2)⟩)
      (G.zeroCheckLanguage 2) Set.univ
      ((((2 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) +
        (2 : ℝ≥0∞) * (((3 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact_mod_cast G.zeroCheck_nonAdaptiveSoundness EG 2

/-! The errors of the zero-check with two variables and degree two, at its challenge nodes: `2 / 17`
at `τ`, and `3 / 17` at the challenge of each of the two rounds over the weighted summand. -/

/-- The round-by-round error of the zero-check at `τ`, the root challenge, is `2 / 17`. -/
example :
    zeroCheckRbrError F 2 2 ⟨.inl ⟨⟩, rfl⟩ = (((2 : ℝ≥0) / 17 : ℝ≥0) : ℝ≥0∞) := by
  rw [show zeroCheckRbrError F 2 2 ⟨.inl ⟨⟩, rfl⟩ =
      ((((2 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) from rfl, ZMod.card]
  norm_num

/-- The round-by-round error of the zero-check at the challenge of the first round, after `τ` and
the first message `g`, is `3 / 17`. A node records the messages on its path but not the
challenges, which do not select a branch. -/
example (g : Sumcheck.Impl.Representation.Message F 3) :
    zeroCheckRbrError F 2 2 ⟨.inr ⟨⟨⟩, .inr ⟨g, .inl ⟨⟩⟩⟩, rfl⟩ =
      (((3 : ℝ≥0) / 17 : ℝ≥0) : ℝ≥0∞) := by
  rw [show zeroCheckRbrError F 2 2 ⟨.inr ⟨⟨⟩, .inr ⟨g, .inl ⟨⟩⟩⟩, rfl⟩ =
      ((((3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) from rfl, ZMod.card]
  norm_num

/-- The round-by-round error of the zero-check at the challenge of the second round, after `τ`,
the first round with message `g₀` and the second message `g₁`, is `3 / 17`. -/
example (g₀ g₁ : Sumcheck.Impl.Representation.Message F 3) :
    zeroCheckRbrError F 2 2 ⟨.inr ⟨⟨⟩, .inr ⟨g₀, .inr ⟨⟨⟩, .inr ⟨g₁, .inl ⟨⟩⟩⟩⟩⟩, rfl⟩ =
      (((3 : ℝ≥0) / 17 : ℝ≥0) : ℝ≥0∞) := by
  rw [show zeroCheckRbrError F 2 2 ⟨.inr ⟨⟨⟩, .inr ⟨g₀, .inr ⟨⟨⟩, .inr ⟨g₁, .inl ⟨⟩⟩⟩⟩⟩, rfl⟩ =
      ((((3 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) from rfl, ZMod.card]
  norm_num

/-- The challenges of the zero-check with two variables are uniform. The instance term that
instance search builds from the parts exceeds its size limit inside the `SampleableType` instances
of the round-by-round security notions, and naming the instance keeps that term small. -/
instance : Choreo.HasUniformChallenges (zeroCheckProtocolSpec F 2 2) :=
  inferInstance

/-- Round-by-round knowledge soundness of the zero-check with two variables. -/
example :
    (Choreo.oracleVerifier (G.zeroCheck EG 2)).rbrKnowledgeSoundness
      (fun c (_ : Unit) => c ∈ G.zeroCheckLanguage 2) (fun _ _ out (_ : Unit) => out ∈ Set.univ)
      (zeroCheckRbrError F 2 2) :=
  G.zeroCheck_rbrKnowledgeSoundness EG 2

end Sumcheck.CheckedTest

/-! ### Axiom checks -/

run_cmd do
  for decl in [``Sumcheck.Summand.sumcheck_perfectlyComplete,
      ``Sumcheck.Summand.sumcheck_rbrSoundness,
      ``Sumcheck.Summand.sumcheck_nonAdaptiveSoundness,
      ``Sumcheck.Summand.sumcheck_rbrKnowledgeSoundness,
      ``Sumcheck.Summand.output_sumcheck_eq_of_verifyWith_eq_some,
      ``Sumcheck.Summand.eval_sumcheck_succ_target,
      ``Sumcheck.Summand.oracleVerifier_sumcheck,
      ``Sumcheck.Summand.checkedSumcheck_perfectlyComplete,
      ``Sumcheck.Summand.checkedSumcheck_rbrSoundness,
      ``Sumcheck.Summand.checkedSumcheck_nonAdaptiveSoundness,
      ``Sumcheck.Summand.checkedSumcheck_rbrKnowledgeSoundness,
      ``Sumcheck.Summand.zeroCheckReduction_perfectlyComplete,
      ``Sumcheck.Summand.zeroCheckReduction_rbrSoundness,
      ``Sumcheck.Summand.zeroCheckReduction_nonAdaptiveSoundness,
      ``Sumcheck.Summand.zeroCheckReduction_rbrKnowledgeSoundness,
      ``Sumcheck.Summand.zeroCheck_perfectlyComplete,
      ``Sumcheck.Summand.zeroCheck_rbrSoundness,
      ``Sumcheck.Summand.zeroCheck_nonAdaptiveSoundness,
      ``Sumcheck.Summand.zeroCheck_rbrKnowledgeSoundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
