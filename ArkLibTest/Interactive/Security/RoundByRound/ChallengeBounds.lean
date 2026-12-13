/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.Choreo.CheckedSteps

/-!
# Tests for the challenge bounds of round-by-round knowledge soundness

This file tests `ArkLib.Interactive.Security.RoundByRound.ChallengeBounds`, ported from leanVM.

1. **Challenge nodes on a path.** A transcript of one challenge passes one challenge node, and a
   transcript of one message passes none, so the hypothesis `challengeNodesOn … = ∅` of the
   challenge-free statements holds on the second and fails on the first.
2. **Larger errors.** Knowledge soundness of a checked challenge at error `1 / 2` gives it at
   error `1`.
3. **Challenge-free impossibility.** A verifier that accepts every message, from a statement with
   no witness, is not knowledge sound at any draw and error.
4. **Error one.** A protocol of one challenge whose every challenge reaches a valid output from a
   statement with no witness has error at least `1` at its challenge, at every draw.

## References

* `ArkLib.Interactive.Security.RoundByRound.ChallengeBounds`, the statements under test.
-/

open Interactive Interactive.Choreo Interaction OracleComp PFunctor
open scoped ENNReal

namespace Security.ChallengeBoundsTests

/-- The protocol of one challenge bit. -/
abbrev bitSpec : OracleProtocolSpec := OracleProtocolSpec.challenge Bool OracleProtocolSpec.done

/-- The protocol of one prover message, a natural number. -/
abbrev natSpec : OracleProtocolSpec :=
  OracleProtocolSpec.message ℕ fun _ => OracleProtocolSpec.done

/-! ### 1. Challenge nodes on a path -/

/-- The transcript of the challenge `true`. -/
def bitTr : OracleTranscript bitSpec := ⟨true, ⟨⟩⟩

/-- The transcript of the message `5`. -/
def natTr : OracleTranscript natSpec := ⟨(5 : ℕ), ⟨⟩⟩

/-- The transcript of a challenge passes exactly one challenge node. -/
example : (challengeNodesOn oracleRoles bitSpec (Generic.Transcript.path bitTr)).card = 1 :=
  rfl

/-- So the transcript of a challenge does not satisfy the challenge-free hypothesis. -/
example : challengeNodesOn oracleRoles bitSpec (Generic.Transcript.path bitTr) ≠ ∅ :=
  fun h => absurd (congrArg Finset.card h) (by decide)

/-- The transcript of a message passes no challenge node. -/
example : challengeNodesOn oracleRoles natSpec (Generic.Transcript.path natTr) = ∅ :=
  rfl

/-! ### 2. Larger errors -/

/-- The input relation: the claim is `true`. -/
def trueRel : Set ((Bool × OracleBundle.empty.Data) × Unit) := {z | z.1.1 = true}

/-- The verifier draws a bit `c` and outputs `s || c`. -/
def orStep : OracleScript Bool OracleBundle.empty Bool OracleBundle.empty bitSpec Unit Unit :=
  sampleChallenge Bool (fun _ => true) fun s c => s || c

/-- Knowledge soundness of `orStep` at error `1 / |Bool|` gives it at error `1`. -/
example
    (h : (oracleVerifier orStep).rbrKnowledgeSoundnessOfNodes (fun x w => (x, w) ∈ trueRel)
      (fun _ _ o w => (o, w) ∈ trueRel) ⟨uniformDraw bitSpec⟩
      (fun _ => (1 : ℝ≥0∞) / (Nat.card Bool : ℝ≥0∞))) :
    (oracleVerifier orStep).rbrKnowledgeSoundnessOfNodes (fun x w => (x, w) ∈ trueRel)
      (fun _ _ o w => (o, w) ∈ trueRel) ⟨uniformDraw bitSpec⟩ (fun _ => 1) :=
  OracleVerifier.rbrKnowledgeSoundnessOfNodes_mono h fun _ => by
    rw [one_div, ← SampleableType.prEvent_uniformSample_eq_singleton_natCard true]
    exact prEvent_le_one _

/-! ### 3. Challenge-free impossibility -/

/-- The verifier reads a number, records a check that always passes and outputs the number. -/
def openStep : OracleScript ℕ OracleBundle.empty ℕ OracleBundle.empty natSpec Unit Unit :=
  sendChecked ℕ (fun _ _ _ => 0) (fun _ _ => true) fun _ m => m

/-- From the claim `0` with no witness, the verifier accepts the message `7` with an output in the
full output relation, on a transcript with no challenge. So it is not knowledge sound. -/
example (draw : QueryImpl (challengeSpec oracleRoles natSpec) ProbComp)
    (ε : ChallengeNode oracleRoles natSpec → ℝ≥0∞) :
    ¬ (oracleVerifier openStep).rbrKnowledgeSoundnessOfNodes
      (fun (_ : ℕ × OracleBundle.empty.Data) (_ : Unit) => False)
      (fun _ _ _ (_ : Unit) => True) draw ε :=
  OracleVerifier.not_rbrKnowledgeSoundnessOfNodes_of_noChallenge (0, ()) (fun _ h => h)
    ⟨(7 : ℕ), ⟨⟩⟩ () (by
      rw [openStep, oracleVerifier_validAcceptance_iff, eval_sendChecked]
      exact ⟨by simp, trivial⟩) rfl

/-! ### 4. Error one -/

/-- With no input witness, a valid output at every challenge of `bitSpec` forces the error at the
challenge to be at least `1`, at every draw. -/
example {draw : QueryImpl (challengeSpec oracleRoles bitSpec) ProbComp}
    {ε : ChallengeNode oracleRoles bitSpec → ℝ≥0∞}
    (hsound : rbrKnowledgeSoundnessOfNodes oracleRoles bitSpec (StmtIn := Unit)
      (WitIn := fun _ => Unit) (W := fun _ _ => Unit) (fun _ _ => False) (fun _ _ _ => True)
      draw ε) :
    1 ≤ ε ⟨.inl ⟨⟩, rfl⟩ :=
  one_le_of_rbrKnowledgeSoundnessOfNodes_of_escape hsound rfl () (fun _ h => h)
    fun _ => ⟨⟨⟩, (), rfl, trivial⟩

/-- The same at the uniform draw, through the escape probability: every challenge escapes, so
the event has probability `1`. -/
example {ε : ChallengeNode oracleRoles bitSpec → ℝ≥0∞}
    (hsound : rbrKnowledgeSoundnessOfNodes oracleRoles bitSpec (StmtIn := Unit)
      (WitIn := fun _ => Unit) (W := fun _ _ => Unit) (fun _ _ => False) (fun _ _ _ => True)
      ⟨uniformDraw bitSpec⟩ ε) :
    1 ≤ ε ⟨.inl ⟨⟩, rfl⟩ := by
  have := prEvent_escape_le_of_rbrKnowledgeSoundnessOfNodes hsound rfl () fun _ h => h
  refine le_trans ?_ this
  refine (prEvent_eq_one_of_forall_mem_support _ _ ?_).ge
  exact fun _ _ => ⟨⟨⟩, (), rfl, trivial⟩

end Security.ChallengeBoundsTests
