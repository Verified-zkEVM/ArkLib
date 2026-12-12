/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.FiatShamir.Grind
import VCVio.OracleComp.FinRatPMF

/-! Tests for grinding. The protocol has one prover message and one Boolean challenge, and the
verifier accepts when the challenge equals the message. Grinding inserts a Boolean nonce before the
challenge and extends the challenge by a proof-of-work word of one bit. -/

namespace Interactive.Tests.Grinding

open PFunctor FreeM OracleSpec OracleComp
open scoped ENNReal

private abbrev protocolSpec : ProtocolSpec :=
  .message Bool fun _ => .challenge Bool .done

private abbrev bits : ChallengeNode plainRoles protocolSpec → ℕ := fun _ => 1

private abbrev nonceTy : ChallengeNode plainRoles protocolSpec → Type := fun _ => Bool

private abbrev groundSpec : ProtocolSpec := protocolSpec.withGrinding bits nonceTy

-- The protocol with grinding sends the message, then the nonce, then the word and the challenge.
example : groundSpec =
    .message Bool fun _ => .message Bool fun _ => .challenge (Fin 2 × Bool) .done := rfl

private instance : DecidableEq (ChallengeNode plainRoles protocolSpec) := by
  letI : DecidableEq (Node protocolSpec) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((m : Bool) × (PUnit ⊕ ((_ : Unit) × PEmpty)))))
  infer_instance

private instance : DecidableEq (ChallengeNode plainRoles groundSpec) := by
  letI : DecidableEq (Node groundSpec) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((m : Bool) × (PUnit ⊕ ((n : Bool) ×
      (PUnit ⊕ ((_ : Unit) × PEmpty)))))))
  infer_instance

private instance (q : ChallengeNode plainRoles protocolSpec) :
    SampleableType (challengeSpec plainRoles protocolSpec q) := by
  obtain ⟨(_ | ⟨_, _ | ⟨_, impossible⟩⟩), h⟩ := q
  · contradiction
  · exact (inferInstance : SampleableType Bool)
  · nomatch impossible

private abbrev worldSpec : OracleSpec Unit := fun _ => Bool

private def verifier : Verifier worldSpec protocolSpec Unit Unit where
  verify _ tr := if (show Bool from tr.1) == (show Bool from tr.2.1) then pure () else failure

private def acceptProb (V : Verifier worldSpec groundSpec Unit Unit) (tr : Transcript groundSpec) :
    ℚ :=
  (simulateQ FinRatPMF.finRatImpl (V.verify () tr).run).prob (some ())

-- The verifier with grinding accepts when the word is zero and the challenge equals the message,
-- whatever the nonce. It rejects a nonzero word and a challenge that differs from the message.
run_cmd do
  let V := verifier.withGrinding bits nonceTy
  let accepted : List (Transcript groundSpec) :=
    [⟨true, false, (0, true), ⟨⟩⟩, ⟨true, true, (0, true), ⟨⟩⟩, ⟨false, true, (0, false), ⟨⟩⟩]
  let rejected : List (Transcript groundSpec) :=
    [⟨true, false, (1, true), ⟨⟩⟩, ⟨true, false, (0, false), ⟨⟩⟩, ⟨false, true, (1, false), ⟨⟩⟩]
  unless accepted.all (acceptProb V · == 1) do
    throwError "the verifier with grinding should accept a zero word and a matching challenge"
  unless rejected.all (acceptProb V · == 0) do
    throwError "the verifier with grinding should reject a nonzero word or a wrong challenge"

/-- The challenge node of `protocolSpec` after the message `m`. -/
private abbrev plainNode (m : Bool) : ChallengeNode plainRoles protocolSpec :=
  ⟨.inr ⟨m, .inl ⟨⟩⟩, rfl⟩

/-- The challenge node of `groundSpec` after the message `m` and the nonce `n`. -/
private abbrev groundNode (m n : Bool) : ChallengeNode plainRoles groundSpec :=
  ⟨.inr ⟨m, .inr ⟨n, .inl ⟨⟩⟩⟩, rfl⟩

example (m n : Bool) : (groundNode m n).original = plainNode m := rfl
example (m n : Bool) : (groundNode m n).nonce = n := rfl

-- Two nonces at the same node give two different random-oracle keys.
example (m : Bool) : ((), groundNode m false) ≠ ((), groundNode m true) := by
  intro h
  exact absurd (congrArg (fun key => key.2.nonce) h) (show false ≠ true by decide)

-- With one bit, the error `1 / 2` of the original protocol becomes `1 / 4`.
example (m n : Bool) :
    (fun c : ChallengeNode plainRoles groundSpec =>
      (fun _ => (1 / 2 : ℝ≥0∞)) c.original * ((2 : ℝ≥0∞) ^ bits c.original)⁻¹)
        (groundNode m n) = 1 / 4 := by
  change (1 / 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1)⁻¹ = 1 / 4
  rw [pow_one, one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

-- With zero bits, the error is unchanged.
example (ε : ChallengeNode plainRoles protocolSpec → ℝ≥0∞)
    (c : ChallengeNode plainRoles protocolSpec) :
    ε c * ((2 : ℝ≥0∞) ^ (0 : ℕ))⁻¹ = ε c := by
  simp

-- A search over two distinct fresh nonces fails with probability `(1 - 1 / 2) ^ 2 = 1 / 4`, as
-- `FiatShamir.prEvent_searchNonce_eq_none` states.
run_cmd do
  let search := FiatShamir.searchNonce (StmtIn := Unit) () (groundNode true false) [false, true]
  let run := (simulateQ (keyedChallengeSpec Unit groundSpec).randomOracle search).run ∅
  let dist := simulateQ FinRatPMF.finRatImpl ((fun r => r.1.isNone) <$> run)
  unless dist.prob true == 1 / 4 do
    throwError "the search over two fresh nonces should fail with probability 1 / 4"

#print axioms prEvent_powWord_eq_zero_and
#print axioms rbrSoundness_withGrinding
#print axioms rbrKnowledgeSoundnessOfNodes_withGrinding
#print axioms Verifier.rbrSoundness_withGrinding
#print axioms Verifier.rbrKnowledgeSoundnessOfNodes_withGrinding
#print axioms Verifier.srSoundness_withGrinding
#print axioms Verifier.srKnowledgeSoundness_withGrinding
#print axioms Verifier.fiatShamir_soundness_withGrinding
#print axioms Verifier.fiatShamir_knowledgeSoundness_withGrinding
#print axioms FiatShamir.prEvent_searchKeys_eq_none
#print axioms FiatShamir.prEvent_searchNonce_eq_none

end Interactive.Tests.Grinding
