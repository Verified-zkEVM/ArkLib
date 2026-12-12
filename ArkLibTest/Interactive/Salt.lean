/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.FiatShamir.Salt
import VCVio.OracleComp.FinRatPMF

/-! Tests for salting a protocol. The protocol has one prover message and one challenge, and the
verifier accepts when the challenge equals the message. Salting inserts a Boolean salt before the
challenge. -/

namespace Interactive.Tests.Salt

open PFunctor FreeM OracleSpec OracleComp

private abbrev protocolSpec : ProtocolSpec :=
  .message Bool fun _ => .challenge Bool .done

private abbrev saltTy : ChallengeNode plainRoles protocolSpec → Type := fun _ => Bool

private abbrev saltedSpec : ProtocolSpec := protocolSpec.salt saltTy

private instance : DecidableEq (ChallengeNode plainRoles protocolSpec) := by
  letI : DecidableEq (Node protocolSpec) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((m : Bool) × (PUnit ⊕ ((_ : Unit) × PEmpty)))))
  infer_instance

-- The salted protocol sends the message, then the salt, then the challenge.
example : saltedSpec = .message Bool fun _ => .message Bool fun _ => .challenge Bool .done := rfl

private abbrev worldSpec : OracleSpec Unit := fun _ => Bool

private def verifier : Verifier worldSpec protocolSpec Unit Unit where
  verify _ tr := if (show Bool from tr.1) == (show Bool from tr.2.1) then pure () else failure

private def acceptProb (V : Verifier worldSpec saltedSpec Unit Unit) (tr : Transcript saltedSpec) :
    ℚ :=
  (simulateQ FinRatPMF.finRatImpl (V.verify () tr).run).prob (some ())

-- The salted verifier ignores the salt: it accepts both salts when the challenge equals the
-- message, and rejects both salts otherwise.
run_cmd do
  let V := verifier.ignoreSalt saltTy
  let accepted : List (Transcript saltedSpec) :=
    [⟨true, false, true, ⟨⟩⟩, ⟨true, true, true, ⟨⟩⟩, ⟨false, true, false, ⟨⟩⟩]
  let rejected : List (Transcript saltedSpec) :=
    [⟨true, false, false, ⟨⟩⟩, ⟨false, true, true, ⟨⟩⟩]
  unless accepted.all (acceptProb V · == 1) do
    throwError "the salted verifier should accept when the challenge equals the message"
  unless rejected.all (acceptProb V · == 0) do
    throwError "the salted verifier should reject when the challenge differs from the message"

/-- The challenge node of `protocolSpec` after the message `m`. -/
private abbrev plainNode (m : Bool) : ChallengeNode plainRoles protocolSpec :=
  ⟨.inr ⟨m, .inl ⟨⟩⟩, rfl⟩

/-- The challenge node of `saltedSpec` after the message `m` and the salt `s`. -/
private abbrev saltedNode (m s : Bool) : ChallengeNode plainRoles saltedSpec :=
  ⟨.inr ⟨m, .inr ⟨s, .inl ⟨⟩⟩⟩, rfl⟩

-- Unsalting forgets the salt and keeps the message.
example (m s : Bool) : (saltedNode m s).unsalt = plainNode m := rfl
example (m s : Bool) : (saltedNode m s).salt = s := rfl

-- Two salts at the same node give two different challenge nodes.
example (m : Bool) : saltedNode m false ≠ saltedNode m true :=
  ChallengeNode.ne_of_salt_ne rfl (show false ≠ true by decide)

-- The error of the salted protocol at a node is the error of the original protocol at its
-- unsalted node. Here the original error is `1 / 4` after the message `true` and `1 / 2` after
-- the message `false`.
example (s : Bool) :
    (fun c : ChallengeNode plainRoles saltedSpec =>
      (fun c' => if c' = plainNode true then (1 / 4 : ENNReal) else 1 / 2) c.unsalt)
        (saltedNode true s) = 1 / 4 := by
  change (if plainNode true = plainNode true then (1 / 4 : ENNReal) else 1 / 2) = 1 / 4
  exact ite_eq_left_iff.mpr fun h => (h rfl).elim

example (s : Bool) :
    (fun c : ChallengeNode plainRoles saltedSpec =>
      (fun c' => if c' = plainNode true then (1 / 4 : ENNReal) else 1 / 2) c.unsalt)
        (saltedNode false s) = 1 / 2 := by
  change (if plainNode false = plainNode true then (1 / 4 : ENNReal) else 1 / 2) = 1 / 2
  exact ite_eq_right_iff.mpr fun h => absurd h (by decide)

#print axioms ChallengeNode.ne_of_salt_ne
#print axioms rbrSoundness_salt
#print axioms rbrKnowledgeSoundnessOfNodes_salt
#print axioms Verifier.rbrSoundness_ignoreSalt
#print axioms Verifier.rbrKnowledgeSoundnessOfNodes_ignoreSalt
#print axioms Verifier.srSoundness_ignoreSalt
#print axioms Verifier.srKnowledgeSoundness_ignoreSalt
#print axioms keyedChallenge_ne_of_salt_ne
#print axioms Verifier.fiatShamir_soundness_ignoreSalt
#print axioms Verifier.fiatShamir_knowledgeSoundness_ignoreSalt

end Interactive.Tests.Salt
