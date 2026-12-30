/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.FiatShamir.Salt
import ArkLibTest.Interactive.Security
import VCVio.OracleComp.FinRatPMF

/-! Tests for salting a protocol. The protocol has one prover message and one challenge, and the
verifier accepts when the challenge equals the message. Salting inserts a Boolean salt before the
challenge. -/

namespace Interactive.Tests.Salt

open PFunctor FreeM OracleSpec OracleComp
open scoped ENNReal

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

/-! ### Two challenges: replacing a later salt keeps the earlier one

The protocol `twoSpec` has two Boolean challenges, and salting puts a Boolean salt before each.
Replacing the salt at the second challenge keeps the salt at the first. -/

private abbrev twoSpec : ProtocolSpec := .challenge Bool (.challenge Bool .done)

private abbrev twoSaltTy : ChallengeNode plainRoles twoSpec → Type := fun _ => Bool

private abbrev twoSalted : ProtocolSpec := twoSpec.salt twoSaltTy

private instance : DecidableEq (ChallengeNode plainRoles twoSalted) := by
  letI : DecidableEq (Node twoSalted) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((s : Bool) × (PUnit ⊕ ((_ : Unit) × (PUnit ⊕ ((s' : Bool) ×
      (PUnit ⊕ ((_ : Unit) × PEmpty)))))))))
  infer_instance

/-- The second challenge node of `twoSalted`, after the salt `s₁` and then the salt `s₂`. -/
private abbrev secondNode (s₁ s₂ : Bool) : ChallengeNode plainRoles twoSalted :=
  ⟨.inr ⟨s₁, .inr ⟨(), .inr ⟨s₂, .inl ⟨⟩⟩⟩⟩, rfl⟩

-- Replacing the salt at the second challenge writes the new salt and keeps the first one.
example : (secondNode true false).replaceInserted true = secondNode true true := rfl
example : (secondNode false false).replaceInserted true = secondNode false true := rfl

-- The result differs from the node that has the other first salt.
example : (secondNode true false).replaceInserted true ≠ secondNode false true := by decide

/-! ### Fiat–Shamir security of the salted coin verifier

`SecurityTests.coinVerifier` reads a shared counter and accepts a true statement or a true
challenge. It is round-by-round sound and knowledge sound with error `1 / 2`, and no smaller error
holds (`SecurityTests.coin_not_rbrSoundnessUsing`). Salting it with a Boolean salt keeps that error.
With one challenge on every path and no counted prover query, the Fiat–Shamir error of the salted
verifier is `(0 + 1) * (1 / 2) = 1 / 2`. -/

section Coin

open SecurityTests

/-- A Boolean salt before the challenge of the coin protocol. -/
private abbrev coinSaltTy : ChallengeNode plainRoles coin → Type := fun _ => Bool

/-- The salted coin protocol. -/
private abbrev coinSalted : ProtocolSpec := coin.salt coinSaltTy

/-- Equality of challenge nodes of `coinSalted`, which key the random oracle. -/
private instance : DecidableEq (ChallengeNode plainRoles coinSalted) := by
  letI : DecidableEq (Node coinSalted) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((s : Bool) × (PUnit ⊕ ((_ : Unit) × PEmpty)))))
  infer_instance

/-- The challenge of `coinSalted` is a uniform Boolean. -/
private instance (c : ChallengeNode plainRoles coinSalted) :
    SampleableType (challengeSpec plainRoles coinSalted c) := by
  obtain ⟨(_ | ⟨_, _ | ⟨_, impossible⟩⟩), h⟩ := c
  · contradiction
  · exact (inferInstance : SampleableType Bool)
  · nomatch impossible

/-- No counted query and one challenge give `(0 + 1) * (1 / 2) = 1 / 2`. -/
private theorem one_mul_half : ((0 + 1 : ℕ) : ℝ≥0∞) * (1 / 2) = 1 / 2 := by
  simp

/-- **Fiat–Shamir soundness of the salted coin verifier.** With one challenge and no counted
prover query, the Fiat–Shamir transform of the salted coin verifier is sound with error
`1 / 2`. -/
theorem coin_fiatShamir_soundness_ignoreSalt :
    NARG.Verifier.soundness (coinVerifier.ignoreSalt coinSaltTy).fiatShamir
      (counterWorld.prod (.cached _)) (fun _ => True) boolRelation.language anyOutput.language 0
      (1 / 2) := by
  have h := coinVerifier.fiatShamir_soundness_ignoreSalt (S := coinSaltTy) counterWorld
    (fun _ => True) 0 coin_rbrSoundness_uniform (fun _ => trivial) (fun _ => le_rfl)
    card_challengeNodesOn_coin_le
  rwa [one_mul_half] at h

/-- The decoder of the compiled salted coin verifier: the accepted statement is the claim and the
decoded witness, and the extractor's input witness is `()`. -/
private def coinSaltedDecoder :
    Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path coinSalted))
      (roles := plainRoles) (ProverOut := fun _ => Nat) (WitOut := fun _ => Unit) Nat Nat where
  claim _ n := some n
  witness _ t _ := some t
  convert _ _ _ := ()

/-- **Fiat–Shamir knowledge soundness of the salted coin verifier.** With no counted prover query,
the extractor built from `coinKnowledge` meets the error `1 / 2` for the concrete decoder
`coinSaltedDecoder`. -/
theorem coin_fiatShamir_knowledgeSoundnessWithExtractor_ignoreSalt :
    NARG.Verifier.knowledgeSoundnessWithExtractor (coinVerifier.ignoreSalt coinSaltTy).fiatShamir
      (counterWorld.prod (.cached _)) (fun _ => True) boolRelation anyOutput 0
      (fun _ => coinSaltedDecoder)
      (coinKnowledge.srExtractorOfInserted (fun _ x => x) (WitOut := fun _ _ => Unit)
        fun _ _ _ => some ()).toNARG (1 / 2) := by
  have h := coinVerifier.fiatShamir_knowledgeSoundnessWithExtractor_ignoreSalt (S := coinSaltTy)
    counterWorld (fun _ => True) (fun _ => coinSaltedDecoder) (inputRelation := boolRelation)
    (outputRelation := anyOutput) (W := fun _ _ => Unit) (relOut := fun _ _ _ _ => True)
    coinKnowledge coinKnowledge_locallyBounded_uniform (fun _ _ _ => some ())
    (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) (fun _ => trivial) (fun _ => le_rfl)
    card_challengeNodesOn_coin_le 0
  rwa [one_mul_half] at h

/-- The same decoder gives one extractor for every budget `q`, with error `(q + 1) * (1 / 2)`. -/
example : NARG.Verifier.knowledgeSoundness (coinVerifier.ignoreSalt coinSaltTy).fiatShamir
    (counterWorld.prod (.cached _)) (fun _ => True) boolRelation anyOutput
    (fun _ => coinSaltedDecoder) (fun q => (q + 1 : ℕ) * (1 / 2)) :=
  coinVerifier.fiatShamir_knowledgeSoundness_ignoreSalt counterWorld (fun _ => True)
    (fun _ => coinSaltedDecoder) (W := fun _ _ => Unit) (relOut := fun _ _ _ _ => True)
    coin_rbrKnowledgeSoundness_uniform (fun _ _ _ => some ())
    (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) (fun _ => trivial) (fun _ => le_rfl)
    card_challengeNodesOn_coin_le

end Coin

#print axioms ChallengeNode.ne_of_salt_ne
#print axioms rbrSoundness_salt
#print axioms rbrKnowledgeSoundness_salt
#print axioms Verifier.rbrSoundness_ignoreSalt
#print axioms Verifier.rbrKnowledgeSoundness_ignoreSalt
#print axioms Verifier.srSoundness_ignoreSalt
#print axioms Verifier.srKnowledgeSoundness_ignoreSalt
#print axioms keyedChallenge_ne_of_salt_ne
#print axioms Verifier.fiatShamir_soundness_ignoreSalt
#print axioms Verifier.fiatShamir_knowledgeSoundness_ignoreSalt
#print axioms Verifier.fiatShamir_knowledgeSoundnessWithExtractor_ignoreSalt
#print axioms coin_fiatShamir_soundness_ignoreSalt
#print axioms coin_fiatShamir_knowledgeSoundnessWithExtractor_ignoreSalt
#print axioms KnowledgeStateFunction.srExtractor_ofInserted

end Interactive.Tests.Salt
