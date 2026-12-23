/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/

import ArkLib.Interactive.Choreo.FiatShamir
import ArkLib.Interactive.FiatShamir.DuplexSponge.SaltedVerifier
import ArkLib.Interactive.Security.StateRestoration.Salt
import ArkLib.ProofSystem.Sumcheck.Loop
import Mathlib.Algebra.Field.ZMod
import VCVio.OracleComp.FinRatPMF

/-! Tests for the salt of duplex-sponge Fiat–Shamir, `prependSaltVerifier V δ`.

* Keys: a challenge key of the salted protocol is the statement, the salt and the node without
  the salt. A different salt gives a different key at the same node. The cached random oracle
  replays the answer of a repeated key, and two different keys can still receive equal answers.
* Sum-check: two rounds of Sum-check of degree one over `ZMod 17` are round-by-round sound with
  error `1/17` per round. Both the one salt of `prependSaltVerifier` and a salt before every
  challenge (`Verifier.ignoreSalt`) give state-restoration error `(Q + 2)/17`.

Parts of this file were produced with Claude (Anthropic).
-/

namespace Interactive.Tests.DuplexSpongeSaltedVerifier

open Interactive.DuplexSponge OracleComp OracleSpec Interaction PFunctor FreeM
  Interaction.TwoParty.Lens
open scoped ENNReal

/-! ## Keys

The protocol `base` has one Boolean challenge. The salted protocol sends a salt of one Boolean
first. -/

private abbrev base : ProtocolSpec := .challenge Bool .done

private abbrev salted : ProtocolSpec := saltedProtocol Bool 1 base

-- The salt is the first prover message.
example : salted = .message (Vector Bool 1) fun _ => .challenge Bool .done := rfl

private instance (c : ChallengeNode plainRoles base) :
    SampleableType (challengeSpec plainRoles base c) := by
  obtain ⟨(_ | ⟨_, impossible⟩), _⟩ := c
  · exact (inferInstance : SampleableType Bool)
  · nomatch impossible

/-- Equality of challenge nodes of `salted`, which key the random oracle. -/
private instance : DecidableEq (ChallengeNode plainRoles salted) := by
  letI : DecidableEq (Node salted) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((s : Vector Bool 1) × (PUnit ⊕ ((_ : Unit) × PEmpty)))))
  infer_instance

/-- The challenge node of `base`. -/
private abbrev baseNode : ChallengeNode plainRoles base := ⟨.inl ⟨⟩, rfl⟩

/-- The challenge node of `salted` after the salt `s`. -/
private abbrev saltedNode (s : Vector Bool 1) : ChallengeNode plainRoles salted :=
  ⟨.inr ⟨s, .inl ⟨⟩⟩, rfl⟩

-- The node records its salt, and dropping the salt gives the node of `base`.
example (s : Vector Bool 1) : (saltedNode s).firstMessage = s := rfl
example (s : Vector Bool 1) : (saltedNode s).dropMessage = baseNode := rfl

-- The salt and the node of `base` determine the node.
example (c : ChallengeNode plainRoles salted) (hn : c.dropMessage = baseNode) :
    c = saltedNode c.firstMessage :=
  ChallengeNode.ext_firstMessage_dropMessage rfl hn

-- At a fixed statement, a different salt gives a different key.
example : (((), saltedNode #v[false]) : Unit × ChallengeNode plainRoles salted) ≠
    ((), saltedNode #v[true]) := by
  decide

/-- Query the keyed random oracle at the keys of the salts `s₁` and `s₂`, and test whether the
answers agree. -/
private def answersAgree (s₁ s₂ : Vector Bool 1) :
    OracleComp (keyedChallengeSpec Unit salted) Bool := do
  let a : Bool ← query (spec := keyedChallengeSpec Unit salted) ((), saltedNode s₁)
  let b : Bool ← query (spec := keyedChallengeSpec Unit salted) ((), saltedNode s₂)
  return a == b

/-- The probability that the cached random oracle, from an empty cache, gives equal answers. -/
private def agreeProb (s₁ s₂ : Vector Bool 1) : ℚ :=
  (simulateQ FinRatPMF.finRatImpl
    (Prod.fst <$> (simulateQ (keyedChallengeSpec Unit salted).randomOracle
      (answersAgree s₁ s₂)).run ∅)).prob true

-- A repeated key replays the cached answer. Two keys that differ only in the salt receive
-- independent answers, which agree with probability `1/2`.
run_cmd do
  unless agreeProb #v[false] #v[false] == 1 do
    throwError "a repeated key should replay the cached answer"
  unless agreeProb #v[false] #v[true] == 1 / 2 do
    throwError "two keys with different salts should agree with probability 1/2"

/-! ## Sum-check

Two rounds of Sum-check of degree one over `ZMod 17`, with the sum `0 + 1` of a summand over the
domain `![0, 1]`. -/

section Sumcheck

open Sumcheck Choreo

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

local instance : SampleableType (ZMod 17) := SampleableType.ofEquiv (ZMod.finEquiv 17).toEquiv

private abbrev sumcheckTwo : OracleProtocolSpec := sumcheckProtocolSpec (ZMod 17) 1 2

private abbrev Sc := oracleSummand (ZMod 17) 1

/-- The plain verifier of two rounds of Sum-check. -/
private noncomputable abbrev plainVerifier := (oracleVerifier (Sc.sumcheck ![0, 1] 2)).toPlain

private instance : DecidableEq ((ZMod 17 × Sc.Stmt 2) × (Sc.Oracle 2).Data) :=
  inferInstanceAs (DecidableEq ((ZMod 17 × Unit) × Input (ZMod 17) 1 2))

private noncomputable instance : DecidableEq (ChallengeNode plainRoles sumcheckTwo.toPlain) :=
  Classical.decEq _

/-- The plain verifier is round-by-round sound in every world. Round-by-round knowledge soundness
of the oracle verifier passes to the plain verifier (`toPlain_rbrKnowledgeSoundness`) and then
gives round-by-round soundness. -/
private theorem plain_rbrSoundness (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1}))
    [Nonempty world.State] :
    plainVerifier.rbrSoundness world.impl (Sc.language ![0, 1] 2) (Sc.language ![0, 1] 0)
      (fun c => sumcheckRbrError (ZMod 17) 1 2 c.erase) := by
  have hk := toPlain_rbrKnowledgeSoundness (W := fun _ _ => Unit)
      (oracleVerifier (Sc.sumcheck ![0, 1] 2)) world
      (Sc.sumcheck_rbrKnowledgeSoundness ![0, 1] 2)
  exact rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_unit hk

/-- Every path of the plain protocol meets at most two challenges. -/
private theorem card_le (path : Path sumcheckTwo.toPlain) :
    (challengeNodesOn plainRoles sumcheckTwo.toPlain path).card ≤ 2 := by
  rw [OracleProtocolSpec.card_challengeNodesOn_pathOfPlain]
  refine (card_challengeNodesOn_repeatDownProtocolSpec_le 2 OracleProtocolSpec.done
      (fun _ => 1) 0 (fun _ path => ?_) (fun _ => le_rfl) _).trans_eq rfl
  rcases path with ⟨_, _, ⟨⟩⟩
  rw [card_challengeNodesOn_sender (h := rfl), card_challengeNodesOn_receiver (h := rfl),
    challengeNodesOn_pure, Finset.card_empty]

/-- Each round has error at most `1/17`. -/
private theorem error_le (c : ChallengeNode plainRoles sumcheckTwo.toPlain) :
    sumcheckRbrError (ZMod 17) 1 2 c.erase ≤ 1 / 17 :=
  (sumcheckRbrError_le (ZMod 17) 1 2 _).trans_eq (by simp [ZMod.card])

/-- One salt before the first move: state-restoration error `(Q + 2)/17`. -/
theorem srSoundness_prependSalt (U : Type) (δ : ℕ)
    [DecidableEq (ChallengeNode plainRoles (saltedProtocol U δ sumcheckTwo.toPlain))]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (Q : ℕ) :
    (prependSaltVerifier (U := U) plainVerifier δ).srSoundness world (fun _ => True)
      (Sc.language ![0, 1] 2) (Sc.language ![0, 1] 0) Q ((Q + 2 : ℕ) * (1 / 17)) :=
  srSoundness_prependSaltVerifier_uniform (plain_rbrSoundness world) (fun _ => trivial) error_le
    card_le

/-- A salt before every challenge: state-restoration error `(Q + 2)/17`. -/
theorem srSoundness_ignoreSalt (S : ChallengeNode plainRoles sumcheckTwo.toPlain → Type)
    [DecidableEq (ChallengeNode plainRoles (sumcheckTwo.toPlain.salt S))]
    [∀ c, SampleableType (challengeSpec plainRoles (sumcheckTwo.toPlain.salt S) c)]
    (world : StatefulOracle unifSpec ([]ₒ : OracleSpec PEmpty.{1})) [Nonempty world.State]
    (Q : ℕ) :
    (plainVerifier.ignoreSalt S).srSoundness world (fun _ => True)
      (Sc.language ![0, 1] 2) (Sc.language ![0, 1] 0) Q ((Q + 2 : ℕ) * (1 / 17)) :=
  Verifier.srSoundness_ignoreSalt_uniform (plain_rbrSoundness world) (fun _ => trivial) error_le
    card_le

end Sumcheck

end Interactive.Tests.DuplexSpongeSaltedVerifier
