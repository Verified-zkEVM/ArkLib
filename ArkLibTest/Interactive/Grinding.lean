/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.FiatShamir.Grind
import ArkLibTest.Interactive.Security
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

-- A search over two distinct fresh nonces fails with probability `(1 - 1 / 2) ^ 2 = 1 / 4`, as
-- `FiatShamir.prEvent_searchNonce_eq_none` states.
run_cmd do
  let search := FiatShamir.searchNonce (StmtIn := Unit) () (groundNode true false) [false, true]
  let run := (simulateQ (keyedChallengeSpec Unit groundSpec).randomOracle search).run ∅
  let dist := simulateQ FinRatPMF.finRatImpl ((fun r => r.1.isNone) <$> run)
  unless dist.prob true == 1 / 4 do
    throwError "the search over two fresh nonces should fail with probability 1 / 4"

-- A search that starts from a cache whose first key already passes returns that key, and leaves
-- the key of the second nonce out of the cache: the cached answer is not a fresh attempt.
run_cmd do
  let firstKey : Unit × ChallengeNode plainRoles groundSpec := ((), groundNode true false)
  let secondKey : Unit × ChallengeNode plainRoles groundSpec := ((), groundNode true true)
  let cache : (keyedChallengeSpec Unit groundSpec).QueryCache :=
    (∅ : (keyedChallengeSpec Unit groundSpec).QueryCache).cacheQuery firstKey
      (show Fin 2 × Bool from (0, true))
  let search := FiatShamir.searchNonce (StmtIn := Unit) () (groundNode true false) [false, true]
  let run := (simulateQ (keyedChallengeSpec Unit groundSpec).randomOracle search).run cache
  let untouched := fun (r : Option ((key : Unit × ChallengeNode plainRoles groundSpec) ×
      (keyedChallengeSpec Unit groundSpec).Range key) ×
      (keyedChallengeSpec Unit groundSpec).QueryCache) =>
    (match r.1 with
      | some ⟨key, _⟩ => decide (key = firstKey)
      | none => false) && (r.2 secondKey).isNone
  let dist := simulateQ FinRatPMF.finRatImpl (untouched <$> run)
  unless dist.prob true == 1 do
    throwError "a cached passing answer should end the search before the second nonce"

/-! ### Zero bits and one-value nonces

With zero bits and `PUnit` nonces, grinding is off: the verifier with grinding accepts exactly the
transcripts that the source verifier accepts. -/

/-- Zero proof-of-work bits at every node. -/
private abbrev zeroBits : ChallengeNode plainRoles protocolSpec → ℕ := fun _ => 0

/-- A nonce type with one value at every node. -/
private abbrev unitNonce : ChallengeNode plainRoles protocolSpec → Type := fun _ => PUnit

/-- The protocol with grinding switched off: zero bits and one-value nonces. -/
private abbrev offSpec : ProtocolSpec := protocolSpec.withGrinding zeroBits unitNonce

example : offSpec =
    .message Bool fun _ => .message PUnit fun _ => .challenge (Fin 1 × Bool) .done := rfl

-- Each transcript of the source protocol and its copy with the one nonce and the zero word get the
-- same verdict.
run_cmd do
  let V := verifier.withGrinding zeroBits unitNonce
  for m in [false, true] do
    for x in [false, true] do
      let source := (simulateQ FinRatPMF.finRatImpl (verifier.verify () ⟨m, x, ⟨⟩⟩).run).prob
        (some ())
      let ground : Transcript offSpec := ⟨m, PUnit.unit, (0, x), ⟨⟩⟩
      let grinding := (simulateQ FinRatPMF.finRatImpl (V.verify () ground).run).prob (some ())
      unless source == grinding do
        throwError "with zero bits the verifier with grinding should agree with the source"

/-! ### Fiat–Shamir security of the coin verifier with grinding

`SecurityTests.coinVerifier` reads a shared counter and accepts a true statement or a true
challenge. It is round-by-round sound and knowledge sound with error `1 / 2`, and no smaller error
holds (`SecurityTests.coin_not_rbrSoundness`). Grinding with one bit and a Boolean nonce scales
that error to `1 / 4`. With one challenge on every path and one counted prover query, the
Fiat–Shamir error is `(1 + 1) * (1 / 4) = 1 / 2`. -/

section Coin

open SecurityTests

/-- One proof-of-work bit at the challenge of the coin protocol. -/
private abbrev coinBits : ChallengeNode plainRoles coin → ℕ := fun _ => 1

/-- A Boolean nonce before the challenge of the coin protocol. -/
private abbrev coinNonce : ChallengeNode plainRoles coin → Type := fun _ => Bool

/-- The coin protocol with a Boolean nonce and a one-bit word. -/
private abbrev coinGround : ProtocolSpec := coin.withGrinding coinBits coinNonce

/-- Equality of challenge nodes of `coinGround`, which key the random oracle. -/
private instance : DecidableEq (ChallengeNode plainRoles coinGround) := by
  letI : DecidableEq (Node coinGround) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((n : Bool) × (PUnit ⊕ ((_ : Unit) × PEmpty)))))
  infer_instance

/-- The challenge of `coinGround` is a uniform word and a uniform Boolean. -/
private instance (c : ChallengeNode plainRoles coinGround) :
    SampleableType (challengeSpec plainRoles coinGround c) := by
  obtain ⟨(_ | ⟨_, _ | ⟨_, impossible⟩⟩), h⟩ := c
  · contradiction
  · exact (inferInstance : SampleableType (PowWord 1 × Bool))
  · nomatch impossible

/-- The scaled error at the challenge node: `1 / 2 * (2 ^ 1)⁻¹ = 1 / 4`. -/
private theorem coin_grindError (c : ChallengeNode plainRoles coin) :
    (1 / 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ coinBits c)⁻¹ ≤ 1 / 4 := by
  change (1 / 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 1)⁻¹ ≤ 1 / 4
  rw [pow_one, one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

/-- One counted query and one challenge give `(1 + 1) * (1 / 4) = 1 / 2`. -/
private theorem two_mul_quarter : ((1 + 1 : ℕ) : ℝ≥0∞) * (1 / 4) = 1 / 2 := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, one_div, one_div,
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc]
  norm_num [ENNReal.mul_inv_cancel]

/-- **Fiat–Shamir soundness of the coin verifier with grinding.** With one bit of grinding, one
challenge and one counted prover query, the Fiat–Shamir transform of the coin verifier with
grinding is sound with error `1 / 2`. -/
theorem coin_fiatShamir_soundness_withGrinding :
    NARG.Verifier.soundness (coinVerifier.withGrinding coinBits coinNonce).fiatShamir
      (counterWorld.prod (.cached _)) (fun _ => True) boolRelation.language anyOutput.language 1
      (1 / 2) := by
  have h := coinVerifier.fiatShamir_soundness_withGrinding (b := coinBits) (Nonce := coinNonce)
    counterWorld (fun _ => True) 1 coin_rbrSoundness_uniform (fun _ => trivial) coin_grindError
    card_challengeNodesOn_coin_le
  rwa [two_mul_quarter] at h

/-- The decoder of the compiled coin verifier: the accepted statement is the claim and the decoded
witness, and the extractor's input witness is `()`. -/
private def coinGroundDecoder :
    Extractor.OutputDecoder (protocol := ProtocolSpec.narg (Path coinGround))
      (roles := plainRoles) (ProverOut := fun _ => Nat) (WitOut := fun _ => Unit) Nat Nat where
  claim _ n := some n
  witness _ t _ := some t
  convert _ _ _ := ()

/-- **Fiat–Shamir knowledge soundness of the coin verifier with grinding.** At one counted prover
query, the extractor built from `coinKnowledge` meets the error `1 / 2` for the concrete decoder
`coinGroundDecoder`. -/
theorem coin_fiatShamir_knowledgeSoundnessWith_withGrinding :
    NARG.Verifier.knowledgeSoundnessWith (coinVerifier.withGrinding coinBits coinNonce).fiatShamir
      (counterWorld.prod (.cached _)) (fun _ => True) boolRelation anyOutput 1
      (fun _ => coinGroundDecoder)
      ((coinKnowledge.ofInserted coinKnowledge_locallyBoundedOfNodes_uniform (fun _ x => x.2)
        (fun _ x => decide (x.1 = 0)) ProtocolSpec.InsertBound.withGrinding_decide).srExtractor
        (WitOut := fun _ _ => Unit) fun _ _ _ => some ()).toNARG (1 / 2) := by
  have h := coinVerifier.fiatShamir_knowledgeSoundnessWith_withGrinding counterWorld
    (fun _ => True) (fun _ => coinGroundDecoder) (inputRelation := boolRelation)
    (outputRelation := anyOutput) (W := fun _ _ => Unit) (relOut := fun _ _ _ _ => True)
    coinKnowledge coinKnowledge_locallyBoundedOfNodes_uniform
    (fun _ _ _ => some ()) (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) (fun _ => trivial)
    coin_grindError card_challengeNodesOn_coin_le 1
  rwa [two_mul_quarter] at h

/-- The same decoder gives one extractor for every budget `q`, with error `(q + 1) * (1 / 4)`. -/
example : NARG.Verifier.knowledgeSoundness
    (coinVerifier.withGrinding coinBits coinNonce).fiatShamir (counterWorld.prod (.cached _))
    (fun _ => True) boolRelation anyOutput (fun _ => coinGroundDecoder)
    (fun q => (q + 1 : ℕ) * (1 / 4)) :=
  coinVerifier.fiatShamir_knowledgeSoundness_withGrinding counterWorld (fun _ => True)
    (fun _ => coinGroundDecoder) (W := fun _ _ => Unit) (relOut := fun _ _ _ _ => True)
    coin_rbrKnowledgeSoundness_uniform (fun _ _ _ => some ())
    (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) (fun _ => trivial) coin_grindError
    card_challengeNodesOn_coin_le

end Coin

#print axioms prEvent_powWord_eq_zero_and
#print axioms rbrSoundness_withGrinding
#print axioms rbrKnowledgeSoundnessOfNodes_withGrinding
#print axioms Verifier.rbrSoundness_withGrinding
#print axioms Verifier.rbrKnowledgeSoundnessOfNodes_withGrinding
#print axioms Verifier.srSoundness_withGrinding
#print axioms Verifier.srKnowledgeSoundness_withGrinding
#print axioms Verifier.fiatShamir_soundness_withGrinding
#print axioms Verifier.fiatShamir_knowledgeSoundness_withGrinding
#print axioms Verifier.fiatShamir_knowledgeSoundnessWith_withGrinding
#print axioms coin_fiatShamir_soundness_withGrinding
#print axioms coin_fiatShamir_knowledgeSoundnessWith_withGrinding
#print axioms FiatShamir.prEvent_searchKeys_eq_none
#print axioms FiatShamir.prEvent_searchNonce_eq_none

end Interactive.Tests.Grinding
