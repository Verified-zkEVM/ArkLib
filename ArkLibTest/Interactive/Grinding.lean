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
challenge and extends the challenge by a proof-of-work word. Most tests use the check
`GrindingCheck.powWord 1`, a word of one bit that passes when it is zero. The last tests use a
64-bit word that passes below a threshold, as spongefish does. -/

namespace Interactive.Tests.Grinding

open PFunctor FreeM OracleSpec OracleComp
open scoped ENNReal

private abbrev protocolSpec : ProtocolSpec :=
  .message Bool fun _ => .challenge Bool .done

/-- One proof-of-work bit at the challenge node. -/
private abbrev check : ChallengeNode plainRoles protocolSpec → GrindingCheck :=
  fun _ => .powWord 1

private abbrev nonceTy : ChallengeNode plainRoles protocolSpec → Type := fun _ => Bool

private abbrev groundSpec : ProtocolSpec := protocolSpec.withGrinding check nonceTy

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

/-- The probability that the verifier `V` accepts the transcript `tr`. -/
private def acceptProb {q : ProtocolSpec} (V : Verifier worldSpec q Unit Unit) (tr : Transcript q) :
    ℚ :=
  (simulateQ FinRatPMF.finRatImpl (V.verify () tr).run).prob (some ())

-- The verifier with grinding accepts when the word is zero and the challenge equals the message,
-- whatever the nonce. It rejects a nonzero word and a challenge that differs from the message.
run_cmd do
  let V := verifier.withGrinding check nonceTy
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

/-! ### Two challenges: replacing a later nonce keeps the earlier one

The protocol `twoSpec` has two Boolean challenges. With grinding, a nonce comes before each of
them. Replacing the nonce at the second challenge must keep the nonce at the first, because the
verifier completes the path with that earlier nonce. -/

private abbrev twoSpec : ProtocolSpec := .challenge Bool (.challenge Bool .done)

private abbrev twoCheck : ChallengeNode plainRoles twoSpec → GrindingCheck := fun _ => .powWord 1

private abbrev twoNonce : ChallengeNode plainRoles twoSpec → Type := fun _ => Bool

private abbrev twoGround : ProtocolSpec := twoSpec.withGrinding twoCheck twoNonce

private instance : DecidableEq (ChallengeNode plainRoles twoGround) := by
  letI : DecidableEq (Node twoGround) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((n : Bool) × (PUnit ⊕ ((_ : Unit) × (PUnit ⊕ ((n' : Bool) ×
      (PUnit ⊕ ((_ : Unit) × PEmpty)))))))))
  infer_instance

/-- The second challenge node of `twoGround`, after the nonce `n₁` and then the nonce `n₂`. -/
private abbrev secondNode (n₁ n₂ : Bool) : ChallengeNode plainRoles twoGround :=
  ⟨.inr ⟨n₁, .inr ⟨(), .inr ⟨n₂, .inl ⟨⟩⟩⟩⟩, rfl⟩

-- Replacing the nonce at the second challenge writes the new nonce and keeps the first one.
example : (secondNode true false).replaceInserted true = secondNode true true := rfl
example : (secondNode false false).replaceInserted true = secondNode false true := rfl
example : (secondNode true true).replaceInserted false = secondNode true false := rfl

-- The keys of the random oracle differ when only the first nonce differs. A replacement that
-- changed the first nonce would land on the key of `secondNode false true` instead.
example : ((), (secondNode true false).replaceInserted true) ≠ ((), secondNode false true) := by
  decide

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

/-! ### Grinding switched off

With the check `GrindingCheck.off` and `PUnit` nonces, the verifier with grinding accepts exactly
the transcripts that the source verifier accepts. The check of zero bits also passes every word,
and with it the verifier with grinding runs the source verifier on every transcript
(`Verifier.withGrinding_powWord_zero_verify`). The protocol specs still differ: the transcript
with grinding carries the one nonce and the one word. -/

-- The word of zero bits has one value, and it passes.
example : ∀ w, (GrindingCheck.powWord 0).pass w = true := by decide

/-- The check that is off at every node. -/
private abbrev offCheck : ChallengeNode plainRoles protocolSpec → GrindingCheck :=
  fun _ => .off

/-- A nonce type with one value at every node. -/
private abbrev unitNonce : ChallengeNode plainRoles protocolSpec → Type := fun _ => PUnit

/-- The protocol with grinding switched off: one-value words and one-value nonces. -/
private abbrev offSpec : ProtocolSpec := protocolSpec.withGrinding offCheck unitNonce

example : offSpec =
    .message Bool fun _ => .message PUnit fun _ => .challenge (PUnit × Bool) .done := rfl

-- With zero bits at every node and `PUnit` nonces, the verifier with grinding runs the source
-- verifier on the transcript without grinding, for every statement and transcript.
example (tr : Transcript (protocolSpec.withGrinding (fun _ => .powWord 0) unitNonce)) :
    (verifier.withGrinding (fun _ => .powWord 0) unitNonce).verify () tr =
      verifier.verify () (Transcript.dropGrinding tr) :=
  Verifier.withGrinding_powWord_zero_verify verifier () tr

-- Each transcript of the source protocol and its copy with the one nonce and the one word get the
-- same verdict.
run_cmd do
  let V := verifier.withGrinding offCheck unitNonce
  for m in [false, true] do
    for x in [false, true] do
      let source := (simulateQ FinRatPMF.finRatImpl (verifier.verify () ⟨m, x, ⟨⟩⟩).run).prob
        (some ())
      let ground : Transcript offSpec := ⟨m, PUnit.unit, (PUnit.unit, x), ⟨⟩⟩
      let grinding := (simulateQ FinRatPMF.finRatImpl (V.verify () ground).run).prob (some ())
      unless source == grinding do
        throwError "with grinding off the verifier with grinding should agree with the source"

/-! ### A threshold check on a 64-bit word

spongefish reads the proof-of-work answer as a 64-bit number and accepts it below a threshold.
With the threshold `2 ^ 62` a uniform word passes with probability `2 ^ 62 / 2 ^ 64 = 1 / 4`. -/

/-- The threshold check with a 64-bit word and the threshold `2 ^ 62`. -/
private abbrev thresholdCheck : ChallengeNode plainRoles protocolSpec → GrindingCheck :=
  fun _ => .threshold (2 ^ 64) (2 ^ 62)

/-- The protocol with a Boolean nonce and a 64-bit word that passes below `2 ^ 62`. -/
private abbrev thresholdSpec : ProtocolSpec := protocolSpec.withGrinding thresholdCheck nonceTy

example : thresholdSpec =
    .message Bool fun _ => .message Bool fun _ => .challenge (Fin (2 ^ 64) × Bool) .done := rfl

-- A uniform 64-bit word is below `2 ^ 62` with probability `1 / 4`.
example : Pr{let w ← $ᵗ (GrindingCheck.threshold (2 ^ 64) (2 ^ 62)).Word}[
    (GrindingCheck.threshold (2 ^ 64) (2 ^ 62)).pass w = true] = 1 / 4 := by
  rw [GrindingCheck.prEvent_threshold_pass _ _ (by norm_num), Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, show (2 : ℝ≥0∞) ^ 64 = 2 ^ 62 * 4 by norm_num]
  conv_lhs => arg 1; rw [← mul_one ((2 : ℝ≥0∞) ^ 62)]
  exact ENNReal.mul_div_mul_left _ _ (by simp) (by simp)

-- The verifier accepts the words `5` and `2 ^ 62 - 1` and rejects the words `2 ^ 62` and
-- `2 ^ 64 - 1`. It rejects a challenge that differs from the message whatever the word.
/-- info: [1, 1, 0, 0, 0] -/
#guard_msgs in
#eval
  let V := verifier.withGrinding thresholdCheck nonceTy
  let transcripts : List (Transcript thresholdSpec) :=
    [⟨true, false, (5, true), ⟨⟩⟩, ⟨false, true, (4611686018427387903, false), ⟨⟩⟩,
      ⟨true, false, (4611686018427387904, true), ⟨⟩⟩,
      ⟨true, true, (18446744073709551615, true), ⟨⟩⟩, ⟨true, false, (5, false), ⟨⟩⟩]
  transcripts.map (acceptProb V)

/-! ### Fiat–Shamir security of the coin verifier with grinding

`SecurityTests.coinVerifier` reads a shared counter and accepts a true statement or a true
challenge. It is round-by-round sound and knowledge sound with error `1 / 2`, and no smaller error
holds (`SecurityTests.coin_not_rbrSoundnessUsing`). Grinding with one bit and a Boolean nonce scales
that error to `1 / 4`. With one challenge on every path and one counted prover query, the
Fiat–Shamir error is `(1 + 1) * (1 / 4) = 1 / 2`. -/

section Coin

open SecurityTests

/-- One proof-of-work bit at the challenge of the coin protocol. -/
private abbrev coinCheck : ChallengeNode plainRoles coin → GrindingCheck := fun _ => .powWord 1

/-- A Boolean nonce before the challenge of the coin protocol. -/
private abbrev coinNonce : ChallengeNode plainRoles coin → Type := fun _ => Bool

/-- The coin protocol with a Boolean nonce and a one-bit word. -/
private abbrev coinGround : ProtocolSpec := coin.withGrinding coinCheck coinNonce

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

/-- The scaled error at the challenge node: the word passes with probability `(2 ^ 1)⁻¹`, and
`1 / 2 * (2 ^ 1)⁻¹ = 1 / 4`. -/
private theorem coin_grindError (c : ChallengeNode plainRoles coin) :
    (1 / 2 : ℝ≥0∞) * Pr{let w ← $ᵗ (coinCheck c).Word}[(coinCheck c).pass w = true] ≤ 1 / 4 := by
  rw [show Pr{let w ← $ᵗ (coinCheck c).Word}[(coinCheck c).pass w = true] =
      ((2 : ℝ≥0∞) ^ 1)⁻¹ from GrindingCheck.prEvent_powWord_pass 1,
    pow_one, one_div, one_div, ← ENNReal.mul_inv (by simp) (by simp)]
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
    NARG.Verifier.soundness (coinVerifier.withGrinding coinCheck coinNonce).fiatShamir
      (counterWorld.prod (.cached _)) (fun _ => True) boolRelation.language anyOutput.language 1
      (1 / 2) := by
  have h := coinVerifier.fiatShamir_soundness_withGrinding (g := coinCheck) (Nonce := coinNonce)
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
theorem coin_fiatShamir_knowledgeSoundnessWithExtractor_withGrinding :
    NARG.Verifier.knowledgeSoundnessWithExtractor
      (coinVerifier.withGrinding coinCheck coinNonce).fiatShamir (counterWorld.prod (.cached _))
      (fun _ => True) boolRelation anyOutput 1
      (fun _ => coinGroundDecoder)
      (coinKnowledge.srExtractorOfInserted (fun _ x => x.2) (WitOut := fun _ _ => Unit)
        fun _ _ _ => some ()).toNARG (1 / 2) := by
  have h := coinVerifier.fiatShamir_knowledgeSoundnessWithExtractor_withGrinding counterWorld
    (fun _ => True) (fun _ => coinGroundDecoder) (inputRelation := boolRelation)
    (outputRelation := anyOutput) (W := fun _ _ => Unit) (relOut := fun _ _ _ _ => True)
    coinKnowledge coinKnowledge_locallyBounded_uniform
    (fun _ _ _ => some ()) (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) (fun _ => trivial)
    coin_grindError card_challengeNodesOn_coin_le 1
  rwa [two_mul_quarter] at h

/-- The same decoder gives one extractor for every budget `q`, with error `(q + 1) * (1 / 4)`. -/
example : NARG.Verifier.knowledgeSoundness
    (coinVerifier.withGrinding coinCheck coinNonce).fiatShamir (counterWorld.prod (.cached _))
    (fun _ => True) boolRelation anyOutput (fun _ => coinGroundDecoder)
    (fun q => (q + 1 : ℕ) * (1 / 4)) :=
  coinVerifier.fiatShamir_knowledgeSoundness_withGrinding counterWorld (fun _ => True)
    (fun _ => coinGroundDecoder) (W := fun _ _ => Unit) (relOut := fun _ _ _ _ => True)
    coin_rbrKnowledgeSoundness_uniform (fun _ _ _ => some ())
    (fun _ _ _ _ _ _ => ⟨(), rfl, trivial⟩) (fun _ => trivial) coin_grindError
    card_challengeNodesOn_coin_le

-- The nonce search lemma holds for the sampler of `coinGround` declared above, which this file's
-- random oracle uses.
example (c : ChallengeNode plainRoles coinGround) (nonces : List (coinNonce c.original))
    (hn : nonces.Nodup) (cache : (keyedChallengeSpec Bool coinGround).QueryCache)
    (hfresh : ∀ n ∈ nonces, cache (false, c.replaceInserted n) = none) :
    Pr{let r ← (simulateQ (keyedChallengeSpec Bool coinGround).randomOracle
        (FiatShamir.searchNonce false c nonces)).run cache}[r.1 = none] =
      (1 - Pr{let w ← $ᵗ (coinCheck c.original).Word}[(coinCheck c.original).pass w = true]) ^
        nonces.length :=
  FiatShamir.prEvent_searchNonce_eq_none false c nonces hn cache hfresh

/-! ### Running the extractor

The extractor of the knowledge results, `KnowledgeStateFunction.srExtractorOfInserted`, takes no
error bound. The coin errors `1 / 2` and `1 / 4` have no executable code, but the extractor for
the coin protocol with one bit of grinding still compiles as an ordinary definition and runs. -/

/-- Run a program that makes no query: answer every query with `none`. -/
private def runQueryFree {ι : Type} {spec : OracleSpec ι} {α : Type}
    (oa : OptionT (OracleComp spec) α) : Option (Option α) :=
  simulateQ (⟨fun _ => none⟩ : QueryImpl spec Option) oa.run

/-- Extraction with `coinKnowledge` along a transcript with grinding, from the output witness
`()`, at the false statement. -/
def coinGroundExtract (tr : Transcript coinGround) : Option Unit :=
  coinKnowledge.extractOfInserted (fun _ x => x.2) (WitOut := fun _ _ => Unit)
    (fun _ _ _ => some ()) false tr ()

/-- The Fiat–Shamir extractor of `coin_fiatShamir_knowledgeSoundnessWithExtractor_withGrinding`. -/
def coinGroundExtractor : Extractor.StraightLine (counter + keyedChallengeSpec Bool coinGround)
    (ProtocolSpec.narg (Path coinGround)) Bool Unit (fun _ => Unit) :=
  (coinKnowledge.srExtractorOfInserted (fun _ x => x.2) (WitOut := fun _ _ => Unit)
    fun _ _ _ => some ()).toNARG

/-- A knowledge state function of the coin protocol whose extracted witness depends on the
transcript: the input witness is the output witness exclusive-or the challenge. Its state is
always true. It tests extraction only, and it carries no security claim. -/
def coinXorKnowledge : KnowledgeStateFunction plainRoles coin Bool (fun _ _ => Bool)
    (fun _ => Bool) (fun _ _ => True) (fun _ _ _ => True) where
  Witness _ {_} _ _ := Bool
  toFun _ {_} _ _ _ := True
  extractRoot _ w := some w
  extractStep _ {_ _} pathPrefix _ x w := by
    cases pathPrefix with
    | root => exact (show Bool from w) != (show Bool from x)
    | down _ tail => cases tail
  extractLeaf _ _ _ w := w
  emptyTranscript _ w _ := ⟨w, rfl, trivial⟩
  proverMove _ _ _ _ _ _ _ := trivial
  fullTranscript _ _ _ _ _ := trivial

/-- Extraction with `coinXorKnowledge` after grinding: the decoder returns the output witness `w`,
and the extractor returns `w` exclusive-or the challenge of the transcript without grinding. -/
def coinXorExtract (tr : Transcript coinGround) (w : Bool) : Option Bool :=
  coinXorKnowledge.extractOfInserted (fun _ x => x.2) (WitOut := fun _ _ => Bool)
    (fun _ _ out => some out) false tr w

/-- The Fiat–Shamir extractor built from `coinXorKnowledge`. -/
def coinXorExtractor : Extractor.StraightLine (counter + keyedChallengeSpec Bool coinGround)
    (ProtocolSpec.narg (Path coinGround)) Bool Bool (fun _ => Bool) :=
  (coinXorKnowledge.srExtractorOfInserted (fun _ x => x.2) (WitOut := fun _ _ => Bool)
    fun _ _ out => some out).toNARG

-- The extracted witness follows the challenge and ignores the nonce and the word.
/-- info: [some false, some true, some true, some false] -/
#guard_msgs in
#eval [coinXorExtract ⟨false, (0, false), ⟨⟩⟩ false, coinXorExtract ⟨true, (1, true), ⟨⟩⟩ false,
  coinXorExtract ⟨false, (0, false), ⟨⟩⟩ true, coinXorExtract ⟨true, (0, true), ⟨⟩⟩ true]

-- The Fiat–Shamir extractors read the completed transcript from the verifier log. They return the
-- witness when the log holds the challenge entry, and fail when it does not.
/-- info: [some (some true), some (some false), some none] -/
#guard_msgs in
#eval
  let tr₁ : Transcript coinGround := ⟨false, (0, true), ⟨⟩⟩
  let tr₂ : Transcript coinGround := ⟨true, (1, true), ⟨⟩⟩
  [runQueryFree (coinXorExtractor false ⟨tr₁.path, ()⟩ false []
      (FiatShamir.verifierLog false ⟨tr₁, rfl⟩ [])),
    runQueryFree (coinXorExtractor false ⟨tr₂.path, ()⟩ true []
      (FiatShamir.verifierLog false ⟨tr₂, rfl⟩ [])),
    runQueryFree (coinXorExtractor false ⟨tr₁.path, ()⟩ false [] [])]

-- The extractor of `coin_fiatShamir_knowledgeSoundnessWithExtractor_withGrinding` runs as well.
/-- info: (some PUnit.unit, some (some PUnit.unit), some none) -/
#guard_msgs in
#eval
  let tr : Transcript coinGround := ⟨true, (1, false), ⟨⟩⟩
  (coinGroundExtract tr,
    runQueryFree (coinGroundExtractor false ⟨tr.path, ()⟩ () []
      (FiatShamir.verifierLog false ⟨tr, rfl⟩ [])),
    runQueryFree (coinGroundExtractor false ⟨tr.path, ()⟩ () [] []))

end Coin

#print axioms GrindingCheck.prEvent_pass_and
#print axioms GrindingCheck.prEvent_powWord_pass
#print axioms GrindingCheck.prEvent_threshold_pass
#print axioms prEvent_powWord_eq_zero_and
#print axioms rbrSoundness_withGrinding
#print axioms rbrKnowledgeSoundness_withGrinding
#print axioms Verifier.rbrSoundness_withGrinding
#print axioms Verifier.rbrKnowledgeSoundness_withGrinding
#print axioms Verifier.srSoundness_withGrinding
#print axioms Verifier.srKnowledgeSoundness_withGrinding
#print axioms Verifier.fiatShamir_soundness_withGrinding
#print axioms Verifier.fiatShamir_knowledgeSoundness_withGrinding
#print axioms Verifier.fiatShamir_knowledgeSoundnessWithExtractor_withGrinding
#print axioms coin_fiatShamir_soundness_withGrinding
#print axioms coin_fiatShamir_knowledgeSoundnessWithExtractor_withGrinding
#print axioms OracleComp.AcceptedScan.prEvent_searchKeys_eq_none
#print axioms Verifier.withGrinding_powWord_zero_verify
#print axioms KnowledgeStateFunction.srExtractor_ofInserted
#print axioms FiatShamir.prEvent_searchNonce_eq_none

end Interactive.Tests.Grinding
