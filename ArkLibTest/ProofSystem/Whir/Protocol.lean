/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.Protocol
import ArkLib.ProofSystem.Whir.FoldingRound.Scalar
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of the generic WHIR protocol

Checks of `ArkLib.ProofSystem.Whir.Protocol` over `ZMod 17`, on a WHIR protocol with one level and
the closing stage. The level folds one row bit of a message of `2 ^ 3` entries with the scalar
folding round, commits to the folded message, reads three positions and batches the claims. The
closing stage folds one more row bit, receives the final message of `2 ^ 1` entries, reads three
positions of the last word and checks the claims directly.

* The honest prover runs against the verifier (`Choreo.oracleReduction`) and the verifier accepts.
* A false input claim is rejected, and so is a transcript whose final message is changed.
* The extractors `levelExtract`, `closeExtract` and `whirExtract` recover the message from an
  honest transcript, and the extractor of the state functions is `whirExtract`.
* The main theorems elaborate.

## References

* `ArkLib.ProofSystem.Whir.Protocol`: the protocol under test.
-/

namespace WhirProtocolTest

open Whir Interactive Interactive.Choreo Interaction OracleComp
open scoped Interactive.Choreo.ProtocolNotation

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The test field. -/
abbrev F17 := ZMod 17

/-- A six-point domain `{1, …, 6}`. -/
def dom17 : Fin 6 ↪ F17 := ⟨fun i => (i.val : F17) + 1, by decide⟩

/-- The domain of both words: six positions. -/
def D6 : FinDomain := ⟨Fin 6⟩

/-- The code of the first word: the monomial encoding of messages of length `2 ^ 2` on `dom17`. -/
def C2 : EvaluableCode F17 (1 + 1) D6.carrier :=
  (ProductEncoding.monomial dom17 2).toEvaluableCode

/-- The code of the second word: the monomial encoding of messages of length `2 ^ 1`. -/
def C1 : EvaluableCode F17 1 D6.carrier :=
  (ProductEncoding.monomial dom17 1).toEvaluableCode

/-- The sampler of three independent positions on a domain of size six. -/
def pos17 : PositionSampler (Fin 6) (Fin 3 → Fin 6) := PositionSampler.iid (Fin 6) 3

/-- The positions in the order of the challenge. -/
def order17 : PositionOrder pos17 := ⟨fun c => List.ofFn c, fun _ => rfl⟩

/-- The level: one scalar fold, no out-of-domain sample, three positions, no reply, and the power
schedule of arity `4` on the list of claims. -/
abbrev level17 : LevelSpec F17 1 1 C2 C1 where
  R := FoldingRound.scalar F17 (Fin 6) 2
  dom i := dom17 i
  OodChal := F17
  OodIdx := Unit
  ood := OutOfDomainSample.monomial dom17 2
  oodIdx := [()]
  oodMode := .none
  PosChal := Fin 3 → Fin 6
  sampler := pos17
  order := order17
  replyMode := .none
  BatchChal := F17
  arity := 4
  batch := BatchSchedule.power F17 4
  batchMode := .ofList

/-- The closing stage: one scalar fold, three positions, the direct check and the direct terminal
mode. -/
abbrev close17 : CloseSpec F17 1 C1 where
  R := FoldingRound.scalar F17 (Fin 6) 1
  dom i := dom17 i
  PosChal := Fin 3 → Fin 6
  sampler := pos17
  order := order17
  checkMode := .direct
  CheckChal := F17
  checkArity := 4
  checkBatch := BatchSchedule.power F17 4
  terminalMode := .direct

/-- The WHIR protocol with one level. -/
abbrev whir17 : WhirSpec F17 D6 1 C2 where
  Df := D6
  kf := 1
  nf := 1
  Cf := C1
  levels := .cons level17 (.nil C1)
  close := close17

/-- The message: `2 ^ 3` entries. -/
def m8 : Fin (2 ^ (1 + (1 + 1))) → F17 := fun i => ((i.val * (i.val + 1) / 2 % 2 : ℕ) : F17)

/-- The committed word of `m8`. -/
def word8 : (wordSlot F17 D6.carrier 1).bundle.Data := C2.interleavedWord 1 m8

/-- A claim that holds on `m8`. -/
def cl8 : LinearClaim F17 (1 + (1 + 1)) :=
  ⟨EvaluableWeight.eq ![2, 3, 5], (EvaluableWeight.eq ![2, 3, 5]).inner m8⟩

/-- A claim that fails on `m8`. -/
def bad8 : LinearClaim F17 (1 + (1 + 1)) := ⟨cl8.weight, cl8.value + 1⟩

/-- The public coins, which the honest provers of the stages never read. -/
def coins17 : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- The scalar round of the level draws no pre-challenge. -/
instance : SampleableType level17.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
/-- The scalar round of the level draws a field element. -/
instance : SampleableType level17.R.Chal := inferInstanceAs (SampleableType F17)
/-- The scalar round of the closing stage draws no pre-challenge. -/
instance : SampleableType close17.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
/-- The scalar round of the closing stage draws a field element. -/
instance : SampleableType close17.R.Chal := inferInstanceAs (SampleableType F17)

/-- The levels of `whir17` have uniform challenges. Instance search does not unfold the recursion
of `whirLevelsSpec`, so this instance unfolds it once. -/
instance : HasUniformChallenges (whirLevelsSpec whir17.levels) :=
  inferInstanceAs (HasUniformChallenges
    (PFunctor.FreeM.append (levelSpec level17) fun _ => OracleProtocolSpec.done))

/-- The coins of the verifier: index `1` of every range with two or more values. A fold challenge
`0` would erase the input claim value of the scalar round, so the coins avoid it. -/
def verifierCoins17 : QueryImpl unifSpec Id where
  toFun n := pure ⟨min 1 n, Nat.lt_succ_of_le (Nat.min_le_right 1 n)⟩

/-- The challenges: the uniform sampler of `whirSpec whir17`, run on the coins
`verifierCoins17`. -/
def chal17 : QueryImpl (challengeSpec oracleRoles (whirSpec whir17)) Id where
  toFun c := simulateQ verifierCoins17 (uniformDraw (whirSpec whir17) c)

/-- The honest run of `whir whir17` against its verifier, on the claim `cl`, the word `word8` and
the message `m8`. -/
def run17 (cl : LinearClaim F17 (1 + (1 + 1))) :=
  simulateQ (coins17 + chal17)
    ((Choreo.oracleReduction (whir whir17)).runOutcome cl word8 m8)

/-- The decidable test that a claim holds. -/
def holds {n : ℕ} (cl : LinearClaim F17 n) (m : Fin (2 ^ n) → F17) : Bool := decide (cl.Holds m)

/-! ## The honest run -/

-- The verifier accepts the honest run, and the folded claim holds on the final message.
/-- info: true -/
#guard_msgs in
#eval
  match (run17 cl8).2.2 with
  | some ((cl, msg), _) => holds cl msg
  | none => false

-- Every check of the script holds on the honest transcript.
/-- info: true -/
#guard_msgs in
#eval
  let tr := (run17 cl8).1
  ((whir whir17 cl8).eval word8 tr).1.all (·.holds)

/-! ## Rejection -/

-- The verifier rejects the honest run on a false claim.
/-- info: true -/
#guard_msgs in
#eval (run17 bad8).2.2.isNone

/-- The honest transcript with the final message replaced by `msg`. -/
def withFinalMessage (msg : Fin (2 ^ 1) → F17) : OracleTranscript (whirSpec whir17) :=
  let sp := Generic.Transcript.split (whirLevelsSpec whir17.levels) (fun _ => closeSpec close17)
    (run17 cl8).1
  let sc := Generic.Transcript.split (foldLoopSpec close17.R 1) _ sp.2
  let sm := Generic.Transcript.split (finalMessageSpec F17 1) _ sc.2
  Generic.Transcript.append _ (fun _ => closeSpec close17) sp.1
    (Generic.Transcript.append _ _ sc.1
      (Generic.Transcript.append (finalMessageSpec F17 1) _ ⟨msg, ⟨⟩⟩ sm.2))

/-- The honest final message. -/
def honestFinal : Fin (2 ^ 1) → F17 :=
  let sp := Generic.Transcript.split (whirLevelsSpec whir17.levels) (fun _ => closeSpec close17)
    (run17 cl8).1
  let sc := Generic.Transcript.split (foldLoopSpec close17.R 1) _ sp.2
  (Generic.Transcript.split (finalMessageSpec F17 1) _ sc.2).1.1

-- Rebuilding the transcript with the honest final message passes every check, and a changed
-- final message fails a check.
/-- info: (true, false) -/
#guard_msgs in
#eval
  let chk (msg : Fin (2 ^ 1) → F17) :=
    ((whir whir17 cl8).eval word8 (withFinalMessage msg)).1.all (·.holds)
  (chk honestFinal, chk (honestFinal + fun _ => 1))

/-! ## Extraction -/

/-- The bounds of the level, with threshold `6` on both words. -/
def levelBounds17 : LevelBounds level17 6 6 where
  E := ProductEncoding.monomial dom17 2
  d := 3
  foldErr _ := 0
  foldList _ := 1
  listSize := 1
  missErr := 0

/-- The bounds of the closing stage, with threshold `6`. -/
def closeBounds17 : CloseBounds close17 6 where
  E := ProductEncoding.monomial dom17 1
  d := 1
  foldErr _ := 0
  foldList _ := 1
  missErr := 0

/-- The bounds of WHIR, with threshold `6` on every word. -/
def whirBounds17 : WhirBounds whir17 6 where
  levels := ⟨6, levelBounds17, ()⟩
  close := closeBounds17

/-- The field elements, for the candidate search of the extractors. -/
def elems17 : List F17 := (List.range 17).map fun i => (i : F17)

/-- The bits `0` and `1`. The evaluated extractors search only the messages with entries in this
list, since a search over all of `F17` enumerates `17 ^ 8` messages. The entries of `m8`, and of
its folds under the challenge that the coins `verifierCoins17` draw, are bits. -/
def bits17 : List F17 := [0, 1]

-- `whirExtract` recovers the message from the honest transcript.
/-- info: true -/
#guard_msgs in
#eval decide (whirExtract whir17 whirBounds17 bits17 (cl8, word8) (run17 cl8).1 () = m8)

/-- The message `m8` folded under the challenges of the first folding round `tr`. -/
def foldFirst (tr : OracleTranscript (foldRoundSpec level17.R)) : Fin (2 ^ (0 + 2)) → F17 :=
  level17.R.foldMessage (j := 0) tr.1 tr.2.2.1 m8

-- `levelExtract` recovers the message from the transcript of the level and the folded message.
/-- info: true -/
#guard_msgs in
#eval
  let sp := Generic.Transcript.split (whirLevelsSpec whir17.levels) (fun _ => closeSpec close17)
    (run17 cl8).1
  let sl := Generic.Transcript.split (levelSpec level17) (fun _ => OracleProtocolSpec.done) sp.1
  let sf := Generic.Transcript.split (foldLoopSpec level17.R 1) _ sl.1
  let folded := foldFirst (Generic.Transcript.split (foldRoundSpec level17.R) _ sf.1).1
  decide (levelExtract level17 levelBounds17 bits17 (cl8, word8) sl.1 folded = m8)

/-- The extractor of the state function of WHIR is `whirExtract`. -/
example (hsec : WhirSecurity whir17 whirBounds17) (helems : ∀ a, a ∈ elems17)
    (x : LinearClaim F17 (1 + (1 + 1)) × (wordSlot F17 D6.carrier 1).bundle.Data)
    (tr : OracleTranscript (whirSpec whir17)) :
    (whirKnowledgeStateFunction whir17 whirBounds17 hsec elems17 helems).extractAlong x tr () =
      some (whirExtract whir17 whirBounds17 elems17 x tr ()) :=
  whirKnowledgeStateFunction_extractAlong whir17 whirBounds17 hsec elems17 helems x tr ()

/-- The program of the straight-line extractor returns `whirExtract`. -/
example (hsec : WhirSecurity whir17 whirBounds17) (helems : ∀ a, a ∈ elems17)
    (x : LinearClaim F17 (1 + (1 + 1)) × (wordSlot F17 D6.carrier 1).bundle.Data)
    (tr : OracleTranscript (whirSpec whir17)) :
    (whirStraightLineProgram whir17 whirBounds17 hsec elems17 helems
      (WitOut := fun _ => Unit) x tr).run () =
      some (whirExtract whir17 whirBounds17 elems17 x tr ()) :=
  run_whirStraightLineProgram whir17 whirBounds17 hsec elems17 helems x tr ()

/-! ## The main theorems -/

#check @levelStep_perfectlyComplete
#check @whir_perfectlyComplete
#check @levelStep_rbrKnowledgeSoundness
#check @whir_rbrKnowledgeSoundness
#check @whirRbrError_sum_le
#check @whir_classicalKnowledgeSoundnessWithResources
#check @whir_classicalKnowledgeSoundnessWithResources_le
#check @whir_srKnowledgeSoundness
#check @whir_fiatShamir_knowledgeSoundness

/--
info: 'Whir.levelStep_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.levelStep_perfectlyComplete

/--
info: 'Whir.closeStage_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.closeStage_perfectlyComplete

/--
info: 'Whir.whirLevels_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirLevels_perfectlyComplete

/--
info: 'Whir.whir_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_perfectlyComplete

/--
info: 'Whir.levelStep_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.levelStep_rbrKnowledgeSoundness

/--
info: 'Whir.whir_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_rbrKnowledgeSoundness

/--
info: 'Whir.whirRbrError_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirRbrError_sum_le

/--
info: 'Whir.whirKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirKnowledgeStateFunction_extractAlong

/--
info: 'Whir.run_whirStraightLineProgram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.run_whirStraightLineProgram

/--
info: 'Whir.whir_classicalKnowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_classicalKnowledgeSoundnessWithResources

/--
info: 'Whir.whir_classicalKnowledgeSoundnessWithResources_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_classicalKnowledgeSoundnessWithResources_le

/--
info: 'Whir.whir_srKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_srKnowledgeSoundness

/--
info: 'Whir.whir_fiatShamir_knowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_fiatShamir_knowledgeSoundness

end WhirProtocolTest
