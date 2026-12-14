/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.Instances.ACFY24
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of the WHIR instance of [ACFY24]

Checks of `ArkLib.ProofSystem.Whir.Instances.FiberChart` and
`ArkLib.ProofSystem.Whir.Instances.ACFY24` over `ZMod 17`. The first word lives on the eight-point
smooth domain `3 * ⟨2⟩` with one row bit, and the second word on the four-point smooth domain
`3 * ⟨4⟩` with one row bit. The protocol has one level with one out-of-domain point and two
positions, and the closing stage reads two positions.

* The fiber chart maps a smooth codeword to the interleaved word of the same message, its two
  maps invert each other, and the folded domain is the square of every fiber point.
* The honest prover runs against the verifier (`Choreo.oracleReduction`) and the verifier accepts.
* A false input claim is rejected, and so is a transcript whose final message is changed.
* `whirExtract` recovers the message from an honest transcript.
* The main theorems elaborate.

## References

* `ArkLib.ProofSystem.Whir.Instances.ACFY24`: the protocol under test.
-/

namespace WhirACFY24Test

open Whir Whir.FiberChart Whir.ACFY24 Domain Interactive Interactive.Choreo Interaction OracleComp
open scoped Interactive.Choreo.ProtocolNotation

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The test field. -/
abbrev F17 := ZMod 17

/-- A generator of the eight-element subgroup of `(ZMod 17)ˣ`. -/
def root8 : F17ˣ := ⟨2, 9, by decide, by decide⟩

/-- A generator of the four-element subgroup of `(ZMod 17)ˣ`. -/
def root4 : F17ˣ := ⟨4, 13, by decide, by decide⟩

/-- The eight-point coset `3 * ⟨2⟩`, with one row bit and two bits of the folded domain. -/
def domain8 : SmoothCosetFftDomain (1 + 2) F17 where
  subgroupDomain :=
    { toFun := fun i ↦ root8 ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := ⟨3, 6, by decide, by decide⟩

/-- The four-point coset `3 * ⟨4⟩`, with one row bit and one bit of the folded domain. -/
def domain4 : SmoothCosetFftDomain (1 + 1) F17 where
  subgroupDomain :=
    { toFun := fun i ↦ root4 ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := ⟨3, 6, by decide, by decide⟩

/-- The message: `2 ^ 3` entries, all bits. -/
def m8 : Fin (2 ^ (1 + (1 + 1))) → F17 := fun i => ((i.val * (i.val + 1) / 2 % 2 : ℕ) : F17)

/-- A message with arbitrary entries. -/
def m8' : Fin (2 ^ (1 + (1 + 1))) → F17 := fun i => ((3 * i.val + 5 : ℕ) : F17)

/-- The smooth codeword of `m8` on `domain8`. -/
def smooth8 : Fin (2 ^ (1 + 2)) → F17 := (smoothCode domain8 (1 + (1 + 1))).enc m8

/-! ## The fiber chart -/

-- The folded domain is the square of every point of the fiber.
/-- info: true -/
#guard_msgs in
#eval decide (∀ y : Fin 4, ∀ j : Fin 2, foldedDomain domain8 y = domain8 (fiberIdx y j) ^ 2)

-- The chart of a smooth codeword is the interleaved word of the same message.
/-- info: true -/
#guard_msgs in
#eval decide (fiberWord domain8 smooth8 = (foldedCode domain8 (1 + 1)).interleavedWord 1 m8)

/-- info: true -/
#guard_msgs in
#eval decide (fiberWord domain8 ((smoothCode domain8 (1 + (1 + 1))).enc m8') =
  (foldedCode domain8 (1 + 1)).interleavedWord 1 m8')

/-- A word on `domain8` that is not a codeword. -/
def noisy8 : Fin (2 ^ (1 + 2)) → F17 := fun i => ((i.val ^ 3 + 1 : ℕ) : F17)

-- The two maps of the chart invert each other.
/-- info: true -/
#guard_msgs in
#eval decide (smoothWord domain8 (fiberWord domain8 noisy8) = noisy8)

/-- info: true -/
#guard_msgs in
#eval decide (fiberWord domain8 (smoothWord domain8 (fiberWord domain8 noisy8)) =
  fiberWord domain8 noisy8)

/-- `smooth8` with the value at index `5` changed. Index `5` lies in the fiber over position
`1`. -/
def changed8 : Fin (2 ^ (1 + 2)) → F17 := fun i => if i.val = 5 then smooth8 i + 1 else smooth8 i

-- The changed word agrees with the codeword on three of the four fibers, and its chart agrees
-- with the interleaved codeword at three of the four positions.
/-- info: (3, 3) -/
#guard_msgs in
#eval (fiberAgreement domain8 smooth8 changed8,
  (Finset.univ.filter fun y =>
    fiberWord domain8 smooth8 y = fiberWord domain8 changed8 y).card)

/-! ## The protocol -/

/-- The parameters: one level from `domain8` with one out-of-domain point, two positions, the
threshold `4` and the list bound `1`, then the closing stage on `domain4` with two positions, the
threshold `2` and the list bound `1`. -/
def P17 : ACFY24Params F17 1 (1 + 1) 2 :=
  .level domain8 ⟨1, 2, 4, 1⟩ (.close domain4 2 2 1)

/-- The parameters of the generic protocol. -/
abbrev W17 := acfy24WhirSpec P17

/-- The committed word of `m8`: the chart of its smooth codeword. -/
def word8 : (wordSlot F17 (Fin (2 ^ 2)) 1).bundle.Data := fiberWord domain8 smooth8

/-- A claim that holds on `m8`. -/
def cl8 : LinearClaim F17 (1 + (1 + 1)) :=
  ⟨EvaluableWeight.eq ![2, 3, 5], (EvaluableWeight.eq ![2, 3, 5]).inner m8⟩

/-- A claim that fails on `m8`. -/
def bad8 : LinearClaim F17 (1 + (1 + 1)) := ⟨cl8.weight, cl8.value + 1⟩

/-- The public coins, which the honest provers of the stages never read. -/
def coins17 : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-- The coins of the verifier: index `1` of every range with two or more values. A fold challenge
`0` would erase the input claim value of the scalar round, so the coins avoid it. -/
def verifierCoins17 : QueryImpl unifSpec Id where
  toFun n := pure ⟨min 1 n, Nat.lt_succ_of_le (Nat.min_le_right 1 n)⟩

/-- The challenges: the uniform sampler of `whirSpec W17`, run on the coins `verifierCoins17`. -/
def chal17 : QueryImpl (challengeSpec oracleRoles (whirSpec W17)) Id where
  toFun c := simulateQ verifierCoins17 (uniformDraw (whirSpec W17) c)

/-- The honest run of `acfy24Whir P17` against its verifier, on the claim `cl`, the word `word8`
and the message `m8`. -/
def run17 (cl : LinearClaim F17 (1 + (1 + 1))) :=
  simulateQ (coins17 + chal17)
    ((Choreo.oracleReduction (acfy24Whir P17)).runOutcome cl word8 m8)

/-- The decidable test that a claim holds. -/
def holds {n : ℕ} (cl : LinearClaim F17 n) (m : Fin (2 ^ n) → F17) : Bool := decide (cl.Holds m)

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
  ((acfy24Whir P17 cl8).eval word8 tr).1.all (·.holds)

/-! ## Rejection -/

-- The verifier rejects the honest run on a false claim.
/-- info: true -/
#guard_msgs in
#eval (run17 bad8).2.2.isNone

/-- The honest transcript with the final message replaced by `msg`. -/
def withFinalMessage (msg : Fin (2 ^ 1) → F17) : OracleTranscript (whirSpec W17) :=
  let sp := Generic.Transcript.split (whirLevelsSpec W17.levels) (fun _ => closeSpec W17.close)
    (run17 cl8).1
  let sc := Generic.Transcript.split (foldLoopSpec W17.close.R 1) _ sp.2
  let sm := Generic.Transcript.split (finalMessageSpec F17 1) _ sc.2
  Generic.Transcript.append _ (fun _ => closeSpec W17.close) sp.1
    (Generic.Transcript.append _ _ sc.1
      (Generic.Transcript.append (finalMessageSpec F17 1) _ ⟨msg, ⟨⟩⟩ sm.2))

/-- The honest final message. -/
def honestFinal : Fin (2 ^ 1) → F17 :=
  let sp := Generic.Transcript.split (whirLevelsSpec W17.levels) (fun _ => closeSpec W17.close)
    (run17 cl8).1
  let sc := Generic.Transcript.split (foldLoopSpec W17.close.R 1) _ sp.2
  (Generic.Transcript.split (finalMessageSpec F17 1) _ sc.2).1.1

-- Rebuilding the transcript with the honest final message passes every check, and a changed
-- final message fails a check.
/-- info: (true, false) -/
#guard_msgs in
#eval
  let chk (msg : Fin (2 ^ 1) → F17) :=
    ((acfy24Whir P17 cl8).eval word8 (withFinalMessage msg)).1.all (·.holds)
  (chk honestFinal, chk (honestFinal + fun _ => 1))

/-! ## Extraction -/

/-- The bits `0` and `1`. The evaluated extractor searches only the messages with entries in this
list, since a search over all of `F17` enumerates `17 ^ 8` messages. The entries of `m8`, and of
its folds under the challenge that the coins `verifierCoins17` draw, are bits. -/
def bits17 : List F17 := [0, 1]

-- `whirExtract` recovers the message from the honest transcript.
/-- info: true -/
#guard_msgs in
#eval decide (whirExtract W17 (acfy24ExtractBounds P17) bits17 (cl8, word8) (run17 cl8).1 () = m8)

/-! ## The main theorems -/

#check @fiberWord_enc
#check @whirInRel_fiberWord_iff_constrained
#check @exists_whirInRel_full_iff
#check @acfy24_perfectlyComplete
#check @acfy24_perfectlyComplete_constrained
#check @acfy24WhirSecurity
#check @acfy24_rbrKnowledgeSoundness
#check @acfy24_rbrKnowledgeSoundness_smooth
#check @acfy24_rbrError_sum_le
#check @acfy24_classicalKnowledgeSoundnessWithResources
#check @acfy24_fiatShamir_knowledgeSoundness

end WhirACFY24Test

/-! ## Axiom checks for the fiber chart and the instance proofs -/

/--
info: 'Whir.FiberChart.foldedDomain_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.foldedDomain_apply

/--
info: 'Whir.FiberChart.smoothWord_interleavedWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.smoothWord_interleavedWord

/--
info: 'Whir.FiberChart.fiberWord_smoothWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberWord_smoothWord

/--
info: 'Whir.FiberChart.smoothWord_fiberWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.smoothWord_fiberWord

/--
info: 'Whir.FiberChart.fiberWord_enc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberWord_enc

/--
info: 'Whir.FiberChart.mem_honestRel_fiberWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.mem_honestRel_fiberWord

/--
info: 'Whir.FiberChart.fiberWord_apply_eq_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberWord_apply_eq_iff

/--
info: 'Whir.FiberChart.card_agree_fiberWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.card_agree_fiberWord

/--
info: 'Whir.FiberChart.fiberAgreement_add_blockDistance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberAgreement_add_blockDistance

/--
info: 'Whir.FiberChart.whirInRel_fiberWord_iff_constrained' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.whirInRel_fiberWord_iff_constrained

/--
info: 'Whir.FiberChart.exists_whirInRel_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.exists_whirInRel_iff

/--
info: 'Whir.FiberChart.exists_whirInRel_full_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.exists_whirInRel_full_iff

/--
info: 'Whir.FiberChart.whirInRel_iff_smoothRel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.whirInRel_iff_smoothRel

/--
info: 'Whir.ACFY24.acfy24LevelComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24LevelComplete

/--
info: 'Whir.ACFY24.acfy24CloseComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24CloseComplete

/--
info: 'Whir.ACFY24.acfy24_whirComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_whirComplete

/--
info: 'Whir.ACFY24.acfy24_whirExtract_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_whirExtract_eq

/--
info: 'Whir.ACFY24.acfy24LevelSecurity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24LevelSecurity

/--
info: 'Whir.ACFY24.acfy24CloseSecurity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24CloseSecurity

/--
info: 'Whir.ACFY24.acfy24WhirSecurity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24WhirSecurity

/--
info: 'Whir.ACFY24.acfy24_whirErrorSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_whirErrorSum
