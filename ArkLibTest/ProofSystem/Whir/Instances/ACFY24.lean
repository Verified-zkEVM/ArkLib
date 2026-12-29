/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.Instances.ACFY24Reschedule
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of the WHIR instance of [ACFY24]

Checks of `ArkLib.ProofSystem.Whir.Instances.FiberChart`,
`ArkLib.ProofSystem.Whir.Instances.ACFY24Reschedule` and
`ArkLib.ProofSystem.Whir.Instances.ACFY24` over `ZMod 17` and `ZMod 97`. In the first example
over `ZMod 17`, the first word lives on the eight-point
smooth domain `3 * ⟨2⟩` with one row bit, and the second word on the four-point smooth domain
`3 * ⟨4⟩` with one row bit. The protocol has one level with one out-of-domain point and two
positions, and the closing stage reads two positions.

* The fiber chart maps a smooth codeword to the interleaved word of the same message, its two
  maps invert each other, and the folded domain is the square of every fiber point.
* A perturbed fiber changes its column answer. The smooth verifier reads both commitments.
* The eager and deferred scripts agree on public moves, commitments and acceptance.
* The honest prover runs against the verifier (`Choreo.oracleReduction`) and the verifier accepts.
* A false input claim is rejected, and so is a transcript whose final message is changed.
* `whirExtract` recovers the message from an honest transcript. We check the arithmetic budget
  for both stages and compare the state function, straight-line extractor and measured program.
* A closing stage recovers the message with one corrupted column but fails with two.
  On the same transcript, a certificate that requires full agreement fails with one corrupted
  column.
* A level with no out-of-domain points uses unique decoding at the next word.
* A two-stage example over `ZMod 97` with no scalar folds (`k = 0` at both words) has a
  certified total error below one. Its fold terms vanish, so it does not bound
  `ReedSolomon.scalarMcaError`.
* A two-stage example over `ZMod 97` with one scalar fold at each word has a certified total
  error below one. Both words are in the unique-decoding range, so `acfy24ErrorSum_le` bounds
  each fold error by `2 ^ n / 97` on the `2 ^ n` points of the folded domain.
* The main theorems depend only on standard axioms.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* `ArkLib.ProofSystem.Whir.Instances.ACFY24`: the protocol under test.
-/

namespace WhirACFY24Test

open Whir Whir.FiberChart Whir.ACFY24 Domain Interactive Interactive.Choreo Interaction OracleComp
open ReedSolomon.HiddenDerivative (johnsonAgreement johnsonRhoMinus)
open scoped ENNReal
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

/-- An arbitrary word on `domain8` for the inverse tests. -/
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
#eval (fiberAgreement (k := 1) (n := 2) smooth8 changed8,
  (Finset.univ.filter fun y =>
    fiberWord domain8 smooth8 y = fiberWord domain8 changed8 y).card)

-- The layered column equals the butterfly specification at every position, for fibers of size
-- 2, 4 and 8 on the same eight-point domain.
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let vals (k : ℕ) : Fin (2 ^ k) → F17 := fun j => ((j.val ^ 2 + 3 * j.val + 5 : ℕ) : F17)
  let agree (k n : ℕ) (D : SmoothCosetFftDomain (k + n) F17) :=
    decide (∀ y : Fin (2 ^ n), fiberColumn D y (vals k) = fiberButterfly D y (vals k))
  (agree 1 2 domain8, agree 2 1 domain8, agree 3 0 domain8)

-- The query touches each index of the perturbed fiber once and detects the change.
/-- info: ([1, 5], true, true) -/
#guard_msgs in
#eval
  let ans := (smoothBundle F17 (1 + 2)).answer changed8
  let q := (fiberOracleMap domain8).impl (1 : Fin 4)
  let col : Fin 2 → F17 := Id.run (simulateQ ans q)
  ((runLog ans q).map (fun x => (x.1 : Fin 8).val), decide (col = fiberWord domain8 changed8 1),
    decide (col ≠ fiberWord domain8 smooth8 1))

/-! ## The protocol -/

/-- The level on `domain8` draws one out-of-domain point. Both stages read two positions. -/
def P17 : ACFY24Params F17 1 (1 + 1) 2 :=
  .level domain8 ⟨1, 2⟩ (.close domain4 2)

/-- Full agreement gives one candidate at each word. -/
def cert17 : ACFY24Cert P17 := .level 4 1 (.close 2 1)

/-- At full agreement each of the two words determines its message. -/
theorem P17_secure : cert17.Secure :=
  ⟨by decide, .unique (by decide) (by decide) le_rfl, fun _ => le_rfl, by decide,
    .unique (by decide) (by decide) le_rfl⟩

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
  let pad := Generic.Transcript.split OracleProtocolSpec.done _ sp.2
  let sc := Generic.Transcript.split (foldLoopSpec W17.close.R 1) _ pad.2
  let sm := Generic.Transcript.split (closeMessageSpec W17.close) _ sc.2
  Generic.Transcript.append _ (fun _ => closeSpec W17.close) sp.1
    (Generic.Transcript.append OracleProtocolSpec.done _ pad.1
      (Generic.Transcript.append _ _ sc.1
        (Generic.Transcript.append (closeMessageSpec W17.close) _ ⟨msg, ⟨⟩⟩ sm.2)))

/-- The honest final message. -/
def honestFinal : Fin (2 ^ 1) → F17 :=
  let sp := Generic.Transcript.split (whirLevelsSpec W17.levels) (fun _ => closeSpec W17.close)
    (run17 cl8).1
  let pad := Generic.Transcript.split OracleProtocolSpec.done _ sp.2
  let sc := Generic.Transcript.split (foldLoopSpec W17.close.R 1) _ pad.2
  (Generic.Transcript.split (closeMessageSpec W17.close) _ sc.2).1.1

-- Rebuilding the transcript with the honest final message passes every check, and a changed
-- final message fails a check.
/-- info: (true, false) -/
#guard_msgs in
#eval
  let chk (msg : Fin (2 ^ 1) → F17) :=
    ((acfy24Whir P17 cl8).eval word8 (withFinalMessage msg)).1.all (·.holds)
  (chk honestFinal, chk (honestFinal + fun _ => 1))

/-! ## Decision-phase reads -/

/-- Run the deferred script with the same prover coins and verifier coins as the eager script. -/
def runDeferred17 (cl : LinearClaim F17 (1 + (1 + 1))) :=
  let draw : QueryImpl (challengeSpec oracleRoles (deferredSpec P17)) Id :=
    ⟨fun c => simulateQ verifierCoins17 (uniformDraw (deferredSpec P17) c)⟩
  simulateQ (coins17 + draw)
    ((Choreo.oracleReduction (deferredWhir P17)).runOutcome cl word8 m8)

/-- All nontrivial moves of the test interaction, including the committed word. -/
def moves17 (tr : OracleTranscript (deferredSpec P17)) :
    (F17 × F17) × F17 × (Fin 2 → Fin 2 → F17) × (Fin 1 → F17) × (Fin 1 → Fin 1 → F17) ×
      ((Fin 2 → Fin 4) × F17) × (F17 × F17) × F17 × (Fin 2 → F17) × (Fin 2 → Fin 2) :=
  let ⟨_, q, r, w, z, ans, draw, _, q', r', msg, pos, _⟩ := tr
  (q, r, w, z, ans, draw, q', r', msg, pos)

-- The independent runs produce identical moves on both a true and a false input claim.
/-- info: ((true, true, true), true, false, false) -/
#guard_msgs in
#eval
  let compareRuns (cl : LinearClaim F17 (1 + (1 + 1))) :=
    let eager := run17 cl
    let late := runDeferred17 cl
    (decide (moves17 (transcriptEquiv P17 eager.1) = moves17 late.1),
      eager.2.2.isSome, late.2.2.isSome)
  (compareRuns cl8, compareRuns bad8)

-- Replay the same honest and tampered messages through both check schedules.
/-- info: ((true, true), false, false) -/
#guard_msgs in
#eval
  let checkBoth (msg : Fin 2 → F17) :=
    let tr := withFinalMessage msg
    (((acfy24Whir P17 cl8).eval word8 tr).1.all (·.holds),
      ((deferredWhir P17 cl8).eval word8 (transcriptEquiv P17 tr)).1.all (·.holds))
  (checkBoth honestFinal, checkBoth (honestFinal + fun _ => 1))

-- With the public view fixed, corrupt first the input and then the later commitment.
/-- info: (true, false, false) -/
#guard_msgs in
#eval
  let tr := (run17 cl8).1
  let word4 : Fin 2 → Fin 2 → F17 := tr.2.2.2.1
  let smooth4 := smoothWord domain4 word4
  let program := smoothVerify P17 cl8 (toView (whirSpec W17) tr)
  let accepts (words : (smoothWords P17).Data) :=
    (Id.run (simulateQ ((smoothWords P17).answer words) program)).isSome
  (accepts (smooth8, smooth4, ()), accepts (changed8, smooth4, ()),
    accepts (smooth8, smooth4 + fun _ => 1, ()))

/-! ## Extraction -/

-- The decoder recovers the original message across both stages.
/-- info: true -/
#guard_msgs in
#eval decide (whirExtract W17 (acfy24WhirBounds P17 cert17) (cl8, word8) (run17 cl8).1 () = m8)

-- The root and 13 moves each budget a width-four solve. The closing solve has width two.
-- Each solve inverts at most once per pivot, so the inversion bound is 14 * 4 + 2.
/-- info: (13, 2496, 464, 58, 912, 2622, 232, 116) -/
#guard_msgs in
#eval
  let tr := (run17 cl8).1
  let cost := whirExtractCostBound W17 tr
  ((completeSpine oracleRoles tr).length, cost .mul, cost .eq, cost .inv, cost .add,
    cost .metadata, cost .valueRead, cost .nodeRead)

-- Recover nonbinary coefficients through the same two folds, including the measured program.
/-- info: (true, true) -/
#guard_msgs in
#eval
  let cl : LinearClaim F17 (1 + (1 + 1)) := ⟨cl8.weight, cl8.weight.inner m8'⟩
  let word := fiberWord domain8 ((smoothCode domain8 (1 + (1 + 1))).enc m8')
  let tr := (simulateQ (coins17 + chal17)
    ((Choreo.oracleReduction (acfy24Whir P17)).runOutcome cl word m8')).1
  let program := whirStraightLineProgram W17 (acfy24WhirBounds P17 cert17)
    (acfy24WhirErrors P17 cert17).mark (acfy24WhirSecurity P17 cert17 P17_secure).terminal
    (WitOut := fun _ => Unit)
  (decide (whirExtract W17 (acfy24WhirBounds P17 cert17) (cl, word) tr () = m8'),
    decide ((program (cl, word) tr).run () = some m8'))

/-! ## List bounds and total error -/

/-- At reduced rate `ρ₋ = 1/4`, the Johnson margin `1/4` gives threshold `3` and list bound `4`. -/
private theorem johnson : ListBoundCert (2 ^ 2) (2 ^ 1 - 1) 3 4 := by
  have hs : √(johnsonRhoMinus (2 ^ 2) (2 ^ 1 - 1)) = 1 / 2 := by
    rw [show johnsonRhoMinus (2 ^ 2) (2 ^ 1 - 1) = (1 / 2) ^ 2 by norm_num [johnsonRhoMinus]]
    exact Real.sqrt_sq (by norm_num)
  refine .johnson (by decide) (by decide) (1 / 4) (by norm_num) ?_ ?_
  · rw [johnsonAgreement, hs]
    norm_num
  · rw [hs]
    norm_num

/-- A scalar fold reduces to a linear message on four points, with no out-of-domain sample. -/
def zeroSample : ACFY24Params F17 1 (0 + 1) 2 :=
  .level domain8 ⟨0, 2⟩ (.close (k := 0) (n := 2) domain4 2)

/-- Both thresholds are three. The second word has at most one candidate. -/
def zeroSampleCert : ACFY24Cert zeroSample := .level 3 4 (.close 3 1)

/-- The next word has at most one candidate agreeing on three of the four points. -/
theorem zeroSample_secure : zeroSampleCert.Secure :=
  ⟨by decide, johnson, fun _ => le_rfl, by decide, .unique (by decide) (by decide) le_rfl⟩

example : WhirSecurity (acfy24WhirSpec zeroSample) (acfy24WhirBounds zeroSample zeroSampleCert)
    (acfy24WhirErrors zeroSample zeroSampleCert) :=
  acfy24WhirSecurity zeroSample zeroSampleCert zeroSample_secure

namespace SmallError

private instance : Fact (Nat.Prime 97) := ⟨by decide⟩

/-- The generator `22` squares to `-1` in `ZMod 97`. -/
def root : (ZMod 97)ˣ := ⟨22, 75, by decide, by decide⟩

/-- The subgroup of order four, with no row bits. -/
def domain : SmoothCosetFftDomain (0 + 2) (ZMod 97) where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := 1

/-- One out-of-domain point and four queries at each word, with no scalar folds. -/
def params : ACFY24Params (ZMod 97) 0 (0 + 1) 2 :=
  .level domain ⟨1, 4⟩ (.close (k := 0) (n := 2) domain 4)

/-- Each word has threshold three and list bound four. -/
def cert : ACFY24Cert params := .level 3 4 (.close 3 4)

/-- Both words meet the Johnson bound with margin `1 / 4`. -/
theorem secure : cert.Secure :=
  ⟨by decide, johnson, by decide, by decide, johnson⟩

/-- The two miss terms, the collision term and the batching term sum to
`2 (3 / 4) ^ 4 + 26 / 97 < 1`. -/
theorem error_lt_one : acfy24ErrorSum params cert < 1 := by
  simp only [params, cert, acfy24ErrorSum, acfy24FoldErrorSum, acfy24MissErr, ACFY24Cert.list,
    Nat.cast_zero, zero_mul, zero_add, ZMod.card, show Nat.choose 4 2 = 6 by decide]
  rw [← ENNReal.ofReal_natCast 4, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_one]
  norm_num

end SmallError

namespace FoldError

private instance : Fact (Nat.Prime 97) := ⟨by decide⟩

/-- A generator of the subgroup of order sixteen of `(ZMod 97)ˣ`. -/
def root16 : (ZMod 97)ˣ := ⟨8, 85, by decide, by decide⟩

/-- A generator of the subgroup of order eight of `(ZMod 97)ˣ`. -/
def root8 : (ZMod 97)ˣ := ⟨64, 47, by decide, by decide⟩

/-- The subgroup of order sixteen, with one row bit and three bits of the folded domain. -/
def domain16 : SmoothCosetFftDomain (1 + 3) (ZMod 97) where
  subgroupDomain :=
    { toFun := fun i ↦ root16 ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := 1

/-- The subgroup of order eight, with one row bit and two bits of the folded domain. -/
def domain8 : SmoothCosetFftDomain (1 + 2) (ZMod 97) where
  subgroupDomain :=
    { toFun := fun i ↦ root8 ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := 1

/-- Each word has one scalar fold and eight reads. The level draws one out-of-domain point. -/
def params : ACFY24Params (ZMod 97) 1 (1 + 1) 3 :=
  .level domain16 ⟨1, 8⟩ (.close (k := 1) (c := 1) (n := 2) domain8 8)

/-- The unique-decoding thresholds are six and three. -/
def cert : ACFY24Cert params := .level 6 1 (.close 3 1)

/-- Both words are in the unique-decoding range: `8 + 3 < 2 * 6` and `4 + 1 < 2 * 3`. -/
theorem secure : cert.Secure :=
  ⟨by decide, .unique (by decide) (by decide) le_rfl, fun _ => le_rfl, by decide,
    .unique (by decide) (by decide) le_rfl⟩

/-- **The total error with two scalar folds is below one.** Each fold error is at most `2 ^ n / 97`
(`acfy24FoldErr_le_unique`). With the claim errors `2 / 97`, the batching term `9 / 97` and the
miss terms `(3 / 4) ^ 8`, the bound is `25 / 97 + 2 (3 / 4) ^ 8 < 1`. The collision term vanishes
since the list bound of the next word is one. -/
theorem errorBound_lt_one : acfy24ErrorBound params cert < 1 := by
  have hq : (2 : ℝ≥0∞) / 97 = ENNReal.ofReal (2 / 97) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h8 : acfy24FoldBound 97 8 3 6 = ENNReal.ofReal (8 / 97) := by
    norm_num [acfy24FoldBound]
  have h4 : acfy24FoldBound 97 4 1 3 = ENNReal.ofReal (4 / 97) := by
    norm_num [acfy24FoldBound]
  simp only [params, cert, acfy24ErrorBound, acfy24FoldBoundSum, acfy24MissErr, ACFY24Cert.list,
    ZMod.card]
  norm_num [h8, h4, hq, show Nat.choose 1 2 = 0 by decide, ← ENNReal.ofReal_add,
    ENNReal.ofReal_lt_one]

/-- The sum of the round-by-round errors, with two scalar folds, is below one. -/
theorem error_lt_one : acfy24ErrorSum params cert < 1 :=
  (acfy24ErrorSum_le params cert).trans_lt errorBound_lt_one

end FoldError

/-! ## Certified extraction at threshold three -/

namespace FullSearch

/-- The closing stage folds two linear rows and samples twice from four positions. -/
def params : ACFY24Params F17 1 1 2 := .close domain8 2

/-- The list bound at threshold three is four. -/
def cert : ACFY24Cert params := .close 3 4

/-- The closing stage has a Johnson certificate at threshold three. -/
theorem secure : cert.Secure := ⟨by decide, johnson⟩

/-- For every message and scalar challenge, the trial on the honest word recovers the message. -/
theorem complete (m : Fin (2 ^ (1 + 1)) → F17) (r : F17) :
    let R := FoldingRound.scalar F17 (Fin (2 ^ 2)) 1
    m ∈ decodeTrials R (foldedEncoding domain8 1) 0 PUnit.unit r
      (fiberWord domain8 ((smoothCode domain8 (1 + 1)).enc m))
      (R.foldMessage (j := 0) PUnit.unit r m) := by
  dsimp only
  rw [fiberWord_enc]
  apply mem_decodeTrials
  · have h := (FoldingRound.scalar_complete (foldedEncoding domain8 1) 0).column
      PUnit.unit r m (2 ^ 1) le_rfl (rowsSupportLT_two_pow _ _)
    unfold agreeSet
    rw [Finset.filter_true_of_mem]
    · decide
    · exact fun x _ => (h x).symm
  · simp [foldedCode]

/-- A message with a nonbinary coefficient. -/
def message : Fin (2 ^ (1 + 1)) → F17 := ![0, 0, 1, 3]

/-- The two rows of the message encoded on the folded domain. -/
def word : (wordSlot F17 (Fin (2 ^ 2)) 1).bundle.Data :=
  fiberWord domain8 ((smoothCode domain8 (1 + 1)).enc message)

/-- A true evaluation claim on the message. -/
def claim : LinearClaim F17 (1 + 1) :=
  ⟨EvaluableWeight.eq ![2, 3], (EvaluableWeight.eq ![2, 3]).inner message⟩

/-- The honest transcript for the same deterministic coins as the two-stage run. -/
def transcript : OracleTranscript (whirSpec (acfy24WhirSpec params)) :=
  let draw : QueryImpl (challengeSpec oracleRoles (whirSpec (acfy24WhirSpec params))) Id :=
    ⟨fun c => simulateQ verifierCoins17 (uniformDraw (whirSpec (acfy24WhirSpec params)) c)⟩
  (simulateQ (coins17 + draw)
    ((Choreo.oracleReduction (acfy24Whir params)).runOutcome claim word message)).1

-- Both extractors run with the certified bounds, whose sampling error is (3 / 4)².
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let x := (claim, word)
  let state := acfy24KnowledgeStateFunction params cert secure
  (((acfy24Whir params claim).eval word transcript).1.all (·.holds),
    decide (whirExtract (acfy24WhirSpec params) (acfy24WhirBounds params cert) x transcript () =
      message),
    decide (state.extractAlong x transcript () = some message))

-- With three agreements the decoder skips the first column. With only two, the recovered
-- rows fail the threshold check even though two columns determine each row.
/-- info: (true, false) -/
#guard_msgs in
#eval
  let recovers (errors : ℕ) :=
    let damaged : Fin 4 → Fin 2 → F17 := fun y i =>
      if y.val < errors then word y i + 1 else word y i
    decide (whirExtract (acfy24WhirSpec params) (acfy24WhirBounds params cert)
      (claim, damaged) transcript () = message)
  (recovers 1, recovers 2)

-- Change the certificate while keeping the protocol, transcript and damaged word fixed.
/-- info: (true, false) -/
#guard_msgs in
#eval
  let full : ACFY24Cert params := .close 4 1
  have h : full.Secure := ⟨by decide, .unique (by decide) (by decide) le_rfl⟩
  let damaged : Fin 4 → Fin 2 → F17 := fun y i => if y = 0 then word y i + 1 else word y i
  let recovers (cs : ACFY24Cert params) (hs : cs.Secure) :=
    decide ((acfy24KnowledgeStateFunction params cs hs).extractAlong (claim, damaged)
      transcript () = some message)
  (recovers cert secure, recovers full h)

-- The straight-line extractor and its measured program both recover the nonbinary message.
/-- info: (true, true) -/
#guard_msgs in
#eval
  let x := (claim, word)
  let extract := whirStraightLineExtractor (acfy24WhirSpec params) (acfy24WhirBounds params cert)
    (acfy24WhirErrors params cert).mark (acfy24WhirSecurity params cert secure).terminal
    (WitOut := fun _ => Unit)
  let program := whirStraightLineProgram (acfy24WhirSpec params) (acfy24WhirBounds params cert)
    (acfy24WhirErrors params cert).mark (acfy24WhirSecurity params cert secure).terminal
    (WitOut := fun _ => Unit)
  (decide (Id.run (simulateQ coins17 (extract x transcript ()).run) = some message),
    decide ((program x transcript).run () = some message))

-- The error certificate used above has a genuinely fractional miss bound.
example : (acfy24WhirErrors params cert).close.missErr = ENNReal.ofReal (9 / 16) := by
  change ENNReal.ofReal (((3 : ℝ) / 2 ^ 2) ^ 2) = _
  norm_num

end FullSearch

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
#check @acfy24_nonAdaptiveKnowledgeSoundnessWithResources
#check @acfy24_srKnowledgeSoundnessWithResources
#check @acfy24_fiatShamir_knowledgeSoundness
#check @acfy24_fiatShamir_knowledgeSoundnessWithResources
#check @acfy24_whirSRError_le

end WhirACFY24Test

/-! ## Axiom checks for the fiber chart and the instance proofs -/

/--
info: 'Whir.FiberChart.fiberIdx_fiberBase_fiberPos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberIdx_fiberBase_fiberPos

/--
info: 'Whir.FiberChart.fiberBase_fiberIdx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberBase_fiberIdx

/--
info: 'Whir.FiberChart.fiberPos_fiberIdx' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberPos_fiberIdx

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
info: 'Whir.FiberChart.le_fiberAgreement_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.le_fiberAgreement_iff

/--
info: 'Whir.FiberChart.whirInRel_fiberWord_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.whirInRel_fiberWord_iff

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
info: 'Whir.ACFY24.ACFY24Cert.Secure.le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.ACFY24Cert.Secure.le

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
info: 'Whir.ACFY24.acfy24_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_perfectlyComplete

/--
info: 'Whir.ACFY24.acfy24_perfectlyComplete_constrained' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_perfectlyComplete_constrained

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

/--
info: 'Whir.ACFY24.acfy24_rbrError_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_rbrError_sum_le

/--
info: 'Whir.ACFY24.acfy24KnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24KnowledgeStateFunction_locallyBounded

/--
info: 'Whir.ACFY24.acfy24_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_rbrKnowledgeSoundness

/--
info: 'Whir.ACFY24.acfy24_rbrKnowledgeSoundness_smooth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_rbrKnowledgeSoundness_smooth

/--
info: 'Whir.ACFY24.acfy24_nonAdaptiveKnowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_nonAdaptiveKnowledgeSoundnessWithResources

/--
info: 'Whir.ACFY24.acfy24_srKnowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_srKnowledgeSoundnessWithResources

/--
info: 'Whir.ACFY24.acfy24_fiatShamir_knowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_fiatShamir_knowledgeSoundness

/--
info: 'Whir.ACFY24.acfy24_fiatShamir_knowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_fiatShamir_knowledgeSoundnessWithResources

/--
info: 'Whir.ACFY24.acfy24_whirSRError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24_whirSRError_le

/--
info: 'WhirACFY24Test.FullSearch.secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirACFY24Test.FullSearch.secure

/--
info: 'WhirACFY24Test.FullSearch.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirACFY24Test.FullSearch.complete

/--
info: 'Whir.ACFY24.acfy24FoldErr_le_johnson' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24FoldErr_le_johnson

/--
info: 'Whir.ACFY24.acfy24FoldErr_le_unique' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24FoldErr_le_unique

/--
info: 'Whir.ACFY24.acfy24FoldErr_le_foldBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24FoldErr_le_foldBound

/--
info: 'Whir.ACFY24.acfy24FoldErrorSum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24FoldErrorSum_le

/--
info: 'Whir.ACFY24.acfy24ErrorSum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.acfy24ErrorSum_le

/--
info: 'WhirACFY24Test.FoldError.secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirACFY24Test.FoldError.secure

/--
info: 'WhirACFY24Test.FoldError.error_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirACFY24Test.FoldError.error_lt_one

/--
info: 'WhirACFY24Test.P17_secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirACFY24Test.P17_secure

/--
info: 'WhirACFY24Test.zeroSample_secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirACFY24Test.zeroSample_secure

/--
info: 'WhirACFY24Test.SmallError.secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirACFY24Test.SmallError.secure

/--
info: 'WhirACFY24Test.SmallError.error_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirACFY24Test.SmallError.error_lt_one

/--
info: 'Whir.FiberChart.foldColumn_fiberWord_eq_iteratedFoldWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.foldColumn_fiberWord_eq_iteratedFoldWord

/--
info: 'Whir.FiberChart.fiberButterfly_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberButterfly_eq

/--
info: 'Whir.FiberChart.columnPair_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.columnPair_lt

/--
info: 'Whir.FiberChart.columnLow_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.columnLow_lt

/--
info: 'Whir.FiberChart.columnPairIdx_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.columnPairIdx_lt

/--
info: 'Whir.FiberChart.columnPoint_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.columnPoint_lt

/--
info: 'Whir.FiberChart.fiberColumn_eq_fiberButterfly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberColumn_eq_fiberButterfly

/--
info: 'Whir.FiberChart.fiberOracleMap_law' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberOracleMap_law

/--
info: 'Whir.FiberChart.fiberOracleMap_runLog' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.fiberOracleMap_runLog

/--
info: 'Whir.FiberChart.simulate_fiberOracleMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.simulate_fiberOracleMap

/--
info: 'Whir.FiberChart.foldColumn_readFiber_eq_iteratedFoldWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.foldColumn_readFiber_eq_iteratedFoldWord

/--
info: 'Whir.FiberChart.scalar_foldList_eq_foldColumn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.scalar_foldList_eq_foldColumn

/--
info: 'Whir.FiberChart.scalar_foldList_readFiber_eq_iteratedFoldWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FiberChart.scalar_foldList_readFiber_eq_iteratedFoldWord

/--
info: 'Whir.ACFY24.simulate_smoothVerify' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.simulate_smoothVerify

/--
info: 'Whir.ACFY24.Plan.preview_weight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.Plan.preview_weight

/--
info: 'Whir.ACFY24.scalarFoldValue_coeffs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.scalarFoldValue_coeffs

/--
info: 'Whir.ACFY24.transcript_roundTrip' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.transcript_roundTrip

/--
info: 'Whir.ACFY24.deferredWhir_eval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.deferredWhir_eval

/--
info: 'Whir.ACFY24.deferredWhir_decision' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.deferredWhir_decision

/--
info: 'Whir.ACFY24.deferredWhir_toView' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.deferredWhir_toView

/--
info: 'Whir.ACFY24.pairViewsEquiv_apply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.pairViewsEquiv_apply

/--
info: 'Whir.ACFY24.pairViews_bijective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.pairViews_bijective

/--
info: 'Whir.ACFY24.deferredWhir_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.ACFY24.deferredWhir_perfectlyComplete
