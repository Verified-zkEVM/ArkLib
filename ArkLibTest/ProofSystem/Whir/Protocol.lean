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
* `whir17_complete` proves the completeness hypotheses `WhirComplete` of this protocol.
* The six-point run exercises `levelExtract` and `whirExtract` by decoding all eight entries.
* A second instance proves `WhirSecurity` and `whirErrorSum < 1` on a one-point domain. The
  state function, straight-line extractor and program recover a two-entry message there.
* An overflow instance commits the low coefficient and sends the high coefficient in the
  clear. The verifier rejects a change to the high coefficient.
* A closing stage pads a single read claim and runs one Sum-check round. The verifier accepts
  the true claim and rejects a false one.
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
  work := C1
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
  let t := Generic.Transcript.split OracleProtocolSpec.done _ sp.2
  let sc := Generic.Transcript.split (foldLoopSpec close17.R 1) _ t.2
  let sm := Generic.Transcript.split (closeMessageSpec close17) _ sc.2
  Generic.Transcript.append _ (fun _ => closeSpec close17) sp.1
    (Generic.Transcript.append OracleProtocolSpec.done _ t.1
      (Generic.Transcript.append _ _ sc.1
        (Generic.Transcript.append (closeMessageSpec close17) _ ⟨msg, ⟨⟩⟩ sm.2)))

/-- The honest final message. -/
def honestFinal : Fin (2 ^ 1) → F17 :=
  let sp := Generic.Transcript.split (whirLevelsSpec whir17.levels) (fun _ => closeSpec close17)
    (run17 cl8).1
  let t := Generic.Transcript.split OracleProtocolSpec.done _ sp.2
  let sc := Generic.Transcript.split (foldLoopSpec close17.R 1) _ t.2
  (Generic.Transcript.split (closeMessageSpec close17) _ sc.2).1.1

-- Rebuilding the transcript with the honest final message passes every check, and a changed
-- final message fails a check.
/-- info: (true, false) -/
#guard_msgs in
#eval
  let chk (msg : Fin (2 ^ 1) → F17) :=
    ((whir whir17 cl8).eval word8 (withFinalMessage msg)).1.all (·.holds)
  (chk honestFinal, chk (honestFinal + fun _ => 1))

/-! ## Completeness -/

/-- The level of `whir17` maps rows of four coefficients to rows of two, and its four claims fit
the arity. -/
theorem level17_complete : LevelComplete level17 4 2 where
  encoding := ⟨ProductEncoding.monomial dom17 2, rfl, rfl, FoldingRound.scalar_complete _⟩
  headroom := le_rfl
  rows _ _ := rowsSupportLT_two_pow (c := 1) 1 _
  arity ch := by
    change 1 + 0 * 1 + (List.ofFn ch).length ≤ 4
    simp

/-- The closing stage of `whir17` is complete on rows of two coefficients. -/
private theorem close17_complete : CloseComplete close17 2 :=
  ⟨⟨ProductEncoding.monomial dom17 1, rfl, rfl, FoldingRound.scalar_complete _⟩, le_rfl,
    by intro h; cases h⟩

/-- `whir17` is complete on every message, since every row has four coefficients. -/
theorem whir17_complete : WhirComplete whir17 4 :=
  ⟨2, ⟨2, level17_complete, rfl⟩, close17_complete⟩

/-- The composed completeness theorem applies to `whir17`. -/
example : PerfectlyComplete (whir whir17) (honestRel C2 1 4) closeHonestOut :=
  whir_perfectlyComplete whir17 whir17_complete

/--
info: 'WhirProtocolTest.whir17_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms whir17_complete

/--
info: 'WhirProtocolTest.level17_complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms level17_complete

/-! ## Extraction -/

/-- The six-point search uses threshold `6` on both words. -/
def levelBounds17 : LevelBounds level17 6 6 where
  E := ProductEncoding.monomial dom17 2
  estimates := ⟨fun _ => 1, 1⟩

/-- The bounds of the closing stage, with threshold `6`. -/
def closeBounds17 : CloseBounds close17 6 where
  E := ProductEncoding.monomial dom17 1
  estimates := ⟨1, fun _ => 1⟩

/-- The bounds of WHIR, with threshold `6` on every word. -/
def whirBounds17 : WhirBounds whir17 6 where
  levels := ⟨6, levelBounds17, ()⟩
  close := closeBounds17

-- `whirExtract` recovers the message from the honest transcript.
/-- info: true -/
#guard_msgs in
#eval decide (whirExtract whir17 whirBounds17 (cl8, word8) (run17 cl8).1 () = m8)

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
  decide (levelExtract level17 6 levelBounds17.E (cl8, word8) sl.1 folded = m8)

section SixPoint

open ReedSolomon
open scoped ENNReal

private theorem unique17 {c : ℕ} (E : ProductEncoding F17 c (Fin 6)) (hc : 2 ^ c ≤ 6)
    (k : ℕ) (f : Fin 6 → Fin (2 ^ k) → F17) :
    (candidates E.toEvaluableCode k 6 f).card ≤ 1 := by
  have eq (m) (hm : m ∈ candidates E.toEvaluableCode k 6 f) :
      E.toEvaluableCode.interleavedWord k m = f := by
    let good := Finset.univ.filter fun x => E.toEvaluableCode.interleavedWord k m x = f x
    have h : 6 ≤ good.card := (mem_candidates ..).mp hm
    have hu := Finset.eq_univ_of_card good
      (le_antisymm (Finset.card_le_univ good) (by simpa using h))
    funext x
    have hx : x ∈ good := by rw [hu]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hx).2
  exact Finset.card_le_one.mpr fun a ha b hb =>
    E.toEvaluableCode.interleavedWord_injective (E.enc_injective (by simpa using hc)) k
      ((eq a ha).trans (eq b hb).symm)

/-- The scalar agreement estimate and a conservative miss bound for the runtime fixture. -/
private noncomputable def errors17 (d : ℕ) : StageErrors where
  foldErr _ := scalarMcaError dom17 d 6 0
  missErr := 1

private theorem miss17 (good : Finset (Fin 6)) :
    (pos17.missCount good : ℝ≥0∞) / Fintype.card (Fin 3 → Fin 6) ≤ 1 := by
  have h : pos17.missCount good ≤ Fintype.card (Fin 3 → Fin 6) :=
    Finset.card_le_univ _
  exact (ENNReal.div_le_div_right (Nat.cast_le.mpr h) _).trans_eq
    (ENNReal.div_self (by positivity) (by simp))

private theorem level17_secure : LevelSecurity level17 levelBounds17 (errors17 3) where
  threshold j hj := by
    obtain rfl : j = 0 := by omega
    decide
  encoding := rfl
  dom := rfl
  card := by decide
  claimSoundness j _ := FoldingRound.scalar_claimSoundness j
  mca j _ := by
    let : Subsingleton level17.R.PreChal := inferInstanceAs (Subsingleton PUnit.{1})
    exact FoldingRound.McaBoundAt.of_subsingleton level17.R
      (FoldingRound.scalar_mcaBound_scalarMcaError (c := 2) dom17 j 3 6)
  witnessLift j _ := FoldingRound.scalar_nonExceptionalWitnessLift dom17 j 3 6
  rowLift j _ := FoldingRound.RowLiftCompat.of_growth_zero
    (FoldingRound.scalar_complete levelBounds17.E j) rfl
  foldList j _ _ := unique17 levelBounds17.E (by decide) (j + 1) _
  newList := unique17 closeBounds17.E (by decide) 1
  unique _ := le_rfl
  coversIdx h := nomatch h
  collision h := nomatch h
  miss g _ := miss17 g
  zeroEvading := BatchSchedule.power_isZeroEvading 4
  reachable := by intros; trivial

private theorem close17_secure : CloseSecurity close17 closeBounds17 (errors17 1) where
  threshold j hj := by
    obtain rfl : j = 0 := by omega
    decide
  encoding := rfl
  dom := rfl
  claimSoundness j _ := FoldingRound.scalar_claimSoundness j
  mca j _ := by
    let : Subsingleton close17.R.PreChal := inferInstanceAs (Subsingleton PUnit.{1})
    exact FoldingRound.McaBoundAt.of_subsingleton close17.R
      (FoldingRound.scalar_mcaBound_scalarMcaError (c := 1) dom17 j 1 6)
  lift j _ := FoldingRound.SupportedLift.full close17.R closeBounds17.E j 1 6 rfl (by decide)
    (FoldingRound.RowLiftCompat.of_growth_zero (FoldingRound.scalar_complete closeBounds17.E j) rfl)
    (FoldingRound.scalar_nonExceptionalWitnessLift dom17 j 1 6)
  foldList j _ _ := unique17 closeBounds17.E (by decide) (j + 1) _
  miss g _ := miss17 g
  zeroEvading h := by cases h
  reachable h := by cases h

/-- Both stages support terminal extraction with exact agreement on the six positions. -/
theorem terminal17 : WhirTerminal whir17 whirBounds17 :=
  ⟨⟨⟨_, level17_secure⟩, trivial⟩, ⟨_, close17_secure⟩⟩

/--
info: 'WhirProtocolTest.terminal17' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms terminal17

-- Check all coefficients of the measured result against the original message.
/-- info: true -/
#guard_msgs in
#eval
  let p := whirStraightLineProgram whir17 whirBounds17 (fun _ _ _ => False) terminal17
    (WitOut := fun _ => Unit)
  decide ((p (cl8, word8) (run17 cl8).1).run () = some m8)

-- Each round solves one system. The level has width four and the closing stage has width two.
/-- info: (2656, 484, 50, 1200, 2306) -/
#guard_msgs in
#eval
  let cost := whirExtractCostBound whir17 (run17 cl8).1
  (cost .mul, cost .eq, cost .inv, cost .add, cost .metadata)

-- Check the full field on a second message whose entries range from 4 through 11.
/-- info: (true, true) -/
#guard_msgs in
#eval
  let m : Fin (2 ^ (1 + (1 + 1))) → F17 := fun i => (i.val : F17) + 4
  let f := C2.interleavedWord 1 m
  let cl : LinearClaim F17 (1 + (1 + 1)) := ⟨cl8.weight, cl8.weight.inner m⟩
  let tr := (simulateQ (coins17 + chal17)
    ((Choreo.oracleReduction (whir whir17)).runOutcome cl f m)).1
  let p := whirStraightLineProgram whir17 whirBounds17 (fun _ _ _ => False) terminal17
    (WitOut := fun _ => Unit)
  (decide (whirExtract whir17 whirBounds17 (cl, f) tr () = m),
    decide ((p (cl, f) tr).run () = some m))

end SixPoint

/-! ## Certified extraction over a one-point domain -/

/-- No exceptional challenges or missed positions in the exact-agreement fixtures. -/
def zeroErrors : WhirErrors where
  close := { foldErr := fun _ => 0, missErr := 0 }
  levels _ := { foldErr := fun _ => 0, missErr := 0 }

namespace OnePoint

open ReedSolomon Polynomial
open scoped ENNReal

/-- A single evaluation point suffices to recover a constant polynomial. -/
abbrev D : FinDomain := ⟨Unit⟩

/-- The evaluation point is zero. -/
def dom : Unit ↪ F17 := ⟨fun _ => 0, fun _ _ _ => rfl⟩

/-- Each row is the coefficient vector of a constant polynomial. -/
def E : ProductEncoding F17 0 Unit := ProductEncoding.monomial dom 0

/-- The same code applies before and after the single fold. -/
abbrev code : EvaluableCode F17 0 D.carrier := E.toEvaluableCode

/-- The verifier reads the only position. -/
def order : PositionOrder (PositionSampler.full Unit) :=
  ⟨fun _ => [()], fun _ => rfl⟩

/-- A scalar fold, a commitment, one read and a batch of the two resulting claims. -/
abbrev level : LevelSpec F17 1 0 code code where
  R := FoldingRound.scalar F17 Unit 0
  dom := dom
  OodChal := F17
  OodIdx := Unit
  ood := OutOfDomainSample.monomial dom 0
  oodIdx := []
  oodMode := .none
  PosChal := Unit
  sampler := PositionSampler.full Unit
  order := order
  replyMode := .none
  BatchChal := F17
  arity := 2
  batch := BatchSchedule.power F17 2
  batchMode := .exact

/-- The final stage checks the constant message directly. -/
abbrev close : CloseSpec F17 0 code where
  work := code
  R := FoldingRound.scalar F17 Unit 0
  dom := dom
  PosChal := Unit
  sampler := PositionSampler.full Unit
  order := order
  checkMode := .direct
  CheckChal := F17
  checkArity := 1
  checkBatch := BatchSchedule.power F17 1
  terminalMode := .direct

/-- The complete one-level instance has a two-entry message. -/
abbrev config : WhirSpec F17 D 1 code where
  Df := D
  kf := 0
  nf := 0
  Cf := code
  levels := .cons level (.nil code)
  close := close

/-- Exact agreement fixes both coefficients. No sample or scalar fold is exceptional. -/
def levelBounds : LevelBounds level 1 1 where
  E := E
  estimates := ⟨fun _ => 1, 1⟩

/-- The closing stage reads the entire word and has no folds. -/
def closeBounds : CloseBounds close 1 where
  E := E
  estimates := ⟨0, fun _ => 1⟩

/-- Both words require agreement at their only position. -/
def bounds : WhirBounds config 1 where
  levels := ⟨1, levelBounds, ()⟩
  close := closeBounds

/-- Every column has at most one preimage, regardless of the number of rows. -/
theorem unique (k : ℕ) (f : Unit → Fin (2 ^ k) → F17) :
    (candidates code k 1 f).card ≤ 1 := by
  have eq (m) (hm : m ∈ candidates code k 1 f) : code.interleavedWord k m = f := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp ((mem_candidates ..).mp hm)
    exact funext fun _ => (Finset.mem_filter.mp hx).2
  exact Finset.card_le_one.mpr fun a ha b hb =>
    code.interleavedWord_injective (E.enc_injective (by simp)) k ((eq a ha).trans (eq b hb).symm)

/-- The second row interpolates as a constant, so subtracting its multiple loses no agreement. -/
private theorem scalar_zero : scalarMcaError dom 0 1 0 ≤ 0 := by
  refine (scalarMcaError_le_of_forall_exists dom (B := 0) ?_).trans (by simp)
  intro f g
  refine ⟨∅, by simp, ?_⟩
  rintro a _ P ⟨hd, -, h⟩
  apply h (P - C a * C (g ())) (C (g ()))
  · exact (degree_sub_le ..).trans
      (max_le hd (by rw [← map_mul]; exact degree_C_le))
  · exact degree_C_le
  refine ⟨(sub_add_cancel ..).symm, ?_⟩
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨⟩ hx
  obtain ⟨hx, hbad⟩ := Finset.mem_filter.mp hx
  rw [mem_polynomialAgreementSet, combinedWord_C] at hx
  simp [hx] at hbad

/-- Every sample contains the only position. -/
theorem no_miss (good : Finset Unit) (h : good.card < 1) :
    ((PositionSampler.full Unit).missCount good : ℝ≥0∞) / Fintype.card Unit ≤ 0 := by
  rw [PositionSampler.full_miss_eq_zero good (good.card_lt_iff_ne_univ.mp (by simpa using h))]
  simp

/-- The level satisfies the scalar fold, list, sampling and batching bounds. -/
theorem level_secure : LevelSecurity level levelBounds (zeroErrors.levels 0) where
  threshold j _ := by simp [LevelBounds.thr, foldThr, FoldingRound.scalar]
  encoding := rfl
  dom := rfl
  card := by change 1 ≤ Fintype.card Unit; simp
  claimSoundness j _ := FoldingRound.scalar_claimSoundness j
  mca j _ := by
    let : Subsingleton level.R.PreChal := inferInstanceAs (Subsingleton PUnit.{1})
    exact FoldingRound.McaBoundAt.of_subsingleton level.R
      ((FoldingRound.scalar_mcaBound_scalarMcaError (c := 0) dom j 0 1).mono level.R scalar_zero)
  witnessLift j _ := FoldingRound.scalar_nonExceptionalWitnessLift dom j 0 1
  rowLift j _ := FoldingRound.RowLiftCompat.of_growth_zero (FoldingRound.scalar_complete E j) rfl
  foldList j _ _ := unique (j + 1) _
  newList := unique 0
  unique _ := le_rfl
  coversIdx h := nomatch h
  collision h := nomatch h
  miss := no_miss
  zeroEvading := BatchSchedule.power_isZeroEvading 2
  reachable := by intros; trivial

/-- The closing stage has no folds, uses a full sample and checks every claim. -/
theorem close_secure : CloseSecurity close closeBounds zeroErrors.close where
  threshold _ h := nomatch h
  encoding := rfl
  dom := rfl
  claimSoundness _ h := (Nat.not_lt_zero _ h).elim
  mca _ h := (Nat.not_lt_zero _ h).elim
  lift _ h := (Nat.not_lt_zero _ h).elim
  foldList _ h := (Nat.not_lt_zero _ h).elim
  miss := no_miss
  zeroEvading := by intro h; cases h
  reachable := by intro h; cases h

/-- The security certificate uses the established bounds at both stages. -/
theorem secure : WhirSecurity config bounds zeroErrors :=
  ⟨⟨level_secure, trivial⟩, close_secure⟩

/-- The fold and batch contribute at most two and one bad seeds respectively. -/
theorem error_lt_one : whirErrorSum config bounds zeroErrors < 1 := by
  change levelErrorSum level levelBounds (zeroErrors.levels 0) + 0 +
    closeErrorSum close closeBounds zeroErrors.close < 1
  simp only [levelErrorSum, closeErrorSum, Finset.sum_fin_eq_sum_range, Finset.sum_range_one,
    Finset.sum_range_zero, splitRoundSum, foldChalError]
  change (0 + (0 + (1 : ℕ) * (2 : ℕ) / Fintype.card F17) + 0 + 0 +
    (1 : ℕ) * ENNReal.ofReal (((BatchSchedule.power F17 2).evasionProbBound : ℚ) : ℝ)) +
    0 + (0 + 0 + 0 + 0) < (1 : ℝ≥0∞)
  rw [BatchSchedule.power_evasionProbBound]
  norm_num [F17, ZMod.card, ENNReal.ofReal_div_of_pos]
  rw [inv_eq_one_div, ← ENNReal.add_div, ENNReal.div_lt_iff (by norm_num) (by norm_num)]
  norm_num

/-- The scalar fold draws a trivial pre-challenge. -/
instance : SampleableType level.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
/-- The scalar challenge is a field element. -/
instance : SampleableType level.R.Chal := inferInstanceAs (SampleableType F17)
/-- Each challenge of the one-level telescope has a uniform draw. -/
instance : HasUniformChallenges (whirLevelsSpec config.levels) :=
  inferInstanceAs (HasUniformChallenges
    (PFunctor.FreeM.append (levelSpec level) fun _ => OracleProtocolSpec.done))

/-- The message has two distinct, nonzero coefficients. -/
def message : Fin (2 ^ (1 + 0)) → F17 := ![4, 9]

/-- The only column contains the coefficients of the two constant rows. -/
def word : (wordSlot F17 D.carrier 1).bundle.Data := code.interleavedWord 1 message

/-- The input claim is evaluation at 3. -/
def claim : LinearClaim F17 (1 + 0) :=
  ⟨EvaluableWeight.eq ![3], (EvaluableWeight.eq ![3]).inner message⟩

/-- The honest prover and verifier use the same deterministic coins as the six-point run. -/
def transcript : OracleTranscript (whirSpec config) :=
  let draw : QueryImpl (challengeSpec oracleRoles (whirSpec config)) Id :=
    ⟨fun c => simulateQ verifierCoins17 (uniformDraw (whirSpec config) c)⟩
  (simulateQ (coins17 + draw)
    ((Choreo.oracleReduction (whir config)).runOutcome claim word message)).1

-- The transcript passes all checks and the decoder recovers the original message.
/-- info: (true, true) -/
#guard_msgs in
#eval
  (((whir config claim).eval word transcript).1.all (·.holds),
    decide (whirExtract config bounds (claim, word) transcript () = message))

-- The certified state function, straight-line extractor and program each recover the message.
/-- info: (true, true, true) -/
#guard_msgs in
#eval
  let x := (claim, word)
  let state := whirKnowledgeStateFunction config bounds zeroErrors.mark secure.terminal
  let extract := whirStraightLineExtractor config bounds zeroErrors.mark secure.terminal
    (WitOut := fun _ => Unit)
  let prog := whirStraightLineProgram config bounds zeroErrors.mark secure.terminal
    (WitOut := fun _ => Unit)
  (decide (state.extractAlong x transcript () = some message),
    decide (Id.run (simulateQ coins17 (extract x transcript ()).run) = some message),
    decide ((prog x transcript).run () = some message))

-- The transcript has `whirMoves config` moves, and every path meets `whirChallenges config`
-- challenges.
/-- info: (8, 8, 5) -/
#guard_msgs in
#eval ((completeSpine oracleRoles transcript).length, whirMoves config, whirChallenges config)

/-- The scalar joint estimate uses a positive cutoff and a fractional miss bound. -/
noncomputable def fractional : WhirErrors where
  close := zeroErrors.close
  levels _ :=
    { foldErr := fun _ => scalarMcaError dom 0 1 0
      missErr := 1 / 17
      cutoff := fun _ => some (1 / 5) }

/-- The same protocol has a certificate with a noncomputable probability estimate. -/
theorem fractional_secure : WhirSecurity config bounds fractional := by
  have h : LevelSecurity level levelBounds (fractional.levels 0) :=
    { level_secure with
      miss := fun g hg => (no_miss g hg).trans bot_le
      mca := fun j _ => ⟨show (0 : ℝ≥0∞) < 1 / 5 by norm_num,
        FoldingRound.scalar_mcaBound_scalarMcaError (c := 0) dom j 0 1⟩ }
  exact ⟨⟨h, trivial⟩, close_secure⟩

-- The proof-only policy and certificate erase even with extended-real division.
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let x := (claim, word)
  let state := whirKnowledgeStateFunction config bounds fractional.mark
    fractional_secure.terminal
  let extract := whirStraightLineExtractor config bounds fractional.mark
    fractional_secure.terminal (WitOut := fun _ => Unit)
  let prog := whirStraightLineProgram config bounds fractional.mark
    fractional_secure.terminal (WitOut := fun _ => Unit)
  (decide (whirExtract config bounds x transcript () = message),
    decide (state.extractAlong x transcript () = some message),
    decide (Id.run (simulateQ coins17 (extract x transcript ()).run) = some message),
    decide ((prog x transcript).run () = some message))

/--
info: 'WhirProtocolTest.OnePoint.fractional_secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fractional_secure

-- Decoding a preimage charges multiplications on this transcript.
/-- info: true -/
#guard_msgs in
#eval
  let measured := whirMeasuredKnowledgeStateFunction config bounds zeroErrors.mark secure.terminal
  decide (0 < (measured.stages.programAlong (claim, word) transcript).budget .mul)

/-- The state function agrees with the decoder on every transcript. -/
example (x : LinearClaim F17 (1 + 0) × (wordSlot F17 D.carrier 1).bundle.Data)
    (tr : OracleTranscript (whirSpec config)) :
    (whirKnowledgeStateFunction config bounds zeroErrors.mark secure.terminal).extractAlong
        x tr () =
      some (whirExtract config bounds x tr ()) :=
  whirKnowledgeStateFunction_extractAlong config bounds zeroErrors.mark secure.terminal
    x tr ()

/-- The program agrees with the decoder on every transcript. -/
example (x : LinearClaim F17 (1 + 0) × (wordSlot F17 D.carrier 1).bundle.Data)
    (tr : OracleTranscript (whirSpec config)) :
    (whirStraightLineProgram config bounds zeroErrors.mark secure.terminal
      (WitOut := fun _ => Unit) x tr).run () =
      some (whirExtract config bounds x tr ()) :=
  run_whirStraightLineProgram config bounds zeroErrors.mark secure.terminal
    x tr ()

/--
info: 'WhirProtocolTest.OnePoint.secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms secure

/--
info: 'WhirProtocolTest.OnePoint.error_lt_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms error_lt_one

end OnePoint

/-! ## Splitting a two-entry message into a low commitment and a high coefficient -/

namespace Overflow

/-- Both points are read to check agreement with the original linear polynomial. -/
abbrev D : FinDomain := ⟨Fin 2⟩

/-- The old domain consists of zero and one. -/
def dom : Fin 2 ↪ F17 := ⟨fun i => (i.val : F17), by decide⟩

/-- The two coefficients represent a polynomial of degree at most one. -/
def E : ProductEncoding F17 1 D.carrier := ProductEncoding.monomial dom 1

/-- The transition sends exactly the second coefficient in the clear. -/
abbrev level : OverflowSpec F17 0 0 1 E.toEvaluableCode OnePoint.code where
  p := 1
  width := le_rfl
  size := le_rfl
  R := FoldingRound.scalar F17 (Fin 2) 1
  E := E
  lowR := FoldingRound.scalar F17 (Fin 2) 0
  OodChal := F17
  OodIdx := Unit
  ood := OutOfDomainSample.monomial dom 0
  oodIdx := []
  oodMode := .none
  PosChal := Unit
  sampler := PositionSampler.full (Fin 2)
  order := ⟨fun _ => [0, 1], by decide⟩
  replyMode := .none
  arity := 3
  BatchChal := F17
  batch := BatchSchedule.power F17 3

/-- The low commitment is the input word of the one-point closing stage. -/
abbrev config : WhirSpec F17 D 0 E.toEvaluableCode where
  Df := OnePoint.D
  kf := 0
  nf := 0
  Cf := OnePoint.code
  levels := .overflow level (.nil OnePoint.code)
  close := OnePoint.close

/-- Both the original message and the low part fit their code widths. -/
theorem level_complete : OverflowComplete level 2 1 where
  encoding := extendZero_monomial le_rfl dom
  complete := FoldingRound.scalar_complete E
  headroom := le_rfl
  rows _ _ := rowsSupportLT_two_pow (c := 0) 0 _
  arity _ := le_rfl

/-- The overflow path is complete through the direct closing check. -/
theorem complete : WhirComplete config 2 :=
  ⟨1, ⟨1, level_complete, rfl⟩,
    ⟨⟨OnePoint.E, rfl, rfl, FoldingRound.scalar_complete OnePoint.E⟩,
      le_rfl, by intro h; cases h⟩⟩

/-- The fixed read uses a singleton challenge space between the two batching seeds. -/
instance : HasUniformChallenges (whirLevelsSpec config.levels) := by
  let : SampleableType level.R.PreChal := inferInstanceAs (SampleableType PUnit.{1})
  let : SampleableType level.R.Chal := inferInstanceAs (SampleableType F17)
  exact inferInstanceAs (HasUniformChallenges
    (PFunctor.FreeM.append (overflowSpec level) fun _ => OracleProtocolSpec.done))

/-- The original linear polynomial has the two coefficients of the one-point test message. -/
def word : (wordSlot F17 D.carrier 0).bundle.Data :=
  E.toEvaluableCode.interleavedWord 0 OnePoint.message

/-- The commitment and clear coefficient follow the padding challenge. -/
def transcript : OracleTranscript (whirSpec config) :=
  let draw : QueryImpl (challengeSpec oracleRoles (whirSpec config)) Id :=
    ⟨fun c => simulateQ verifierCoins17 (uniformDraw (whirSpec config) c)⟩
  (simulateQ (coins17 + draw)
    ((Choreo.oracleReduction (whir config)).runOutcome OnePoint.claim word OnePoint.message)).1

/-- Change only the clear coefficient. The low commitment and closing transcript stay fixed. -/
def tampered : OracleTranscript (whirSpec config) :=
  ⟨transcript.1, transcript.2.1, fun _ => 10, transcript.2.2.2⟩

-- The committed low value is 4 and the transmitted high value is 9. Changing the latter fails.
/-- info: (true, true, true, false) -/
#guard_msgs in
#eval
  let check (t : OracleTranscript (whirSpec config)) :=
    ((whir config OnePoint.claim).eval word t).1.all (·.holds)
  (decide (transcript.2.1 () 0 = (4 : F17)), decide (transcript.2.2.1 0 = (9 : F17)),
    check transcript, check tampered)

/-- Both points of the original word and the sole low column must agree. -/
def levelBounds : OverflowBounds level 2 1 where
  estimates := ⟨1, 1, fun _ => 1, 1⟩

/-- Agreement at both points determines the full polynomial before the split. -/
private theorem unique (f : Fin 2 → Fin (2 ^ 0) → F17) :
    (candidates E.toEvaluableCode 0 2 f).card ≤ 1 := by
  have eq (m) (hm : m ∈ candidates E.toEvaluableCode 0 2 f) :
      E.toEvaluableCode.interleavedWord 0 m = f := by
    have h := (mem_candidates ..).mp hm
    let good := Finset.univ.filter fun x => E.toEvaluableCode.interleavedWord 0 m x = f x
    have he := Finset.eq_univ_of_card good (le_antisymm (Finset.card_le_univ good)
      (by simpa [D] using (show 2 ≤ good.card from h)))
    funext x
    have hx : x ∈ good := by rw [he]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hx).2
  exact Finset.card_le_one.mpr fun a ha b hb =>
    E.toEvaluableCode.interleavedWord_injective (E.enc_injective (by simp [D])) 0
      ((eq a ha).trans (eq b hb).symm)

/-- Opening both columns covers the threshold. The low column determines its unique candidate. -/
theorem level_secure : OverflowSecurity level levelBounds (zeroErrors.levels 0) where
  threshold _ h := nomatch h
  encoding := extendZero_monomial le_rfl dom
  padList _ := unique
  initialSupport h := nomatch h
  claimSoundness _ h := (Nat.not_lt_zero _ h).elim
  mca _ h := (Nat.not_lt_zero _ h).elim
  lift _ h := (Nat.not_lt_zero _ h).elim
  foldList _ h := (Nat.not_lt_zero _ h).elim
  newList := OnePoint.unique 0
  unique _ := le_rfl
  coversIdx h := nomatch h
  collision h := nomatch h
  miss good h := by
    have hlt : good.card < Fintype.card (Fin 2) := by simpa using (show good.card < 2 from h)
    change ((PositionSampler.full (Fin 2)).missCount good : ENNReal) / Fintype.card Unit ≤ 0
    rw [PositionSampler.full_miss_eq_zero good (good.card_lt_iff_ne_univ.mp hlt)]
    simp
  zeroEvading := BatchSchedule.power_isZeroEvading 3
  reachable := by intros; trivial

/-- The low commitment uses the same threshold as the closing stage. -/
def bounds : WhirBounds config 2 where
  levels := ⟨1, levelBounds, ()⟩
  close := OnePoint.closeBounds

/-- The overflow instance satisfies all hypotheses of the composed security theorem. -/
theorem secure : WhirSecurity config bounds zeroErrors :=
  ⟨⟨level_secure, trivial⟩, OnePoint.close_secure⟩

/-- The composed completeness theorem applies to the positive overflow instance. -/
example : PerfectlyComplete (whir config) (honestRel E.toEvaluableCode 0 2) closeHonestOut :=
  whir_perfectlyComplete config complete

/-- The composed round-by-round guarantee applies with the two-point input relation. -/
example :
    (oracleVerifier (whir config)).rbrKnowledgeSoundness
      (whirInRel E.toEvaluableCode 0 2) (fun _ _ => whirOutRel config.close.terminalMode)
      (whirRbrError config bounds zeroErrors) :=
  whir_rbrKnowledgeSoundness config bounds zeroErrors secure

-- Reattaching the high part recovers both coefficients through the measured program.
/-- info: (true, true) -/
#guard_msgs in
#eval
  let x := (OnePoint.claim, word)
  let prog := whirStraightLineProgram config bounds zeroErrors.mark secure.terminal
    (WitOut := fun _ => Unit)
  (decide (whirExtract config bounds x transcript () = OnePoint.message),
    decide ((prog x transcript).run () = some OnePoint.message))

/--
info: 'WhirProtocolTest.Overflow.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complete

/--
info: 'WhirProtocolTest.Overflow.secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms secure

end Overflow

/-! ## The main theorems -/

/--
info: 'Whir.eval_prepareFold' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_prepareFold

/--
info: 'Whir.Levels.Secure.terminal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.Levels.Secure.terminal

/--
info: 'Whir.WhirSecurity.terminal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.WhirSecurity.terminal

/--
info: 'Whir.foldLoop_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldLoop_extractAlong

/--
info: 'Whir.levelFoldKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.levelFoldKnowledgeStateFunction_extractAlong

/--
info: 'Whir.readPhaseKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.readPhaseKnowledgeStateFunction_extractAlong

#check @levelStep_perfectlyComplete
#check @whir_perfectlyComplete
#check @levelStep_rbrKnowledgeSoundness
#check @whir_rbrKnowledgeSoundness
#check @whirRbrError_sum_le
#check @whir_nonAdaptiveKnowledgeSoundnessWithResources
#check @whir_nonAdaptiveKnowledgeSoundnessWithResources_le
#check @whir_srKnowledgeSoundness
#check @whir_srKnowledgeSoundness_uniform
#check @whir_fiatShamir_knowledgeSoundness
#check @whir_fiatShamir_knowledgeSoundness_uniform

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
info: 'Whir.whir_nonAdaptiveKnowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_nonAdaptiveKnowledgeSoundnessWithResources

/--
info: 'Whir.whir_nonAdaptiveKnowledgeSoundnessWithResources_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_nonAdaptiveKnowledgeSoundnessWithResources_le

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

/--
info: 'Whir.whirInRel_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirInRel_iff

/--
info: 'Whir.levelStepKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.levelStepKnowledgeStateFunction_extractAlong

/--
info: 'Whir.closeStageKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.closeStageKnowledgeStateFunction_extractAlong

/--
info: 'Whir.whirLevelsKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirLevelsKnowledgeStateFunction_extractAlong

/--
info: 'Whir.levelStepKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.levelStepKnowledgeStateFunction_locallyBounded

/--
info: 'Whir.closeStageKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.closeStageKnowledgeStateFunction_locallyBounded

/--
info: 'Whir.whirLevelsKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirLevelsKnowledgeStateFunction_locallyBounded

/--
info: 'Whir.whirKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirKnowledgeStateFunction_locallyBounded

/--
info: 'Whir.levelRbrError_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.levelRbrError_sum_le

/--
info: 'Whir.closeRbrError_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.closeRbrError_sum_le

/--
info: 'Whir.whirLevelsRbrError_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirLevelsRbrError_sum_le

/--
info: 'Whir.batchStage_exact_family' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.batchStage_exact_family

/--
info: 'Whir.OverflowSpec.rejoin_buffer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OverflowSpec.rejoin_buffer

/--
info: 'Whir.OverflowSpec.correct_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OverflowSpec.correct_iff

/--
info: 'Whir.OverflowSpec.claims_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.OverflowSpec.claims_iff

/--
info: 'Whir.eval_overflowRead' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_overflowRead

/--
info: 'Whir.overflowStep_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.overflowStep_perfectlyComplete

/--
info: 'Whir.overflowSuffixKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.overflowSuffixKnowledgeStateFunction_extractAlong

/--
info: 'Whir.overflowExtract_commit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.overflowExtract_commit

/--
info: 'Whir.overflowStepKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.overflowStepKnowledgeStateFunction_extractAlong

/--
info: 'Whir.overflowStepKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.overflowStepKnowledgeStateFunction_locallyBounded

/--
info: 'Whir.overflowStep_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.overflowStep_rbrKnowledgeSoundness

/--
info: 'Whir.overflowRbrError_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.overflowRbrError_sum_le

/--
info: 'Whir.closeEnd_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.closeEnd_perfectlyComplete

/--
info: 'Whir.closeEndKnowledgeStateFunction_locallyBounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.closeEndKnowledgeStateFunction_locallyBounded

/--
info: 'Whir.closeEndKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.closeEndKnowledgeStateFunction_extractAlong

/--
info: 'Whir.tailError_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.tailError_sum_le

/--
info: 'Whir.foldLoopExtractProgram_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldLoopExtractProgram_budget

/--
info: 'Whir.budgetAtMost_levelStepMeasuredStages' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.budgetAtMost_levelStepMeasuredStages

/--
info: 'Whir.budgetAtMost_overflowStepMeasuredStages' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.budgetAtMost_overflowStepMeasuredStages

/--
info: 'Whir.budgetAtMost_closeStageMeasuredStages' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.budgetAtMost_closeStageMeasuredStages

/--
info: 'Whir.budgetAtMost_whirMeasuredStages' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.budgetAtMost_whirMeasuredStages

/--
info: 'Whir.run_whirSRExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.run_whirSRExtractor

/--
info: 'Whir.run_whirFiatShamirExtractor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.run_whirFiatShamirExtractor

/--
info: 'Whir.whirFiatShamirExtractor_missing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirFiatShamirExtractor_missing

/--
info: 'Whir.whir_srKnowledgeSoundnessWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_srKnowledgeSoundnessWith

/--
info: 'Whir.whir_fiatShamir_knowledgeSoundnessWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_fiatShamir_knowledgeSoundnessWith

/--
info: 'Whir.length_completeSpine_le_whirMoves' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.length_completeSpine_le_whirMoves

/--
info: 'Whir.card_challengeNodesOn_le_whirChallenges' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.card_challengeNodesOn_le_whirChallenges

/--
info: 'Whir.whirSRError_le_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirSRError_le_uniform

/--
info: 'Whir.whirSRError_le_errorSum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirSRError_le_errorSum

/--
info: 'Whir.whirSRError_zero_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whirSRError_zero_le

/--
info: 'Whir.whir_srKnowledgeSoundness_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_srKnowledgeSoundness_uniform

/--
info: 'Whir.whir_fiatShamir_knowledgeSoundness_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.whir_fiatShamir_knowledgeSoundness_uniform

/-! ## Padded read claims and a one-round Sum-check tail -/

namespace Closing

open CPoly Sumcheck

/-- The linear polynomial whose value at zero is the inner product. -/
def summand (a : F17) : Input F17 1 1 :=
  ⟨CMvPolynomial.C a + CMvPolynomial.X 0, fun j => by
    refine (degreeOf_add_le j _ _).trans ?_
    simp [degreeOf_C, degreeOf_X, Subsingleton.elim j (0 : Fin 1)]⟩

/-- The sum over the singleton grid is the inner product. The terminal claim checks the
evaluation of the polynomial at the verifier's challenge. -/
def bridge : TailBridge F17 1 where
  sample := inferInstance
  rounds := 1
  degree := 1
  width := 1
  S := oracleSummand F17 1
  grid _ := 0
  codec := .plain
  lawful := Codec.plain_lawful _
  start cl m := ((cl.value, ()), summand (cl.weight.inner m))
  start_iff cl m := by
    erw [Summand.mem_language]
    simp [oracleSummand, summand, LinearClaim.Holds]
  finish _ x := ⟨0, x.2.val.eval Fin.elim0 - x.1.1⟩
  finish_iff m x := by
    obtain ⟨⟨t, s⟩, f⟩ := x
    rw [Summand.mem_language_zero]
    simp only [LinearClaim.Holds, oracleSummand, EvaluableWeight.inner_zero]
    rw [eq_comm, sub_eq_zero]

/-- The second claim is padding, so the first coefficient suffices to detect every error. -/
def padded : BatchSchedule F17 F17 2 where
  coeffs _ := ![1, 0]
  Reachable v := v 1 = 0
  evasionBound := 0

/-- A nonzero reachable vector cannot evade the padded schedule. -/
theorem padded_zeroEvading : padded.IsZeroEvading where
  zero_evasion v hv hn := by
    have h0 : v 0 ≠ 0 := by
      intro h
      apply hn
      funext i
      fin_cases i
      · exact h
      · exact hv
    simp [BatchSchedule.evasionCount, BatchSchedule.combine, padded, Fin.sum_univ_two, h0]

/-- The closing stage reads one position, pads its check to arity two and runs one tail round. -/
abbrev stage : CloseSpec F17 0 C1 where
  work := C1
  R := close17.R
  dom := dom17
  PosChal := Fin 1 → Fin 6
  sampler := PositionSampler.iid (Fin 6) 1
  order := ⟨fun ch => List.ofFn ch, fun _ => rfl⟩
  checkMode := .batched
  CheckChal := F17
  checkArity := 2
  checkBatch := padded
  tailMode := .sumcheck bridge
  terminalMode := .direct

/-- Every closing prefix gives a reachable vector, even for a dishonest message. -/
theorem padded_reachable (x : LinearClaim F17 (0 + 1) × (wordSlot F17 D6.carrier 0).bundle.Data)
    (tf : OracleTranscript (foldLoopSpec stage.R 0)) (msg : Fin (2 ^ 1) → F17)
    (ch : stage.PosChal) (tr : OracleTranscript readSpec) :
    stage.checkBatch.Reachable fun i => (LinearClaim.nth (closePrefixClaims stage x tf ch tr)
      i).error msg := by
  change (LinearClaim.nth (closePrefixClaims stage x tf ch tr) 1).error msg = 0
  cases tr
  rw [closePrefixClaims, readColumnsWord, eval_readColumns]
  change (LinearClaim.zero : LinearClaim F17 1).error msg = 0
  simp [LinearClaim.error, LinearClaim.zero]

/-- There are no folds. One read detects a message that agrees nowhere. -/
def bounds : CloseBounds stage 1 where
  E := ProductEncoding.monomial dom17 1
  estimates := ⟨1, fun _ => 0⟩

/-- The closing security hypotheses hold for this restricted schedule and positive tail. -/
theorem secure : CloseSecurity stage bounds zeroErrors.close where
  threshold _ h := nomatch h
  encoding := rfl
  dom := rfl
  claimSoundness _ h := nomatch h
  mca _ h := nomatch h
  lift _ h := nomatch h
  foldList _ h := nomatch h
  miss good h := by
    change good.card < 1 at h
    have he := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h)
    have hm : stage.sampler.missCount ∅ = 0 := by decide
    rw [he, hm]
    simp [zeroErrors]
  zeroEvading _ := padded_zeroEvading
  reachable _ x tf msg ch tr := padded_reachable x tf (stage.rejoin msg) ch tr

/-- The sent message is nonzero at both entries. -/
def msg : Fin (2 ^ 1) → F17 := ![3, 7]

/-- The terminal verdict and the challenge from the single Sum-check round. -/
def run (offset : F17) : Bool × F17 :=
  let challenges : QueryImpl (challengeSpec oracleRoles (closeSpec stage)) Id :=
    ⟨fun c => simulateQ verifierCoins17 (uniformDraw (closeSpec stage) c)⟩
  let w : EvaluableWeight F17 1 := EvaluableWeight.eq ![3]
  let result := simulateQ (coins17 + challenges)
    ((Choreo.oracleReduction (closeStage stage)).runOutcome
      ⟨w, w.inner msg + offset⟩ (C1.interleavedWord 0 msg) msg)
  (result.2.2.isSome, result.1.2.2.2.2.1)

/-- info: [(true, 1), (false, 1)] -/
#guard_msgs in
#eval [run 0, run 1]

/--
info: 'WhirProtocolTest.Closing.padded_zeroEvading' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms padded_zeroEvading

/--
info: 'WhirProtocolTest.Closing.padded_reachable' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms padded_reachable

/--
info: 'WhirProtocolTest.Closing.secure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms secure

end Closing

end WhirProtocolTest
