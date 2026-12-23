/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.Stage
import ArkLib.ProofSystem.Whir.FoldingRound.Scalar
import ArkLib.ProofSystem.Whir.FoldingRound.Affine
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of the WHIR stage library

Checks of `ArkLib.ProofSystem.Whir.Stage` over `ZMod 17`. Each check runs a stage on concrete
inputs, either through `Choreo.eval` on a transcript or through the honest prover and the
verifier (`Choreo.oracleReduction`) with fixed challenges.

* `foldRound` and `foldLoop`, with the scalar, the deployed affine and the equal-degree affine
  folding rounds. The affine loops are consistent with the old word: their folded columns are the
  encoding of the folded message. The equal-degree loop, the only one with a real pre-challenge,
  runs through `Choreo.oracleReduction`.
* `commit` and `commitOverflow`: the committed word is the level word of the message, or of its low
  part, and the overflow is sent in the clear. Both run through `Choreo.oracleReduction`.
* `oodBlock`, `oodStep`, `oodSeq`, `positions` and the batching stage `batchSeed` with its
  statement maps `batchSeedOfList` and `batchSeedFor`.
* `batchSeedOfList` and `finalCheckBatchedOfList` reject oversized lists at every seed,
  even when the indexed claims hold.
* `reply`, `readColumns` (also through `Choreo.oracleReduction` after the equal-degree loop, and
  with a repetition code that is not a product encoding) and
  `finalMessage`, `finalCheck`, the three `finalCheckBatched` stages, and `terminal`.
* `tail`, the Sum-check loop, over `ZMod 17` with its own codec, grid and oracle.

Every stage with a check has a failing case: a false claim, a wrong announced symbol, or a wrong
message.

## References

* `ArkLib.ProofSystem.Whir.Stage`: the stages under test.
-/

namespace WhirStageTest

open Whir Interactive Interactive.Choreo Interaction OracleComp
open scoped Interactive.Choreo.ProtocolNotation

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The test field. -/
abbrev F17 := ZMod 17

/-- A six-point domain `{1, …, 6}`. -/
def dom17 : Fin 6 ↪ F17 := ⟨fun i => (i.val : F17) + 1, by decide⟩

/-- The monomial encoding of messages of length `2 ^ 2` on `dom17`. -/
def E17 : ProductEncoding F17 2 (Fin 6) := ProductEncoding.monomial dom17 2

/-- A message of `2 ^ 4` entries: two row bits and two message bits. -/
def m17 : Fin (2 ^ 4) → F17 := fun i => ((i.val * i.val + 3 * i.val + 5 : ℕ) : F17)

/-- The message `m17` with entries at indices `≥ 8` cut to zero, so that its rows have room for
two affine folds. -/
def m17' : Fin (2 ^ 4) → F17 := fun i => if i.val < 8 then m17 i else 0

/-- A claim that holds on `m17`. -/
def cl17 : LinearClaim F17 4 :=
  ⟨EvaluableWeight.eq ![2, 3, 5, 7], (EvaluableWeight.eq ![2, 3, 5, 7]).inner m17⟩

/-- A claim that fails on `m17`. -/
def bad17 : LinearClaim F17 4 := ⟨cl17.weight, cl17.value + 1⟩

/-- The scalar folding round. -/
abbrev sc17 : FoldingRound F17 (Fin 6) 2 := FoldingRound.scalar F17 (Fin 6) 2

/-- The deployed affine folding round. -/
abbrev aff17 : FoldingRound F17 (Fin 6) 2 :=
  FoldingRound.affine F17 (Fin 6) 2 (MulX.monomial F17 2)

/-- The decidable test that a claim holds. -/
def holds {n : ℕ} (cl : LinearClaim F17 n) (m : Fin (2 ^ n) → F17) : Bool := decide (cl.Holds m)

/-- The honest transcript of a folding round at the challenges `pre` and `ch`. -/
def foldTranscript (R : FoldingRound F17 (Fin 6) 2) (j : ℕ) (pre : R.PreChal) (ch : R.Chal)
    (cl : LinearClaim F17 (j + 2 + 1)) (m : Fin (2 ^ (j + 2 + 1)) → F17) :
    OracleTranscript (foldRoundSpec R) :=
  ⟨pre, ⟨R.honestMsg pre cl.weight m, ⟨ch, ⟨⟩⟩⟩⟩

/-- The public coins, which the honest provers of the stages never read. -/
def coins17 : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.zero_lt_succ n⟩

/-! ## `foldRound` -/

/-- The stage output on the honest transcript: the output claim holds on the folded message, there
is no check, and the history holds the challenges. -/
def foldRoundOk (R : FoldingRound F17 (Fin 6) 2) (pre : R.PreChal) (ch : R.Chal)
    (cl : LinearClaim F17 4) (m : Fin (2 ^ 4) → F17) : Bool :=
  let out := (foldRound (B := .empty) R 1 ⟨cl, []⟩).eval ()
    (foldTranscript R 1 pre ch cl m)
  out.1.isEmpty && holds out.2.1.claim (R.foldMessage pre ch m) && out.2.1.history.length == 1

/-- info: (true, true) -/
#guard_msgs in
#eval (foldRoundOk sc17 PUnit.unit (3 : F17) cl17 m17,
  foldRoundOk aff17 PUnit.unit ((3, 5) : F17 × F17) cl17 m17)

-- A false claim gives a false output claim, at these challenges.
/-- info: (false, false) -/
#guard_msgs in
#eval (foldRoundOk sc17 PUnit.unit (3 : F17) bad17 m17,
  foldRoundOk aff17 PUnit.unit ((3, 5) : F17 × F17) bad17 m17)

-- A dishonest round message gives a false output claim, at this challenge.
/-- info: false -/
#guard_msgs in
#eval
  let msg := sc17.honestMsg PUnit.unit cl17.weight m17
  let tr : OracleTranscript (foldRoundSpec sc17) :=
    ⟨PUnit.unit, ⟨(msg.1 + 1, msg.2), ⟨(3 : F17), ⟨⟩⟩⟩⟩
  let out := (foldRound (B := .empty) sc17 1 ⟨cl17, []⟩).eval () tr
  holds out.2.1.claim (sc17.foldMessage PUnit.unit (3 : F17) m17)

/-! ## `foldLoop` -/

/-- Two rounds of the loop on the honest transcript: no check fails, the output claim holds on the
message folded twice, and the history holds both pairs of challenges. -/
def loopOk (R : FoldingRound F17 (Fin 6) 2) (pre₁ : R.PreChal) (ch₁ : R.Chal) (pre₀ : R.PreChal)
    (ch₀ : R.Chal) (cl : LinearClaim F17 (1 + 2 + 1)) (m : Fin (2 ^ (1 + 2 + 1)) → F17) : Bool :=
  let msg₁ := R.honestMsg pre₁ cl.weight m
  let cl₁ := R.updateClaim pre₁ ch₁ msg₁ cl
  let m₁ := R.foldMessage pre₁ ch₁ m
  let msg₀ := R.honestMsg pre₀ cl₁.weight m₁
  let out := (foldLoop (B := .empty) R 2 ⟨cl, []⟩).eval ()
    ⟨pre₁, msg₁, ch₁, pre₀, msg₀, ch₀, ⟨⟩⟩
  out.1.isEmpty && holds out.2.1.claim (R.foldMessage pre₀ ch₀ m₁) && out.2.1.history.length == 2

/-- info: (true, true, false) -/
#guard_msgs in
#eval (loopOk sc17 PUnit.unit (3 : F17) PUnit.unit (4 : F17) cl17 m17,
  loopOk aff17 PUnit.unit ((3, 5) : F17 × F17) PUnit.unit ((2, 6) : F17 × F17) cl17 m17,
  loopOk sc17 PUnit.unit (3 : F17) PUnit.unit (4 : F17) bad17 m17)

/-- Equality of the pre-challenges of `aff17`, which form a singleton. -/
local instance : DecidableEq aff17.PreChal := inferInstanceAs (DecidableEq PUnit)

/-- Equality of the challenges of `aff17`, which compares two field elements componentwise. -/
local instance : DecidableEq aff17.Chal := inferInstanceAs (DecidableEq (F17 × F17))

/-- A claim that holds on `m17'`. -/
def clAff17 : LinearClaim F17 4 := ⟨cl17.weight, cl17.weight.inner m17'⟩

-- The affine loop starts with two supported coefficients per row and can grow by two.
example : RowsSupportLT (c := 2) 2 2 m17' ∧ 2 + 2 * aff17.growth ≤ 2 ^ 2 := by
  unfold RowsSupportLT
  decide

/-- The honest transcript of two affine rounds on `m17'`, with the challenge `c₁` in the first round
and `c₀` in the second round. -/
def affTranscript (c₁ c₀ : F17 × F17) : OracleTranscript (foldLoopSpec aff17 2) :=
  let msg₁ := aff17.honestMsg PUnit.unit clAff17.weight m17'
  let cl₁ := aff17.updateClaim PUnit.unit c₁ msg₁ clAff17
  let msg₀ := aff17.honestMsg PUnit.unit cl₁.weight (aff17.foldMessage PUnit.unit c₁ m17')
  ⟨PUnit.unit, msg₁, c₁, PUnit.unit, msg₀, c₀, ⟨⟩⟩

/-- The output of the affine loop on `m17'` and the folded message of the same challenges. -/
def affOut (c₁ c₀ : F17 × F17) :=
  ((foldLoop (B := .empty) aff17 2 ⟨clAff17, []⟩).eval () (affTranscript c₁ c₀),
    aff17.foldMessage PUnit.unit c₀ (aff17.foldMessage PUnit.unit c₁ m17'))

/-- Whether the history of the affine loop is `hist`, the output claim holds on the folded message,
and the six columns of the old word on `m17'`, folded by `hist`, are the encoding of the folded
message at the six positions. The first two parts check the order of the challenges. -/
def affConsistent (c₁ c₀ : F17 × F17) (hist : List (aff17.PreChal × aff17.Chal)) :
    Bool × Bool × Bool :=
  let out := affOut c₁ c₀
  (decide (out.1.2.1.history = hist), holds out.1.2.1.claim out.2,
    decide (∀ x, aff17.foldList (E17.dom x) out.1.2.1.history
      (E17.toEvaluableCode.interleavedWord 2 m17' x) = E17.toEvaluableCode.enc out.2 x))

-- The history is `[c₁, c₀]`, the oldest round first, and all six columns are consistent. With the
-- history in the other order the check of the order fails.
/-- info: ((true, true, true), false, true, true) -/
#guard_msgs in
#eval (affConsistent (3, 5) (2, 6) [((), (3, 5)), ((), (2, 6))],
  affConsistent (3, 5) (2, 6) [((), (2, 6)), ((), (3, 5))])

-- Consistency needs the support bound of `FoldingRound.consistent_interleavedWord`. On `m17`, whose
-- rows have entries above the bound, the folded columns disagree with the encoding.
/-- info: false -/
#guard_msgs in
#eval
  let tr := affTranscript (3, 5) (2, 6)
  let out := (foldLoop (B := .empty) aff17 2 ⟨clAff17, []⟩).eval () tr
  let m₂ := aff17.foldMessage PUnit.unit (2, 6) (aff17.foldMessage PUnit.unit (3, 5) m17)
  decide (∀ x, aff17.foldList (E17.dom x) out.2.1.history
    (E17.toEvaluableCode.interleavedWord 2 m17 x) = E17.toEvaluableCode.enc m₂ x)

-- With no rounds, the loop preserves an existing history and the input oracle.
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let s := (affOut (3, 5) (2, 6)).1.2.1
  let w := E17.toEvaluableCode.interleavedWord 2 m17'
  let out := (foldLoop (B := (wordSlot F17 (Fin 6) 2).bundle) aff17 0 s).eval w ⟨⟩
  (out.1.isEmpty, out.2.1.claim.value == s.claim.value, decide (out.2.1.history = s.history),
    decide (out.2.2 = w))

/-! ### The equal-degree affine loop through `Choreo.oracleReduction` -/

/-- The equal-degree affine folding round. It is the only folding round with a real
pre-challenge, the scalar `θ`. -/
abbrev eqd17 : FoldingRound F17 (Fin 6) 2 :=
  FoldingRound.equalDegreeAffine F17 (Fin 6) 2 (MulX.monomial F17 2)

/-- Equality of the pre-challenges of `eqd17`, which are field elements. -/
local instance instDecEqEqdPreChal : DecidableEq eqd17.PreChal := inferInstanceAs (DecidableEq F17)

/-- Equality of the challenges of `eqd17`, which compares two field elements componentwise. -/
local instance instDecEqEqdChal : DecidableEq eqd17.Chal :=
  inferInstanceAs (DecidableEq (F17 × F17))

/-- The challenge handler of one folding round, which answers the pre-challenge `pre` and the
challenge `ch`. -/
def foldRoundChallenge (R : FoldingRound F17 (Fin 6) 2) (pre : R.PreChal) (ch : R.Chal)
    (c : ChallengeNode oracleRoles (foldRoundSpec R)) :
    Id (challengeSpec oracleRoles (foldRoundSpec R) c) :=
  match c with
  | ⟨.inl ⟨⟩, _⟩ => pure pre
  | ⟨.inr ⟨⟨⟩, .inl ⟨⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨⟨⟩, .inr ⟨_, .inl ⟨⟩⟩⟩, _⟩ => pure ch
  | ⟨.inr ⟨⟨⟩, .inr ⟨_, .inr ⟨⟨⟩, n⟩⟩⟩, _⟩ => n.elim

/-- The challenge handler of two folding rounds, which answers `pre₁` and `ch₁` in the first round
and `pre₀` and `ch₀` in the second round. -/
def foldLoopChallenges (R : FoldingRound F17 (Fin 6) 2) (pre₁ : R.PreChal) (ch₁ : R.Chal)
    (pre₀ : R.PreChal) (ch₀ : R.Chal) :
    QueryImpl (challengeSpec oracleRoles (foldLoopSpec R 2)) Id where
  toFun := combineDraw oracleRoles (foldRoundSpec R) _ (foldRoundChallenge R pre₁ ch₁) fun _ =>
    combineDraw oracleRoles (foldRoundSpec R) _ (foldRoundChallenge R pre₀ ch₀) fun _ c =>
      nomatch c.val

/-- The history of the equal-degree runs: the pre-challenge `7` and the challenge `(3, 5)` in the
first round, then `4` and `(2, 6)`. -/
def eqdHist : List (eqd17.PreChal × eqd17.Chal) :=
  [((7 : F17), ((3, 5) : F17 × F17)), ((4 : F17), ((2, 6) : F17 × F17))]

/-- The honest run of two equal-degree affine rounds against the verifier, on the claim `cl` and
the message `m`, with the level word of `m` as the oracle and the challenges of `eqdHist`. -/
def eqdRun (cl : LinearClaim F17 (2 + 2)) (m : Fin (2 ^ (2 + 2)) → F17) :=
  simulateQ (coins17 + foldLoopChallenges eqd17 (7 : F17) ((3, 5) : F17 × F17) (4 : F17)
      ((2, 6) : F17 × F17))
    ((Choreo.oracleReduction (foldLoop (B := (wordSlot F17 (Fin 6) 2).bundle) eqd17 2)).runOutcome
      ⟨cl, []⟩ (E17.toEvaluableCode.interleavedWord 2 m) m)

/-- The result of the equal-degree run on `cl` and `m`, from the output statement of the verifier
and the folded message of the prover: whether the verifier accepts with the history `eqdHist`,
whether the output claim holds on the folded message, whether the folded message is `foldMsgs` of
the history, and whether the old word is consistent with the folded message. -/
def eqdOk (cl : LinearClaim F17 (2 + 2)) (m : Fin (2 ^ (2 + 2)) → F17) :
    Bool × Bool × Bool × Bool :=
  let run := eqdRun cl m
  match run.2.2 with
  | some (s, _) =>
    (decide (s.history = eqdHist), holds s.claim run.2.1.2,
      decide (run.2.1.2 = eqd17.foldMsgs s.history m),
      decide (∀ x, eqd17.foldList (E17.dom x) s.history
        (E17.toEvaluableCode.interleavedWord 2 m x) = E17.toEvaluableCode.enc run.2.1.2 x))
  | none => (false, false, false, false)

/-- A false claim on `m17'`. -/
def badAff17 : LinearClaim F17 4 := ⟨clAff17.weight, clAff17.value + 1⟩

-- The honest prover of the loop runs against the verifier with both pre-challenges. On `m17'`,
-- whose rows leave room for two folds, every part holds. A false claim gives a false output
-- claim. On `m17`, whose rows exceed the bound, the old word is not consistent with the folded
-- message.
/-- info: ((true, true, true, true), (true, false, true, true), true, true, true, false) -/
#guard_msgs in
#eval (eqdOk clAff17 m17', eqdOk badAff17 m17', eqdOk cl17 m17)

/-! ## `commit` -/

/-- The challenge handler of `commit`, which has no challenge. -/
def commitChallenge : QueryImpl (challengeSpec oracleRoles (commitSpec F17 (Fin 6) 2)) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The honest run of `commit` against its verifier on the message `m`. -/
def commitRun (m : Fin (2 ^ (2 + 2)) → F17) :=
  simulateQ (coins17 + commitChallenge)
    ((Choreo.oracleReduction (commit (X := Unit) (B := .empty) E17.toEvaluableCode 2)).runOutcome
      () () m)

/-- Whether the verifier accepts the honest run of `commit` on the message `m`, and the oracle that
it receives is the level word of the message `m'`. -/
def commitWordIs (m m' : Fin (2 ^ (2 + 2)) → F17) : Bool :=
  match (commitRun m).2.2 with
  | some (_, (_, w)) => decide (w = E17.toEvaluableCode.interleavedWord 2 m')
  | none => false

-- The verifier accepts, and the oracle that it receives is the level word of the message of the
-- prover. It is not the word of another message.
/-- info: (true, true, false, false) -/
#guard_msgs in
#eval (commitWordIs m17 m17, commitWordIs m17' m17', commitWordIs m17 m17',
  commitWordIs m17' m17)

/-- A message of `2 ^ 2 + 1` entries, with the last entry in the overflow. -/
def mOv (v : F17) : Fin (2 ^ (0 + 2) + 1) → F17 := ![1, 2, 3, 4, v]

/-- The challenge handler of `commitOverflow`, which has no challenge. -/
def overflowChallenge :
    QueryImpl (challengeSpec oracleRoles (commitOverflowSpec F17 (Fin 6) 0 1)) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

/-- The honest run of `commitOverflow` against its verifier on the message `m`. -/
def overflowRun (m : Fin (2 ^ (0 + 2) + 1) → F17) :=
  simulateQ (coins17 + overflowChallenge)
    ((Choreo.oracleReduction (commitOverflow (X := Unit) (B := .empty) E17.toEvaluableCode 0
      1)).runOutcome () () m)

/-- Whether the run of `commitOverflow` on `m` accepts, the oracle is the word of the low part of
`m`, and the clear message is the high part of `m`. -/
def overflowOk (m : Fin (2 ^ (0 + 2) + 1) → F17) : Bool :=
  match (overflowRun m).2.2 with
  | some ((_, high), (_, w)) =>
    decide (w = E17.toEvaluableCode.interleavedWord 0 (lowPart m)) && decide (high = highPart m)
  | none => false

-- The overflow `7` is sent in the clear and the oracle is the word of the first four entries.
-- The word of the whole message cannot be the oracle, since it needs more row bits.
/-- info: (true, true, true) -/
#guard_msgs in
#eval (overflowOk (mOv 7), overflowOk (mOv 0), overflowOk ![0, 0, 0, 0, 1])

-- On the message `(0, 0, 0, 0, 1)` the low word is zero and the public part is `(1)`.
/-- info: (true, true) -/
#guard_msgs in
#eval
  match (overflowRun ![0, 0, 0, 0, 1]).2.2 with
  | some ((_, high), (_, w)) => (decide (w = fun _ _ => 0), decide (high = ![1]))
  | none => (false, false)

-- A message with a nonzero low part commits a nonzero word.
/-- info: (false, true) -/
#guard_msgs in
#eval
  match (overflowRun (mOv 7)).2.2 with
  | some ((_, high), (_, w)) => (decide (w = fun _ _ => 0), decide (high = ![7]))
  | none => (true, false)

/-! ## Out-of-domain stages -/

/-- A message with `2` bits. -/
def m4 : Fin (2 ^ 2) → F17 := ![3, 1, 4, 2]

/-- The out-of-domain sample of the monomial encoding. -/
def ood17 : OutOfDomainSample F17 2 F17 Unit := OutOfDomainSample.monomial dom17 2

/-- A claim that holds on `m4`. -/
def cl4 : LinearClaim F17 2 := ⟨EvaluableWeight.eq ![2, 3], (EvaluableWeight.eq ![2, 3]).inner m4⟩

/-- A false claim about `m4`. -/
def bad4 : LinearClaim F17 2 := ⟨cl4.weight, cl4.value + 1⟩

/-- The pending claims of the tests: one claim that holds on `m4`. -/
def pend4 : List (LinearClaim F17 2) := [cl4]

/-- Whether the block with challenges `z` and answers `ans` leaves all claims true on `m4`. -/
def blockOk (z : Fin 2 → F17) (ans : Fin 2 → Fin 1 → F17) : Bool :=
  let out := (oodBlock (B := .empty) ood17 2 [()] pend4).eval () ⟨z, ⟨ans, ⟨⟩⟩⟩
  out.1.isEmpty && out.2.1.length == 3 && decide (AllHold out.2.1 m4)

/-- info: (true, false) -/
#guard_msgs in
#eval (blockOk ![3, 5] fun i => oodAnswer ood17 [()] (![3, 5] i) m4,
  blockOk ![3, 5] fun i => oodAnswer ood17 [()] (![3, 5] i) m4 + fun _ => 1)

/-- Whether both answers give true claims when the second answer is `ans₁`. -/
def seqOk (ans₁ : Fin 1 → F17) : Bool :=
  let tr : OracleTranscript (oodSeqSpec F17 F17 2 1) :=
    ⟨(3 : F17), oodAnswer ood17 [()] 3 m4, (5 : F17), ans₁, ⟨⟩⟩
  let out := (oodSeq (B := .empty) ood17 2 [()] pend4).eval () tr
  out.1.isEmpty && out.2.1.length == 3 && decide (AllHold out.2.1 m4)

/-- info: (true, false) -/
#guard_msgs in
#eval (seqOk (oodAnswer ood17 [()] 5 m4), seqOk (oodAnswer ood17 [()] 5 m4 + fun _ => 1))

-- Arbitrary answers appear in transcript order after the pending claim, even if false.
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let w := E17.toEvaluableCode.interleavedWord 2 m17
  let tr : OracleTranscript (oodSeqSpec F17 F17 2 1) :=
    ⟨(3 : F17), ![7], (5 : F17), ![11], ⟨⟩⟩
  let out := (oodSeq (B := (wordSlot F17 (Fin 6) 2).bundle) ood17 2 [()] pend4).eval w tr
  let empty := (oodSeq (B := .empty) ood17 0 [()] pend4).eval () ⟨⟩
  (out.1.isEmpty, out.2.1.map (·.value) == [cl4.value, 7, 11], decide (out.2.2 = w),
    empty.1.isEmpty && empty.2.1.map (·.value) == [cl4.value])

/-! ## `positions` -/

/-- The sampler of three independent positions on a domain of size six. -/
def pos17 : PositionSampler (Fin 6) (Fin 3 → Fin 6) := PositionSampler.iid (Fin 6) 3

/-- The positions in the order of the challenge. -/
def order17 : PositionOrder pos17 := ⟨fun c => List.ofFn c, fun _ => rfl⟩

/-- info: (true, true) -/
#guard_msgs in
#eval
  let out := (positions (X := Unit) (B := .empty) (W := Unit) order17 ()).eval ()
    ⟨![4, 1, 4], ⟨⟩⟩
  (out.1.isEmpty && out.2.1.2 == [4, 1, 4],
    decide ((out.2.1.2 : Multiset (Fin 6)) = pos17.sample ![4, 1, 4]))

/-! ## Batching -/

/-- A second claim about `m17`. -/
def cl17' : LinearClaim F17 4 :=
  ⟨EvaluableWeight.eq ![1, 0, 1, 1], (EvaluableWeight.eq ![1, 0, 1, 1]).inner m17⟩

/-- The power schedule, for every number of claims. -/
abbrev sched17 (t : ℕ) : BatchSchedule F17 F17 t := BatchSchedule.power F17 t

-- List mode checks the length before running the indexed stage. Count mode needs no check.
example {t : ℕ} (xs : List (LinearClaim F17 4)) :
    batchSeedOfList (O := .empty) (W := Unit) (sched17 t) xs =
      Choreo.check "batch arity" (decide (xs.length ≤ t))
        (batchSeed (sched17 t) (fun i => LinearClaim.nth xs i)) := rfl

example (xs : List (LinearClaim F17 4)) :
    batchSeedFor (O := .empty) (W := Unit) (C := fun _ => F17) sched17 xs () =
      batchSeed (sched17 xs.length) xs.get := rfl

/-- Whether the combined claim of `batchSeedFor` holds on `m17` at seed `ρ`. A zero coefficient
can mask an error, and errors from different claims can cancel. -/
def batchOk (cls : List (LinearClaim F17 4)) (ρ : F17) : Bool :=
  let out := (batchSeedFor (O := .empty) (W := Unit) (C := fun _ => F17) sched17 cls ()).eval ()
    ⟨ρ, ⟨⟩⟩
  out.1.isEmpty && holds out.2.1 m17

-- At the seed `3` the false last claim is caught, since its coefficient is `3 ^ 2`. At the seed `0`
-- only the first coefficient is nonzero, so the same list passes.
/-- info: (true, false, true) -/
#guard_msgs in
#eval (batchOk [cl17, cl17, cl17'] 3, batchOk [cl17, cl17', bad17] 3,
  batchOk [cl17, cl17', bad17] 0)

-- With two identical errors, the coefficients 1 and 16 sum to zero in the test field.
/-- info: (true, true, false) -/
#guard_msgs in
#eval (batchOk [cl17, bad17] 0, batchOk [bad17, bad17] 16, batchOk [bad17, bad17] 3)

-- The false claim at another place is caught as well.
/-- info: (false, false) -/
#guard_msgs in
#eval (batchOk [cl17, bad17] 3, batchOk [bad17, cl17'] 3)

/-- Whether the combined claim of `batchSeed` on two claims holds on `m17` at the seed `ρ`. -/
def batchFinOk (cls : Fin 2 → LinearClaim F17 4) (ρ : F17) : Bool :=
  let out := (batchSeed (O := .empty) (W := Unit) (sched17 2) cls).eval () ⟨ρ, ⟨⟩⟩
  out.1.isEmpty && holds out.2.1 m17

/-- info: (true, false, false) -/
#guard_msgs in
#eval (batchFinOk ![cl17, cl17'] 3, batchFinOk ![cl17, bad17] 3, batchFinOk ![bad17, cl17'] 3)

/-- Check the arity and evaluate the combined claim on `m17` at seed `ρ`. -/
def batchListOk (t : ℕ) (cls : List (LinearClaim F17 4)) (ρ : F17) : Bool :=
  let out := (batchSeedOfList (O := .empty) (W := Unit) (sched17 t) cls).eval () ⟨ρ, ⟨⟩⟩
  out.1.map (·.holds) == [true] && holds out.2.1 m17

-- A missing claim is the zero claim, which holds on every message.
/-- info: (true, true, false) -/
#guard_msgs in
#eval (batchListOk 2 [cl17] 3, batchListOk 3 [cl17, cl17'] 3, batchListOk 3 [cl17, bad17] 3)

-- The first two claims hold, but a third claim exceeds the schedule's arity.
/-- info: [("batch arity", false)] -/
#guard_msgs in
#eval
  let stage := batchSeedOfList (O := .empty) (W := Unit) (sched17 2) [cl17, cl17', bad17]
  (stage.eval () ⟨(3 : F17), ⟨⟩⟩).1.map fun chk => (chk.name, chk.holds)

-- No transcript of the standalone stage accepts an oversized list.
example {F C W : Type} [Field F] {t n : ℕ} {O : OracleBundle} (B : BatchSchedule F C t)
    (xs : List (LinearClaim F n)) (hlen : t < xs.length) (o : O.Data)
    (tr : OracleTranscript (batchSeedSpec C)) :
    (oracleVerifier (batchSeedOfList (O := O) (W := W) B)).decisionOn (xs, o) tr = none := by
  obtain ⟨ρ, ⟨⟩⟩ := tr
  rw [oracleVerifier_decisionOn_eq, eval_batchSeedOfList,
    decide_eq_false (Nat.not_le_of_lt hlen)]
  rfl

/-! ## `reply` and `readColumns` -/

/-- The announced symbols at positions `0` and `3`. -/
def syms17 : List F17 := [0, 3].map (E17.toEvaluableCode.enc m4)

/-- info: ([], true) -/
#guard_msgs in
#eval
  let out := (reply (B := .empty) E17.toEvaluableCode [0, 3]).eval () ⟨syms17, ⟨⟩⟩
  (out.1, out.2.1 == ([0, 3], syms17))

/-- A message with three bits, which one scalar fold takes to `2` bits. -/
def m3 : Fin (2 ^ (1 + 2)) → F17 := fun i => ((i.val ^ 3 + 2 * i.val + 1 : ℕ) : F17)

/-- The old word, with one row bit. -/
def word3 : Fin 6 → Fin (2 ^ 1) → F17 := E17.toEvaluableCode.interleavedWord 1 m3

/-- The message of the old word, folded by `3`. -/
def folded3 : Fin (2 ^ 2) → F17 := sc17.foldMessage PUnit.unit (3 : F17) m3

/-- The read statement: one round with challenge `3`, positions `0` and `3`, and the announced
symbols `exp`, if any. -/
def readSt (exp : Option (List F17)) : ReadStmt sc17 :=
  ⟨[(PUnit.unit, (3 : F17))], [0, 3], exp, []⟩

/-- The checks and the claims of the read with the announced symbols `exp`. -/
def readOut (exp : Option (List F17)) :=
  (readColumnsWord (W := Unit) sc17 E17.dom E17.toEvaluableCode 1 (readSt exp)).eval word3 ⟨⟩

/-- The folded columns give the claims, which hold on the folded message, and the announced symbols
pass the check. -/
def readOk (exp : Option (List F17)) : Bool × Bool :=
  ((readOut exp).1.all (·.holds), decide (AllHold (readOut exp).2.1.claims folded3))

/-- The honest announced symbols: the encodings of the folded message at the positions. -/
def honestSyms : List F17 := [0, 3].map (E17.toEvaluableCode.enc folded3)

-- The read gives one claim per position, in the order of the positions, and each claim value is the
-- folded column at its position.
/-- info: (2, [12, 2]) -/
#guard_msgs in
#eval ((readOut none).2.1.claims.length, (readOut none).2.1.claims.map (·.value))

-- Honest symbols and no symbols pass. A wrong symbol fails, and so does `some []`, since the
-- statement has positions.
/-- info: ((true, true), (true, true), (false, true), false, true) -/
#guard_msgs in
#eval (readOk (some honestSyms), readOk none, readOk (some (honestSyms.map (· + 1))),
  readOk (some []))

/-- The checks of the read of `word3`, which has one row bit, with the challenges `hist`. -/
def readChecksWith (hist : List (sc17.PreChal × sc17.Chal)) : List (String × Bool) :=
  ((readColumnsWord (W := Unit) sc17 E17.dom E17.toEvaluableCode 1
      ⟨hist, [0, 3], none, []⟩).eval word3 ⟨⟩).1.map fun chk => (chk.name, chk.holds)

-- One challenge per row bit passes. No challenge, or two, fails the history-length check, which
-- would otherwise accept the junk value of `FoldingRound.foldList`. With no announced symbols the
-- read makes no check of them.
/-- info: ([("history length", true)], [("history length", false)], [("history length", false)]) -/
#guard_msgs (whitespace := lax) in
#eval (readChecksWith [(PUnit.unit, (3 : F17))], readChecksWith [],
  readChecksWith [(PUnit.unit, (3 : F17)), (PUnit.unit, (5 : F17))])

-- With announced symbols the read checks them: the honest symbols pass and a wrong one fails.
/-- info: ([("history length", true), ("expected symbols", true)],
 [("history length", true), ("expected symbols", false)]) -/
#guard_msgs (whitespace := lax) in
#eval
  let names := fun (exp : Option (List F17)) =>
    (readOut exp).1.map fun chk => (chk.name, chk.holds)
  (names (some honestSyms), names (some (honestSyms.map (· + 1))))

/-! ### `readColumns` through `Choreo.oracleReduction` -/

/-- The challenge handler of `readColumns`, which has no challenge. -/
def readChallenge : QueryImpl (challengeSpec oracleRoles readSpec) Id where
  toFun c := nomatch c.val

/-- The message `m17'` folded by the two equal-degree rounds of `eqdHist`. -/
def eqdFolded : Fin (2 ^ 2) → F17 := eqd17.foldMsgs eqdHist (k := 2) m17'

/-- The honest announced symbols of the equal-degree read: the encodings of the folded message at
the positions `0` and `3`. -/
def eqdSyms : List F17 := [0, 3].map (E17.toEvaluableCode.enc eqdFolded)

/-- The honest run of `readColumnsWord` against its verifier, on the level word of `m17'` with two
row bits, after the equal-degree rounds of `eqdHist`, at the positions `0` and `3` and with the
announced symbols `exp`. -/
def eqdReadRun (exp : Option (List F17)) :=
  simulateQ (coins17 + readChallenge)
    ((Choreo.oracleReduction
        (readColumnsWord (W := Unit) eqd17 E17.dom E17.toEvaluableCode 2)).runOutcome
      ⟨eqdHist, [0, 3], exp, []⟩ (E17.toEvaluableCode.interleavedWord 2 m17') ())

/-- Whether the verifier of the read accepts with the announced symbols `exp`, and whether all
claims of its output statement hold on the folded message. -/
def eqdReadOk (exp : Option (List F17)) : Bool × Bool :=
  match (eqdReadRun exp).2.2 with
  | some (st, _) => (true, decide (AllHold st.claims eqdFolded))
  | none => (false, false)

-- The verifier accepts the honest symbols and no symbols, and the two claims of the read hold on
-- the folded message. It rejects a wrong symbol, and a history of one round for the two row bits.
/-- info: ((true, true), (true, true), (false, false), false) -/
#guard_msgs in
#eval (eqdReadOk (some eqdSyms), eqdReadOk none, eqdReadOk (some (eqdSyms.map (· + 1))),
  (simulateQ (coins17 + readChallenge)
    ((Choreo.oracleReduction
        (readColumnsWord (W := Unit) eqd17 E17.dom E17.toEvaluableCode 2)).runOutcome
      ⟨eqdHist.take 1, [0, 3], none, []⟩ (E17.toEvaluableCode.interleavedWord 2 m17')
        ())).2.2.isSome)

/-! ## `readColumns` after `commit` -/

/-- A code for the new word, with no row bits. Its weights do not matter for the evaluation of the
stages. -/
def code3 : EvaluableCode F17 2 (Fin 3) := ⟨fun _ => EvaluableWeight.eq ![0, 0]⟩

/-- The old word with one row bit, with constant columns `7`. -/
def oldConst : Fin 6 → Fin (2 ^ 1) → F17 := fun _ _ => 7

/-- The new word with no row bits, which the prover commits, with constant value `11`. -/
def newConst : Fin 3 → Fin (2 ^ 0) → F17 := fun _ _ => 11

/-- The read statement of the composition: one round with challenge `3`, the position `0`, no
announced symbols and no pending claims. -/
def stCR : ReadStmt sc17 := ⟨[(PUnit.unit, (3 : F17))], [0], none, []⟩

/-- `commit` of the new word, then `readColumns` of the old word, as evaluations on transcripts.
The old word is the first oracle of the pair and the new word is the second. The result is the
checks and the claim values of the read, and the value of the new word at the position `0` and the
row `0`, which a later stage queries. -/
def commitThenRead : List Bool × List F17 × F17 :=
  let B₀ := (wordSlot F17 (Fin 6) 1).bundle
  let B₁ := (wordSlot F17 (Fin 3) 0).bundle
  let c := (commit (X := ReadStmt sc17) (B := B₀) code3 0 stCR).eval oldConst ⟨newConst, ⟨⟩⟩
  let r := (readColumns (W := Unit) sc17 E17.dom E17.toEvaluableCode 1 (OracleMap.fst B₀ B₁)
    c.2.1).eval c.2.2 ⟨⟩
  (r.1.map (·.holds), r.2.1.claims.map (·.value), (OracleMap.snd B₀ B₁).f r.2.2 0 0)

-- The read passes its check and its claim has the value `7` of the folded old columns. The new
-- word that the prover committed is still available after the read, with value `11`.
/-- info: ([true], [7], 11) -/
#guard_msgs in
#eval commitThenRead

/-! ## `readColumns` with a code that is not a product encoding -/

/-- The repetition code on `18` positions with no message bits: the weight at every position is
the one weight of the message of length `1`. -/
def rep18 : EvaluableCode F17 0 (Fin 18) := ⟨fun _ => EvaluableWeight.eq Fin.elim0⟩

/-- The scalar folding round with no row bits left. -/
abbrev sc0 : FoldingRound F17 (Fin 18) 0 := FoldingRound.scalar F17 (Fin 18) 0

/-- The read statement of the repetition code: no challenges, positions `17` and `0`, and the
announced symbols `exp`. -/
def repSt (exp : List F17) : ReadStmt sc0 := ⟨[], [17, 0], some exp, []⟩

/-- The checks and the claims of the read of the old word `fun _ _ => 7` of the message `![7]`
with the announced symbols `exp`. The position map is constant `0`. -/
def repOut (exp : List F17) :=
  (readColumnsWord (W := Unit) sc0 (fun _ => 0) rep18 0 (repSt exp)).eval (fun _ _ => (7 : F17))
    ⟨⟩

-- The honest read passes, with two claims that hold on the message `(7)`. A wrong announced symbol
-- fails the check.
/-- info: (true, 2, true, false) -/
#guard_msgs in
#eval ((repOut [7, 7]).1.all (·.holds), (repOut [7, 7]).2.1.claims.length,
  decide (AllHold (repOut [7, 7]).2.1.claims ![(7 : F17)]), (repOut [7, 8]).1.all (·.holds))

/-- The honest read relation holds for the repetition code, which is not a product encoding, so
`readColumnsWord_perfectlyComplete` applies to it. -/
example : ReadOk (k := 0) sc0 (fun _ => 0) rep18 (repSt [7, 7]) (fun _ _ => (7 : F17))
    ![(7 : F17)] := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold FoldingRound.Consistent
    decide
  · intro cl hcl
    simp [repSt] at hcl
  · intro syms h
    simp only [repSt, Option.some.injEq] at h
    subst h
    decide

/-- No product encoding of messages of length `1` exists on `18` positions over `ZMod 17`, since
the domain would embed the `18` positions into the `17` field elements. -/
example : IsEmpty (ProductEncoding F17 0 (Fin 18)) :=
  ⟨fun E => by simpa using Fintype.card_le_of_embedding E.dom⟩

/-! ## `finalMessage` and the final checks -/

/-- The final message is in the output, with no check. -/
def finalMessageOk : Bool :=
  let out := (finalMessage (X := Unit) (B := .empty) () : Choreo _ _ _ _ _ _ _).eval () ⟨m4, ⟨⟩⟩
  out.1.isEmpty && decide (out.2.1.2 = m4)

/-- info: true -/
#guard_msgs in
#eval finalMessageOk

/-- The checks of `finalCheck` on the pending claims `cls` and the message `msg`. -/
def finalChecks (cls : List (LinearClaim F17 2)) (msg : Fin (2 ^ 2) → F17) : List Bool :=
  ((finalCheck (B := .empty) (W := Unit) (cls, msg)).eval () ⟨⟩).1.map (·.holds)

/-- info: ([true], [false], [false]) -/
#guard_msgs in
#eval (finalChecks pend4 m4, finalChecks pend4 (m4 + fun _ => 1),
  finalChecks [⟨cl4.weight, cl4.value + 1⟩] m4)

/-- The check of `finalCheckBatched` on the `t` claims `cls`, at the seed `ρ`. -/
def finalBatched {t : ℕ} (cls : Fin t → LinearClaim F17 2) (msg : Fin (2 ^ 2) → F17) (ρ : F17) :
    List Bool :=
  ((finalCheckBatched (O := .empty) (W := Unit) (sched17 t) (cls, msg)).eval ()
    ⟨ρ, ⟨⟩⟩).1.map (·.holds)

/-- info: ([true], [false], [false]) -/
#guard_msgs in
#eval (finalBatched ![cl4, cl4] m4 3, finalBatched ![cl4, cl4] (m4 + fun _ => 1) 3,
  finalBatched ![cl4, bad4] m4 3)

/-- The arity and combined claim checks of `finalCheckBatchedOfList`, in order. -/
def finalBatchedList (t : ℕ) (cls : List (LinearClaim F17 2))
    (msg : Fin (2 ^ 2) → F17) (ρ : F17) : List Bool :=
  ((finalCheckBatchedOfList (O := .empty) (W := Unit) (sched17 t) (cls, msg)).eval ()
    ⟨ρ, ⟨⟩⟩).1.map (·.holds)

-- The list is padded with zero claims, which hold on every message.
/-- info: ([true, true], [true, false], [true, false]) -/
#guard_msgs in
#eval (finalBatchedList 3 pend4 m4 3, finalBatchedList 3 pend4 (m4 + fun _ => 1) 3,
  finalBatchedList 3 [cl4, bad4] m4 3)

-- The arity check fails even when the combined claim passes.
/-- info: [("final arity", false), ("combined claim", true)] -/
#guard_msgs in
#eval
  let stage := finalCheckBatchedOfList (O := .empty) (W := Unit) (sched17 1) ([cl4, bad4], m4)
  (stage.eval () ⟨(3 : F17), ⟨⟩⟩).1.map fun chk => (chk.name, chk.holds)

example {F C W : Type} [Field F] [DecidableEq F] {t n : ℕ} {O : OracleBundle}
    (B : BatchSchedule F C t) (xs : List (LinearClaim F n)) (hlen : t < xs.length)
    (msg : Fin (2 ^ n) → F) (o : O.Data) (tr : OracleTranscript (batchSeedSpec C)) :
    (oracleVerifier (finalCheckBatchedOfList (O := O) (W := W) B)).decisionOn
      ((xs, msg), o) tr = none := by
  obtain ⟨ρ, ⟨⟩⟩ := tr
  rw [oracleVerifier_decisionOn_eq, eval_finalCheckBatchedOfList,
    decide_eq_false (Nat.not_le_of_lt hlen)]
  rfl

/-- The check of `finalCheckBatchedFor` on the list `cls`, at the seed `ρ`. -/
def finalBatchedFor (cls : List (LinearClaim F17 2)) (msg : Fin (2 ^ 2) → F17) (ρ : F17) :
    List Bool :=
  ((finalCheckBatchedFor (O := .empty) (W := Unit) (C := fun _ => F17) sched17 cls msg).eval ()
    ⟨ρ, ⟨⟩⟩).1.map (·.holds)

-- The false last claim of the three claims is caught at the seed `3`. At the seed `0` only the
-- first coefficient is nonzero, so the list passes.
/-- info: ([true], [false], [false], [true]) -/
#guard_msgs in
#eval (finalBatchedFor [cl4, cl4, cl4] m4 3, finalBatchedFor [cl4, cl4, cl4] (m4 + fun _ => 1) 3,
  finalBatchedFor [cl4, cl4, bad4] m4 3, finalBatchedFor [cl4, cl4, bad4] m4 0)

/-- The check of `terminal` with the claim `cl` on the message `msg`. -/
def terminalChecks (mode : TerminalMode) (cl : LinearClaim F17 2) (msg : Fin (2 ^ 2) → F17) :
    List Bool :=
  ((terminal (B := .empty) (W := Unit) mode (cl, msg)).eval () ⟨⟩).1.map (·.holds)

-- The direct mode checks the claim, and the deferred mode makes no check and leaves the claim to
-- the caller.
/-- info: ([true], [false], []) -/
#guard_msgs in
#eval (terminalChecks .direct cl4 m4, terminalChecks .direct bad4 m4,
  terminalChecks .deferred bad4 m4)

/-! ## Statement invariants and boundary cases -/

-- Test the statement argument of each invariant on the honest fixtures above.
example := foldRound_perfectlyComplete (B := .empty) sc17 E17 1 4
  (FoldingRound.scalar_complete E17 1) (by decide) (fun st _ m => st.claim = cl17 ∧ m = m17)

example := batchSeedOfList_perfectlyComplete (O := .empty) (n := 2) (sched17 3)
  (fun xs _ m => xs = pend4 ∧ m = m4)

example := batchSeedFor_perfectlyComplete (O := .empty) (C := fun _ => F17) sched17 pend4
  (fun u _ m => u = () ∧ m = m4)

example := finalMessage_perfectlyComplete (B := .empty) (c := 2) (F := F17)
  (fun cl _ m => cl = cl4 ∧ m = m4)

example := finalCheck_perfectlyComplete (B := .empty) (W := Unit)
  (fun x _ _ => x = (pend4, m4))

example := finalCheckBatched_perfectlyComplete (O := .empty) (c := 2) (W := Unit)
  (sched17 2) (fun x _ _ => x.1 0 = cl4 ∧ x.2 = m4)

example := finalCheckBatchedOfList_perfectlyComplete (O := .empty) (W := Unit)
  (sched17 2) (fun x _ _ => x = (pend4, m4))

example := finalCheckBatchedFor_perfectlyComplete (O := .empty) (C := fun _ => F17) (W := Unit)
  sched17 pend4 (fun m _ _ => m = m4)

-- The evaluator exposes the full statement even for a dishonest transcript.
example := eval_foldRound (B := .empty) sc17 1 ⟨bad17, []⟩ () PUnit.unit
  (sc17.honestMsg PUnit.unit cl17.weight m17) (3 : F17)
example := eval_commitOverflow (B := .empty) E17.toEvaluableCode 0 1 () ()
  (fun _ _ => 0) ![7]
example := eval_reply (B := .empty) E17.toEvaluableCode [0, 3] () syms17.reverse
example := eval_finalMessage (B := .empty) (c := 2) bad4 () m4

-- Empty loops keep the statement. A single sample adds exactly one answer.
example : (foldLoopEval sc17 0 ⟨cl4, []⟩ ⟨⟩).claim = cl4 := by
  exact congrArg FoldStmt.claim (foldLoopEval_zero sc17 ⟨cl4, []⟩ ⟨⟩)

example : oodSeqClaims ood17 [()] 0 ⟨⟩ = [] := oodSeqClaims_zero _ _ _

example : oodSeqClaims ood17 [()] 1 ⟨(5 : F17), oodAnswer ood17 [()] 5 m4, ⟨⟩⟩ =
    oodClaims ood17 [()] 5 (oodAnswer ood17 [()] 5 m4) := by
  exact oodSeqClaims_succ ood17 [()] 0 ⟨(5 : F17), oodAnswer ood17 [()] 5 m4, ⟨⟩⟩

/-! ## `tail` -/

section Tail

open CPoly OracleSpec Sumcheck

/-- Plain Sum-check over `ZMod 17` with degree bound `1`: the oracle holds the summand. -/
abbrev tailS : Summand F17 1 := oracleSummand F17 1

/-- The codec of the tail: with `deg = 1`, the prover sends `c₀` only. -/
abbrev tailC : Codec F17 1 := Codec.omitCoeff 1

/-- The Boolean grid `{0, 1}`. -/
def tailD : Fin 2 → F17 := ![0, 1]

/-- The polynomial `1 + 2x₀ + 3x₁ + x₀x₁`, with sum `1 + 3 + 4 + 7 = 15` over `{0, 1}²`. -/
def tailF : Input F17 1 2 :=
  ⟨1 + CMvPolynomial.C 2 * CMvPolynomial.X 0 + CMvPolynomial.C 3 * CMvPolynomial.X 1 +
    CMvPolynomial.X 0 * CMvPolynomial.X 1, by decide +kernel⟩

/-- The challenge handler of one round of the tail, which answers `r`. -/
def tailRoundChallenge (r : F17) (c : ChallengeNode oracleRoles tailC.roundProtocolSpec) :
    Id (challengeSpec oracleRoles tailC.roundProtocolSpec c) :=
  match c with
  | ⟨.inl ⟨⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl ⟨⟩⟩, _⟩ => pure r
  | ⟨.inr ⟨_, .inr ⟨⟨⟩, n⟩⟩, _⟩ => n.elim

/-- The challenge handler of the two-round tail, which answers `r₀` and then `r₁`. -/
def tailChallenges (r₀ r₁ : F17) :
    QueryImpl (challengeSpec oracleRoles (tailC.sumcheckProtocolSpec 2)) Id where
  toFun := combineDraw oracleRoles tailC.roundProtocolSpec _ (tailRoundChallenge r₀) fun _ =>
    combineDraw oracleRoles tailC.roundProtocolSpec _ (tailRoundChallenge r₁) fun _ c =>
      nomatch c.val

/-- The honest run of `tail` on two Sum-check rounds against its verifier, on the claim `t` about
`tailF`, with the challenges `3` and `5`. -/
def tailRun (t : F17) :=
  simulateQ (coins17 + tailChallenges 3 5)
    ((Choreo.oracleReduction (Whir.tail tailS tailD tailC 2 Unit)).runOutcome (t, ()) tailF ())

-- The claim `15` is the sum of `tailF` over `{0, 1}²`. The tail accepts, and the final claim is
-- `tailF(3, 5) = 1 + 6 + 15 + 15 = 3`, the value of the final oracle.
/-- info: true -/
#guard_msgs in
#eval
  match (tailRun 15).2.2 with
  | some ((claim, ()), final) =>
    claim == 3 && claim == tailF.val.eval ![3, 5] && final.val.eval Fin.elim0 == claim
  | none => false

-- On the perturbed claim `16`, the loop still accepts, since the codec `omitCoeff 1` determines
-- the Boolean rule. The final claim is then not the value of the final oracle.
/-- info: true -/
#guard_msgs in
#eval
  match (tailRun 16).2.2 with
  | some ((claim, ()), final) => final.val.eval Fin.elim0 != claim
  | none => false

/-- The tail is the Sum-check loop with the codec. -/
example : Whir.tail tailS tailD tailC 2 Unit = tailS.sumcheckWith tailD tailC 2 Unit :=
  tail_eq_sumcheckWith tailS tailD tailC 2 Unit

end Tail

end WhirStageTest

/-! ## Axiom dependencies -/

/--
info: 'Whir.LinearClaim.holds_cast' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.LinearClaim.holds_cast

/--
info: 'Whir.allHold_append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.allHold_append

/--
info: 'Whir.foldRound_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldRound_perfectlyComplete

/--
info: 'Whir.foldLoop_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldLoop_perfectlyComplete

/--
info: 'Whir.foldLoop_consistent_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldLoop_consistent_perfectlyComplete

/--
info: 'Whir.commit_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.commit_perfectlyComplete

/--
info: 'Whir.agreeOnWeights_iff_oodAnswer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.agreeOnWeights_iff_oodAnswer

/--
info: 'Whir.oodBlock_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.oodBlock_perfectlyComplete

/--
info: 'Whir.oodSeq_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.oodSeq_perfectlyComplete

/--
info: 'Whir.positions_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.positions_perfectlyComplete

/--
info: 'Whir.AllHold.combine_nth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.AllHold.combine_nth

/--
info: 'Whir.batchSeed_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.batchSeed_perfectlyComplete

/--
info: 'Whir.reply_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.reply_perfectlyComplete

/--
info: 'Whir.readColumns_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.readColumns_perfectlyComplete

/--
info: 'Whir.finalMessage_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.finalMessage_perfectlyComplete

/--
info: 'Whir.finalCheck_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.finalCheck_perfectlyComplete

/--
info: 'Whir.finalCheckBatched_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.finalCheckBatched_perfectlyComplete

/--
info: 'Whir.tail_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.tail_perfectlyComplete

/--
info: 'Whir.terminal_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.terminal_perfectlyComplete

/--
info: 'Whir.eval_foldRound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_foldRound

/--
info: 'Whir.eval_commit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_commit

/--
info: 'Whir.eval_oodBlock' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_oodBlock

/--
info: 'Whir.eval_oodStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_oodStep

/--
info: 'Whir.eval_positions' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_positions

/--
info: 'Whir.eval_batchSeed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_batchSeed

/--
info: 'Whir.eval_reply' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_reply

/--
info: 'Whir.eval_readColumns' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_readColumns

/--
info: 'Whir.eval_finalMessage' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_finalMessage

/--
info: 'Whir.eval_finalCheck' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_finalCheck

/--
info: 'Whir.eval_finalCheckBatched' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_finalCheckBatched

/--
info: 'Whir.tail_eq_sumcheckWith' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.tail_eq_sumcheckWith

/--
info: 'Whir.eval_terminal_direct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_terminal_direct

/--
info: 'Whir.eval_terminal_deferred' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_terminal_deferred

/-- info: 'Whir.eval_checkAnnounced' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_checkAnnounced

/-- info: 'Whir.announcedChecks_all_holds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Whir.announcedChecks_all_holds

/--
info: 'Whir.eval_foldLoop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_foldLoop

/--
info: 'Whir.eval_oodSeq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_oodSeq

/--
info: 'Whir.eval_commitOverflow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_commitOverflow

/--
info: 'Whir.commitOverflow_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.commitOverflow_perfectlyComplete

/--
info: 'Whir.eval_batchSeedOfList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_batchSeedOfList

/--
info: 'Whir.eval_batchSeedFor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_batchSeedFor

/--
info: 'Whir.batchSeedOfList_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.batchSeedOfList_perfectlyComplete

/--
info: 'Whir.batchSeedFor_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.batchSeedFor_perfectlyComplete

/--
info: 'Whir.eval_finalCheckBatchedOfList' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_finalCheckBatchedOfList

/--
info: 'Whir.eval_finalCheckBatchedFor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_finalCheckBatchedFor

/--
info: 'Whir.finalCheckBatchedOfList_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.finalCheckBatchedOfList_perfectlyComplete

/--
info: 'Whir.finalCheckBatchedFor_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.finalCheckBatchedFor_perfectlyComplete

/--
info: 'Whir.foldLoopEval_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldLoopEval_succ

/--
info: 'Whir.foldLoopEval_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldLoopEval_zero

/--
info: 'Whir.oodSeqClaims_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.oodSeqClaims_zero

/--
info: 'Whir.oodSeqClaims_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.oodSeqClaims_succ

/--
info: 'Whir.oodStep_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.oodStep_perfectlyComplete

/--
info: 'Whir.readColumnsWord_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.readColumnsWord_perfectlyComplete
