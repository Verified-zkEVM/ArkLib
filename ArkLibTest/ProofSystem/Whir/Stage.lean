/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.Stage
import ArkLib.ProofSystem.Whir.FoldingRound.Scalar
import ArkLib.ProofSystem.Whir.FoldingRound.Affine
import ArkLib.ProofSystem.Whir.PositionSampler
import ArkLib.ProofSystem.Whir.BatchSchedule
import ArkLibTest.ProofSystem.Sumcheck.Codec
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of the WHIR stage library

Checks of `ArkLib.ProofSystem.Whir.Stage` over `ZMod 17`. Each check runs a stage on concrete
inputs, either through `Choreo.eval` on a transcript or through the honest prover and the
verifier (`Choreo.oracleReduction`) with fixed challenges.

* `foldRound` and `foldLoop`, with the scalar and the deployed affine folding rounds.
* `commit`: the committed word is the level word of the message.
* `oodBlock`, `oodSeq`, `positions` and `batchSeed`.
* `reply`, `readColumns` and `finalMessage`, `finalCheck`, `finalCheckBatched`, `terminal`.
* `tail`, the Sum-check loop.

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
an affine fold. -/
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

/-! ## `commit` -/

/-- The word that `commit` adds as an oracle is the level word of the message. -/
def commitOk : Bool :=
  let w := E17.toEvaluableCode.interleavedWord 2 m17
  let out := (commit (X := Unit) (B := .empty) E17.toEvaluableCode 2 ()).eval () ⟨w, ⟨⟩⟩
  out.1.isEmpty && decide (out.2.2.2 = w)

/-- info: true -/
#guard_msgs in
#eval commitOk

-- The committed word has the claimed shape: six positions, four rows each.
/-- info: (6, 4) -/
#guard_msgs in
#eval (List.length (List.finRange 6),
  List.length (List.ofFn (E17.toEvaluableCode.interleavedWord 2 m17 0)))

/-! ## Out-of-domain stages -/

/-- A message with `2` bits. -/
def m4 : Fin (2 ^ 2) → F17 := ![3, 1, 4, 2]

/-- The out-of-domain sample of the monomial encoding. -/
def ood17 : OutOfDomainSample F17 2 F17 Unit := OutOfDomainSample.monomial dom17 2

/-- A claim that holds on `m4`. -/
def cl4 : LinearClaim F17 2 := ⟨EvaluableWeight.eq ![2, 3], (EvaluableWeight.eq ![2, 3]).inner m4⟩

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

/-- The sequence of two steps on the honest transcript. -/
def seqOk (ans₁ : Fin 1 → F17) : Bool :=
  let tr : OracleTranscript (oodSeqSpec F17 F17 2 1) :=
    ⟨(3 : F17), oodAnswer ood17 [()] 3 m4, (5 : F17), ans₁, ⟨⟩⟩
  let out := (oodSeq (B := .empty) ood17 2 [()] pend4).eval () tr
  out.1.isEmpty && out.2.1.length == 3 && decide (AllHold out.2.1 m4)

/-- info: (true, false) -/
#guard_msgs in
#eval (seqOk (oodAnswer ood17 [()] 5 m4), seqOk (oodAnswer ood17 [()] 5 m4 + fun _ => 1))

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

/-! ## `batchSeed` -/

/-- A second claim about `m17`. -/
def cl17' : LinearClaim F17 4 :=
  ⟨EvaluableWeight.eq ![1, 0, 1, 1], (EvaluableWeight.eq ![1, 0, 1, 1]).inner m17⟩

/-- The power schedule on two claims. -/
abbrev sched17 : BatchSchedule F17 F17 2 := BatchSchedule.power F17 2

/-- The combined claim of the seed `ρ` holds on `m17`, so a false claim among the batched claims
fails it. -/
def batchOk (cls : List (LinearClaim F17 4)) (ρ : F17) : Bool :=
  let out := (batchSeed (O := .empty) (W := Unit) sched17 cls).eval () ⟨ρ, ⟨⟩⟩
  out.1.isEmpty && holds out.2.1 m17

/-- info: (true, false, false) -/
#guard_msgs in
#eval (batchOk [cl17, cl17'] 3, batchOk [cl17, bad17] 3, batchOk [bad17, cl17'] 3)

-- A missing claim is the zero claim, which holds on every message.
/-- info: true -/
#guard_msgs in
#eval batchOk [cl17] 3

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
  (readColumns (W := Unit) sc17 E17.dom E17.toEvaluableCode 1 (readSt exp)).eval word3 ⟨⟩

/-- The folded columns give the claims, which hold on the folded message, and the announced symbols
pass the check. -/
def readOk (exp : Option (List F17)) : Bool × Bool :=
  ((readOut exp).1.all (·.holds), decide (AllHold (readOut exp).2.1.claims folded3))

/-- The honest announced symbols: the encodings of the folded message at the positions. -/
def honestSyms : List F17 := [0, 3].map (E17.toEvaluableCode.enc folded3)

-- Honest symbols and no symbols pass. A wrong symbol fails, and so does `some []`, since the
-- statement has positions.
/-- info: ((true, true), (true, true), (false, true), false, true) -/
#guard_msgs in
#eval (readOk (some honestSyms), readOk none, readOk (some (honestSyms.map (· + 1))),
  readOk (some []))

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

/-- The check of `finalCheckBatched` on the pending claims, at the seed `ρ`. -/
def finalBatched (cls : List (LinearClaim F17 2)) (msg : Fin (2 ^ 2) → F17) (ρ : F17) :
    List Bool :=
  ((finalCheckBatched (O := .empty) (W := Unit) sched17 (cls, msg)).eval ()
    ⟨ρ, ⟨⟩⟩).1.map (·.holds)

/-- info: ([true], [false]) -/
#guard_msgs in
#eval (finalBatched (pend4 ++ pend4) m4 3, finalBatched (pend4 ++ pend4) (m4 + fun _ => 1) 3)

/-- The check of `terminal` with the claim `cl` on the message `msg`. -/
def terminalChecks (mode : TerminalMode) (cl : LinearClaim F17 2) (msg : Fin (2 ^ 2) → F17) :
    List Bool :=
  ((terminal (B := .empty) (W := Unit) mode (cl, msg)).eval () ⟨⟩).1.map (·.holds)

/-- A false claim about `m4`. -/
def bad4 : LinearClaim F17 2 := ⟨cl4.weight, cl4.value + 1⟩

-- The direct mode checks the claim, and the deferred mode leaves it to the caller.
/-- info: ([true], [false], [true]) -/
#guard_msgs in
#eval (terminalChecks .direct cl4 m4, terminalChecks .direct bad4 m4,
  terminalChecks .deferred bad4 m4)

/-! ## `tail` -/

open Sumcheck.CodecTest in
/-- The tail on two Sum-check rounds, with the honest prover and the challenges `3` and `5`. -/
def tailRun (t : F) :=
  simulateQ (coins + loopChallenges 3 5)
    ((Choreo.oracleReduction (tail S D C 2 Unit)).runOutcome (t, ()) f ())

open Sumcheck.CodecTest in
-- The tail agrees with the Sum-check loop on the Boolean grid: the claim `1` is the sum of `f` over
-- `{0, 1}²` and the final claim is `f(3, 5) = 2`.
/-- info: true -/
#guard_msgs in
#eval
  match (tailRun 1).2.2 with
  | some ((claim, ()), final) =>
    claim == 2 && claim == f.val.eval ![3, 5] && final.val.eval Fin.elim0 == claim
  | none => false

open Sumcheck.CodecTest in
-- On the false claim `2`, the loop still accepts and the final claim does not match the final
-- oracle, as for the loop itself.
/-- info: true -/
#guard_msgs in
#eval
  match (tailRun 2).2.2 with
  | some ((claim, ()), final) => final.val.eval Fin.elim0 != claim
  | none => false

open Sumcheck.CodecTest in
/-- The tail is the Sum-check loop with the codec. -/
example : tail S D C 2 Unit = S.sumcheckWith D C 2 Unit := tail_eq_sumcheckWith S D C 2 Unit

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
info: 'Whir.FoldingRound.consistent_interleavedWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.FoldingRound.consistent_interleavedWord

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
info: 'Whir.eval_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.eval_terminal
