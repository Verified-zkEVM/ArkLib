/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLibTest.ProofSystem.Whir.Protocol

/-!
# Deferred closing in WHIR

Tests of `ArkLib.ProofSystem.Whir.Protocol.Close`. With no folds or tail, the caller receives
the original claim and evaluator. An incorrect residual claim on a correct word distinguishes
the deferred check from the direct check. A second test checks the terminal and final stages
after twelve scalar folds of an equality weight.

## References

* `ArkLib.ProofSystem.Whir.Stage.Final` defines both terminal modes.
-/

namespace WhirProtocolTest.Deferred

open Whir Interactive Interactive.Choreo

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The verifier checks three columns of one row and returns both coefficients. -/
abbrev stage (mode : TerminalMode) : CloseSpec F17 0 C1 where
  work := C1
  R := FoldingRound.scalar F17 (Fin 6) 1
  dom := dom17
  PosChal := Fin 3 → Fin 6
  sampler := pos17
  order := order17
  checkMode := .direct
  terminalMode := mode

/-- The polynomial is `4 + 9X`. -/
def message : Fin (2 ^ 1) → F17 := ![4, 9]

/-- The oracle contains the correct encoding at every position. -/
def word : (wordSlot F17 D6.carrier 0).bundle.Data := C1.interleavedWord 0 message

/-- The proof sends the actual message and opens the first three columns. -/
def transcript (mode : TerminalMode) : OracleTranscript (closeSpec (stage mode)) :=
  ⟨message, ![0, 1, 2], ⟨⟩⟩

-- Definitional equality protects the original evaluator from replacement by a dense table.
example (cl : LinearClaim F17 1) : (stage .deferred).initial cl = cl := rfl
example (cl : LinearClaim F17 1) : (stage .deferred).correct message cl = cl := rfl

/-- The residual claim says the coefficient at index one equals eight. -/
def falseClaim : LinearClaim F17 1 := ⟨.eq ![1], 8⟩

-- The deferred verifier accepts, the caller detects the mismatch, and direct closing rejects.
/-- info: (true, 8, 9, false, false) -/
#guard_msgs in
#eval
  let run := fun mode => (closeStage (stage mode) falseClaim).eval word (transcript mode)
  let out := run .deferred
  let (cl, low) := out.2.1
  (out.1.all (·.holds), cl.value, cl.weight.inner low, decide (cl.Holds low),
    (run .direct).1.all (·.holds))

-- No fold means no solve, even when the caller will reject the residual claim.
/-- info: ([4, 9], 0) -/
#guard_msgs in
#eval
  let p := closeExtractProgram (stage .deferred) 6 (ProductEncoding.monomial dom17 1)
    (falseClaim, word) (transcript .deferred)
  (List.ofFn (p.program.run ()), p.budget .inv)

/-- A wider working row with no transmitted excess tests correction on arbitrary buffers. -/
private abbrev wide : CloseSpec F17 0 C1 where
  p := 2
  width := by decide
  size := by decide
  R := FoldingRound.scalar F17 (Fin 6) 2
  work := C2
  compatible := extendZero_monomial (by decide) dom17
  dom := dom17
  PosChal := Fin 3 → Fin 6
  sampler := pos17
  order := order17
  checkMode := .direct
  terminalMode := .deferred

-- Both high entries contribute, even beyond the coefficients sent on an honest transcript.
/-- info: (5, true, false) -/
#guard_msgs in
#eval
  let cl : LinearClaim F17 2 := ⟨.dense ![1, 2, 3, 4], 2⟩
  let low := wide.correct ![4, 9, 1, 7] cl
  let altered := wide.correct ![4, 9, 1, 0] cl
  (low.value, decide (low.Holds message), decide (altered.Holds message))

/-- Fold an equality weight at zero until one coefficient remains. -/
private def folded : (k : ℕ) → EvaluableWeight F17 k → EvaluableWeight F17 0
  | 0, w => w
  | k + 1, w => folded k (w.partialEvalLow 0)

-- The verifier checks one point after twelve scalar folds. Expanding the table would
-- recompute the equality kernel at all 4096 leaves for each check.
/-- info: (true, false, true, false) -/
#guard_msgs in
#eval
  let cl : LinearClaim F17 0 := ⟨folded 12 (.eq fun _ => 0), 7⟩
  let check (m : F17) :=
    ((terminal (B := (wordSlot F17 D6.carrier 0).bundle) (W := Unit)
      .direct (cl, fun _ => m)).eval word ⟨⟩).1.all (·.holds)
  let checkList (m : F17) :=
    ((finalCheck (B := (wordSlot F17 D6.carrier 0).bundle) (W := Unit)
      ([cl], fun _ => m)).eval word ⟨⟩).1.all (·.holds)
  (check 7, check 8, checkList 7, checkList 8)

/--
info: 'Whir.EvaluableWeight.evalInner_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.EvaluableWeight.evalInner_eq

/--
info: 'Whir.LinearClaim.evalHolds_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.LinearClaim.evalHolds_iff

/--
info: 'Whir.LinearClaim.correct_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.LinearClaim.correct_iff

/--
info: 'Whir.LinearClaim.correct_extend' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.LinearClaim.correct_extend

/--
info: 'Whir.LinearClaim.correct_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.LinearClaim.correct_self

/--
info: 'Whir.CloseSpec.correct_rejoin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.CloseSpec.correct_rejoin

/--
info: 'Whir.batchStage_perfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.batchStage_perfectlyComplete

/--
info: 'Whir.oodStage_length' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.oodStage_length

end WhirProtocolTest.Deferred
