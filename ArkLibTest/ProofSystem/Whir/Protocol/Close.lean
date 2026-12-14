/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLibTest.ProofSystem.Whir.Protocol
import ArkLib.ProofSystem.Whir.FoldingRound.Affine

/-!
# An affine closing fold with a nonzero high coefficient

Tests of `ArkLib.ProofSystem.Whir.Protocol.Close` and
`ArkLib.ProofSystem.Whir.Protocol.CloseSecurity`. The last fold maps the even row `X`
and odd row `0` to `X²`. A read at one detects a change to the high coefficient.

## References

* `ArkLib.ProofSystem.Whir.FoldingRound.Affine` supplies the folding rule.
-/

namespace WhirProtocolTest.AffineClose

open Whir Interactive Interactive.Choreo

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The closing stage commits two coefficients per row and sends three after the fold. -/
abbrev stage : CloseSpec F17 1 C1 where
  p := 2
  width := by decide
  ℓ := 1
  size := by decide
  R := FoldingRound.affine F17 (Fin 6) 2 (MulX.monomial F17 2)
  excess := by decide
  work := C2
  compatible := extendZero_monomial (by decide) dom17
  dom := dom17
  PosChal := Fin 3 → Fin 6
  sampler := pos17
  order := order17
  checkMode := .direct
  CheckChal := F17
  checkArity := 3
  checkBatch := BatchSchedule.power F17 3
  terminalMode := .direct

/-- Working rows have room for the affine shift even with full committed rows. -/
theorem complete : CloseComplete stage 2 where
  encoding := ⟨ProductEncoding.monomial dom17 2, rfl, rfl,
    FoldingRound.affine_complete _ _ (MulX.monomial_spec dom17)⟩
  headroom := by decide
  arity h := by cases h

/-- The committed rows are the polynomials `X` and `0`. -/
def message : Fin (2 ^ (1 + 1)) → F17 := ![0, 0, 1, 0]

/-- The oracle encodes only the two original entries per row. -/
def word : (wordSlot F17 D6.carrier 1).bundle.Data := C1.interleavedWord 1 message

/-- The working fold with challenge `(0, 1)` multiplies the even polynomial by `X`. -/
def folded : Fin (2 ^ 2) → F17 :=
  stage.R.foldMessage (j := 0) ⟨⟩ (0, 1) (stage.pad message)

/-- Keep the round message and challenges fixed and vary only the last coefficient. -/
def transcript (high : F17) : OracleTranscript (closeSpec stage) :=
  let msg := stage.R.honestMsg (j := 0) ⟨⟩ (stage.initial .zero).weight (stage.pad message)
  ⟨⟨⟩, msg, (0, 1), ![folded 0, folded 1, high], (fun _ => 0), ⟨⟩⟩

/-- The verifier checks the working polynomial before returning the low coefficients. -/
def accepts (high : F17) : Bool :=
  ((closeStage stage .zero).eval word (transcript high)).1.all (·.holds)

/-- info: ([0, 0, 1, 0], true, false) -/
#guard_msgs in
#eval (List.ofFn folded, accepts (folded 2), accepts 0)

/-- Parameters for recovering the committed rows from the transmitted coefficients. -/
def bounds : CloseBounds stage 5 where
  E := ProductEncoding.monomial dom17 2
  d := 3
  foldList _ := 1

/-- info: [0, 0, 1, 0] -/
#guard_msgs in
#eval List.ofFn (closeExtract stage bounds [0, 1] (.zero, word) (transcript (folded 2)) ())

/--
info: 'Whir.encoding_extend_self' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.encoding_extend_self

/--
info: 'Whir.CloseSpec.initial_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.CloseSpec.initial_iff

/--
info: 'Whir.CloseSpec.correct_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.CloseSpec.correct_iff

/--
info: 'Whir.close_trim_word' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.close_trim_word

/--
info: 'Whir.closeStage_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.closeStage_knowledgeTerminal

/--
info: 'WhirProtocolTest.AffineClose.complete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirProtocolTest.AffineClose.complete

/--
info: 'Whir.extendZero_last' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.extendZero_last

/--
info: 'Whir.extendZero_rows_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.extendZero_rows_restrict

end WhirProtocolTest.AffineClose
