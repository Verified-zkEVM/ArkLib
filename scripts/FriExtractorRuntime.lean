/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
import ArkLib.Interactive.Choreo.Projection
import ArkLib.ProofSystem.Fri.ExtractionCost
import ArkLib.ProofSystem.Fri.MeasuredKnowledgeSoundness
import ArkLib.ToCompPoly.Univariate.ArithmeticEvaluation
import ArkLib.ToCompPoly.Univariate.ArithmeticNodalInterpolation
import ArkLib.ToCompPoly.Univariate.ArithmeticPolynomial
import Mathlib.Algebra.Field.ZMod

/-!
# Compiled FRI extractor checks

This executable runs the FRI extractor of `ArkLib.ProofSystem.Fri.Extraction` as compiled code
and checks its results and its instruction counts on concrete inputs.

* **Arithmetic.** Corner cases of the measured arithmetic of `ArkLib.ToCompPoly`: raw
  convolution, evaluation, Lagrange and nodal interpolation, and trimming, with their exact
  instruction counts.
* **The extractor.** FRI over `ZMod 17` on the eight-point coset `3 * ⟨2⟩`, with two binary
  folds, final degree bound `1`, the input polynomial `p₀ = X ^ 3 + 2 * X + 5` and the fold
  challenges `5, 7`. The honest prover computes the words. The checks run the extractor program
  `extractProgram` on the honest words and on words with changed positions, compare its result
  with `extractPolynomial`, and check that its charge fits the budget `extractCostBound` at every
  kind of instruction. They also run the packaged program `extractBudgetedProgram` and the
  straight-line extractor `friStraightLineProgram` of the knowledge soundness theorem
  `fri_nonAdaptiveKnowledgeSoundnessWithResources_le`.

The executable prints one line per check, and the charges and the budget of the extractor runs.
-/

namespace FriExtractorRuntime

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp Fri

abbrev F := ZMod 17

instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Fail the executable when a delayed assertion is false. -/
def check (label : String) (ok : Unit → Bool) : IO Unit := do
  unless ok () do throw (IO.userError s!"FRI extractor runtime check failed: {label}")
  IO.println s!"ok: {label}"

/-- Coordinate order: add, subtract, multiply, invert, compare, coefficient, node, value,
then metadata. -/
def arithmeticKinds : List ArithmeticCostKind :=
  [.add, .sub, .mul, .inv, .eq, .coefficientRead, .nodeRead, .valueRead, .metadata]

/-- The counts of `cost` in the order of `arithmeticKinds`. -/
def arithmeticCounts (cost : ArithmeticCost) : List ℕ :=
  arithmeticKinds.map cost

/-- Every coordinate of `cost` is at most the matching coordinate of `bound`. -/
def withinArithmeticBound (cost bound : ArithmeticCost) : Bool :=
  arithmeticKinds.all fun kind ↦ cost kind ≤ bound kind

/-! ### Arithmetic -/

/-- Check raw convolution charges, interpolation, and data-dependent trimming. -/
def arithmeticChecks : IO Unit := do
  let rightEmpty := profileArithmetic (Arithmetic.mulRaw (#[3, 4] : Array F) #[])
  check "raw convolution preserves padding with an empty right factor" fun _ ↦
    rightEmpty.1.val == #[0] &&
    arithmeticCounts rightEmpty.2 == [0, 0, 0, 0, 0, 0, 0, 0, 2]
  let leftEmpty := profileArithmetic (Arithmetic.mulRaw (#[] : Array F) #[3, 4])
  check "empty raw left has one terminal tick" fun _ ↦
    leftEmpty.1.val.isEmpty &&
    arithmeticCounts leftEmpty.2 == [0, 0, 0, 0, 0, 0, 0, 0, 1]
  let rightShort := profileArithmetic (Arithmetic.mulRaw ((Array.replicate 15 (2 : F)).push 0) #[3])
  check "short right factor charges each stored coefficient pair" fun _ ↦
    rightShort.1.val == (Array.replicate 15 (6 : F)).push 0 &&
    arithmeticCounts rightShort.2 == [16, 0, 16, 0, 0, 32, 0, 0, 33]
  let emptyEval := profileArithmetic (Arithmetic.evalRaw (#[] : Array F) 3)
  check "empty power sum has one terminal tick" fun _ ↦
    emptyEval.1.val == 0 &&
    arithmeticCounts emptyEval.2 == [0, 0, 0, 0, 0, 0, 0, 0, 1]
  let emptyInterp := profileArithmetic (Arithmetic.interpolate (#[] : Array F) #[] 0)
  check "empty interpolation has two terminal ticks" fun _ ↦
    emptyInterp.1.val.val.isEmpty &&
    arithmeticCounts emptyInterp.2 == [0, 0, 0, 0, 0, 0, 0, 0, 2]
  let zeroInterp := profileArithmetic (Arithmetic.interpolate (#[3] : Array F) #[0] 1)
  check "zero sample retains raw singleton scalar before trimming" fun _ ↦
    zeroInterp.1.val.val.isEmpty &&
    arithmeticCounts zeroInterp.2 == [2, 0, 1, 0, 2, 6, 0, 1, 11]
  let collide := profileArithmetic (Arithmetic.interpolate (#[3, 3] : Array F) #[0, 0] 2)
  check "colliding nodes still request every inverse" fun _ ↦ collide.2 .inv == 2
  let nodal := profileArithmetic
    (Arithmetic.interpolateNodal (#[0, 1, 3, 5] : Array F) #[5, 6, 8, 10] 4)
  check "nodal interpolation recovers a linear polynomial within its proved budget" fun _ ↦
    nodal.1.val.val == #[5, 1] &&
    withinArithmeticBound nodal.2 (Arithmetic.nodalInterpolationProfileBound 4)
  let fewNodes := profileArithmetic
    (Arithmetic.interpolateNodal (#[0, 1, 3] : Array F) #[5, 6, 8] 3)
  check "nodal interpolation below four nodes recovers the polynomial within its budget" fun _ ↦
    fewNodes.1.val.val == #[5, 1] &&
    withinArithmeticBound fewNodes.2 (Arithmetic.nodalInterpolationProfileBound 3)
  let repeatedNodes : Array F := #[3, 3, -3]
  let repeatedValues : Array F := #[1, 0, 5]
  let lagrange := profileArithmetic (Arithmetic.interpolate repeatedNodes repeatedValues 4)
  let repeated := profileArithmetic (Arithmetic.interpolateNodal repeatedNodes repeatedValues 4)
  check "nodal interpolation preserves repeated nodes and defaulted reads" fun _ ↦
    repeated.1.val.val == lagrange.1.val.val &&
    withinArithmeticBound repeated.2 (Arithmetic.nodalInterpolationProfileBound 4)
  let zeros := profileArithmetic (Arithmetic.trimRaw (#[0, 0, 0] : Array F))
  let stop := profileArithmetic (Arithmetic.trimRaw (#[0, 0, 3] : Array F))
  check "trim counts zero scans and stops at a nonzero last coefficient" fun _ ↦
    zeros.1.val.isEmpty && stop.1.val == #[0, 0, 3] &&
    arithmeticCounts zeros.2 == [0, 0, 0, 0, 3, 3, 0, 0, 4] &&
    arithmeticCounts stop.2 == [0, 0, 0, 0, 1, 1, 0, 0, 1]

/-! ### The FRI fixture -/

/-- A generator of the eight-element subgroup of `(ZMod 17)ˣ`. -/
def root : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩

/-- The eight-point coset `3 * {2 ^ i}` of `ZMod 17`. -/
def domain : SmoothCosetFftDomain 3 F where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := ⟨3, 6, by decide, by decide⟩

/-- Two binary folds: one fold round and the final fold. -/
def schedule : Fin 2 → ℕ+ := fun _ ↦ 1

/-- The two folds fit in the eight-point domain. -/
theorem scheduleFits : ∑ j, (schedule j : ℕ) ≤ 3 := by decide

/-- The honest input polynomial, of degree `3 < 2 ^ 2 * 1`. -/
def p₀ : CPolynomial F :=
  CPolynomial.X ^ 3 + CPolynomial.C 2 * CPolynomial.X + CPolynomial.C 5

/-- The input word: the evaluations of `p₀`. -/
def word₀ : Fin 1 → F → F := fun _ x ↦ p₀.eval x

/-- The private coins of the honest prover. The FRI provers flip none. -/
def noCoins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.succ_pos n⟩

/-- The challenge `β` of a fold round. -/
def foldChallenge (β : F) : QueryImpl (challengeSpec oracleRoles (foldProtocolSpec F)) Id where
  toFun
  | ⟨.inl _, _⟩ => pure β
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

/-- The challenge `β` of the final fold. -/
def finalChallenge (β : F) : QueryImpl (challengeSpec oracleRoles (finalProtocolSpec F)) Id where
  toFun
  | ⟨.inl _, _⟩ => pure β
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

/-- The honest run of fold round `0` with challenge `5`. -/
def foldRun :=
  Id.run (simulateQ (noCoins + foldChallenge 5)
    ((Choreo.oracleReduction (foldRound schedule (0 : Fin 1))).runOutcome Fin.elim0 word₀ p₀))

/-- The honest run of the final fold with challenge `7`, from the output of `foldRun`. -/
def finalRun :=
  Id.run (simulateQ (noCoins + finalChallenge 7)
    ((Choreo.oracleReduction (finalFold schedule 1)).runOutcome foldRun.2.1.1.1
      foldRun.2.1.1.2 foldRun.2.1.2))

/-- The honest statement after the final fold: the challenges `5, 7` and the final polynomial. -/
def finalStmt : FinalStatement F 1 := finalRun.2.1.1.1

/-- The honest words after the final fold. -/
def finalWords : Fin 2 → F → F := finalRun.2.1.1.2

/-- The honest words with the input word changed by `1` at the points `domain i` for `i ∈ S`. -/
def changedAt (S : List (Fin (2 ^ 3))) : Fin 2 → F → F := fun j x ↦
  if j = 0 ∧ S.any (fun i ↦ x == domain i) then finalWords j x + 1 else finalWords j x

/-- The honest words with the folded word changed by `1` everywhere: every fold check at level
`0` fails. -/
def foldedShifted : Fin 2 → F → F := fun j x ↦
  if j = 1 then finalWords j x + 1 else finalWords j x

/-- The selected positions, from the words `w`. -/
def selected (w : Fin 2 → F → F) : List ℕ :=
  (selectedPositions domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2).map Fin.val

/-- The extracted polynomial, from the words `w`. -/
def extract (w : Fin 2 → F → F) : CPolynomial F :=
  extractPolynomial domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2

/-- The extractor program on the words `w`: its result and its charge. -/
def extractRun (w : Fin 2 → F → F) : CPolynomial F × ArithmeticCost :=
  let r := profileArithmetic
    (extractProgram domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2)
  (r.1.val, r.2)

/-- The budget: `extractCostBound` for a final polynomial of at most one coefficient. -/
def budget : ArithmeticCost := extractCostBound 3 schedule 1 1

/-- The charge of a measured program on the input `i`: the charge of the path its answers pick. -/
def runCharge {I R : Type} (M : PFunctor.FreeM.MeasuredProgram I R ArithmeticCost) (i : I) :
    ArithmeticCost :=
  PFunctor.FreeM.Path.charge M.cost (M.program (M.view i))
    (PFunctor.FreeM.Path.ofHandler (M.answer (M.view i)) _)

/-- A transcript of `fri` with two queries: the challenges `5, 7`, the folded word `g`, the final
polynomial `q` and the query positions `zs`. -/
def friTranscript (g : F → F) (q : CPolynomial F) (zs : Fin 2 → Fin (2 ^ 3)) :
    OracleTranscript (friProtocolSpec F 3 1 2) :=
  ⟨(5 : F), ⟨g, ⟨(7 : F), ⟨q, ⟨zs, ⟨⟩⟩⟩⟩⟩⟩

/-- The input of `fri` with the input word `v`. -/
def friInput (v : F → F) : (Fin 0 → F) × (historySlot F 0).bundle.Data :=
  (Fin.elim0, fun _ => v)

/-- The program of the straight-line extractor of `fri` with two queries, at the input word `v`
and the transcript `tr`. -/
def straightLine (v : F → F) (tr : OracleTranscript (friProtocolSpec F 3 1 2)) :=
  friStraightLineProgram domain schedule scheduleFits 1 2 0 0 (DecodedWit := Unit)
    (friInput v) tr

/-- Run the extractor on the fixture and check its results and charges. -/
def extractorChecks : IO Unit := do
  IO.println s!"budget extractCostBound 3 schedule 1 1: {arithmeticCounts budget}"
  check "the honest final polynomial has one coefficient" fun _ ↦ finalStmt.2.val.size == 1
  check "honest words: the extractor keeps positions 0, 1, 2, 3 and returns p₀" fun _ ↦
    selected finalWords == [0, 1, 2, 3] && extract finalWords == p₀
  check "input word changed at domain 1: the extractor keeps 0, 2, 3, 4 and returns p₀" fun _ ↦
    selected (changedAt [1]) == [0, 2, 3, 4] && extract (changedAt [1]) == p₀
  let few := changedAt [0, 1, 3]
  check "input word changed at domain 0, 1, 3: the extractor interpolates at 2 and 6" fun _ ↦
    selected few == [2, 6] && (extract few).natDegree == 1 &&
      [2, 6].all fun i : Fin (2 ^ 3) ↦ (extract few).eval (domain i) == few 0 (domain i)
  check "folded word shifted: no position passes and the extractor returns 0" fun _ ↦
    selected foldedShifted == [] && extract foldedShifted == 0
  for (label, w) in [("honest words", finalWords), ("changed at domain 1", changedAt [1]),
      ("changed at domain 0, 1, 3", few), ("folded word shifted", foldedShifted)] do
    let r := extractRun w
    IO.println s!"extractProgram charge, {label}: {arithmeticCounts r.2}"
    check s!"extractProgram returns extractPolynomial within extractCostBound, {label}" fun _ ↦
      r.1 == extract w && withinArithmeticBound r.2 budget
  check "extractBudgetedProgram returns extractPolynomial on (w, α, q)" fun _ ↦
    (extractBudgetedProgram domain schedule scheduleFits 1 finalStmt.2.val.size).program.run
      ⟨(changedAt [1], finalStmt.1, finalStmt.2), le_rfl⟩ == extract (changedAt [1])
  let honestTr := friTranscript (finalWords 1) finalStmt.2 ![0, 5]
  for (label, v, w) in [("honest input", word₀ 0, finalWords),
      ("input changed at domain 1", changedAt [1] 0, changedAt [1])] do
    let P := straightLine v honestTr
    IO.println s!"friStraightLineProgram charge, {label}: {arithmeticCounts (runCharge P ())}"
    check s!"friStraightLineProgram returns some p₀ with the charge of extractProgram, {label}"
      fun _ ↦ P.run () == some p₀ &&
        arithmeticCounts (runCharge P ()) == arithmeticCounts (extractRun w).2 &&
        withinArithmeticBound (runCharge P ()) budget
  let guardFail := straightLine (word₀ 0) (friTranscript (finalWords 1) CPolynomial.X ![0, 5])
  check "friStraightLineProgram with final polynomial X: guard fails, some 0, no instruction"
    fun _ ↦ guardFail.run () == some 0 &&
      arithmeticCounts (runCharge guardFail ()) == [0, 0, 0, 0, 0, 0, 0, 0, 0]

end FriExtractorRuntime

def main : IO Unit := do
  FriExtractorRuntime.arithmeticChecks
  FriExtractorRuntime.extractorChecks
