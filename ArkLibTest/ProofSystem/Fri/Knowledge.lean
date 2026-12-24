/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa
import ArkLib.Interactive.Choreo.Projection
import ArkLib.ProofSystem.Fri.ExtractionCost
import ArkLib.ProofSystem.Fri.Knowledge
import ArkLib.ProofSystem.Fri.MeasuredKnowledge
import ArkLib.ProofSystem.Fri.MeasuredKnowledgeSoundness
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the FRI extractor and FRI knowledge soundness

The fixture is the one of `ArkLibTest/ProofSystem/Fri/Protocol.lean`: FRI over `ZMod 17` on the
eight-point coset `3 * ⟨2⟩`, with two binary folds, final degree bound `1`, the input polynomial
`p₀ = X ^ 3 + 2 * X + 5` and the fold challenges `5, 7`. The extractor keeps
`2 ^ 2 * 1 = 4` positions. The positions `z` and `z + 4` read the same pair of points at level `0`.

1. On the honest words the extractor keeps the positions `0, 1, 2, 3` and returns `p₀`.
2. With the input word changed at `domain 1`, the positions `1` and `5` fail. The extractor keeps
   `0, 2, 3, 4` and still returns `p₀`.
3. With the input word changed at `domain 0`, `domain 1` and `domain 3`, only the positions `2`
   and `6` pass. The extractor does not fail: it returns the interpolant of the word at these two
   points, of degree less than `2`.
4. The extractor as a measured program (`extractProgram`). On the words of items 1 to 3 it returns
   `extractPolynomial`, and its charge fits the budget `extractCostBound` at every kind of
   instruction. With the change at `domain 1`, the check of position `1` stops at its failing fold
   check at level `0`, and the scan stops after position `4`. The packaged program
   `extractBudgetedProgram` returns `extractPolynomial` on the input `(w, α, q)`.
5. `extractPolynomial_spec`, `fri_rbrKnowledgeSoundness` and the main statements of
   `ExtractionCost.lean` depend only on the standard axioms, and `fri_rbrKnowledgeSoundness`
   instantiates on the fixture with two queries, `θ = 1 / 4` and `δ = 1 / 2`.
6. The input relation is strict. With the input word changed at `domain 1`, the cubic `p₀` is at
   relative distance `1 / 8` from it. It is a witness at `δ = 5 / 16` and not at `δ = 1 / 8`.
7. An error below one. With `θ = 1 / 8`, `δ = 5 / 16` and `l = 8` queries, each fold lies in the
   unique-decoding range of its next code. The [BCIKS20] bound `rs_mcaError_le_of_le_relUDR` gives
   `foldingError 0 ≤ 4 / 17` and `foldingError 1 ≤ 2 / 17`. The query error is `(7 / 8) ^ 8`, and
   the errors along every path sum to less than `0.7` (`sum_challengeNodesOn_friRbrError_le`).
   A direct count of the bad seeds gives `1 / 17` at each fold and a total below `0.462`. That
   count is done by hand, outside Lean.
8. The measured state function of `fri` (`MeasuredKnowledge.lean`), on transcripts with two
   queries. On the honest words, and with the input word changed at `domain 1`, the guard passes:
   the composed extraction program returns the extraction of `friKnowledgeStateFunction`, which is
   `p₀`, it charges exactly the instructions of `extractProgram` on the words of the transcript,
   and the charge fits the budget `extractCostBound 3 schedule 1 1`. With the final polynomial `X`
   the guard fails, and the program returns `0` with no instruction. The main statements of
   `MeasuredKnowledge.lean` depend only on the standard axioms.
9. Knowledge soundness with a measured extractor (`MeasuredKnowledgeSoundness.lean`). The program
   `friStraightLineProgram` of the straight-line extractor returns `some p₀` on the transcripts of
   item 8 whose guard passes, charges exactly the instructions of `extractProgram` there, and
   fits the budget `extractCostBound 3 schedule 1 1`. When the guard fails it returns `some 0`
   with no instruction. `fri_nonAdaptiveKnowledgeSoundnessWithResources_le` instantiates on the
   fixture at the parameters of item 7, with the closed-form error. Its `mapCost` bounds the sum of
   the prices over all nine kinds, and every arithmetic instruction has total price one. The new
   statements depend only on the standard axioms.
-/

/--
info: 'Fri.extractPolynomial_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.extractPolynomial_spec

/--
info: 'Fri.fri_rbrKnowledgeSoundness' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_rbrKnowledgeSoundness

/--
info: 'Fri.profileArithmetic_extractProgram_fst' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.profileArithmetic_extractProgram_fst

/--
info: 'Fri.profileArithmetic_extractProgram_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.profileArithmetic_extractProgram_le

/--
info: 'Fri.extractCostBound_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.extractCostBound_le

/--
info: 'Fri.extractBudgetedProgram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.extractBudgetedProgram

/--
info: 'Fri.finalRelation_guardedExtract_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.finalRelation_guardedExtract_iff

/--
info: 'Fri.locallyBounded_friKnowledgeStateFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.locallyBounded_friKnowledgeStateFunction

/--
info: 'Fri.friMeasuredStages' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.friMeasuredStages

/--
info: 'Fri.run_friMeasuredStages' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.run_friMeasuredStages

/--
info: 'Fri.programAlong_budget_friMeasuredStages_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.programAlong_budget_friMeasuredStages_le

/--
info: 'Fri.programAlong_budget_friMeasuredStages_le_closedForm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.programAlong_budget_friMeasuredStages_le_closedForm

/--
info: 'Fri.run_friStraightLineProgram' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.run_friStraightLineProgram

/--
info: 'Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources

/--
info: 'Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_nonAdaptiveKnowledgeSoundnessWithResources_le

namespace Fri.KnowledgeTest

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- A generator of the eight-element subgroup of `(ZMod 17)ˣ`. -/
private def root : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩

/-- The eight-point coset `3 * {2 ^ i}` of `ZMod 17`. -/
private def domain : SmoothCosetFftDomain 3 (ZMod 17) where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := ⟨3, 6, by decide, by decide⟩

/-- Two binary folds: one fold round and the final fold. -/
private def schedule : Fin 2 → ℕ+ := fun _ ↦ 1

/-- The two folds fit in the eight-point domain. -/
private theorem scheduleFits : ∑ j, (schedule j : ℕ) ≤ 3 := by decide

/-- The honest input polynomial, of degree `3 < 2 ^ 2 * 1`. -/
private def p₀ : CPolynomial (ZMod 17) :=
  CPolynomial.X ^ 3 + CPolynomial.C 2 * CPolynomial.X + CPolynomial.C 5

/-- The input word: the evaluations of `p₀`. -/
private def word₀ : Fin 1 → ZMod 17 → ZMod 17 := fun _ x ↦ p₀.eval x

/-- The private coins of the honest prover. The FRI provers flip none. -/
private def noCoins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.succ_pos n⟩

/-- The challenge `β` of a fold round. -/
private def foldChallenge (β : ZMod 17) :
    QueryImpl (challengeSpec oracleRoles (foldProtocolSpec (ZMod 17))) Id where
  toFun
  | ⟨.inl _, _⟩ => pure β
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

/-- The challenge `β` of the final fold. -/
private def finalChallenge (β : ZMod 17) :
    QueryImpl (challengeSpec oracleRoles (finalProtocolSpec (ZMod 17))) Id where
  toFun
  | ⟨.inl _, _⟩ => pure β
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

/-- The honest run of fold round `0` with challenge `5`. -/
private def foldRun :=
  Id.run (simulateQ (noCoins + foldChallenge 5)
    ((Choreo.oracleReduction (foldRound schedule (0 : Fin 1))).runOutcome Fin.elim0 word₀ p₀))

/-- The honest run of the final fold with challenge `7`, from the output of `foldRun`. -/
private def finalRun :=
  Id.run (simulateQ (noCoins + finalChallenge 7)
    ((Choreo.oracleReduction (finalFold schedule 1)).runOutcome foldRun.2.1.1.1
      foldRun.2.1.1.2 foldRun.2.1.2))

/-- The honest statement after the final fold: the challenges `5, 7` and the final polynomial. -/
private def finalStmt : FinalStatement (ZMod 17) 1 := finalRun.2.1.1.1

/-- The honest words after the final fold. -/
private def finalWords : Fin 2 → ZMod 17 → ZMod 17 := finalRun.2.1.1.2


/-- The honest words with the input word changed by `1` at the points `domain i` for `i ∈ S`. -/
private def changedAt (S : List (Fin (2 ^ 3))) : Fin 2 → ZMod 17 → ZMod 17 := fun j x ↦
  if j = 0 ∧ S.any (fun i ↦ x == domain i) then finalWords j x + 1 else finalWords j x

/-- The selected positions of the fixture, from the words `w`. -/
private def selected (w : Fin 2 → ZMod 17 → ZMod 17) : List (Fin (2 ^ 3)) :=
  selectedPositions domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2

/-- The extractor of the fixture, from the words `w`. -/
private def extract (w : Fin 2 → ZMod 17 → ZMod 17) : CPolynomial (ZMod 17) :=
  extractPolynomial domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2

/-! ### The honest words and one change -/

-- The extractor keeps the first four passing positions. A change at `domain 1` makes the
-- positions `1` and `5` fail, and the extractor returns `p₀` in both cases.
/-- info: ([0, 1, 2, 3], [0, 2, 3, 4], true, true) -/
#guard_msgs in
#eval (selected finalWords, selected (changedAt [1]), extract finalWords == p₀,
  extract (changedAt [1]) == p₀)

/-! ### Few passing positions -/

-- Changes at `domain 0`, `domain 1` and `domain 3` leave two passing positions. The extractor
-- interpolates at both: the result has degree `1` and agrees with the changed word there.
/-- info: (2, [2, 6], 1, true, false) -/
#guard_msgs in
#eval
  let w := changedAt [0, 1, 3]
  ((acceptingSet domain schedule scheduleFits w finalStmt.1 finalStmt.2).card, selected w,
    (extract w).natDegree,
    [2, 6].all fun i : Fin (2 ^ 3) ↦ (extract w).eval (domain i) == w 0 (domain i),
    extract w == p₀)

/-! ### The extractor as a measured program -/

/-- The kinds of arithmetic instruction, in the order of `ArithmeticCostKind`. -/
private def costKinds : List ArithmeticCostKind :=
  [.add, .sub, .mul, .inv, .eq, .coefficientRead, .nodeRead, .valueRead, .metadata]

/-- The extractor program of the fixture on the words `w`: its result and its charge. -/
private def extractRun (w : Fin 2 → ZMod 17 → ZMod 17) :
    CPolynomial (ZMod 17) × ArithmeticCost :=
  let r := profileArithmetic
    (extractProgram domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2)
  (r.1.val, r.2)

/-- The budget of the fixture: `extractCostBound` for a final polynomial of at most one
coefficient. -/
private def budget : ArithmeticCost := extractCostBound 3 schedule 1 1

/-- The charge of the fold check at the position `z` and the level `i`, on the words `w`. -/
private def foldCheckCharge (w : Fin 2 → ZMod 17 → ZMod 17) (z : Fin (2 ^ 3)) (i : Fin 2) :
    ArithmeticCost :=
  (profileArithmetic
    (foldCheckProgram domain schedule scheduleFits w finalStmt.1 finalStmt.2 z i)).2

/-- The charge of the check of the position `z`, on the words `w`. -/
private def positionCharge (w : Fin 2 → ZMod 17 → ZMod 17) (z : Fin (2 ^ 3)) : ArithmeticCost :=
  (profileArithmetic
    (positionCheckProgram domain schedule scheduleFits w finalStmt.1 finalStmt.2 z)).2

-- The final polynomial of the fixture has one coefficient, and the budget `extractCostBound`
-- with `e = 1` applies.
/-- info: 1 -/
#guard_msgs in
#eval finalStmt.2.val.size

-- On the honest words, with one change and with three changes, the program returns
-- `extractPolynomial`, and its charge fits the budget at every kind of instruction.
/-- info: [(true, true), (true, true), (true, true)] -/
#guard_msgs in
#eval [finalWords, changedAt [1], changedAt [0, 1, 3]].map fun w ↦
  ((extractRun w).1 == extract w, costKinds.all (fun kind ↦ (extractRun w).2 kind ≤ budget kind))

-- With the change at `domain 1`, position `1` fails its fold check at level `0`. Its check stops
-- there and costs that one fold check, while the check of position `0` costs both fold checks.
-- The scan keeps `0, 2, 3, 4` and stops: it costs the checks of the positions `0, …, 4`.
/-- info: (false, true, true, true) -/
#guard_msgs in
#eval
  let w := changedAt [1]
  (foldConsistent domain schedule scheduleFits w finalStmt.1 finalStmt.2 1 0,
    costKinds.map (positionCharge w 1) == costKinds.map (foldCheckCharge w 1 0),
    costKinds.map (positionCharge w 0) ==
      costKinds.map (foldCheckCharge w 0 0 + foldCheckCharge w 0 1),
    costKinds.map (profileArithmetic
        (scanProgram domain schedule scheduleFits 1 w finalStmt.1 finalStmt.2)).2 ==
      costKinds.map (((List.finRange (2 ^ 3)).take 5).map (positionCharge w)).sum)

-- The packaged program, run on the input `(w, α, q)`, returns `extractPolynomial`.
/-- info: true -/
#guard_msgs in
#eval (extractBudgetedProgram domain schedule scheduleFits 1 finalStmt.2.val.size).program.run
  ⟨(changedAt [1], finalStmt.1, finalStmt.2), le_rfl⟩ == extract (changedAt [1])

/-! ### The measured state function of `fri` -/

/-- The charge of a measured program on the input `i`: the charge of the path its answers pick. -/
private def runCharge {I R : Type} (M : PFunctor.FreeM.MeasuredProgram I R ArithmeticCost)
    (i : I) : ArithmeticCost :=
  PFunctor.FreeM.Path.charge M.cost (M.program (M.view i))
    (PFunctor.FreeM.Path.ofHandler (M.answer (M.view i)) _)

/-- A transcript of `fri` on the fixture with two queries: the challenges `5, 7`, the folded word
`g`, the final polynomial `q` and the query positions `zs`. -/
private def friTranscript (g : ZMod 17 → ZMod 17) (q : CPolynomial (ZMod 17))
    (zs : Fin 2 → Fin (2 ^ 3)) : OracleTranscript (friProtocolSpec (ZMod 17) 3 1 2) :=
  ⟨(5 : ZMod 17), ⟨g, ⟨(7 : ZMod 17), ⟨q, ⟨zs, ⟨⟩⟩⟩⟩⟩⟩

/-- The input of `fri` with the input word `v`. -/
private def friInput (v : ZMod 17 → ZMod 17) :
    (Fin 0 → ZMod 17) × (historySlot (ZMod 17) 0).bundle.Data :=
  (Fin.elim0, fun _ => v)

/-- On the input word `v` and the transcript `tr`: whether the composed extraction program
returns the extraction of `friKnowledgeStateFunction`, its result, and whether its charge fits its
budget and the budget fits `extractCostBound 3 schedule 1 1`, at every kind of instruction. -/
private def measuredRun (θ δ : ℝ) (v : ZMod 17 → ZMod 17)
    (tr : OracleTranscript (friProtocolSpec (ZMod 17) 3 1 2)) :
    Bool × Option (CPolynomial (ZMod 17)) × Bool :=
  let M := (friMeasuredStages domain schedule scheduleFits 1 2 θ δ
    (fun _ (_ : Unit) => True)).programAlong (friInput v) tr
  let r := M.program.run ()
  (r == (friKnowledgeStateFunction domain schedule scheduleFits 1 2 θ δ
      (fun _ (_ : Unit) => True)).extractAlong (friInput v) tr (),
    r,
    costKinds.all fun kind =>
      runCharge M.program () kind ≤ M.budget kind ∧ M.budget kind ≤ budget kind)

/-- The input word changed by `1` at `domain 1`. -/
private def inputChangedAtOne : ZMod 17 → ZMod 17 := changedAt [1] 0

-- On the honest words, and with the input word changed at `domain 1`, the guard passes. The
-- composed program returns the extraction of the state function, which is `p₀`, and its charge
-- fits the budget `extractCostBound 3 schedule 1 1`. The radii `θ` and `δ` enter only the
-- relations, and the runs take them as arguments.
/-- info: [(true, true, true), (true, true, true)] -/
#guard_msgs in
#eval [word₀ 0, inputChangedAtOne].map fun v =>
  let r := measuredRun 0 0 v (friTranscript (finalWords 1) finalStmt.2 ![0, 5])
  (r.1, r.2.1 == some p₀, r.2.2)

-- When the guard passes, the composed program charges exactly the instructions of the extractor
-- program `extractProgram` on the words of the transcript: every other stage is free.
/-- info: [true, true] -/
#guard_msgs in
#eval [(word₀ 0, finalWords), (inputChangedAtOne, changedAt [1])].map fun (v, w) =>
  let M := (friMeasuredStages domain schedule scheduleFits 1 2 0 0
    (fun _ (_ : Unit) => True)).programAlong (friInput v)
      (friTranscript (finalWords 1) finalStmt.2 ![0, 5])
  costKinds.map (runCharge M.program ()) == costKinds.map (extractRun w).2

-- With the final polynomial `X`, which has two coefficients, the guard fails. The composed
-- program returns `0` without any instruction, and that is the extraction of the state function.
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let tr := friTranscript (finalWords 1) CPolynomial.X ![0, 5]
  let r := measuredRun 0 0 (word₀ 0) tr
  let M := (friMeasuredStages domain schedule scheduleFits 1 2 0 0
    (fun _ (_ : Unit) => True)).programAlong (friInput (word₀ 0)) tr
  ((CPolynomial.X : CPolynomial (ZMod 17)).val.size == 2, r.1, r.2.1 == some 0,
    costKinds.all fun kind => runCharge M.program () kind = 0)

/-! ### The straight-line extractor of `fri` -/

/-- The program of the straight-line extractor of `fri` on the fixture with two queries, at the
input word `v` and the transcript `tr`, with the output witness `Unit`. -/
private def straightLine (v : ZMod 17 → ZMod 17)
    (tr : OracleTranscript (friProtocolSpec (ZMod 17) 3 1 2)) :=
  friStraightLineProgram domain schedule scheduleFits 1 2 0 0 (WitOut := fun _ => Unit)
    (friInput v) tr

-- On the honest words, and with the input word changed at `domain 1`, the program of the
-- straight-line extractor returns `some p₀`, and its charge fits the budget
-- `extractCostBound 3 schedule 1 1` of `fri_nonAdaptiveKnowledgeSoundnessWithResources`.
/-- info: [(true, true), (true, true)] -/
#guard_msgs in
#eval [word₀ 0, inputChangedAtOne].map fun v =>
  let P := straightLine v (friTranscript (finalWords 1) finalStmt.2 ![0, 5])
  (P.run () == some p₀, costKinds.all fun kind => runCharge P () kind ≤ budget kind)

-- When the guard passes, the program of the straight-line extractor charges exactly the
-- instructions of `extractProgram` on the words of the transcript: decoding and every other stage
-- are free.
/-- info: [true, true] -/
#guard_msgs in
#eval [(word₀ 0, finalWords), (inputChangedAtOne, changedAt [1])].map fun (v, w) =>
  let P := straightLine v (friTranscript (finalWords 1) finalStmt.2 ![0, 5])
  costKinds.map (runCharge P ()) == costKinds.map (extractRun w).2

-- With the final polynomial `X` the guard fails: the program returns `some 0` with no instruction.
/-- info: (true, true) -/
#guard_msgs in
#eval
  let P := straightLine (word₀ 0) (friTranscript (finalWords 1) CPolynomial.X ![0, 5])
  (P.run () == some 0, costKinds.all fun kind => runCharge P () kind = 0)

/-! ### Knowledge soundness on the fixture -/

/-- Uniform challenges in `ZMod 17 = Fin 17`. -/
private instance : SampleableType (ZMod 17) := inferInstanceAs (SampleableType (Fin 17))

/-- Round-by-round knowledge soundness of the verifier of `fri` on the fixture, with two queries,
`θ = 1 / 4` and `δ = 1 / 2`, and the output relation `True`. -/
example :
    (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 2)).rbrKnowledgeSoundness
      (proximityRelation domain schedule 1 (1 / 2)) (fun _ _ _ (_ : Unit) => True)
      (friRbrError domain schedule 1 2 (1 / 4) (1 / 2)) :=
  fri_rbrKnowledgeSoundness domain schedule scheduleFits 1 2 (1 / 4) (1 / 2) _

/-! ### The boundary of the input relation -/

-- The relation `proximityRelation` asks for relative distance strictly less than `δ`. A word at
-- distance `1 / 8` from `p₀` has `p₀` as a witness at a larger radius, and not at `δ = 1 / 8`.

/-- The input word with its value at `domain 1` changed by `1`. -/
private def oneChange : Fin 1 → ZMod 17 → ZMod 17 := fun _ x ↦
  if x = domain 1 then p₀.eval x + 1 else p₀.eval x

/-- One changed position out of eight: the distance from the cubic `p₀` is `1 / 8`. -/
private theorem relHammingDist_oneChange :
    Code.relHammingDist (fun z ↦ oneChange 0 (domain z)) (fun z ↦ p₀.eval (domain z)) =
      1 / 8 := by
  have h : hammingDist (fun z ↦ oneChange 0 (domain z)) (fun z ↦ p₀.eval (domain z)) = 1 := by
    rw [hammingDist, Finset.card_eq_one]
    refine ⟨1, Finset.ext fun z ↦ ?_⟩
    simp only [oneChange, Finset.mem_singleton]
    by_cases hz : z = 1
    · subst hz
      simp
    · have hne : domain z ≠ domain 1 := fun h ↦ hz (CosetFftDomainClass.injective domain h)
      simp [hne, hz]
  rw [Code.relHammingDist, h, Fintype.card_fin]
  norm_num

/-- The degree of `p₀` is `3 < 2 ^ 2 * 1`. -/
private theorem natDegree_p₀ : p₀.natDegree < 2 ^ (∑ j, (schedule j : ℕ)) * ((1 : ℕ+) : ℕ) := by
  have h : p₀.toPoly = Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X + Polynomial.C 5 := by
    simp [p₀, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly]
  rw [CPolynomial.natDegree_toPoly, h]
  have : (Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X + Polynomial.C 5 :
      Polynomial (ZMod 17)).natDegree ≤ 3 := by compute_degree
  exact this.trans_lt (by simp [schedule])

/-- At radius `5 / 16`, the cubic `p₀` is a witness for the changed word. -/
example : proximityRelation domain schedule 1 (5 / 16) (Fin.elim0, oneChange) p₀ := by
  refine ⟨natDegree_p₀, ?_⟩
  change ((Code.relHammingDist (fun z ↦ oneChange 0 (domain z))
    (fun z ↦ p₀.eval (domain z)) : ℚ≥0) : ℝ) < 5 / 16
  rw [relHammingDist_oneChange]
  norm_num

/-- At radius exactly `1 / 8` the relation is strict, and `p₀` is not a witness. -/
example : ¬ proximityRelation domain schedule 1 (1 / 8) (Fin.elim0, oneChange) p₀ := by
  rintro ⟨-, h⟩
  change ((Code.relHammingDist (fun z ↦ oneChange 0 (domain z))
    (fun z ↦ p₀.eval (domain z)) : ℚ≥0) : ℝ) < 1 / 8 at h
  rw [relHammingDist_oneChange] at h
  norm_num at h

/-! ### An error below one -/

-- The parameters are `θ = 1 / 8`, `δ = 5 / 16` and `l = 8`. At `θ = 1 / 8` the next code of each
-- fold has relative unique-decoding radius `1 / 4 ≥ θ`, and the unique-decoding bound for the
-- affine-line generator applies. The radius `δ = 5 / 16` is half the relative minimum distance
-- `5 / 8` of the initial code, and each word has at most one witness. Far words exist: the word
-- `x ↦ x ^ 4` is at distance exactly `1 / 2` from the code (`ArkLibTest/ProofSystem/Fri`).

open scoped ENNReal NNReal

/-- **A fold error in the unique-decoding range.** If the next domain of fold `i` has `N` points,
the next code has degree bound `D ≤ N`, and `θ = 1 / 8` is at most its relative unique-decoding
radius `(1 - D / N) / 2`, then `foldingError i ≤ N / 17`. The proof uses the [BCIKS20] bound
`rs_mcaError_le_of_le_relUDR` for the affine-line generator, which is the powers generator of
one binary fold. -/
private theorem foldingError_le_of_udr (i : Fin 2) (N D : ℕ)
    (hN : 2 ^ (3 - Fri.foldingPrefix schedule i.castSucc - (schedule i : ℕ)) = N)
    (hD : Fri.foldingDegree schedule 1 i.succ = D) (hDpos : 0 < D) (hDN : D ≤ N)
    (hudr : (1 / 8 : ℝ≥0) ≤ ((1 : ℝ≥0) - D / N) / 2) :
    (foldingError (ω := domain) schedule 1 (1 / 8) i : ℝ≥0∞) ≤ ((N / 17 : ℝ≥0) : ℝ≥0∞) := by
  rw [foldingError, ENNReal.coe_toNNReal (CoreDefinitions.mcaError_ne_top _ _ _)]
  have hgen : CoreDefinitions.univariatePowersGenerator (ZMod 17) (2 ^ (schedule i : ℕ) - 1) =
      CoreDefinitions.AffineLineGenerator (ZMod 17) :=
    CoreDefinitions.univariatePowersGenerator_one_eq_affineLineGenerator
  have hθ : ((1 / 8 : ℝ≥0) : ℝ) = 1 / 8 := by norm_num
  have : NeZero (Fri.foldingDegree schedule 1 i.succ) := ⟨hD ▸ hDpos.ne'⟩
  rw [hgen, ← hθ]
  refine (ProximityGap.rs_mcaError_le_of_le_relUDR (by norm_num) ?_).trans ?_
  · rw [ReedSolomon.relativeUniqueDecodingRadius_RS_eq
      (by rw [Fintype.card_fin, hN, hD]; exact hDN), Fintype.card_fin, hN, hD]
    exact hudr
  · rw [Fintype.card_fin, hN, ZMod.card]
    exact le_rfl

/-- At the two folds of the fixture `D / N = 1 / 2`, and the radius bound is `1 / 4`. -/
private theorem one_eighth_le_udr : (1 / 8 : ℝ≥0) ≤ ((1 : ℝ≥0) - 1 / 2) / 2 := by
  rw [tsub_eq_of_eq_add (by norm_num : (1 : ℝ≥0) = 1 / 2 + 1 / 2), div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num)

/-- `foldingError 0 ≤ 4 / 17`: the first fold maps onto four points, with degree bound `2`. -/
private theorem foldingError_zero_le :
    (foldingError (ω := domain) schedule 1 (1 / 8) 0 : ℝ≥0∞) ≤ ((4 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := foldingError_le_of_udr 0 4 2 (by decide) (by decide) (by norm_num) (by norm_num)
    (by convert one_eighth_le_udr using 3; norm_num)
  simpa using h

/-- `foldingError 1 ≤ 2 / 17`: the final fold maps onto two points, with degree bound `1`. -/
private theorem foldingError_one_le :
    (foldingError (ω := domain) schedule 1 (1 / 8) 1 : ℝ≥0∞) ≤ ((2 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := foldingError_le_of_udr 1 2 1 (by decide) (by decide) (by norm_num) (by norm_num)
    (by convert one_eighth_le_udr using 3; norm_num)
  simpa using h

/-- The query error at `θ = 1 / 8`, `δ = 5 / 16` and `l = 8` is `(7 / 8) ^ 8 < 0.344`. -/
example : ENNReal.ofReal (1 - min (1 / 8 : ℝ) (5 / 16)) ^ 8 = ENNReal.ofReal ((7 / 8) ^ 8) ∧
    ((7 : ℝ) / 8) ^ 8 < 0.344 := by
  refine ⟨?_, by norm_num⟩
  rw [← ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- Round-by-round knowledge soundness of `fri` on the fixture at the parameters of this section:
`θ = 1 / 8`, `δ = 5 / 16` and `l = 8`. -/
example :
    (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 8)).rbrKnowledgeSoundness
      (proximityRelation domain schedule 1 (5 / 16)) (fun _ _ _ (_ : Unit) => True)
      (friRbrError domain schedule 1 8 (1 / 8) (5 / 16)) :=
  fri_rbrKnowledgeSoundness domain schedule scheduleFits 1 8 (1 / 8) (5 / 16) _

/-- **Knowledge soundness with a measured extractor** of `fri` on the fixture at the parameters of
this section, with the closed-form error `foldingError 0 + foldingError 1 + (7 / 8) ^ 8`, for every
output decoder and the output relation `Set.univ`. Every execution path of the extractor's program
costs at most `extractCostBound 3 schedule 1 1`. -/
example {ProverOut WitOut : OracleTranscript (friProtocolSpec (ZMod 17) 3 1 8) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (FinalStatement (ZMod 17) 1)
        (historySlot (ZMod 17) 1).bundle) Unit) :
    OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources
      (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 8))
      (.ofStateless ⟨uniformDraw (friProtocolSpec (ZMod 17) 3 1 8)⟩)
      {z | proximityRelation domain schedule 1 (5 / 16) z.1 z.2} Set.univ D
      (friStraightLineExtractor domain schedule scheduleFits 1 8 (1 / 8) (5 / 16))
      (∑ j, (foldingError (ω := domain) schedule 1 (1 / 8) j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min (1 / 8 : ℝ) (5 / 16)) ^ 8)
      (friStraightLineProgram domain schedule scheduleFits 1 8 (1 / 8) (5 / 16))
      (fun _ _ => extractCostBound 3 schedule 1 1) :=
  fri_nonAdaptiveKnowledgeSoundnessWithResources_le domain schedule scheduleFits 1 8 (1 / 8)
    (5 / 16) Set.univ D

/-- The total of a vector of instruction counts, over all nine kinds. -/
private def totalCost : ArithmeticCost →+ ℕ where
  toFun cost := ∑ kind, cost kind
  map_zero' := by simp
  map_add' _ _ := Finset.sum_add_distrib

private theorem totalCost_monotone : Monotone totalCost := fun a b h =>
  show ∑ kind, a kind ≤ ∑ kind, b kind from Finset.sum_le_sum fun kind _ => h kind

/-- Every arithmetic instruction has total price one. The total of a charge is therefore the number
of arithmetic instructions, and a new instruction with price `0` would fail this check. -/
example {F : Type} (op : ArithmeticOp F) : totalCost (arithmeticCost op) = 1 := by
  change (∑ kind : ArithmeticCostKind, if kind = op.costKind then 1 else 0) = 1
  simp

/-- Change of cost model: the same extractor and error, with the sum of the prices over all nine
kinds bounded by the total of `extractCostBound`. -/
example {ProverOut WitOut : OracleTranscript (friProtocolSpec (ZMod 17) 3 1 8) → Type}
    (D : Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := WitOut) (OracleVerifier.Output (FinalStatement (ZMod 17) 1)
        (historySlot (ZMod 17) 1).bundle) Unit) :
    OracleVerifier.nonAdaptiveKnowledgeSoundnessWithResources
      (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 8))
      (.ofStateless ⟨uniformDraw (friProtocolSpec (ZMod 17) 3 1 8)⟩)
      {z | proximityRelation domain schedule 1 (5 / 16) z.1 z.2} Set.univ D
      (friStraightLineExtractor domain schedule scheduleFits 1 8 (1 / 8) (5 / 16))
      (∑ j, (foldingError (ω := domain) schedule 1 (1 / 8) j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min (1 / 8 : ℝ) (5 / 16)) ^ 8)
      (fun stmt tr => (friStraightLineProgram domain schedule scheduleFits 1 8 (1 / 8) (5 / 16)
        stmt tr).mapCost totalCost)
      (fun _ _ => ∑ kind, extractCostBound 3 schedule 1 1 kind) :=
  (fri_nonAdaptiveKnowledgeSoundnessWithResources_le domain schedule scheduleFits 1 8 (1 / 8)
    (5 / 16) Set.univ D).mapCost totalCost totalCost_monotone

open PFunctor FreeM in
/-- **An error below one.** With `θ = 1 / 8`, `δ = 5 / 16` and `l = 8` queries, the errors
`friRbrError` along every path of `fri` sum to at most `4 / 17 + 2 / 17 + (7 / 8) ^ 8 < 0.7`. -/
example (path : Path (friProtocolSpec (ZMod 17) 3 1 8)) :
    ∑ c ∈ challengeNodesOn oracleRoles (friProtocolSpec (ZMod 17) 3 1 8) path,
      friRbrError domain schedule 1 8 (1 / 8) (5 / 16) c < 7 / 10 := by
  refine (sum_challengeNodesOn_friRbrError_le domain schedule 1 8 (1 / 8) (5 / 16) path).trans_lt
    ?_
  rw [Fin.sum_univ_two]
  refine (add_le_add (add_le_add foldingError_zero_le foldingError_one_le) le_rfl).trans_lt ?_
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal (p := 2 / 17), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_lt_iff_lt_toReal (by positivity)
      (ENNReal.div_lt_top (by simp) (by simp)).ne]
  norm_num

end Fri.KnowledgeTest
