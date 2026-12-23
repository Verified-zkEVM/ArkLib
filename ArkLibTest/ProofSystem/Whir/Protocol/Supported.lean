/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.Protocol.SupportedProgram
import ArkLib.ProofSystem.Whir.FoldingRound.Affine
import Mathlib.Algebra.Field.ZMod

/-!
# WHIR extraction under row support constraints

Tests of `ArkLib.ProofSystem.Whir.Protocol.SupportedFold` and
`ArkLib.ProofSystem.Whir.Protocol.SupportedProgram`. The even row is the monomial
`X` and the odd row is zero. Multiplication by `X` recovers the required `X²` exactly
when the search permits a linear input row.

## References

* `ArkLib.ProofSystem.Whir.FoldingRound.Affine` supplies the positive-growth fold.
-/

namespace WhirProtocolTest.Supported

open Whir Interactive Interactive.Choreo OracleComp

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

-- Three points each require two factor lookups, four additions and eight multiplications: four
-- for the bit factors and one for each of the four products of two factors.
/-- info: ([3, 11, 13, 8], 6, 12, 24) -/
#guard_msgs in
#eval
  let dom : Fin 3 ↪ ZMod 17 := ⟨fun i => i.val, by decide⟩
  let E := ProductEncoding.powMultilinear dom 2
  let (W, cost) := CompPoly.profileArithmetic (CandidateSearch.weightTableProgram E)
  (List.ofFn (W.val 2), cost .metadata, cost .add, cost .mul)

-- Four sample points supply a square matrix and two right-hand sides.
/-- info: (16, 8) -/
#guard_msgs in
#eval
  let read := fun n => CompPoly.profileArithmetic
    (CandidateSearch.readMatrix (fun i : Fin n => fun k : Fin 4 => (i.val + k.val : ZMod 17)))
  ((read 4).2 .metadata, (read 2).2 .metadata)

/-- Decode the monomial at width `D` in a four-coefficient buffer. -/
def recover (D : ℕ) : List (ZMod 17) :=
  let dom : Fin 17 ↪ ZMod 17 := ⟨fun i => i.val, by decide⟩
  let E := ProductEncoding.monomial dom 2
  let R := (FoldingRound.affine (ZMod 17) (Fin 17) 2 (MulX.monomial _ _)).withSupport E
    (fun j => if j = 0 then 3 else D)
  let tr : OracleTranscript (foldRoundSpec R) := ⟨⟨⟩, ⟨0, 0, 0, 0⟩, (0, 1), ⟨⟩⟩
  List.ofFn (supportedRoundExtract R E 0 17 D (fun x => ![dom x, 0]) tr ![0, 0, 1, 0])

/-- info: [0, 0, 1, 0, 0, 0, 0, 0] -/
#guard_msgs in
#eval recover 2

/-- info: [0, 0, 0, 0, 0, 0, 0, 0] -/
#guard_msgs in
#eval recover 1

-- Corrupt one of the first five columns while preserving its fold. All five trials run
-- four pivots each. Only the trial discarding the corruption recovers the supported rows.
-- The level builds the weight table before the round, so the round charges no factor lookup.
-- The 880 ticks cover 5 * 24 input reads and 20 * 38 solver steps.
-- The solver budget charges one inversion and 38 ticks per pivot, so the inversion and metadata
-- budgets are exact here.
/-- info: ([0, 0, 1, 0, 0, 0, 0, 0], 20, 20, 880, 880) -/
#guard_msgs in
#eval
  let dom : Fin 17 ↪ ZMod 17 := ⟨fun i => i.val, by decide⟩
  let E := ProductEncoding.monomial dom 2
  let R := FoldingRound.affine (ZMod 17) (Fin 17) 2 (MulX.monomial _ _)
  let f := fun i => if i = 2 then ![dom i + 1, -dom i] else ![dom i, 0]
  let p := CandidateSearch.supportedProgram (j := 0) f 17 R E ⟨⟩ (0, 1) 2
  let W : CandidateSearch.Weights E := ⟨_, rfl⟩
  let v := p.program.view (W, ![0, 0, 1, 0])
  let result := (simulateQ ((p.program.queryImpl v).withAddCost p.program.cost)
    (p.program.program v)).runAdd
  (List.ofFn result.1.2, result.2 .inv, p.budget .inv, result.2 .metadata, p.budget .metadata)

/-- Two rounds of a level share one weight table. -/
example (loss d c : ℕ) (b : Bool) :
    foldExtractCost loss d c b 2 = d • CandidateSearch.weightRowCost c +
      (CandidateSearch.roundCost loss d 0 c b + CandidateSearch.roundCost loss d 1 c b) := by
  simp [foldExtractCost, foldSearchCost]

end WhirProtocolTest.Supported

/--
info: 'Whir.CandidateSearch.decode_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.CandidateSearch.decode_bound

/--
info: 'Whir.FoldingRound.withSupport_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.FoldingRound.withSupport_lift

/--
info: 'Whir.FoldingRound.SupportedLift.full' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.FoldingRound.SupportedLift.full

/--
info: 'Whir.supportedRoundExtract_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.supportedRoundExtract_spec

/--
info: 'Whir.supportedLoop_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.supportedLoop_lift

/--
info: 'Whir.supportedLoop_word' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.supportedLoop_word

/--
info: 'Whir.supportedLoopExtractProgram_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Whir.supportedLoopExtractProgram_budget

/--
info: 'Whir.supportedRound_knowledgeTerminal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.supportedRound_knowledgeTerminal

/--
info: 'Whir.CandidateSearch.roundCost_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.CandidateSearch.roundCost_le

/--
info: 'Whir.supportedLoopTableProgram_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.supportedLoopTableProgram_budget

/--
info: 'Whir.foldLoopTableProgram_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldLoopTableProgram_budget

/--
info: 'Whir.CandidateSearch.weightTableProgram_cost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.CandidateSearch.weightTableProgram_cost

/--
info: 'Whir.CandidateSearch.readMatrix_cost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.CandidateSearch.readMatrix_cost
