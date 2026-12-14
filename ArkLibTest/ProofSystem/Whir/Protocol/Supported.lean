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
/-- info: ([0, 0, 1, 0, 0, 0, 0, 0], 20, 1940) -/
#guard_msgs in
#eval
  let dom : Fin 17 ↪ ZMod 17 := ⟨fun i => i.val, by decide⟩
  let E := ProductEncoding.monomial dom 2
  let R := FoldingRound.affine (ZMod 17) (Fin 17) 2 (MulX.monomial _ _)
  let f := fun i => if i = 2 then ![dom i + 1, -dom i] else ![dom i, 0]
  let p := CandidateSearch.supportedProgram (j := 0) f 17 R E ⟨⟩ (0, 1) 2
  let v := p.program.view ![0, 0, 1, 0]
  let result := (simulateQ ((p.program.queryImpl v).withAddCost p.program.cost)
    (p.program.program v)).runAdd
  (List.ofFn result.1, result.2 .inv, p.budget .inv)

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
