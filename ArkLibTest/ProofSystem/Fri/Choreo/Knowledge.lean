/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Choreo.Projection
import ArkLib.ProofSystem.Fri.Choreo.Knowledge
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the FRI extractor and FRI knowledge soundness

The fixture is the one of `ArkLibTest/ProofSystem/Fri/Choreo.lean`: FRI over `ZMod 17` on the
eight-point coset `3 * ⟨2⟩`, with two binary folds, final degree bound `1`, the input polynomial
`p₀ = X ^ 3 + 2 * X + 5` and the fold challenges `5, 7`. The extractor keeps
`2 ^ 2 * 1 = 4` positions. The positions `z` and `z + 4` read the same pair of points at level `0`.

1. On the honest words the extractor keeps the positions `0, 1, 2, 3` and returns `p₀`.
2. With the input word changed at `domain 1`, the positions `1` and `5` fail. The extractor keeps
   `0, 2, 3, 4` and still returns `p₀`.
3. With the input word changed at `domain 0`, `domain 1` and `domain 3`, only the positions `2`
   and `6` pass. The extractor does not fail: it returns the interpolant of the word at these two
   points, of degree less than `2`.
4. `extractPolynomial_spec` and `fri_rbrKnowledgeSoundness` depend only on the standard axioms, and
   `fri_rbrKnowledgeSoundness` instantiates on the fixture with two queries, `θ = 1 / 4` and
   `δ = 1 / 2`.
-/

/--
info: 'Fri.Choreo.extractPolynomial_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Choreo.extractPolynomial_spec

/--
info: 'Fri.Choreo.fri_rbrKnowledgeSoundness' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Choreo.fri_rbrKnowledgeSoundness

namespace Fri.Choreo.KnowledgeTest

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
    QueryImpl (challengeSpec oracleRoles (foldProtocol (ZMod 17))) Id where
  toFun
  | ⟨.inl _, _⟩ => pure β
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, c⟩⟩, _⟩ => nomatch c

/-- The challenge `β` of the final fold. -/
private def finalChallenge (β : ZMod 17) :
    QueryImpl (challengeSpec oracleRoles (finalProtocol (ZMod 17))) Id where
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

/-! ### Knowledge soundness on the fixture -/

/-- Uniform challenges in `ZMod 17 = Fin 17`. -/
private instance : SampleableType (ZMod 17) := inferInstanceAs (SampleableType (Fin 17))

/-- Round-by-round knowledge soundness of the verifier of `fri` on the fixture, with two queries,
`θ = 1 / 4` and `δ = 1 / 2`, and the output relation `True`. -/
example :
    (Choreo.oracleVerifier (fri domain schedule scheduleFits 1 2)).rbrKnowledgeSoundnessOfNodes
      (proximityRelation domain schedule 1 (1 / 2)) (fun _ _ _ (_ : Unit) => True)
      ⟨uniformDraw (friProtocol (ZMod 17) 3 1 2)⟩
      (friRbrError domain schedule 1 2 (1 / 4) (1 / 2)) :=
  fri_rbrKnowledgeSoundness domain schedule scheduleFits 1 2 (1 / 4) (1 / 2) _

end Fri.Choreo.KnowledgeTest
