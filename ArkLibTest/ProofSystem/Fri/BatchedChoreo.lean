/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.ProofSystem.Fri.Choreo.Batched.Completeness
import ArkLib.ProofSystem.Fri.Choreo.Batched.Soundness
import Mathlib.Algebra.Field.ZMod
import VCVio.OracleComp.RunIO

/-!
# Executable tests for batched FRI

The fixture is the FRI fixture of `ArkLibTest.ProofSystem.Fri.Choreo`: `ZMod 17`, the eight-point
coset `3 * ⟨2⟩`, two binary folds and final degree bound `1`. Batched FRI runs on two words, the
evaluations of `X ^ 3 + 2 * X + 5` and of `X ^ 2 + 1`, with the generator `x ↦ ![1, x]`.

1. The batching round, run on its own with the seed `3`, outputs the combined word and the
   combined polynomial, and the combined word agrees with the combined polynomial.
2. The whole composed reduction, `(batchedProvers …).reduction` run with
   `batchedChain.challengeImpl` and uniform challenges, accepts the honest words with eight queries
   and with none.
3. Runs that the verifier rejects. Every uniform sample is replaced by the constant `3`, so the
   runs are deterministic: the seed and the fold challenges are `3`, and every query position is
   `3`. A second word changed at the point `domain 3`, with the honest polynomials, fails the fold
   check at level `0` of the query at position `3`. A second word `x ↦ x ^ 4`, with the witness
   `X ^ 4`, fails the degree check of the final fold even with no queries.
4. A read-count canary: one query to the exported word `0`, the combined word, makes two reads of
   the input words, and one query to the exported word `1` makes one read.
5. Axiom guards on the completeness and soundness theorems, and `batchedChain_soundness`
   instantiated on the fixture.
-/

/--
info: 'Fri.Choreo.batchedChain_completeness' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Choreo.batchedChain_completeness

/--
info: 'Fri.Choreo.batchedChain_rbrSoundness' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Choreo.batchedChain_rbrSoundness

/--
info: 'Fri.Choreo.batchedChain_soundness' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Choreo.batchedChain_soundness

namespace Fri.Choreo.BatchedTest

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

/-- The generator `x ↦ ![1, x]`: the combined word is `f 0 + x • f 1`. -/
private def gen : CoreDefinitions.Generator (ZMod 17) (Fin 2) (ZMod 17) := fun x ↦ ![1, x]

/-- The honest polynomials, of degrees `3` and `2`, both below `2 ^ 2 * 1`. -/
private def polys : Fin 2 → CPolynomial (ZMod 17) :=
  ![CPolynomial.X ^ 3 + CPolynomial.C 2 * CPolynomial.X + CPolynomial.C 5,
    CPolynomial.X ^ 2 + CPolynomial.C 1]

/-- The evaluations of the polynomials `ps`. -/
private def words (ps : Fin 2 → CPolynomial (ZMod 17)) : Fin 2 → ZMod 17 → ZMod 17 :=
  fun i x ↦ (ps i).eval x

/-- The honest words with the second word changed at the domain point `domain 3`. The query at
position `3` reads that point at level `0`. -/
private def changedWords : Fin 2 → ZMod 17 → ZMod 17 := fun i x ↦
  if i = 1 ∧ x = domain 3 then words polys i x + 1 else words polys i x

/-- The private coins of the honest prover. The provers flip none. -/
private def noCoins : QueryImpl unifSpec Id where
  toFun n := pure ⟨0, Nat.succ_pos n⟩

/-- Coins that are always `3` (reduced into the range of the query), which make every uniform
challenge deterministic. -/
private def threeCoins : QueryImpl unifSpec Id where
  toFun n := pure ⟨3 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- The seed `x` of the batching round. -/
private def batchChallenge (x : ZMod 17) :
    QueryImpl (challengeSpec oracleRoles (batchProtocol (ZMod 17))) Id where
  toFun
  | ⟨.inl _, _⟩ => pure x
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

/-- The honest run of the batching round on its own, with the seed `3`. -/
private def batchRun :=
  Id.run (simulateQ (noCoins + batchChallenge 3)
    ((Choreo.oracleReduction (batchRound gen)).runOutcome () (words polys) polys))

/-! ### The batching round -/

-- The batching round accepts. Its output word is `f 0 + 3 • f 1` at every point, and it agrees with
-- the combined polynomial `p 0 + 3 • p 1`, of degree `3`.
/-- info: (true, true, true, 3) -/
#guard_msgs in
#eval
  let points : List (ZMod 17) := (List.finRange 17).map fun i ↦ (i.val : ZMod 17)
  (batchRun.2.2.isSome,
    points.all fun y ↦ batchRun.2.1.1.2 0 y == words polys 0 y + 3 * words polys 1 y,
    points.all fun y ↦ batchRun.2.1.1.2 0 y == batchRun.2.1.2.eval y,
    batchRun.2.1.2.natDegree)

/-! ### The composed reduction -/

/-- Uniform challenges in `ZMod 17 = Fin 17`. -/
private instance : SampleableType (ZMod 17) := inferInstanceAs (SampleableType (Fin 17))

/-- Batched FRI with `l` queries. -/
private def bfri (l : ℕ) := batchedChain domain schedule scheduleFits 1 l gen

/-- The whole reduction with `l` queries, from the words `ws` and the witness `ps`, with every
challenge drawn by `(bfri l).chain.challengeImpl`. -/
private def batchedOutcome (l : ℕ) (ws : Fin 2 → ZMod 17 → ZMod 17)
    (ps : Fin 2 → CPolynomial (ZMod 17)) :=
  simulateQ (bfri l).chain.challengeImpl
    (((batchedProvers domain schedule scheduleFits 1 l gen).reduction
      (bfri l).compatibility).runOutcome () ws ps)

/-- Whether the whole reduction accepts, with uniform challenges drawn in `IO`. -/
private def batchedAccepts (l : ℕ) (ws : Fin 2 → ZMod 17 → ZMod 17)
    (ps : Fin 2 → CPolynomial (ZMod 17)) : IO Bool := do
  let outcome ← OracleComp.runIO (batchedOutcome l ws ps)
  pure outcome.2.2.isSome

/-- Whether the whole reduction accepts when every uniform sample is `3`. -/
private def acceptsAtThree (l : ℕ) (ws : Fin 2 → ZMod 17 → ZMod 17)
    (ps : Fin 2 → CPolynomial (ZMod 17)) : Bool :=
  (Id.run (simulateQ threeCoins (batchedOutcome l ws ps))).2.2.isSome

-- The honest words are accepted with eight queries and with none, under uniform challenges.
/-- info: (true, true) -/
#guard_msgs in
#eval do
  return (← batchedAccepts 8 (words polys) polys, ← batchedAccepts 0 (words polys) polys)

/-! ### Rejected runs -/

-- With every sample `3`, the honest words are accepted. The changed second word is rejected by
-- the fold check of the query at position `3`, and accepted with no queries. The second word
-- `x ↦ x ^ 4` with the witness `X ^ 4` folds, with the seed `3`, to a final polynomial of degree
-- `1`, which the degree check rejects with eight queries and with none.
/-- info: (true, false, true, false, false) -/
#guard_msgs in
#eval
  (acceptsAtThree 8 (words polys) polys, acceptsAtThree 8 changedWords polys,
    acceptsAtThree 0 changedWords polys,
    acceptsAtThree 8 (words ![polys 0, CPolynomial.X ^ 4]) ![polys 0, CPolynomial.X ^ 4],
    acceptsAtThree 0 (words ![polys 0, CPolynomial.X ^ 4]) ![polys 0, CPolynomial.X ^ 4])

/-! ### Read counts of the composed verifier -/

/-- Answer the queries of a bundle from `data` and count them. -/
private def countingAnswer {B : OracleBundle} (data : B.Data) : QueryImpl B.spec (StateM ℕ) where
  toFun q := do
    modify (· + 1)
    pure (B.answer data q)

/-- The canary for the composed verifier with one query, on the honest run with every sample `3`.
For `j = 0` and `j = 1`, whether one query `(j, domain 5)` to the exported history returns the
word value, with the number of reads of the input words. -/
private def readCounts : (Bool × ℕ) × (Bool × ℕ) :=
  let outcome := Id.run (simulateQ threeCoins (batchedOutcome 1 (words polys) polys))
  let v := toView (bfri 1).chain.protocol outcome.1
  let data : (pathBundle (historySlot (ZMod 17) 1).bundle (bfri 1).chain.protocol v.path).Data :=
    (words polys, viewMessages (bfri 1).chain.protocol outcome.1)
  let read (j : Fin 2) :=
    let r := ((simulateQ (countingAnswer data)
      (((bfri 1).verifier.outputMap () v).impl (j, domain 5))).run 0 : Id _)
    let value : ZMod 17 := r.1
    (value == ((bfri 1).verifier.outputMap () v).f data j (domain 5), r.2)
  (read 0, read 1)

-- A query to the combined word reads both input words once. A query to the committed word reads
-- it once. No stage reruns a query program for either.
/-- info: ((true, 2), true, 1) -/
#guard_msgs in
#eval readCounts

/-! ### Soundness -/

open scoped ENNReal NNReal in
/-- Soundness of the composed verifier of the fixture with two queries, for pairs of words that
are not jointly `1 / 2`-close to the code of degree below `2 ^ 2 * 1`, with radius `θ = 1 / 4`. -/
example : (bfri 2).verifier.soundness (.ofStateless ⟨(bfri 2).chain.draw⟩)
    (batchedProximityLanguage domain schedule 1 (1 / 2)) Set.univ
    (ProximityGap.caError gen
        ((ReedSolomon.code domain (2 ^ (∑ j, (schedule j : ℕ)) * 1) :
          Submodule (ZMod 17) (Fin (2 ^ 3) → ZMod 17)) : Set (Fin (2 ^ 3) → ZMod 17))
        (1 / 2) (1 / 2) +
      ∑ j, (foldingError (ω := domain) schedule 1 (1 / 4) j : ℝ≥0∞) +
      ENNReal.ofReal (1 - min (1 / 4) (((1 / 2 : ℝ≥0)) : ℝ)) ^ 2) :=
  batchedChain_soundness domain schedule scheduleFits 1 2 gen (1 / 4) (1 / 2)

end Fri.Choreo.BatchedTest
