/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.ProofSystem.Fri.Choreo.Completeness
import ArkLib.ProofSystem.Fri.Choreo.Soundness
import Mathlib.Algebra.Field.ZMod
import VCVio.OracleComp.RunIO

/-!
# Executable tests for the FRI `Choreo` scripts

The fixture is FRI over `ZMod 17` on the eight-point coset `3 * ⟨2⟩`, with two binary folds
(`s = ![1, 1]`: one fold round and the final fold), final degree bound `1` and the input
polynomial `X ^ 3 + 2 * X + 5`.

1. Each stage, run with fixed challenges and with each stage's output threaded into the next,
   accepts the honest run, with all eight positions queried.
2. Each of the two fold checks of a query catches a change on its own. A change of the input word
   fails only the check at level `0`, and a change of the revealed polynomial by a constant, which
   keeps its degree below `1`, fails only the check at level `1`.
3. The degree check of the final fold rejects a revealed polynomial of degree `1`.
4. The whole composed reduction, `(provers …).reduction` run with `chain.challengeImpl` and
   uniform challenges, accepts the honest witness with eight queries and with none, and rejects
   `X ^ 4`, of degree `4 ≥ 2 ^ 2 * 1`, even with no queries.
5. A read-count canary for the composed verifier with one query: its decision makes five reads of
   the words, and one query to an exported word makes one read.
6. Soundness: `chain_rbrSoundness` and `chain_soundness` depend only on the standard axioms, and
   `chain_soundness` instantiates on the fixture with two queries, `θ = 1 / 4` and `δ = 1 / 2`.
-/

/--
info: 'Fri.Choreo.chain_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Choreo.chain_completeness

/--
info: 'Fri.Choreo.chain_rbrSoundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Choreo.chain_rbrSoundness

/--
info: 'Fri.Choreo.chain_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.Choreo.chain_soundness

namespace Fri.Choreo.Test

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

/-- The query positions `zs` of the query round. -/
private def queryChallenge {l : ℕ} (zs : Fin l → Fin (2 ^ 3)) :
    QueryImpl (challengeSpec oracleRoles (queryProtocol 3 l)) Id where
  toFun
  | ⟨.inl _, _⟩ => pure zs
  | ⟨.inr ⟨_, c⟩, _⟩ => nomatch c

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

/-- The query round with positions `zs`, on the statement `stmt` and the words `words`. -/
private def queryRun {l : ℕ} (zs : Fin l → Fin (2 ^ 3)) (stmt : FinalStatement (ZMod 17) 1)
    (words : Fin 2 → ZMod 17 → ZMod 17) :=
  Id.run (simulateQ (noCoins + queryChallenge zs)
    ((Choreo.oracleReduction (queryRound domain schedule scheduleFits l)).runOutcome stmt
      words finalRun.2.1.2))

/-- The results of the two fold checks, at levels `0` and `1`, of the query at position `z`, on
the statement `stmt` and the words `words`. -/
private def levelChecks (z : Fin (2 ^ 3)) (stmt : FinalStatement (ZMod 17) 1)
    (words : Fin 2 → ZMod 17 → ZMod 17) : List Bool :=
  (((queryRound domain schedule scheduleFits 1) stmt).eval words ⟨![z], ⟨⟩⟩).1.map
    (·.holds)

/-- All eight positions of the domain. -/
private def allPositions : Fin 8 → Fin (2 ^ 3) := fun z ↦ ⟨z.val, z.isLt.trans_le (by decide)⟩

/-- The honest words with the input word changed at the domain point `domain 1`. The query at
position `1` reads that point at level `0`. -/
private def changedInput : Fin 2 → ZMod 17 → ZMod 17 := fun j x ↦
  if j = 0 ∧ x = domain 1 then finalWords j x + 1 else finalWords j x

/-- The honest statement with the revealed polynomial changed by the constant `1`. The new
polynomial is still constant and passes the degree check of the final fold. -/
private def changedReveal : FinalStatement (ZMod 17) 1 :=
  (finalStmt.1, finalStmt.2 + CPolynomial.C 1)

/-! ### The honest run is accepted -/

-- Every stage accepts, and the two folds leave a constant final polynomial.
/-- info: (true, true, true, 0) -/
#guard_msgs in
#eval (foldRun.2.2.isSome, finalRun.2.2.isSome,
  (queryRun allPositions finalStmt finalWords).2.2.isSome, finalStmt.2.natDegree)

/-! ### Each fold check catches a change on its own -/

-- On the honest run both checks of the query at position `1` hold. A change of the input word
-- fails only the check at level `0`. A change of the revealed polynomial by a constant fails
-- only the check at level `1`, and its degree stays `0 < 1`.
/-- info: ([true, true], [false, true], [true, false], 0) -/
#guard_msgs in
#eval (levelChecks 1 finalStmt finalWords, levelChecks 1 finalStmt changedInput,
  levelChecks 1 changedReveal finalWords, changedReveal.2.natDegree)

-- The query round rejects both changes when it queries every position, and the query at
-- position `0`, which does not read `domain 1`, accepts the changed input word.
/-- info: (false, false, true) -/
#guard_msgs in
#eval ((queryRun allPositions finalStmt changedInput).2.2.isSome,
  (queryRun allPositions changedReveal finalWords).2.2.isSome,
  (queryRun ![(0 : Fin (2 ^ 3))] finalStmt changedInput).2.2.isSome)

/-! ### The degree check of the final fold -/

-- With the input `α = ![5]` and the words `finalWords`, the final fold accepts the revealed
-- constant `3` and rejects the revealed polynomial `X`, of degree `1`.
/-- info: ([true], [false]) -/
#guard_msgs in
#eval
  (((finalFold schedule 1 ![5]).eval finalWords ⟨(7 : ZMod 17), ⟨CPolynomial.C 3, ⟨⟩⟩⟩).1.map
      (·.holds),
    ((finalFold schedule 1 ![5]).eval finalWords ⟨(7 : ZMod 17), ⟨CPolynomial.X, ⟨⟩⟩⟩).1.map
      (·.holds))

/-! ### The composed reduction -/

/-- Uniform challenges in `ZMod 17 = Fin 17`. -/
private instance : SampleableType (ZMod 17) := inferInstanceAs (SampleableType (Fin 17))

/-- The chain with `l` queries. -/
private def fri (l : ℕ) := chain domain schedule scheduleFits 1 l

/-- The whole reduction with `l` queries, from the empty statement, the evaluations of `p` and the
witness `p`, with every challenge drawn by `(fri l).chain.challengeImpl`. -/
private def friOutcome (l : ℕ) (p : CPolynomial (ZMod 17)) :=
  simulateQ (fri l).chain.challengeImpl
    (((provers domain schedule scheduleFits 1 l).reduction (fri l).compatibility).runOutcome
      Fin.elim0 (fun _ x ↦ p.eval x) p)

/-- Whether the whole reduction accepts, with uniform challenges drawn in `IO`. -/
private def friAccepts (l : ℕ) (p : CPolynomial (ZMod 17)) : IO Bool := do
  let outcome ← OracleComp.runIO (friOutcome l p)
  pure outcome.2.2.isSome

-- The honest witness is accepted with eight queries and with none. The witness `X ^ 4` has
-- degree `4`, not below `2 ^ 2 * 1`. Its two folds reveal `X` whatever the challenges, which
-- fails the degree check of the final fold. The reduction rejects it even with no queries.
/-- info: (true, true, false, false) -/
#guard_msgs in
#eval do
  return (← friAccepts 8 p₀, ← friAccepts 0 p₀, ← friAccepts 0 (CPolynomial.X ^ 4),
    ← friAccepts 8 (CPolynomial.X ^ 4))

/-! ### Read counts of the composed verifier -/

/-- Answer the queries of a bundle from `data` and count them. -/
private def countingAnswer {B : OracleBundle} (data : B.Data) : QueryImpl B.spec (StateM ℕ) where
  toFun q := do
    modify (· + 1)
    pure (B.answer data q)

/-- The canary for the composed verifier with one query, on the honest run with every challenge
`0`. The four components are whether the decision accepts and its number of reads, then whether
one query `(j, domain 3)` to the exported history, for `j = 0` and for `j = 1`, returns the word
value, with the number of reads of each. -/
private def readCounts : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) :=
  let outcome := Id.run (simulateQ noCoins (friOutcome 1 p₀))
  let v := toView (fri 1).chain.protocol outcome.1
  let data : (pathBundle (historySlot (ZMod 17) 0).bundle (fri 1).chain.protocol v.path).Data :=
    (word₀, viewMessages (fri 1).chain.protocol outcome.1)
  let decision := ((simulateQ (countingAnswer data)
    ((fri 1).verifier.verify Fin.elim0 v).run).run 0 : Id _)
  let read (j : Fin 2) :=
    let r := ((simulateQ (countingAnswer data)
      (((fri 1).verifier.outputMap Fin.elim0 v).impl (j, domain 3))).run 0 : Id _)
    let value : ZMod 17 := r.1
    (value == ((fri 1).verifier.outputMap Fin.elim0 v).f data j (domain 3), r.2)
  ((decision.1.isSome, decision.2), read 0, read 1)

-- One query to the exported history makes one read: no stage reruns the query program for it.
-- The decision accepts with at most five reads: two fiber points and the next value at level
-- `0`, and two fiber points at level `1`, where the next value is the revealed polynomial. The
-- bound is an upper bound, so that a decision that caches the point shared by adjacent fibers
-- still passes.
/-- info: true -/
#guard_msgs in
#eval readCounts.1.1 && readCounts.1.2 ≤ 5 && readCounts.2.1 == (true, 1) &&
  readCounts.2.2 == (true, 1)

/-! ### Soundness -/

open scoped ENNReal in
/-- Soundness of the composed verifier of the fixture with two queries, for inputs at relative
distance at least `1 / 2` from the code of degree below `2 ^ 2 * 1`, with radius `θ = 1 / 4`. -/
example : (fri 2).verifier.soundness (.ofStateless ⟨(fri 2).chain.draw⟩)
    (proximityLanguage domain schedule 1 (1 / 2)) Set.univ
    (∑ j, (foldingError (ω := domain) schedule 1 (1 / 4) j : ℝ≥0∞) +
      ENNReal.ofReal (1 - min (1 / 4) (1 / 2)) ^ 2) :=
  chain_soundness domain schedule scheduleFits 1 2 (1 / 4) (1 / 2)

end Fri.Choreo.Test
