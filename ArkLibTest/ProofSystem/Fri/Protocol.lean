/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.ProofSystem.Fri.Completeness
import ArkLib.ProofSystem.Fri.Soundness
import Mathlib.Algebra.Field.ZMod
import VCVio.OracleComp.RunIO

/-!
# Executable tests for the FRI `Choreo` scripts

The fixture is FRI over `ZMod 17` on the eight-point coset `3 * ⟨2⟩`, with two binary folds
(`s = ![1, 1]`: one fold round and the final fold), final degree bound `1` and the input
polynomial `X ^ 3 + 2 * X + 5`.

1. Each round, run with fixed challenges and with each round's output threaded into the next,
   accepts the honest run, with all eight positions queried.
2. Each of the two fold checks of a query catches a change on its own. A change of the input word
   fails only the check at level `0`. A change of the revealed polynomial by a constant keeps its
   degree below `1` and fails only the check at level `1`.
3. The degree check of the final fold rejects a revealed polynomial of degree `1`.
4. The oracle reduction of the whole block `fri` runs with uniform challenges
   (`Choreo.uniformDraw`). It accepts the honest witness with eight queries and with none. It
   rejects `X ^ 4`, of degree `4 ≥ 2 ^ 2 * 1`, even with no queries. The prover and the verifier
   of `fri` both run under `#eval`.
5. A read-count canary for the verifier of `fri` with one query. Its decision makes at most five
   reads of the words, and one query to an exported word makes one read.
6. Completeness and soundness: `fri_completeness`, `fri_rbrSoundness` and `fri_nonAdaptiveSoundness`
   depend only on the standard axioms, and `fri_nonAdaptiveSoundness` instantiates on the fixture
   with two queries, `θ = 1 / 4` and `δ = 1 / 2`.
   The word `x ↦ x ^ 4`, at relative distance exactly `1 / 2` from the initial code, lies outside
   the input language at `δ = 1 / 2`.
-/

/--
info: 'Fri.fri_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_completeness

/--
info: 'Fri.fri_rbrSoundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_rbrSoundness

/--
info: 'Fri.fri_nonAdaptiveSoundness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_nonAdaptiveSoundness

namespace Fri.ProtocolTest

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

/-- The query positions `zs` of the query round. -/
private def queryChallenge {l : ℕ} (zs : Fin l → Fin (2 ^ 3)) :
    QueryImpl (challengeSpec oracleRoles (queryProtocolSpec 3 l)) Id where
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

-- Every round accepts, and the two folds leave a constant final polynomial.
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

-- The query round rejects both changes when it queries every position. The query at position `0`
-- does not read `domain 1` and accepts the changed input word.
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

/-! ### The whole block -/

/-- Uniform challenges in `ZMod 17 = Fin 17`. -/
private instance : SampleableType (ZMod 17) := inferInstanceAs (SampleableType (Fin 17))

/-- The protocol spec of the fixture with `l` queries. -/
private abbrev friFixtureProtocolSpec (l : ℕ) : OracleProtocolSpec :=
  friProtocolSpec (ZMod 17) 3 1 l

/-- The FRI block of the fixture with `l` queries. -/
private def friScript (l : ℕ) := fri domain schedule scheduleFits 1 l

/-- The whole reduction with `l` queries, from the empty statement, the evaluations of `p` and the
witness `p`, with every challenge drawn uniformly by `uniformDraw (friFixtureProtocolSpec l)`. -/
private def friOutcome (l : ℕ) (p : CPolynomial (ZMod 17)) :=
  simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk (uniformDraw (friFixtureProtocolSpec l)))
    ((Choreo.oracleReduction (friScript l)).runOutcome Fin.elim0 (fun _ x ↦ p.eval x) p)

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

/-! ### Read counts of the verifier -/

/-- Answer the queries of a bundle from `data` and count them. -/
private def countingAnswer {B : OracleBundle} (data : B.Data) : QueryImpl B.spec (StateM ℕ) where
  toFun q := do
    modify (· + 1)
    pure (B.answer data q)

/-- The canary for the verifier of `fri` with one query, on the honest run with every challenge
`0`. The first pair is whether the decision accepts and its number of reads. The second and third
pairs are, for `j = 0` and for `j = 1`, whether one query `(j, domain 3)` to the exported history
returns the word value, with the number of reads. -/
private def readCounts : (Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ) :=
  let outcome := Id.run (simulateQ noCoins (friOutcome 1 p₀))
  let V := Choreo.oracleVerifier (friScript 1)
  let v := toView (friFixtureProtocolSpec 1) outcome.1
  let data : (pathBundle (historySlot (ZMod 17) 0).bundle (friFixtureProtocolSpec 1) v.path).Data :=
    (word₀, viewMessages (friFixtureProtocolSpec 1) outcome.1)
  let decision := ((simulateQ (countingAnswer data) ((V.verify Fin.elim0 v).run)).run 0 : Id _)
  let read (j : Fin 2) :=
    let r := ((simulateQ (countingAnswer data)
      ((V.outputMap Fin.elim0 v).impl (j, domain 3))).run 0 : Id _)
    let value : ZMod 17 := r.1
    (value == (V.outputMap Fin.elim0 v).f data j (domain 3), r.2)
  ((decision.1.isSome, decision.2), read 0, read 1)

-- One query to the exported history makes one read: no round reruns the query program for it.
-- The decision accepts with at most five reads. It reads two fiber points and the next value at
-- level `0`, and two fiber points at level `1`. At level `1` the next value is the revealed
-- polynomial. The bound is an upper bound, so that a decision that caches the point shared by
-- adjacent fibers still passes.
/-- info: true -/
#guard_msgs in
#eval readCounts.1.1 && readCounts.1.2 ≤ 5 && readCounts.2.1 == (true, 1) &&
  readCounts.2.2 == (true, 1)

/-! ### Soundness -/

/-- The input word `x ↦ x ^ 4` lies outside the input language at `δ = 1 / 2`. It has relative
distance exactly `1 / 2` from the code of degree below `2 ^ 2 * 1` on the eight-point domain. A
polynomial of degree below `4` agrees with `x ^ 4` on at most four points, since `X ^ 4 - p` has
at most four roots, and interpolation attains four. `fri_nonAdaptiveSoundness` therefore bounds the
acceptance probability of this word. With a closed inequality `≤ δ` in `proximityLanguage`, the
word would lie inside. With a reversed inequality, the zero codeword, at distance `1`, would put it
inside. -/
private theorem powFour_not_mem_proximityLanguage :
    ((Fin.elim0, fun _ x ↦ x ^ 4) : (Fin 0 → ZMod 17) × (historySlot (ZMod 17) 0).bundle.Data) ∉
      proximityLanguage domain schedule 1 (1 / 2) := by
  classical
  rintro ⟨u, hu, hlt⟩
  obtain ⟨p, hp, rfl⟩ := ReedSolomon.mem_code_iff_exists_polynomial_of_ne_zero.mp hu
  have hp4 : p.natDegree < 4 := by simpa [schedule] using hp
  set q : Polynomial (ZMod 17) := Polynomial.X ^ 4 - p with hq
  have hqdeg : q.natDegree = 4 := by
    rw [hq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp4)]
    simp
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hqdeg
  let A := Finset.univ.filter fun z : Fin (2 ^ 3) ↦ domain z ^ 4 = p.eval (domain z)
  have hA : A.card ≤ 4 := by
    calc A.card ≤ q.roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun z ↦ domain z) (fun z hz ↦ ?_) ?_
          · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, A] at hz
            refine Multiset.mem_toFinset.2 ((Polynomial.mem_roots hq0).2 ?_)
            simp [hq, hz]
          · intro a _ b _ h
            exact CosetFftDomainClass.injective domain h
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ 4 := hqdeg ▸ Polynomial.card_roots' q
  have hdist : 4 ≤ hammingDist (fun z ↦ domain z ^ 4) (ReedSolomon.evalOnPoints domain p) := by
    change 4 ≤ (Finset.univ.filter fun z ↦ ¬ domain z ^ 4 = p.eval (domain z)).card
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun z : Fin (2 ^ 3) ↦ domain z ^ 4 = p.eval (domain z))
    rw [Finset.card_univ, Fintype.card_fin] at this
    change A.card + _ = 2 ^ 3 at this
    omega
  have hrel : (1 / 2 : ℝ) ≤ (Code.relHammingDist (fun z ↦ domain z ^ 4)
      (ReedSolomon.evalOnPoints domain p) : ℝ) := by
    rw [Code.relHammingDist, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
      Fintype.card_fin, le_div_iff₀ (by norm_num)]
    have h4 : (4 : ℝ) ≤ hammingDist (fun z ↦ domain z ^ 4) (ReedSolomon.evalOnPoints domain p) := by
      exact_mod_cast hdist
    norm_num
    linarith
  exact absurd hlt (not_lt.2 hrel)

open scoped ENNReal in
/-- Soundness of the verifier of `fri` on the fixture with two queries and radius `θ = 1 / 4`. It
covers inputs at relative distance at least `1 / 2` from the code of degree below
`2 ^ 2 * 1`. -/
example : (Choreo.oracleVerifier (friScript 2)).nonAdaptiveSoundness
    (.ofStateless ⟨uniformDraw (friFixtureProtocolSpec 2)⟩)
    (proximityLanguage domain schedule 1 (1 / 2)) Set.univ
    (∑ j, (foldingError (ω := domain) schedule 1 (1 / 4) j : ℝ≥0∞) +
      ENNReal.ofReal (1 - min (1 / 4) (1 / 2)) ^ 2) :=
  fri_nonAdaptiveSoundness domain schedule scheduleFits 1 2 (1 / 4) (1 / 2)

end Fri.ProtocolTest
