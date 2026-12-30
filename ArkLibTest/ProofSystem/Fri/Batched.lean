/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.ProofSystem.Fri.Batched.Completeness
import ArkLib.ProofSystem.Fri.Batched.Knowledge
import ArkLib.ProofSystem.Fri.Batched.Soundness
import Mathlib.Algebra.Field.ZMod
import VCVio.OracleComp.RunIO

/-!
# Executable tests for batched FRI

The fixture is the FRI fixture of `ArkLibTest.ProofSystem.Fri.Protocol`: `ZMod 17`, the eight-point
coset `3 * ⟨2⟩`, two binary folds and final degree bound `1`. Batched FRI runs on two words, the
evaluations of `X ^ 3 + 2 * X + 5` and of `X ^ 2 + 1`, with the generator `x ↦ ![1, x]`.

1. The batching round runs on its own with the seed `3`. It outputs the combined word and the
   combined polynomial, and the combined word agrees with the combined polynomial.
2. The oracle reduction of the whole block `batchedFri`, run with uniform challenges
   (`Choreo.uniformDraw`), accepts the honest words with eight queries and with none.
3. Runs that the verifier rejects. The tests replace every uniform sample by the constant `3`,
   which makes the runs deterministic. The seed, the fold challenges and every query position are
   `3`. A second word changed at the point `domain 3`, with the honest polynomials, fails the fold
   check at level `0` of the query at position `3`. A second word `x ↦ x ^ 4`, with the witness
   `X ^ 4`, fails the degree check of the final fold even with no queries.
4. A log of the reads of the verifier of `batchedFri`, with the seed `3` and with the seed `0`.
   The exported word `0` is the combined word. One query to it reads input word `0` and input word
   `1` at the requested point, even when the coefficient of word `1` is `0`. One query to the
   exported word `1` reads the word that the prover sent, once, and no input word.
5. The input language. At the radius `1 / 16` the honest words are in
   `batchedProximityLanguage` and the changed words are not. The radius `1 / 8` is the equality
   case. At that radius the changed words are in the closed language, and the seed `3` is bad for
   them (`BatchBad`). The combined word that the batching round outputs is outside FRI's strict
   language.
6. Axiom guards on the completeness and soundness theorems, and `batchedFri_nonAdaptiveSoundness`
   instantiated on the fixture at `θ = δ = 1 / 16` with eight queries. Item 5 shows that the
   changed words are outside the input language at that radius.
7. Knowledge soundness. Axiom guards on the knowledge theorems. At every radius the honest words
   satisfy the input relation `batchedProximityRelation` with the honest polynomials, and
   `batchedFri_rbrKnowledgeSoundness` instantiates on the fixture at `θ = δ = 1 / 16` with eight
   queries and the universal relation with unit witnesses.
8. The radius of the input relation at `1 / 8`. Change both words by `1` at the same domain point:
   the joint distance is `1 / 8`, and the honest polynomials witness `batchedProximityRelation`.
   Change them at two different points: each word is at distance `1 / 8` from its honest word,
   the joint distance is `2 / 8`, and no family of polynomials witnesses the relation. The first
   case fails for a strict radius, and the second for a radius measured word by word.
-/

/--
info: 'Fri.batchedFri_completeness' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchedFri_completeness

/--
info: 'Fri.batchedFri_rbrSoundness' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchedFri_rbrSoundness

/--
info: 'Fri.batchedFri_nonAdaptiveSoundness' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchedFri_nonAdaptiveSoundness

/--
info: 'Fri.batchedProximityLanguage_eq' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchedProximityLanguage_eq

/--
info: 'Fri.batchRound_rbrKnowledgeSoundness' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchRound_rbrKnowledgeSoundness

/--
info: 'Fri.batchedFri_rbrKnowledgeSoundness' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchedFri_rbrKnowledgeSoundness

namespace Fri.BatchedTest

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp
open scoped NNReal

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
    QueryImpl (challengeSpec oracleRoles (batchProtocolSpec (ZMod 17))) Id where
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

/-! ### The whole block -/

/-- Uniform challenges in `ZMod 17 = Fin 17`. -/
private instance : SampleableType (ZMod 17) := inferInstanceAs (SampleableType (Fin 17))

/-- The protocol of batched FRI on the fixture with `l` queries. -/
private abbrev bfriProtocolSpec (l : ℕ) : OracleProtocolSpec := batchedFriProtocolSpec (ZMod 17)
    (ZMod 17) 3 1 l

/-- Batched FRI with `l` queries. -/
private def bfri (l : ℕ) := batchedFri domain schedule scheduleFits 1 l gen

/-- The whole reduction with `l` queries, from the words `ws` and the witness `ps`, with every
challenge drawn uniformly by `uniformDraw (bfriProtocolSpec l)`. -/
private def batchedOutcome (l : ℕ) (ws : Fin 2 → ZMod 17 → ZMod 17)
    (ps : Fin 2 → CPolynomial (ZMod 17)) :=
  simulateQ (QueryImpl.id' unifSpec + QueryImpl.mk (uniformDraw (bfriProtocolSpec l)))
    ((Choreo.oracleReduction (bfri l)).runOutcome () ws ps)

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
-- the fold check of the query at position `3`, and accepted with no queries. With the seed `3`,
-- the second word `x ↦ x ^ 4` with the witness `X ^ 4` folds to a final polynomial of degree `1`.
-- The degree check rejects it with eight queries and with none.
/-- info: (true, false, true, false, false) -/
#guard_msgs in
#eval
  (acceptsAtThree 8 (words polys) polys, acceptsAtThree 8 changedWords polys,
    acceptsAtThree 0 changedWords polys,
    acceptsAtThree 8 (words ![polys 0, CPolynomial.X ^ 4]) ![polys 0, CPolynomial.X ^ 4],
    acceptsAtThree 0 (words ![polys 0, CPolynomial.X ^ 4]) ![polys 0, CPolynomial.X ^ 4])

/-! ### Reads of the verifier -/

/-- One read of the verifier of `batchedFri`: `some (i, y)` for a query `(i, y)` to the input
words, and `none` for a query to a word that the prover sent. -/
private abbrev Read := Option (Fin 2 × ZMod 17)

/-- Answer the queries of the input words and of the prover's words from `data`, and append each
query to the log. The log records a query `(i, y)` to the input words as `some (i, y)` and a query
to a word that the prover sent as `none`. -/
private def loggingAnswer {M : OracleBundle}
    (data : ((batchInput (ZMod 17) 1).bundle.sum M).Data) :
    QueryImpl ((batchInput (ZMod 17) 1).bundle.sum M).spec (StateM (List Read)) where
  toFun
  | .inl q => do
    modify (· ++ [some q])
    pure (((batchInput (ZMod 17) 1).bundle.sum M).answer data (.inl q))
  | .inr q => do
    modify (· ++ [none])
    pure (((batchInput (ZMod 17) 1).bundle.sum M).answer data (.inr q))

/-- The reads of one query `(j, domain 5)` to the exported history of `bfri 1`, together with
whether its answer is the value of word `j`. The query is made on the honest run whose uniform
samples all come from `coins`. -/
private def queryLog (coins : QueryImpl unifSpec Id) (j : Fin 2) : Bool × List Read :=
  let outcome := Id.run (simulateQ coins (batchedOutcome 1 (words polys) polys))
  let V := Choreo.oracleVerifier (bfri 1)
  let v := toView (bfriProtocolSpec 1) outcome.1
  let data : (pathBundle (batchInput (ZMod 17) 1).bundle (bfriProtocolSpec 1) v.path).Data :=
    (words polys, viewMessages (bfriProtocolSpec 1) outcome.1)
  let r := ((simulateQ (loggingAnswer data)
    ((V.outputMap () v).impl (j, domain 5))).run [] : Id _)
  let value : ZMod 17 := r.1
  (value == (V.outputMap () v).f data j (domain 5), r.2)

-- The query point `domain 5` is `3 * 2 ^ 5 = 11`. The tests use the seed `3` (`threeCoins`) and
-- the seed `0` (`noCoins`). With either seed, a query to the combined word `0` reads input word `0`
-- and then input word `1`, both at `11`. This holds even when the coefficient of word `1` is `0`.
-- A query to word `1` makes one read, of the word that the prover sent, and no read of the input
-- words.
/-- info: (true, true, true, true) -/
#guard_msgs in
#eval
  let combined : Bool × List Read := (true, [some (0, 11), some (1, 11)])
  let later : Bool × List Read := (true, [none])
  (queryLog threeCoins 0 == combined, queryLog threeCoins 1 == later,
    queryLog noCoins 0 == combined, queryLog noCoins 1 == later)

/-! ### The input language -/

/-- The initial code of the fixture: evaluations on the eight points of polynomials of degree less
than `2 ^ 2 * 1 = 4`. -/
private noncomputable abbrev initialCode : Submodule (ZMod 17) (Fin (2 ^ 3) → ZMod 17) :=
  ReedSolomon.code domain (2 ^ (∑ j, (schedule j : ℕ)) * ((1 : ℕ+) : ℕ))

/-- The degree bound of the initial code is `4`. -/
private theorem initialDegree : 2 ^ (∑ j, (schedule j : ℕ)) * ((1 : ℕ+) : ℕ) = 4 := by decide

/-- The word `Pi.single j e` with `e ≠ 0` is not in the initial code. A polynomial of degree less
than `4` that vanishes at the seven other points is zero. -/
private theorem single_not_mem_initialCode (j : Fin (2 ^ 3)) {e : ZMod 17} (he : e ≠ 0) :
    Pi.single j e ∉ initialCode := by
  intro h
  obtain ⟨p, hp, hev⟩ := ReedSolomon.mem_code_iff_eval.1 h
  have hp0 : p = 0 := by
    by_contra hne
    rw [initialDegree, ← Polynomial.natDegree_lt_iff_degree_lt hne] at hp
    refine hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (ι := {z : Fin (2 ^ 3) // z ≠ j}) (f := fun z ↦ domain z.val)
      (fun a b hab ↦ Subtype.ext (CosetFftDomain.injective hab)) (fun z ↦ ?_) ?_)
    · exact (hev z.val).trans (by simp [z.property])
    · rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      omega
  have := hev j
  rw [hp0, Polynomial.eval_zero, Pi.single_eq_same] at this
  exact he this.symm

/-- The evaluations on the domain of a polynomial of degree less than `4` form a codeword. -/
private theorem eval_mem_initialCode (q : CPolynomial (ZMod 17)) (hq : q.natDegree < 4) :
    (fun z ↦ q.eval (domain z)) ∈ initialCode := by
  refine ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval q.toPoly ?_ fun z ↦ ?_
  · rw [initialDegree, ← CPolynomial.natDegree_toPoly]
    exact hq
  · exact CPolynomial.eval_toPoly _ _

/-- The honest polynomials have degree less than `4`. -/
private theorem polys_natDegree_lt (i : Fin 2) : (polys i).natDegree < 4 := by
  rw [CPolynomial.natDegree_toPoly]
  fin_cases i
  · change (CPolynomial.X ^ 3 + CPolynomial.C 2 * CPolynomial.X +
      CPolynomial.C (5 : ZMod 17)).toPoly.natDegree < 4
    rw [CPolynomial.toPoly_add, CPolynomial.toPoly_add, CPolynomial.toPoly_mul,
      CPolynomial.toPoly_pow, CPolynomial.X_toPoly, CPolynomial.C_toPoly, CPolynomial.C_toPoly]
    refine lt_of_le_of_lt (b := 3) ?_ (by norm_num)
    compute_degree!
  · change (CPolynomial.X ^ 2 + CPolynomial.C (1 : ZMod 17)).toPoly.natDegree < 4
    rw [CPolynomial.toPoly_add, CPolynomial.toPoly_pow, CPolynomial.X_toPoly,
      CPolynomial.C_toPoly]
    refine lt_of_le_of_lt (b := 2) ?_ (by norm_num)
    compute_degree!

/-- Each honest word on the domain is a codeword. -/
private theorem honest_mem_initialCode (i : Fin 2) :
    (fun z ↦ words polys i (domain z)) ∈ initialCode :=
  eval_mem_initialCode (polys i) (polys_natDegree_lt i)

/-- The changed words agree with the honest words on the domain, except word `1` at point `3`,
where it is larger by `1`. -/
private theorem changedWords_apply (i : Fin 2) (z : Fin (2 ^ 3)) :
    changedWords i (domain z) =
      words polys i (domain z) + Pi.single (M := fun _ ↦ ZMod 17) 3 (if i = 1 then 1 else 0) z := by
  by_cases hz : z = 3
  · subst hz
    fin_cases i <;> simp [changedWords]
  · have hne : domain z ≠ domain 3 := fun h ↦ hz (CosetFftDomain.injective h)
    simp [changedWords, hne, Pi.single_eq_of_ne hz]

/-- Two functions on the eight points that agree off one point are at relative distance at most
`1 / 8`. -/
private theorem relHammingDist_le_of_eqOn {A : Type} [DecidableEq A] {u v : Fin (2 ^ 3) → A}
    (j : Fin (2 ^ 3)) (h : ∀ z, z ≠ j → u z = v z) :
    ((Code.relHammingDist u v : ℚ≥0) : ℝ≥0) ≤ 1 / 8 := by
  have hcard : hammingDist u v ≤ 1 := by
    calc hammingDist u v = (Finset.univ.filter fun z ↦ u z ≠ v z).card := rfl
      _ ≤ ({j} : Finset (Fin (2 ^ 3))).card := Finset.card_le_card fun z hz ↦ by
          rw [Finset.mem_filter] at hz
          rw [Finset.mem_singleton]
          by_contra hzj
          exact hz.2 (h z hzj)
      _ = 1 := Finset.card_singleton j
  simp only [Code.relHammingDist, Fintype.card_fin]
  have : (hammingDist u v : ℝ≥0) ≤ 1 := by exact_mod_cast hcard
  push_cast
  exact div_le_div_of_nonneg_right this (by positivity)

/-- Two functions on the eight points at relative distance less than `1 / 8` are equal. -/
private theorem eq_of_relHammingDist_lt {A : Type} [DecidableEq A] {u v : Fin (2 ^ 3) → A}
    (h : (Code.relHammingDist u v : ℝ) < 1 / 8) : u = v := by
  simp only [Code.relHammingDist, Fintype.card_fin] at h
  push_cast at h
  have hlt : (hammingDist u v : ℝ) < 1 := by linarith
  exact hammingDist_eq_zero.1 (Nat.lt_one_iff.1 (by exact_mod_cast hlt))

/-- The relative distance is at most a radius `δ : ℝ≥0` exactly when its real value is. -/
private theorem relHammingDist_le_nnreal_iff {A : Type} [DecidableEq A]
    {u v : Fin (2 ^ 3) → A} (δ : ℝ≥0) :
    ((Code.relHammingDist u v : ℚ≥0) : ℝ≥0) ≤ δ ↔ (Code.relHammingDist u v : ℝ) ≤ δ := by
  rw [← NNReal.coe_le_coe]
  rfl

/-- A function on the eight points is at relative distance `0` from itself. -/
private theorem relHammingDist_self_le {A : Type} [DecidableEq A] (u : Fin (2 ^ 3) → A)
    (δ : ℝ≥0) : ((Code.relHammingDist u u : ℚ≥0) : ℝ≥0) ≤ δ := by
  simp [Code.relHammingDist]

/-- The honest stack is jointly within any radius of the initial code: each word is a codeword. -/
private theorem words_mem_language (δ : ℝ≥0) :
    ((), words polys) ∈ batchedProximityLanguage domain schedule 1 δ := by
  change δᵣ(⋈|batchStack domain (words polys), Code.interleavedCodeSet _) ≤ _
  refine (Code.relCloseToCode_iff_relCloseToCodeword_of_minDist _ δ).2
    ⟨⋈|batchStack domain (words polys), fun k ↦ honest_mem_initialCode k,
      relHammingDist_self_le (⋈|batchStack domain (words polys)) δ⟩

/-- **The one-point corruption is outside the language below `1 / 8`.** Every codeword stack
differs from the changed stack in at least one column, since word `1` is a codeword plus
`Pi.single 3 1`. -/
private theorem changedWords_not_mem_language {δ : ℝ≥0} (hδ : δ < 1 / 8) :
    ((), changedWords) ∉ batchedProximityLanguage domain schedule 1 δ := by
  intro h
  change δᵣ(⋈|batchStack domain changedWords, Code.interleavedCodeSet _) ≤ _ at h
  obtain ⟨v, hv, hdist⟩ := (Code.relCloseToCode_iff_relCloseToCodeword_of_minDist _ δ).1 h
  have heq := eq_of_relHammingDist_lt
    (((relHammingDist_le_nnreal_iff δ).1 hdist).trans_lt (by exact_mod_cast hδ))
  subst heq
  have hrow : (fun z ↦ changedWords 1 (domain z)) ∈ initialCode := hv 1
  refine single_not_mem_initialCode 3 one_ne_zero ?_
  convert initialCode.sub_mem hrow (honest_mem_initialCode 1) using 1
  funext z
  change Pi.single (M := fun _ ↦ ZMod 17) 3 1 z =
    changedWords 1 (domain z) - words polys 1 (domain z)
  rw [changedWords_apply, add_sub_cancel_left, ite_eq_left_of_eq_true _ _ (eq_self 1)]

/-- **The equality case: the one-point corruption is in the language at `1 / 8`.** The honest
stack differs from it in the column `3` alone. With `changedWords_not_mem_language`, its joint
distance to the initial code is exactly `1 / 8`. -/
private theorem changedWords_mem_language_eighth :
    ((), changedWords) ∈ batchedProximityLanguage domain schedule 1 (1 / 8) := by
  change δᵣ(⋈|batchStack domain changedWords, Code.interleavedCodeSet _) ≤ _
  refine (Code.relCloseToCode_iff_relCloseToCodeword_of_minDist _ _).2
    ⟨⋈|batchStack domain (words polys), fun k ↦ honest_mem_initialCode k, ?_⟩
  exact relHammingDist_le_of_eqOn (u := ⋈|batchStack domain changedWords)
    (v := ⋈|batchStack domain (words polys)) 3 fun z hz ↦ by
      funext k
      change changedWords k (domain z) = words polys k (domain z)
      rw [changedWords_apply, Pi.single_eq_of_ne hz, add_zero]

/-- The combined changed word with the seed `3` is the combined honest word plus
`Pi.single 3 3`. -/
private theorem combined_changed_apply (z : Fin (2 ^ 3)) :
    ∑ i, gen 3 i * changedWords i (domain z) =
      ∑ i, gen 3 i * words polys i (domain z) + Pi.single (M := fun _ ↦ ZMod 17) 3 3 z := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, changedWords_apply, changedWords_apply]
  by_cases hz : z = 3
  · subst hz
    simp only [gen, Pi.single_eq_same]
    norm_num
    ring
  · simp only [Pi.single_eq_of_ne hz, add_zero]

/-- The combined honest word with the seed `3` is a codeword. -/
private theorem combined_honest_mem :
    (fun z ↦ ∑ i, gen 3 i * words polys i (domain z)) ∈ initialCode := by
  convert initialCode.sum_mem fun i (_ : i ∈ Finset.univ) ↦
    initialCode.smul_mem (gen 3 i) (honest_mem_initialCode i) using 1
  funext z
  simp [Finset.sum_apply]

/-- **The equality case: the seed `3` is bad at `1 / 8`.** The combination of the changed words
with `gen 3` differs from a codeword at the point `3` alone, so `BatchBad` holds at the radius
`1 / 8`. -/
private theorem batchBad_three : BatchBad domain schedule 1 gen (1 / 8) changedWords 3 := by
  refine (Code.relCloseToCode_iff_relCloseToCodeword_of_minDist _ _).2
    ⟨_, combined_honest_mem, ?_⟩
  exact relHammingDist_le_of_eqOn
    (u := ∑ i, gen 3 i • batchStack domain changedWords i)
    (v := fun z ↦ ∑ i, gen 3 i * words polys i (domain z)) 3 fun z hz ↦ by
      have h := combined_changed_apply z
      rw [Pi.single_eq_of_ne hz, add_zero] at h
      simpa [Finset.sum_apply, batchStack, Matrix.of_apply] using h

/-- **The equality case: the combined word is outside FRI's strict language at `1 / 8`.** The
batching round with the seed `3` outputs the combined changed word. That word is a codeword plus
`Pi.single 3 3`. Therefore it is at distance at least `1 / 8` from every codeword. -/
private theorem combined_not_mem_proximityLanguage :
    ((Fin.elim0, (combineWords (gen 3)).f changedWords) :
        (Fin 0 → ZMod 17) × (historySlot (ZMod 17) 0).bundle.Data) ∉
      proximityLanguage domain schedule 1 (1 / 8 : ℝ) := by
  rintro ⟨u, hu, hlt⟩
  have heq := eq_of_relHammingDist_lt hlt
  refine single_not_mem_initialCode 3 (by decide : (3 : ZMod 17) ≠ 0) ?_
  have hu' : u ∈ initialCode := hu
  convert initialCode.sub_mem hu' combined_honest_mem using 1
  funext z
  rw [← heq]
  change Pi.single (M := fun _ ↦ ZMod 17) 3 3 z =
    (∑ i, gen 3 i * changedWords i (domain z)) - ∑ i, gen 3 i * words polys i (domain z)
  rw [combined_changed_apply, add_sub_cancel_left]

-- The honest words are in the language at `1 / 16`, and the changed words are not.
example : ((), words polys) ∈ batchedProximityLanguage domain schedule 1 (1 / 16) :=
  words_mem_language _

example : ((), changedWords) ∉ batchedProximityLanguage domain schedule 1 (1 / 16) :=
  changedWords_not_mem_language (by norm_num)

-- At `1 / 8` the changed words are in the closed language. The seed `3` is bad for them, and the
-- combined word that the batching round outputs is outside FRI's strict language.
example : ((), changedWords) ∈ batchedProximityLanguage domain schedule 1 (1 / 8) ∧
    BatchBad domain schedule 1 gen (1 / 8) changedWords 3 ∧
    ((Fin.elim0, (combineWords (gen 3)).f changedWords) :
        (Fin 0 → ZMod 17) × (historySlot (ZMod 17) 0).bundle.Data) ∉
      proximityLanguage domain schedule 1 (1 / 8 : ℝ) :=
  ⟨changedWords_mem_language_eighth, batchBad_three, combined_not_mem_proximityLanguage⟩

/-! ### Soundness -/

open scoped ENNReal NNReal in
/-- Soundness of the verifier of `batchedFri` on the fixture with eight queries and radii
`θ = δ = 1 / 16`. The input language at `1 / 16` contains the honest words
(`words_mem_language`) and not the changed words (`changedWords_not_mem_language`), so the bound
applies to the changed words. At these radii every agreement test needs full agreement on its
domain, and the reviewer's calculation outside Lean bounds the error by
`3 / 17 + (15 / 16) ^ 8 < 1`. No Lean theorem here certifies that number. -/
example : (Choreo.oracleVerifier (bfri 8)).nonAdaptiveSoundness
    (.ofStateless ⟨uniformDraw (bfriProtocolSpec 8)⟩)
    (batchedProximityLanguage domain schedule 1 (1 / 16)) Set.univ
    (ProximityGap.caError gen
        ((ReedSolomon.code domain (2 ^ (∑ j, (schedule j : ℕ)) * 1) :
          Submodule (ZMod 17) (Fin (2 ^ 3) → ZMod 17)) : Set (Fin (2 ^ 3) → ZMod 17))
        (1 / 16) (1 / 16) +
      ∑ j, (foldingError (ω := domain) schedule 1 (1 / 16) j : ℝ≥0∞) +
      ENNReal.ofReal (1 - min (1 / 16) (((1 / 16 : ℝ≥0)) : ℝ)) ^ 8) :=
  batchedFri_nonAdaptiveSoundness domain schedule scheduleFits 1 8 gen (1 / 16) (1 / 16)

/-! ### Knowledge soundness -/

/-- **The honest input satisfies the input relation of knowledge soundness.** At every radius
`δ`, the honest polynomials witness `batchedProximityRelation` for the honest words. Each has
degree less than `4`, and the stack of their evaluations is the stack of the honest words. -/
private theorem honest_batchedProximityRelation (δ : ℝ≥0) :
    batchedProximityRelation domain schedule 1 δ ((), words polys) polys :=
  ⟨fun i ↦ by
    rw [initialDegree]
    exact polys_natDegree_lt i,
    relHammingDist_self_le (⋈|batchStack domain (words polys)) δ⟩

open scoped ENNReal NNReal in
/-- Round-by-round knowledge soundness of the verifier of `batchedFri` on the fixture with eight
queries, radii `θ = δ = 1 / 16` and the universal relation with unit witnesses. The errors are those
of `batchedFri_rbrSoundness`. -/
example : (Choreo.oracleVerifier (bfri 8)).rbrKnowledgeSoundness
    {q | batchedProximityRelation domain schedule 1 (1 / 16) q.1 q.2}
      (Set.univ : Set (_ × Unit))
    (batchedFriRbrError domain schedule 1 8 gen (1 / 16) (1 / 16)) :=
  batchedFri_rbrKnowledgeSoundness domain schedule scheduleFits 1 8 gen (1 / 16) (1 / 16) _

/-! ### The radius of the input relation -/

/-- The honest words with word `0` changed at the domain point `domain a` and word `1` changed at
the domain point `domain b`, each by `1`. -/
private def corruptedWords (a b : Fin (2 ^ 3)) : Fin 2 → ZMod 17 → ZMod 17 := fun i x ↦
  if (i = 0 ∧ x = domain a) ∨ (i = 1 ∧ x = domain b) then words polys i x + 1
  else words polys i x

/-- On the domain, the corrupted words are the honest words plus `1` at the changed points. -/
private theorem corruptedWords_apply (a b : Fin (2 ^ 3)) (i : Fin 2) (z : Fin (2 ^ 3)) :
    corruptedWords a b i (domain z) =
      words polys i (domain z) + if (i = 0 ∧ z = a) ∨ (i = 1 ∧ z = b) then 1 else 0 := by
  have hinj : ∀ w : Fin (2 ^ 3), domain z = domain w ↔ z = w :=
    fun w ↦ ⟨fun h ↦ CosetFftDomain.injective h, fun h ↦ h ▸ rfl⟩
  simp only [corruptedWords, hinj]
  split_ifs <;> simp

/-- Two functions on the eight points at relative distance at most `1 / 8` agree off one point. -/
private theorem exists_eqOn_of_relHammingDist_le {A : Type} [DecidableEq A]
    {u v : Fin (2 ^ 3) → A} (h : ((Code.relHammingDist u v : ℚ≥0) : ℝ≥0) ≤ 1 / 8) :
    ∃ j, ∀ z, z ≠ j → u z = v z := by
  rw [relHammingDist_le_nnreal_iff] at h
  simp only [Code.relHammingDist, Fintype.card_fin] at h
  push_cast at h
  have hle : (hammingDist u v : ℝ) ≤ 1 := by linarith
  have hcard : (Finset.univ.filter fun z ↦ u z ≠ v z).card ≤ 1 := by exact_mod_cast hle
  by_cases hne : ∃ j, u j ≠ v j
  · obtain ⟨j, hj⟩ := hne
    refine ⟨j, fun z hz ↦ ?_⟩
    by_contra hzv
    exact hz (Finset.card_le_one.1 hcard z (by simpa using hzv) j (by simpa using hj))
  · exact ⟨0, fun z _ ↦ not_not.1 fun h ↦ hne ⟨z, h⟩⟩

/-- A codeword of the initial code that vanishes off the two positions `j` and `c` is zero. A
polynomial of degree less than `4` that vanishes at six points is zero. -/
private theorem eq_zero_of_vanish_off_two {u : Fin (2 ^ 3) → ZMod 17} (hu : u ∈ initialCode)
    (j c : Fin (2 ^ 3)) (h : ∀ z, z ≠ j → z ≠ c → u z = 0) : u = 0 := by
  obtain ⟨p, hp, hev⟩ := ReedSolomon.mem_code_iff_eval.1 hu
  have hp0 : p = 0 := by
    by_contra hne
    rw [initialDegree, ← Polynomial.natDegree_lt_iff_degree_lt hne] at hp
    refine hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (ι := {z : Fin (2 ^ 3) // z ≠ j ∧ z ≠ c}) (f := fun z ↦ domain z.val)
      (fun a b hab ↦ Subtype.ext (CosetFftDomain.injective hab))
      (fun z ↦ (hev z.val).trans (h z.val z.property.1 z.property.2)) ?_)
    have hfilter : (Finset.univ.filter fun z : Fin (2 ^ 3) ↦ z ≠ j ∧ z ≠ c) = ({j, c})ᶜ := by
      ext z
      simp
    have htwo : ({j, c} : Finset (Fin (2 ^ 3))).card ≤ 2 := Finset.card_le_two
    rw [Fintype.card_subtype, hfilter, Finset.card_compl, Fintype.card_fin]
    omega
  funext z
  rw [← hev z, hp0, Polynomial.eval_zero]
  rfl

/-- **One changed row rules out a close codeword stack.** Let row `r` of the words `w` be the
honest word plus `1` at the position `c`. A stack `v` of codewords that agrees with the words off
a position `j ≠ c` does not exist: row `r` of `v` minus the honest word would be a codeword that
vanishes off `j` and `c` and is `1` at `c`. -/
private theorem false_of_changed_row {w : Fin 2 → ZMod 17 → ZMod 17}
    {v : Matrix (Fin (2 ^ 3)) (Fin 2) (ZMod 17)} (hv : ∀ k, (fun z ↦ v z k) ∈ initialCode)
    (r : Fin 2) (c j : Fin (2 ^ 3)) (hcj : c ≠ j)
    (hrow : ∀ z, w r (domain z) = words polys r (domain z) + if z = c then 1 else 0)
    (hj : ∀ z, z ≠ j → (⋈|batchStack domain w) z = v z) : False := by
  let u : Fin (2 ^ 3) → ZMod 17 := fun z ↦ v z r - words polys r (domain z)
  have hu : u ∈ initialCode := initialCode.sub_mem (hv r) (honest_mem_initialCode r)
  have hval : ∀ z, z ≠ j → u z = if z = c then 1 else 0 := fun z hz ↦ by
    have h1 := congrFun (hj z hz) r
    change w r (domain z) = v z r at h1
    simp only [u, ← h1, hrow, add_sub_cancel_left]
  have hzero := congrFun (eq_zero_of_vanish_off_two hu j c fun z hzj hzc ↦ by
    simp [hval z hzj, hzc]) c
  simp [hval c hcj] at hzero

/-- **Changes at two different points put the words outside the language at `1 / 8`.** Every
stack of codewords differs from the changed stack in at least two columns. -/
private theorem corruptedWords_not_mem_language_eighth :
    ((), corruptedWords 2 3) ∉ batchedProximityLanguage domain schedule 1 (1 / 8) := by
  intro h
  change δᵣ(⋈|batchStack domain (corruptedWords 2 3), Code.interleavedCodeSet _) ≤ _ at h
  obtain ⟨v, hv, hdist⟩ := (Code.relCloseToCode_iff_relCloseToCodeword_of_minDist _ _).1 h
  obtain ⟨j, hj⟩ := exists_eqOn_of_relHammingDist_le hdist
  by_cases hj2 : (2 : Fin (2 ^ 3)) = j
  · subst hj2
    exact false_of_changed_row hv 1 3 2 (by decide)
      (fun z ↦ by rw [corruptedWords_apply]; simp) hj
  · exact false_of_changed_row hv 0 2 j hj2 (fun z ↦ by rw [corruptedWords_apply]; simp) hj

-- Both words changed at the point `3`: the joint distance is `1 / 8`, and the honest polynomials
-- witness the input relation at the closed radius `1 / 8`.
example : batchedProximityRelation domain schedule 1 (1 / 8) ((), corruptedWords 3 3) polys :=
  ⟨fun i ↦ by
    rw [initialDegree]
    exact polys_natDegree_lt i,
    relHammingDist_le_of_eqOn (u := ⋈|batchStack domain (corruptedWords 3 3))
      (v := ⋈|batchStack domain (words polys)) 3 fun z hz ↦ by
        funext k
        change corruptedWords 3 3 k (domain z) = words polys k (domain z)
        rw [corruptedWords_apply]
        simp [hz]⟩

-- Word `0` changed at the point `2` and word `1` at the point `3`: each word is at distance
-- `1 / 8` from its honest word, but the joint distance is `2 / 8`. No family of polynomials
-- witnesses the input relation at `1 / 8`. The proof goes through `batchedProximityLanguage_eq`.
example : ¬ ∃ ps, batchedProximityRelation domain schedule 1 (1 / 8) ((), corruptedWords 2 3) ps :=
  fun hex ↦ corruptedWords_not_mem_language_eighth
    ((batchedProximityLanguage_eq domain schedule 1 (1 / 8)).symm ▸ hex)

end Fri.BatchedTest
