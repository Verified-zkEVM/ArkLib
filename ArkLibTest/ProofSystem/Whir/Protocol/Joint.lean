/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Whir.Protocol.LevelSecurity
import ArkLib.ProofSystem.Whir.FoldingRound.Affine
import Mathlib.Algebra.Field.ZMod

/-!
# Joint agreement certificates for WHIR

These tests of the cutoff split of `ArkLib.ProofSystem.Whir.Security.Fold` and
`ArkLib.ProofSystem.Whir.Protocol.LevelSecurity` use the equal-degree affine round over
`ZMod 17` with full agreement on all 17 points. The even row is zero and the odd row is
the identity. Every pair of challenges is exceptional after a zero pre-challenge.

## References

* `ArkLib.ProofSystem.Whir.FoldingRound.Affine` supplies the joint certificate.
-/

namespace WhirProtocolTest.Joint

open Whir Interactive Interactive.Choreo OracleComp Finset ReedSolomon Polynomial
open scoped ENNReal

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev K := ZMod 17
private abbrev dom : K ↪ K := Function.Embedding.refl _
private abbrev R := FoldingRound.equalDegreeAffine K K 1 (MulX.monomial K 1)
private abbrev E := ProductEncoding.monomial dom 1

/-- The worst-case joint estimate and a cutoff on conditional probability. -/
noncomputable def estimates : StageErrors where
  foldErr _ := interleavedEqualDegreeMcaError dom 1 1 17 1
  missErr := 0
  cutoff _ := some (1 / 3)

/-- One pair of rows, output degree at most one and threshold 17. -/
theorem joint : R.McaEstimate dom 0 1 17 estimates :=
  ⟨show (0 : ℝ≥0∞) < 1 / 3 by norm_num,
    FoldingRound.equalDegreeAffine_mcaBound _ dom 0 1 17⟩

private def word : Fin (2 ^ (0 + 1)) → K → K :=
  Fin.interleave (fun _ : Fin (2 ^ 0) => fun _ => 0) (fun _ => id)

-- The exceptional pre-challenge still gives enough folded agreements for three trials.
/-- info: (17, true) -/
#guard_msgs in
#eval
  let s := agreeSet R E 0 (0 : K) (0, 1) (fun x v => word v x) ![0, 1]
  (s.card, decide (2 ^ 1 + R.loss ≤ s.card))

/-- Every pair is exceptional when the pre-challenge is zero. -/
private theorem exceptional (ch : R.Chal) :
    R.exceptional dom 1 17 word ((0 : K), ch) := by
  change K × K at ch
  change ∃ P, IsInterleavedEqualDegreeExceptional dom (Fin.evens word) (Fin.odds word)
    1 17 1 0 ch.1 ch.2 P
  unfold word
  rw [Fin.evens_interleave, Fin.odds_interleave]
  have hs : interleavedEqualDegreeAgreementSet dom (fun _ : Fin (2 ^ 0) => fun _ => 0)
      (fun _ => id) 0 ch.1 ch.2 (fun _ => X) = univ := by
    ext i
    simp [equalDegreeWord, dom]
  refine ⟨fun _ => X, fun _ => by simp, ?_, ?_⟩
  · exact le_of_eq ((congrArg Finset.card hs).trans (card_univ.trans (ZMod.card _))).symm
  · intro f g _ hg _
    have hdeg : (g 0).natDegree = 0 := by
      by_cases h : g 0 = 0
      · simp [h]
      · exact Nat.lt_one_iff.mp ((natDegree_lt_iff_degree_lt h).mpr (hg 0))
    let y := (g 0).coeff 0
    refine lt_of_lt_of_le (b := (univ.erase y).card) ?_ (card_le_card ?_)
    · rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
      decide
    · intro i hi
      simp only [mem_interleavedEqualDegreeAgreementLoss]
      refine ⟨?_, 0, Or.inr ?_⟩
      · simp [equalDegreeWord, dom]
      rw [eq_C_of_natDegree_eq_zero hdeg, eval_C]
      exact (mem_erase.mp hi).1.symm

/-- The pre-challenge with conditional rate one is marked. -/
theorem zero_marked : estimates.mark 0 (R.exceptionRate dom 1 17 word (0 : K)) := by
  classical
  change (1 : ℝ≥0∞) / 3 < R.exceptionRate dom 1 17 word (0 : K)
  unfold FoldingRound.exceptionRate
  rw [filter_true_of_mem (fun ch _ => exceptional ch), card_univ,
    ENNReal.div_self (by positivity) (by simp)]
  norm_num

/-- Two candidates at threshold sixteen coincide on at least fifteen points. -/
private theorem unique (k : ℕ) (f : K → Fin (2 ^ k) → K) :
    (candidates E.toEvaluableCode k 16 f).card ≤ 1 := by
  refine card_le_one.mpr fun m hm n hn => ?_
  let S := univ.filter fun x => E.toEvaluableCode.interleavedWord k m x = f x
  let T := univ.filter fun x => E.toEvaluableCode.interleavedWord k n x = f x
  have hs : 16 ≤ S.card := (mem_candidates ..).mp hm
  have ht : 16 ≤ T.card := (mem_candidates ..).mp hn
  have hu := card_union_add_card_inter S T
  have hc := card_le_univ (S ∪ T)
  rw [ZMod.card] at hc
  apply E.toEvaluableCode.interleavedWord_injective (E.enc_injective (by rw [ZMod.card]; decide))
  funext i r
  obtain ⟨P, hP, hPm⟩ := mem_code_iff_eval.mp (E.interleavedWord_mem_code k m r)
  obtain ⟨Q, hQ, hQn⟩ := mem_code_iff_eval.mp (E.interleavedWord_mem_code k n r)
  have hst : 2 ^ 1 ≤ (S ∩ T).card := by omega
  have hk : ((2 ^ 1 : ℕ) : WithBot ℕ) ≤ (S ∩ T).card := by exact_mod_cast hst
  have hPQ : P = Q := by
    refine eq_of_degrees_lt_of_eval_index_eq (S ∩ T) E.dom.injective.injOn
      (hP.trans_le hk) (hQ.trans_le hk) fun x hx => ?_
    rw [hPm, hQn]
    exact congrFun (((mem_filter.mp (mem_inter.mp hx).1).2).trans
      (mem_filter.mp (mem_inter.mp hx).2).2.symm) r
  exact (hPm i).symm.trans (hPQ ▸ hQn i)

/-- The round's joint certificate bounds both nodes of the one-round loop. -/
theorem local_bound (x : FoldStmt R (1 + 1) × (wordSlot K K 1).bundle.Data)
    (u : UniformChallenges (foldLoopSpec R 1)) :
    (foldLoopBadEvents R E 1 (foldThr 16 1 R.loss) dom estimates.mark 1 x).Bounded ⟨u.draw⟩
      (splitLoopError R 1 estimates (fun _ => 1)) := by
  refine foldLoopBadEvents_bounded R E 1 16 dom estimates _ ?_
    (fun j _ => FoldingRound.equalDegreeAffine_claimSoundness _ j)
    ?_ 1 le_rfl x u
  · intro j hj
    obtain rfl : j = 0 := by omega
    exact joint
  · intro j hj y
    obtain rfl : j = 0 := by omega
    exact unique _ _

/--
info: 'Whir.foldTo_cons' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldTo_cons

/--
info: 'Interactive.Generic.Transcript.append_split' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Generic.Transcript.append_split

/--
info: 'Interactive.Choreo.bounded_append_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.bounded_append_uniform

/--
info: 'Interactive.Choreo.Public.oracleAccepts_claim' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.Public.oracleAccepts_claim

/--
info: 'Interactive.Choreo.oracleAccepts_claim' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.oracleAccepts_claim

/--
info: 'Interactive.Choreo.uniform_next' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.uniform_next

/--
info: 'Interactive.Choreo.split_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.split_uniform

/--
info: 'Interactive.Choreo.boundedAt_bindPathKnowledgeStateFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.boundedAt_bindPathKnowledgeStateFunction

/--
info: 'Interactive.Choreo.bindPathKnowledgeStateFunction_extractAlong' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.bindPathKnowledgeStateFunction_extractAlong

/--
info: 'Interactive.Choreo.bindKnowledgeStateFunction_extractAlong_split' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.bindKnowledgeStateFunction_extractAlong_split

/--
info: 'Interactive.Choreo.boundedAt_bindKnowledgeStateFunction_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.boundedAt_bindKnowledgeStateFunction_uniform

/--
info: 'Interactive.Choreo.locallyBounded_bindKnowledgeStateFunction_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.locallyBounded_bindKnowledgeStateFunction_uniform

/--
info: 'Interactive.Choreo.locallyBounded_repeatDownKnowledgeStateFunction_anyUniform'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.locallyBounded_repeatDownKnowledgeStateFunction_anyUniform

/--
info: 'Interactive.Choreo.boundedAt_badEventsKnowledgeStateFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.Choreo.boundedAt_badEventsKnowledgeStateFunction

/--
info: 'Interactive.KnowledgeStateFunction.extractAlong_comapFamily' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.extractAlong_comapFamily

/--
info: 'Interactive.KnowledgeStateFunction.BoundedAt.append' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.BoundedAt.append

/--
info: 'Interactive.OracleVerifier.boundedAt_appendKnowledgeStateFunction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.OracleVerifier.boundedAt_appendKnowledgeStateFunction

/--
info: 'Interactive.KnowledgeStateFunction.boundedAt_ofBadEvents' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Interactive.KnowledgeStateFunction.boundedAt_ofBadEvents

end WhirProtocolTest.Joint

/--
info: 'Finset.card_filter_fiber_gt_div_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Finset.card_filter_fiber_gt_div_le

/--
info: 'Whir.prob_marked_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.prob_marked_le

/--
info: 'Whir.prob_unmarked_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.prob_unmarked_le

/--
info: 'Whir.splitRoundBadEvents_occurs' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.splitRoundBadEvents_occurs

/--
info: 'Whir.foldLoopBadEvents_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldLoopBadEvents_bounded

/--
info: 'Whir.foldLoopError_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldLoopError_sum_le

/--
info: 'WhirProtocolTest.Joint.joint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirProtocolTest.Joint.joint

/--
info: 'WhirProtocolTest.Joint.zero_marked' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirProtocolTest.Joint.zero_marked

/--
info: 'WhirProtocolTest.Joint.local_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WhirProtocolTest.Joint.local_bound

/--
info: 'Whir.foldTo_snoc' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldTo_snoc

/--
info: 'Whir.foldTo_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.foldTo_zero
