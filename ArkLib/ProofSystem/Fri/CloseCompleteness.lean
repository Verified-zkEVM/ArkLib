/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.CompletenessError
public import ArkLib.ProofSystem.Fri.Completeness
public import ArkLib.ProofSystem.Fri.QueryCompleteness
public import ArkLib.ProofSystem.Fri.Soundness

/-!
# Completeness of FRI on inputs close to the code

This file proves that FRI (`Fri.fri`) is complete, with an error, on input words that are close
to the initial Reed–Solomon code but need not lie in it. Suppose the input word, read on the
domain `ω`, has relative distance at most `δ` from the evaluation of a polynomial of degree less
than `2 ^ (∑ j, s j) * d`, and the folds fit in the domain (`∑ j, s j ≤ n`). With uniform
challenges, the honest run of `fri` then accepts and ends in the output relation with probability
at least `1 - completenessError s δ l`, where

  `completenessError s δ l = 1 - (1 - min 1 (2 ^ s 0 * δ)) ^ l`.

The honest prover folds the polynomial, not the word. Every fold round and the final fold are
therefore perfectly complete, as in `Fri.fri_completeness`. Only the query round can reject: a
query fails only when the fiber it reads from the input word meets a position where the word and
the polynomial disagree. A query whose fiber avoids every such position is clean
(`cleanFirstQueries`), and the honest checks pass at it (`foldConsistent_eq_true_of_clean`). At
most a `min 1 (2 ^ s 0 * δ)` fraction of the queries is not clean, so `l` independent uniform
queries are all clean with probability at least `(1 - min 1 (2 ^ s 0 * δ)) ^ l`
(`one_sub_completenessError_le_prob_uniform_queries`).

The proof states completeness outside bad events (`Choreo.CompleteOutside`). The bad event sits at
the query vector and says that the claim is in the output relation and some fold check fails
(`closeQueryBadEvents`). The fold rounds and the final fold have no bad events.
`Choreo.completeOutside_repeatUp` composes the loop of fold rounds in front of the final fold and
the query round. `Choreo.CompleteOutside.completeness` then bounds the failure probability by the
sum of the bad-event bounds along a path, which is `completenessError s δ l`.

## Main definitions

* `Fri.closeFoldRel`: the relation after `i` fold rounds on an input word close to the code. It is
  `Fri.foldRel` with the agreement of the input word replaced by relative distance at most `δ`.
* `Fri.closeFinalRel`: the relation after the final fold, the close analogue of `Fri.finalRel`.
* `Fri.closeQueryBadEvents`: the bad event at the query vector.
* `Fri.closeCompletenessNodeError`: the node errors of completeness, `completenessError s δ l` at
  the query vector and `0` elsewhere.

## Main statements

* `Fri.foldConsistent_eq_true_of_clean`: the honest fold checks pass at every clean query.
* `Fri.closeQueryBadEvents_bounded`: the bad event at the query vector has probability at most
  `completenessError s δ l`, at every claim.
* `Fri.fri_closeCompleteOutside`: `fri` is complete outside the bad events from `closeFoldRel 0` to
  `closeFinalRel`.
* `Fri.fri_closeCompleteness`: the oracle reduction of `fri` is complete from `closeFoldRel 0` to
  `closeFinalRel`, with error `completenessError s δ l`.
* `Fri.closeFoldRel_zero_radius`, `Fri.closeFinalRel_zero_radius`: at radius `0` the relations are
  `foldRel` and `finalRel`.

## Implementation notes

The output relation `closeFinalRel` keeps the input word at relative distance at most `δ` from the
first polynomial. Every later word is the evaluation map of its polynomial, as in `finalRel`. The
verifier never changes the input word, so the output relation cannot say more about it.

The fold rounds form the loop `Choreo.repeatUp`, whose bad events and completeness are
`Choreo.repeatUpBadEvents` and `Choreo.completeOutside_repeatUp`
(`ArkLib/Interactive/Choreo/CompletenessError.lean`).

## References

* [Ben-Sasson, E., Bentov, I., Horesh, Y., Riabzev, M., *Fast Reed–Solomon Interactive Oracle
  Proofs of Proximity*][BBHR18FRI]
-/

@[expose] public section

namespace Fri

open Interactive Interactive.Choreo Interaction Domain CompPoly OracleComp
open PFunctor
open scoped ENNReal NNReal ProbabilityTheory

variable {F : Type} [Field F] [DecidableEq F]
variable {n k : ℕ} (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+)
  (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+) (δ : ℝ≥0) (l : ℕ)

/-! ### The relations -/

/-- **The relation at boundary `i` on an input word close to the code**, after `i` fold rounds,
between the challenges `α`, the words `w` and the prover's polynomial `p`. There are polynomials
`Q 0, …, Q i` that meet four conditions. Each is the fold of the one before it, and the input word
`w 0`, read on the domain `ω`, has relative distance at most `δ` from the evaluations of `Q 0`.
Every later word `w j` is the evaluation map of `Q j`. Finally, `p` is `Q i` and has degree less
than `foldingDegree s d i`. It is `foldRel` with the agreement of the input word replaced by
relative distance at most `δ`, and it is `foldRel` at radius `0` (`closeFoldRel_zero_radius`). -/
def closeFoldRel (i : Fin (k + 1)) :
    Set (((Fin i → F) × (Fin (i + 1) → F → F)) × CPolynomial F) :=
  {x | ∃ Q : Fin (i + 1) → CPolynomial F, FoldsWith s i.isLt.le x.1.1 Q ∧
    (Code.relHammingDist (fun z => x.1.2 0 (ω z)) (fun z => (Q 0).eval (ω z)) : ℝ≥0) ≤ δ ∧
    (∀ j : Fin i, x.1.2 j.succ = fun y => (Q j.succ).eval y) ∧
    x.2 = Q (Fin.last i) ∧ x.2.natDegree < foldingDegree s d i.castSucc}

/-- At boundary `0`, the relation says that the input word, read on `ω`, has relative distance at
most `δ` from the evaluations of `p`, and that `p` has degree less than
`foldingDegree s d 0 = 2 ^ (∑ j, s j) * d`. -/
theorem mem_closeFoldRel_zero (α : Fin 0 → F) (w : Fin 1 → F → F) (p : CPolynomial F) :
    ((α, w), p) ∈ closeFoldRel ω s d δ 0 ↔
      (Code.relHammingDist (fun z => w 0 (ω z)) (fun z => p.eval (ω z)) : ℝ≥0) ≤ δ ∧
        p.natDegree < foldingDegree s d 0 := by
  constructor
  · rintro ⟨Q, -, hw, -, rfl, hdeg⟩
    exact ⟨hw, hdeg⟩
  · rintro ⟨hw, hdeg⟩
    exact ⟨fun _ => p, fun j => j.elim0, hw, fun j => j.elim0, rfl, hdeg⟩

/-- **The relation after the final fold on an input word close to the code**, between the
statement `(α, q)`, the words `w` and the prover's polynomial. There are polynomials
`Q 0, …, Q (k + 1)` that meet four conditions. Each is the fold of the one before it, and the input
word `w 0`, read on the domain `ω`, has relative distance at most `δ` from the evaluations of
`Q 0`. Every later word `w j` is the evaluation map of `Q j`. Finally, `q` is `Q (k + 1)` with
degree less than `d`, and the prover holds `q`. It is `finalRel` with the agreement of the input
word replaced by relative distance at most `δ`. -/
def closeFinalRel : Set ((FinalStatement F k × (Fin (k + 1) → F → F)) × CPolynomial F) :=
  {x | ∃ Q : Fin (k + 2) → CPolynomial F, FoldsWith s le_rfl x.1.1.1 Q ∧
    (Code.relHammingDist (fun z => x.1.2 0 (ω z)) (fun z => (Q 0).eval (ω z)) : ℝ≥0) ≤ δ ∧
    (∀ j : Fin k, x.1.2 j.succ = fun y => (Q j.succ.castSucc).eval y) ∧
    x.1.1.2 = Q (Fin.last (k + 1)) ∧ x.2 = x.1.1.2 ∧ x.1.1.2.natDegree < d}

omit [Field F] in
/-- Two words have relative distance at most `0` exactly when they are equal. -/
theorem relHammingDist_le_zero_iff {u v : Fin (2 ^ n) → F} :
    (Code.relHammingDist u v : ℝ≥0) ≤ 0 ↔ u = v := by
  simp [Code.relHammingDist, hammingDist_eq_zero]

/-- **At radius `0` the close relation is the exact one**: `closeFoldRel ω s d 0 i` is
`foldRel ω s d i`. -/
theorem closeFoldRel_zero_radius (i : Fin (k + 1)) : closeFoldRel ω s d 0 i = foldRel ω s d i := by
  ext x
  simp only [closeFoldRel, foldRel, Set.mem_ofPred_eq, relHammingDist_le_zero_iff, funext_iff]

/-- **At radius `0` the close final relation is the exact one**: `closeFinalRel ω s d 0` is
`finalRel ω s d`. -/
theorem closeFinalRel_zero_radius : closeFinalRel ω s d 0 = finalRel ω s d := by
  ext x
  simp only [closeFinalRel, finalRel, Set.mem_ofPred_eq, relHammingDist_le_zero_iff, funext_iff]

/-! ### The fold rounds and the final fold -/

/-- **The honest fold round keeps the close relation** from boundary `i` to boundary `i + 1`. With
the challenge `β`, the new word and the new polynomial are both `fold s i p β`. The input word does
not change. -/
theorem closeFoldRel_succ (i : Fin k) {α : Fin i → F} {w : Fin (i + 1) → F → F}
    {p : CPolynomial F} (h : ((α, w), p) ∈ closeFoldRel ω s d δ i.castSucc) (β : F) :
    ((Fin.snoc α β, Fin.snoc (α := fun _ => F → F) w fun y => (fold s i.castSucc p β).eval y),
      fold s i.castSucc p β) ∈ closeFoldRel ω s d δ i.succ := by
  obtain ⟨Q, hQ, hw0, hw, rfl, hdeg⟩ := h
  refine ⟨Fin.snoc (α := fun _ => CPolynomial F) Q (fold s i.castSucc (Q (Fin.last i)) β),
    FoldsWith.snoc s i.succ.isLt.le hQ β, ?_, fun j => ?_,
    (Fin.snoc_last (α := fun _ => CPolynomial F) (p := Q) _).symm,
    natDegree_fold_lt s d i.castSucc β hdeg⟩
  · change (Code.relHammingDist
      (fun z => Fin.snoc (α := fun _ => F → F) w
        (fun y => (fold s i.castSucc (Q (Fin.last i)) β).eval y) (Fin.castSucc (0 : Fin (i + 1)))
        (ω z))
      (fun z => (Fin.snoc (α := fun _ => CPolynomial F) Q (fold s i.castSucc (Q (Fin.last i)) β)
        (Fin.castSucc (0 : Fin (i + 1)))).eval (ω z)) : ℝ≥0) ≤ δ
    simp only [Fin.snoc_castSucc]
    exact hw0
  · induction j using Fin.lastCases with
    | last =>
      change Fin.snoc (α := fun _ => F → F) w _ (Fin.last (i + 1)) =
        fun y => (Fin.snoc (α := fun _ => CPolynomial F) (n := i + 1) Q _ (Fin.last (i + 1))).eval y
      rw [Fin.snoc_last, Fin.snoc_last]
      rfl
    | cast j => simp only [Fin.succ_castSucc, Fin.snoc_castSucc]; exact hw j

/-- **Perfect completeness of fold round `i` on close inputs**: every honest run of the round
accepts. The round takes the close relation at boundary `i` to the one at boundary `i + 1`
(`closeFoldRel_succ`). -/
theorem foldRound_closePerfectlyComplete (i : Fin k) :
    PerfectlyComplete (foldRound s i) (closeFoldRel ω s d δ i.castSucc)
      (closeFoldRel ω s d δ i.succ) := by
  rintro ⟨α, w⟩ p hrel obs hobs
  simp only [Choreo.jointRun, foldRound, withInputOracles, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish,
    Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hobs
  obtain ⟨β, -, rfl⟩ := hobs
  exact ⟨rfl, closeFoldRel_succ ω s d δ i hrel β⟩

/-- **Perfect completeness of the final fold on close inputs**: the honest final polynomial
`fold s k p β` has degree less than `foldingDegree s d (k + 1) = d` (`natDegree_fold_lt`). The
degree check therefore passes, and the relation `closeFinalRel` holds. -/
theorem finalFold_closePerfectlyComplete :
    PerfectlyComplete (finalFold s d) (closeFoldRel ω s d δ (Fin.last k))
      (closeFinalRel ω s d δ) := by
  rintro ⟨α, w⟩ p hrel obs hobs
  simp only [Choreo.jointRun, finalFold, withInputOracles, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_send, Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish,
    Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind, support_pure, Set.mem_iUnion,
    Set.mem_singleton_iff, exists_prop, VerifierComp.eval_monadBind, VerifierComp.eval_check,
    VerifierComp.eval_monadPure] at hobs
  obtain ⟨β, -, rfl⟩ := hobs
  obtain ⟨Q, hQ, hw0, hw, rfl, hdeg⟩ := hrel
  have hq := natDegree_fold_lt s d (Fin.last k) β hdeg
  rw [Fin.succ_last, foldingDegree_last] at hq
  refine ⟨by simpa using hq,
    Fin.snoc (α := fun _ => CPolynomial F) Q (fold s (Fin.last k) (Q (Fin.last k)) β),
    FoldsWith.snoc s le_rfl hQ β, ?_, fun j => ?_, ?_, rfl, hq⟩
  · change (Code.relHammingDist (fun z => w 0 (ω z))
      (fun z => (Fin.snoc (α := fun _ => CPolynomial F) (n := k + 1) Q
        (fold s (Fin.last k) (Q (Fin.last k)) β) (Fin.castSucc 0)).eval (ω z)) : ℝ≥0) ≤ δ
    simp only [Fin.snoc_castSucc]
    exact hw0
  · change w j.succ = fun y => (Fin.snoc (α := fun _ => CPolynomial F) (n := k + 1) Q _
      (Fin.castSucc j.succ)).eval y
    rw [Fin.snoc_castSucc]
    exact hw j
  · change _ = Fin.snoc (α := fun _ => CPolynomial F) (n := k + 1) Q _ (Fin.last (k + 1))
    rw [Fin.snoc_last]
    rfl

/-! ### The query round -/

/-- **The honest fold checks pass at every clean query.** Let the words be the evaluations of
polynomials `Q 0, …, Q (k + 1)` that fold into each other with the challenges `α`, except for the
input word `w 0`. Let the query `z` be clean for `w 0` and `Q 0`: every point of the domain in the
fiber of `z` at level `0` is a position where the two agree (`cleanFirstQueries`). If the folds fit
in the domain, the check of `z` at every level `i` passes. The points that `z` reads at level `0`
are the points `ω v` of the domain with `ω v ^ 2 ^ s 0 = ω z ^ 2 ^ s 0` (`fiberPoint_pow`), so
`foldConsistent_eq_true_of_fiber` applies. -/
theorem foldConsistent_eq_true_of_clean {α : Fin (k + 1) → F} {w : Fin (k + 1) → F → F}
    {Q : Fin (k + 2) → CPolynomial F} (hQ : FoldsWith s le_rfl α Q)
    (hw : ∀ j : Fin k, w j.succ = fun y => (Q j.succ.castSucc).eval y) {z : Fin (2 ^ n)}
    (hz : z ∈ cleanFirstQueries ω (s 0 : ℕ) (fun z => w 0 (ω z)) (fun z => (Q 0).eval (ω z)))
    (i : Fin (k + 1)) :
    foldConsistent ω s hs w α (Q (Fin.last (k + 1))) z i = true := by
  refine foldConsistent_eq_true_of_fiber ω s hs hQ hw z (fun t => ?_) i
  obtain ⟨v, hv⟩ : ∃ v, fiberPoint ω s hs z 0 t = ω v ^ 2 ^ foldingPrefix s (Fin.castSucc 0) :=
    ⟨_, subdomain_apply_eq_pow ω _ _⟩
  rw [Fin.castSucc_zero, foldingPrefix_zero, pow_zero, pow_one] at hv
  have hpow := fiberPoint_pow ω s hs z 0 t
  rw [hv, foldPoint, foldingPrefix_succ, Fin.castSucc_zero, foldingPrefix_zero, zero_add] at hpow
  rw [hv]
  exact (mem_cleanFirstQueries ω (s 0 : ℕ) _ _ z).mp hz v hpow

/-- **The bad event of the query round**, from the claim `x = ((α, q), w)` after the final fold.
The query vector `zs` is bad when `x` is in `closeFinalRel` with some prover polynomial and some
fold check `foldConsistent` fails at some query `zs m`. Outside the relation the event is empty. -/
def closeQueryBadEvents (x : FinalStatement F k × (Fin (k + 1) → F → F)) :
    BadEventTree oracleRoles (queryProtocolSpec n l) :=
  .oracleChallenge (fun zs => (∃ p, (x, p) ∈ closeFinalRel ω s d δ) ∧
    ¬ ∀ m i, foldConsistent ω s hs x.2 x.1.1 x.1.2 (zs m) i = true) fun _ => .done

/-- **The query round is complete outside its bad event**, from `closeFinalRel` to itself. If no
fold check fails, the verifier accepts, and the claim and the prover's polynomial do not change. -/
theorem queryRound_closeCompleteOutside :
    CompleteOutside (queryRound ω s hs l) (closeFinalRel ω s d δ) (closeFinalRel ω s d δ)
      (closeQueryBadEvents ω s hs d δ l) := by
  rintro ⟨⟨α, q⟩, w⟩ p hrel obs hobs hclean
  simp only [Choreo.jointRun, queryRound, withInputOracles, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_finish, pure_bind, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, VerifierComp.eval_monadBind,
    eval_checkQueries, VerifierComp.eval_monadPure] at hobs
  obtain ⟨zs, -, rfl⟩ := hobs
  have hpass : ∀ m i, foldConsistent ω s hs w α q (zs m) i = true := by
    by_contra h
    exact hclean (Or.inl ⟨⟨p, hrel⟩, h⟩)
  refine ⟨?_, hrel⟩
  dsimp only
  rw [ite_eq_left]
  simp only [Bool.true_and, List.append_nil, List.all_eq_true, List.mem_flatMap, List.mem_map]
  rintro _ ⟨m, -, i, -, rfl⟩
  exact hpass m i

/-- **The bad event of the query round is rare**, at every claim `x`, honest or not. For `l`
uniform queries, the probability is at most `completenessError s δ l`. If `x` is in
`closeFinalRel`, the honest checks pass at every clean query (`foldConsistent_eq_true_of_clean`),
and `l` uniform queries are all clean with probability at least `1 - completenessError s δ l`
(`one_sub_completenessError_le_prob_uniform_queries`). Otherwise the event is empty. -/
theorem closeQueryBadEvents_bounded (x : FinalStatement F k × (Fin (k + 1) → F → F)) :
    (closeQueryBadEvents ω s hs d δ l x).Bounded ⟨uniformDraw (queryProtocolSpec n l)⟩
      fun _ => (completenessError s δ l : ℝ≥0∞) := by
  classical
  refine ⟨?_, fun _ _ => trivial⟩
  obtain ⟨⟨α, q⟩, w⟩ := x
  change Pr{let zs ← $ᵗ (Fin l → Fin (2 ^ n))}[(∃ p, (((α, q), w), p) ∈ closeFinalRel ω s d δ) ∧
    ¬ ∀ m i, foldConsistent ω s hs w α q (zs m) i = true] ≤ (completenessError s δ l : ℝ≥0∞)
  by_cases hx : ∃ p, (((α, q), w), p) ∈ closeFinalRel ω s d δ
  · obtain ⟨_, Q, hQ, hclose, hw, hq, -, -⟩ := id hx
    dsimp only at hQ hclose hw hq
    subst hq
    let A : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun z => ∀ i, foldConsistent ω s hs w α (Q (Fin.last (k + 1))) z i = true
    have hA : cleanFirstQueries ω (s 0 : ℕ) (fun z => w 0 (ω z)) (fun z => (Q 0).eval (ω z)) ⊆
        A := fun z hz =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, foldConsistent_eq_true_of_clean ω s hs hQ hw hz⟩
    have hlow := one_sub_completenessError_le_prob_uniform_queries ω s (fun z => w 0 (ω z))
      (fun z => (Q 0).eval (ω z)) δ hclose A hA l
    rw [prEvent_congr _ _ (fun zs => ¬ ∀ m, zs m ∈ A) fun zs => by
      simp only [hx, true_and, A, Finset.mem_filter, Finset.mem_univ], prEvent_not_eq_one_sub]
    exact tsub_le_iff_tsub_le.mp hlow
  · rw [prEvent_congr _ _ (fun _ => False) fun zs => by simp only [hx, false_and],
      prEvent_const_of_not _ not_false]
    exact zero_le

/-! ### The whole protocol -/

/-- **The close relation at boundary `i`, indexed by `ℕ`**: `closeFoldRel ω s d δ i` for `i ≤ k`,
and the empty relation after it. `completeOutside_repeatUp` indexes the boundary relations of a
loop by `ℕ`. Only the boundaries `0, …, k` occur in FRI (`closeFoldRelNat_of_lt`). -/
def closeFoldRelNat (i : ℕ) : Set (((Fin i → F) × (Fin (i + 1) → F → F)) × CPolynomial F) :=
  if h : i < k + 1 then closeFoldRel ω s d δ ⟨i, h⟩ else ∅

/-- At a boundary `i ≤ k`, the `ℕ`-indexed relation is `closeFoldRel ω s d δ i`. -/
theorem closeFoldRelNat_of_lt (i : ℕ) (h : i < k + 1) :
    closeFoldRelNat ω s d δ i = closeFoldRel ω s d δ ⟨i, h⟩ :=
  dite_eq_left h

/-- **The bad events after the fold rounds**: none at the final fold, then `closeQueryBadEvents` at
the claim that the final fold outputs. -/
def finalQueryCloseBadEvents (x : (Fin k → F) × (historySlot F k).bundle.Data) :
    BadEventTree oracleRoles (FreeM.append (finalProtocolSpec F) fun _ => queryProtocolSpec n l) :=
  (BadEventTree.none (finalProtocolSpec F)).append (p₂ := fun _ => queryProtocolSpec n l)
    fun tr => closeQueryBadEvents ω s hs d δ l (evalClaim (finalFold s d x.1) x.2 tr)

/-- **The bad events of FRI on close inputs**: none at the fold rounds and the final fold, and
`closeQueryBadEvents` at the query vector. -/
def friCloseBadEvents (x : (Fin 0 → F) × (historySlot F 0).bundle.Data) :
    BadEventTree oracleRoles (friProtocolSpec F n k l) :=
  repeatUpBadEvents (T := fun i => Fin i → F) (B := fun i => (historySlot F i).bundle)
    (W := fun _ => CPolynomial F) (p := fun _ => foldProtocolSpec F) k
    (fun i x => foldRound s i x) (finalQueryCloseBadEvents ω s hs d δ l) x

/-- **FRI is complete outside its bad events** on close inputs, from `closeFoldRel ω s d δ 0` to
`closeFinalRel ω s d δ`. The fold rounds (`foldRound_closePerfectlyComplete`) and the final fold
(`finalFold_closePerfectlyComplete`) are perfectly complete. The query round is complete outside
`closeQueryBadEvents` (`queryRound_closeCompleteOutside`). `Choreo.CompleteOutside.bind` and
`completeOutside_repeatUp` compose them. -/
theorem fri_closeCompleteOutside :
    CompleteOutside (fri ω s hs d l) (closeFoldRel ω s d δ 0) (closeFinalRel ω s d δ)
      (friCloseBadEvents ω s hs d δ l) := by
  have h := completeOutside_repeatUp (T := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
    (p := fun _ => foldProtocolSpec F) k (body := fun i x => foldRound s i x)
    (tail := fun x => (finalFold s d x).bind fun y => queryRound ω s hs l y)
    (badTail := finalQueryCloseBadEvents ω s hs d δ l)
    (closeFoldRelNat ω s d δ)
    (fun i => by
      rw [closeFoldRelNat_of_lt ω s d δ i (by omega),
        closeFoldRelNat_of_lt ω s d δ (i + 1) (by omega)]
      exact foldRound_closePerfectlyComplete ω s d δ i)
    (by
      rw [closeFoldRelNat_of_lt ω s d δ k (by omega)]
      exact (finalFold_closePerfectlyComplete ω s d δ).completeOutside.bind
        (queryRound_closeCompleteOutside ω s hs d δ l))
  rw [closeFoldRelNat_of_lt ω s d δ 0 (by omega)] at h
  exact h

variable (n) in
/-- **The node errors of completeness on close inputs**: `0` at the challenge of every fold round
and at the final challenge, and `completenessError s δ l` at the query vector. It is noncomputable
only because the error is an extended real number. -/
noncomputable def closeCompletenessNodeError :
    ChallengeNode oracleRoles (friProtocolSpec F n k l) → ℝ≥0∞ :=
  repeatNodes (M := fun _ => ℝ≥0∞) k _ (fun _ _ => 0)
    (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (finalProtocolSpec F)
      (fun _ => queryProtocolSpec n l) (fun _ => 0) fun _ _ => completenessError s δ l)

omit [DecidableEq F] in
/-- Every path of FRI meets the query vector once: the errors `closeCompletenessNodeError` along
a path sum to at most `completenessError s δ l`. -/
theorem sum_challengeNodesOn_closeCompletenessNodeError_le
    (path : FreeM.Path (friProtocolSpec F n k l)) :
    ∑ c ∈ challengeNodesOn oracleRoles (friProtocolSpec F n k l) path,
        closeCompletenessNodeError (F := F) n s δ l c ≤ completenessError s δ l := by
  refine (sum_challengeNodesOn_repeatNodes_le k _ _ _ (fun _ => 0)
    (0 + (completenessError s δ l : ℝ≥0∞)) (fun _ => sum_challengeNodesOn_foldProtocolSpec_le F 0)
    (fun path' => (sum_challengeNodesOn_combineDraw (finalProtocolSpec F)
      (fun _ => queryProtocolSpec n l) _ _ path').le.trans
        (add_le_add (sum_challengeNodesOn_finalProtocolSpec_le F _ _)
          (sum_challengeNodesOn_queryProtocolSpec_le n l _ _))) path).trans_eq ?_
  simp

variable [SampleableType F]

/-- **The bad events of FRI on close inputs are bounded** by `closeCompletenessNodeError` under
the uniform sampler, at every input claim. The fold rounds and the final fold have no bad events
(`BadEventTree.bounded_none`), and the bad event of the query round is bounded at every claim
(`closeQueryBadEvents_bounded`), which is what `BadEventTree.bounded_append` and
`repeatUpBadEvents_bounded` need. -/
theorem friCloseBadEvents_bounded (x : (Fin 0 → F) × (historySlot F 0).bundle.Data) :
    (friCloseBadEvents ω s hs d δ l x).Bounded ⟨uniformDraw (friProtocolSpec F n k l)⟩
      (closeCompletenessNodeError n s δ l) := by
  rw [uniformDraw_repeatProtocolSpec]
  refine repeatUpBadEvents_bounded (T := fun i => Fin i → F)
    (B := fun i => (historySlot F i).bundle) (W := fun _ => CPolynomial F)
    (p := fun _ => foldProtocolSpec F) k (body := fun i x => foldRound s i x) (fun y => ?_) x
  rw [uniformDraw_append]
  exact BadEventTree.bounded_append _ _ ⟨uniformDraw (finalProtocolSpec F)⟩
    (fun _ => ⟨uniformDraw (queryProtocolSpec n l)⟩) (fun _ => 0)
    (fun _ _ => (completenessError s δ l : ℝ≥0∞)) (BadEventTree.bounded_none _)
    fun _ _ => closeQueryBadEvents_bounded ω s hs d δ l _

/-- **Completeness of FRI on inputs close to the code.** Suppose the input word, read on the domain
`ω`, has relative distance at most `δ` from the evaluations of a polynomial of degree less than
`2 ^ (∑ j, s j) * d` (`closeFoldRel ω s d δ 0`, see `mem_closeFoldRel_zero`), and the folds fit in
the domain. With every challenge drawn uniformly, the oracle reduction of `fri` is complete into
`closeFinalRel ω s d δ` with error `completenessError s δ l = 1 - (1 - min 1 (2 ^ s 0 * δ)) ^ l`.
At `δ = 0` the error is `0` (`completenessError_zero`), and the relations are those of
`fri_completeness` (`closeFoldRel_zero_radius`, `closeFinalRel_zero_radius`).

The proof applies `Choreo.CompleteOutside.completeness` to `fri_closeCompleteOutside` with the
bound `friCloseBadEvents_bounded`, and sums the errors along each path with
`sum_challengeNodesOn_closeCompletenessNodeError_le`. -/
theorem fri_closeCompleteness :
    (Choreo.oracleReduction (fri ω s hs d l)).completeness (closeFoldRel ω s d δ 0)
      (closeFinalRel ω s d δ) (completenessError s δ l) :=
  OracleReduction.completeness_mono
    ((fri_closeCompleteOutside ω s hs d δ l).completeness fun stmt _ _ =>
      friCloseBadEvents_bounded ω s hs d δ l stmt)
    (iSup_le (sum_challengeNodesOn_closeCompletenessNodeError_le s δ l))

end Fri
