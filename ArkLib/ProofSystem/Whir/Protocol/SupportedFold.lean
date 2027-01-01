/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Protocol.LevelSecurity

/-!
# Extracting WHIR folds with row support bounds

A transition may fold in a wider buffer than the committed rows. Its extractor searches only
decoded messages with the prescribed support at each round. A supported witness can disagree
with the word on at most the allowed number of folded agreements.
The round's bad events enforce the claim separately.

## Main definitions

* `Whir.supportedRoundExtract` checks agreement, folding and row support.
* `Whir.FoldingRound.SupportedLift` requires a supported preimage outside exceptional challenges.
* `Whir.FoldingRound.withSupport` declares failure of this lift exceptional.
* `Whir.supportedLoopExtract` searches in reverse round order.

## Main statements

* `Whir.supportedRoundExtract_spec` recovers a supported preimage from the decoding trials.
* `Whir.FoldingRound.SupportedLift.full` specializes the usual row lift to full buffers.
* `Whir.supportedRound_knowledgeTerminal` recovers a valid input or identifies a bad event.
* `Whir.supportedLoop_word` recovers a close input satisfying both the claim and the row bound.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open Interactive Interactive.Choreo OracleComp PFunctor Finset
open scoped ENNReal

variable {F ι : Type} [Field F] {k c : ℕ}

variable [Fintype F] [DecidableEq F] [Fintype ι]

namespace FoldingRound

variable (R : FoldingRound F ι c) (E : ProductEncoding F c ι)

/-- Every supported candidate of the folded word has a supported preimage at the input
threshold. The preimage disagrees on at most `R.loss` of the folded agreements. -/
def HasSupportedPreimages (j A D D' : ℕ) (f : ι → Fin (2 ^ (j + 1)) → F)
    (pre : R.PreChal) (ch : R.Chal) : Prop :=
  ∀ w ∈ candidates E.toEvaluableCode j A (fun y => R.foldColumn pre ch (E.dom y) (f y)),
    RowsSupportLT j D' w →
      ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) f,
        RowsSupportLT (j + 1) D m ∧
        R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m) = w ∧
        ((agreeSet R E j pre ch f w).filter fun x =>
          E.toEvaluableCode.interleavedWord (j + 1) m x ≠ f x).card ≤ R.loss

/-- Outside the exceptional set, every close supported output lifts to a close supported input.
The lift makes no assumption about the prover's message or the validity of the input claim. -/
def SupportedLift (j d A D D' : ℕ) : Prop :=
  ∀ (f : ι → Fin (2 ^ (j + 1)) → F) (pre : R.PreChal) (ch : R.Chal),
    ¬ R.exceptional E.dom d A (fun v y => f y v) (pre, ch) →
      R.HasSupportedPreimages E j A D D' f pre ch

/-- Use exactly the failure of supported lifting as the exceptional event for the chosen code.
All messages, challenge spaces and folding operations remain unchanged. The MCA estimate must
bound this exceptional set for the chosen widths. -/
def withSupport (width : ℕ → ℕ) : FoldingRound F ι c :=
  { R with
    exceptional := fun {j} _ _ A f z =>
      ¬ R.HasSupportedPreimages E j A (width (j + 1)) (width j) (fun y v => f v y) z.1 z.2 }

/-- The support-specific exceptional set suffices at every round and threshold. -/
theorem withSupport_lift (width : ℕ → ℕ) (j d A : ℕ) :
    (R.withSupport E width).SupportedLift E j d A (width (j + 1)) (width j) :=
  fun _ _ _ h => not_not.mp h

/-- The ordinary polynomial witness lift supplies the support condition at full width. -/
theorem SupportedLift.full (j d A : ℕ) (hd : d + 1 = 2 ^ c) (hcard : 2 ^ c ≤ Fintype.card ι)
    (hrow : R.RowLiftCompat E j d) (hN : R.NonExceptionalWitnessLift E.dom j d A) :
    R.SupportedLift E j d A (2 ^ c) (2 ^ c) := by
  intro f pre ch hne w hw _
  obtain ⟨m, hm, heq, herr⟩ := exists_fold_candidate R E j d A hd hcard hrow hN f pre ch hne w hw
  exact ⟨m, hm, rowsSupportLT_two_pow _ _, heq, herr⟩

end FoldingRound

/-- Check the zero padding of every row in a finite message. -/
instance instDecidableRowsSupportLT (D : ℕ) (m : Fin (2 ^ (k + c)) → F) :
    Decidable (RowsSupportLT k D m) := by
  unfold RowsSupportLT
  infer_instance

variable [LinearOrder ι]

/-- Return the first decoded preimage that passes agreement, folding and row support. -/
def supportedRoundExtract (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (j A D : ℕ) (word : ι → Fin (2 ^ (j + 1)) → F)
    (tr : OracleTranscript (foldRoundSpec R)) (w : Fin (2 ^ (j + c)) → F) :
    Fin (2 ^ (j + 1 + c)) → F :=
  ((decodeTrials R E j tr.1 tr.2.2.1 word w).find? fun m =>
    decide (A - R.loss ≤ #(univ.filter fun y =>
      E.toEvaluableCode.interleavedWord (j + 1) m y = word y) ∧
      RowsSupportLT (j + 1) D m ∧
      R.foldMessage tr.1 tr.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m) = w)).getD 0

/-- A supported lift with at most `R.loss` mismatches on the folded agreements guarantees
that the decoder returns a supported candidate folding to the prescribed output. -/
theorem supportedRoundExtract_spec (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (j A D : ℕ) (word : ι → Fin (2 ^ (j + 1)) → F)
    (hA : 2 ^ c + R.loss ≤ A)
    (tr : OracleTranscript (foldRoundSpec R)) (w : Fin (2 ^ (j + c)) → F)
    (hw : w ∈ candidates E.toEvaluableCode j A
      (fun y => R.foldColumn tr.1 tr.2.2.1 (E.dom y) (word y)))
    (h : ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) word,
      RowsSupportLT (j + 1) D m ∧
      R.foldMessage tr.1 tr.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m) = w ∧
      ((agreeSet R E j tr.1 tr.2.2.1 word w).filter fun x =>
        E.toEvaluableCode.interleavedWord (j + 1) m x ≠ word x).card ≤ R.loss) :
    let m := supportedRoundExtract R E j A D word tr w
    m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) word ∧
    RowsSupportLT (j + 1) D m ∧
    R.foldMessage tr.1 tr.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m) = w := by
  simp only [mem_candidates, supportedRoundExtract] at h ⊢
  cases hfind : List.find? _ _ with
  | none =>
    obtain ⟨m, hm, hs, heq, herr⟩ := h
    exact False.elim (List.find?_eq_none.mp hfind m
      (mem_decodeTrials R E j _ _ _ _ m (hA.trans ((mem_candidates ..).mp hw)) herr)
      (decide_eq_true ⟨hm, hs, heq⟩))
  | some m =>
    have htest := List.find?_some hfind
    exact of_decide_eq_true htest

/-- A supported witness satisfying the updated claim yields a supported input satisfying
the original claim, unless the transcript contains a bad challenge. -/
theorem supportedRound_knowledgeTerminal {B : OracleBundle}
    (R : FoldingRound F ι c) (E : ProductEncoding F c ι) (j d A D D' : ℕ)
    (word : FoldStmt R (j + 1 + c) × B.Data → ι → Fin (2 ^ (j + 1)) → F)
    (hl : R.SupportedLift E j d A D D') (hA : 2 ^ c + R.loss ≤ A)
    (x : FoldStmt R (j + 1 + c) × B.Data) (tr : OracleTranscript (foldRoundSpec R))
    (w : Fin (2 ^ (j + c)) → F)
    (hw : w ∈ candidates E.toEvaluableCode j A
      (fun y => R.foldColumn tr.1 tr.2.2.1 (E.dom y) (word x y)))
    (hs : RowsSupportLT j D' w)
    (hpass : (R.updateClaim tr.1 tr.2.2.1 tr.2.1
      (x.1.claim.cast (Nat.add_right_comm j 1 c))).Holds w) :
    let m := supportedRoundExtract R E j A D (word x) tr w
    ((x, m) ∈ foldRel R E (j + 1) (A - R.loss) word ∧ RowsSupportLT (j + 1) D m) ∨
      (foldRoundBadEvents R E j d A word x).Occurs tr := by
  obtain ⟨pre, msg, ch, ⟨⟩⟩ := tr
  by_cases hb : foldChalBad R E j d A word x pre msg ch
  · exact .inr (.inr (.inl hb))
  have lift := hl (word x) pre ch (fun h => hb (.inl h)) w hw hs
  obtain ⟨hm, hsup, heq⟩ := supportedRoundExtract_spec R E j A D (word x) hA
    ⟨pre, msg, ch, ⟨⟩⟩ w hw lift
  refine .inl ⟨⟨hm, ?_⟩, hsup⟩
  simp only [AllHold, List.mem_singleton, forall_eq]
  apply (LinearClaim.holds_cast (Nat.add_right_comm j 1 c) _ _).mp
  by_contra hfail
  exact hb (.inr ⟨_, hm, fun h => hfail h.1, heq.symm ▸ hpass⟩)

/-- Undo the folds in reverse order, checking the row width at each round. -/
def supportedLoopExtract (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (width : ℕ → ℕ) :
    (j : ℕ) → FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data →
      OracleTranscript (foldLoopSpec R j) → (Fin (2 ^ c) → F) → Fin (2 ^ (j + c)) → F
  | 0, _, _, w => castMsg (Nat.zero_add _).symm w
  | j + 1, x, tr, w =>
    let sp := Generic.Transcript.split (foldRoundSpec R) (fun _ => foldLoopSpec R j) tr
    let x' := (((foldRoundAt (B := (wordSlot F ι k).bundle) R j x.1).eval x.2 sp.1).2.1, x.2)
    supportedRoundExtract R E j (thr j) (width (j + 1)) (foldWord R dom (j + 1) x) sp.1
      (supportedLoopExtract R E thr dom width j x' sp.2 w)

/-- Outside the bad events, a supported witness lifts through all remaining rounds. -/
theorem supportedLoop_lift {n A d : ℕ} (R : FoldingRound F ι n) (E : ProductEncoding F n ι)
    (dom : ι → F) (hdom : ⇑E.dom = dom)
    (thr : ℕ → ℕ) (ht : thr = foldThr A k R.loss)
    (width : ℕ → ℕ)
    (hl : ∀ j < k, R.SupportedLift E j d (thr j) (width (j + 1)) (width j))
    (hA : ∀ j < k, 2 ^ n + R.loss ≤ thr j) (o : (wordSlot F ι k).bundle.Data)
    (j : ℕ) (s : FoldStmt R (j + n)) (hlen : s.history.length + j = k)
    (tr : OracleTranscript (foldLoopSpec R j)) (w : Fin (2 ^ n) → F)
    (hcl : (foldLoopEval R j s tr).claim.Holds w)
    (hw : CloseTo E.toEvaluableCode (thr 0)
      (fun y => R.foldList (dom y) (foldLoopEval R j s tr).history (o y)) w)
    (hsupp : RowsSupportLT 0 (width 0) (castMsg (Nat.zero_add n).symm w))
    {mark : ℕ → ℝ≥0∞ → Prop}
    (hb : ¬ (foldLoopBadEvents R E d thr dom mark j (s, o)).Occurs tr) :
    ((s, o), supportedLoopExtract R E thr dom width j (s, o) tr w) ∈
      foldRel R E j (thr j) (foldWord R dom j) ∧
    RowsSupportLT j (width j) (supportedLoopExtract R E thr dom width j (s, o) tr w) := by
  induction j with
  | zero =>
    refine ⟨?_, hsupp⟩
    apply (foldLoopTail_knowledgeTerminal R E (thr 0) (foldWord R dom 0) (s, o) tr w
      ?_).resolve_right hb
    refine ⟨?_, ?_⟩
    · change castMsg (Nat.zero_add n).symm w ∈
        candidates E.toEvaluableCode 0 (thr 0) (fun y => R.foldTo (dom y) 0 s.history (o y))
      simp_rw [show ∀ y, R.foldTo (dom y) 0 s.history (o y) =
          fun _ => R.foldList (dom y) s.history (o y) from
        fun y => funext (foldTo_zero R _ _ _ (by omega))]
      exact (closeTo_iff_mem_candidates ..).mp hw
    · simp only [AllHold, List.mem_singleton, forall_eq]
      exact (LinearClaim.holds_cast (Nat.zero_add n).symm _ _).mpr hcl
  | succ j ih =>
    obtain ⟨pre, msg, ch, tail⟩ := tr
    let p : R.PreChal × R.Chal := (pre, ch)
    let s' : FoldStmt R (j + n) :=
      ⟨R.updateClaim pre ch msg (s.claim.cast (Nat.add_right_comm j 1 n)), s.history ++ [p]⟩
    have hj : j < k := by omega
    have ht' : thr (j + 1) = thr j - R.loss := by
      rw [ht, foldThr_succ A R.loss hj]
    rw [foldLoopBadEvents] at hb
    have hb' := mt (BadEventTree.occurs_append (roles := oracleRoles)
      (p₁ := foldRoundSpec R) (p₂ := fun _ => foldLoopSpec R j)
      (splitRoundBadEvents R E j d (thr j) (foldWord R dom (j + 1)) mark (s, o))
      (fun t => foldLoopBadEvents R E d thr dom mark j
        (((foldRoundAt (B := (wordSlot F ι k).bundle) R j s).eval o t).2.1, o))
      ⟨pre, msg, ch, ⟨⟩⟩ tail).mpr hb
    obtain ⟨h, hs⟩ := ih s' (by simp [s']; omega) tail hcl hw (fun h => hb' (.inr h))
    let f := foldWord R dom (j + 1) (s, o)
    have heq : (fun y => R.foldColumn pre ch (E.dom y) (f y)) = foldWord R dom j (s', o) := by
      funext y
      simp only [f, foldWord, hdom]
      exact (foldTo_snoc R _ _ p _).symm
    let w' := supportedLoopExtract R E thr dom width j (s', o) tail w
    rw [ht']
    apply Or.resolve_right (supportedRound_knowledgeTerminal R E j d (thr j) (width (j + 1))
      (width j) (foldWord R dom (j + 1)) (hl j hj) (hA j hj) (s, o) ⟨pre, msg, ch, ⟨⟩⟩ w'
      (heq.symm ▸ h.1) hs (h.2 _ (List.mem_singleton_self _)))
    exact fun h => hb' (.inl (splitRoundBadEvents_occurs _ _ _ _ _ _ _ _ _ h))

/-- Starting with an empty history recovers a supported witness for the original word. -/
theorem supportedLoop_word {n A d : ℕ} {C : EvaluableCode F n ι}
    (R : FoldingRound F ι n) (E : ProductEncoding F n ι) (hE : E.toEvaluableCode = C)
    (dom : ι → F) (hdom : ⇑E.dom = dom)
    (thr : ℕ → ℕ) (ht : thr = foldThr A k R.loss)
    (width : ℕ → ℕ)
    (hl : ∀ j < k, R.SupportedLift E j d (thr j) (width (j + 1)) (width j))
    (hA : ∀ j < k, 2 ^ n + R.loss ≤ thr j)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec R k)) (w : Fin (2 ^ n) → F)
    (hcl : (foldLoopEval R k ⟨x.1, []⟩ tr).claim.Holds w)
    (hw : CloseTo C (thr 0)
      (fun y => R.foldList (dom y) (foldLoopEval R k ⟨x.1, []⟩ tr).history (x.2 y)) w)
    (hsupp : RowsSupportLT 0 (width 0) (castMsg (Nat.zero_add n).symm w))
    {mark : ℕ → ℝ≥0∞ → Prop}
    (hb : ¬ (foldLoopBadEvents R E d thr dom mark k (⟨x.1, []⟩, x.2)).Occurs tr) :
    (x, supportedLoopExtract R E thr dom width k (⟨x.1, []⟩, x.2) tr w) ∈ wordRel C k A ∧
      RowsSupportLT k (width k)
        (supportedLoopExtract R E thr dom width k (⟨x.1, []⟩, x.2) tr w) := by
  subst C
  have h := supportedLoop_lift R E dom hdom thr ht width hl hA x.2 k ⟨x.1, []⟩
    (Nat.zero_add k) tr w hcl hw hsupp hb
  have heq : foldWord R dom k (⟨x.1, []⟩, x.2) = x.2 := by
    funext y i
    simp [foldWord, FoldingRound.foldTo, FoldingRound.foldToRev]
  rw [mem_foldRel_iff] at h
  rw [heq, show thr k = A by simp [ht, foldThr]] at h
  exact h

end Whir
