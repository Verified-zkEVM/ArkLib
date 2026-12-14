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
messages with the prescribed support at each round. A supported witness lift concerns agreement
and the folded message alone. The round's bad events enforce the claim separately.

## Main definitions

* `Whir.supportedMessages` enumerates the unpadded coefficients and fills the rest with zeros.
* `Whir.FoldingRound.SupportedLift` requires a supported preimage outside exceptional challenges.
* `Whir.FoldingRound.withSupport` declares failure of this lift exceptional.
* `Whir.supportedLoopExtract` searches in reverse round order.

## Main statements

* `Whir.mem_supportedMessages` characterizes the search space.
* `Whir.FoldingRound.SupportedLift.full` specializes the usual row lift to full buffers.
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

/-- Enumerate the supported entries in interleaved order, padding the other slots with zero.
The empty alphabet gives an empty list even if the width is zero. -/
def supportedMessages (elems : List F) (k c D : ℕ) : List (Fin (2 ^ (k + c)) → F) :=
  if elems.isEmpty then [] else
  (messageList elems (2 ^ k * min D (2 ^ c))).map fun m =>
    ofRows k fun u w =>
      if h : w.val < D then m ⟨u.val + 2 ^ k * w.val, by
        have hw : w.val + 1 ≤ min D (2 ^ c) := le_min h w.isLt
        have ht := Nat.mul_le_mul_left (2 ^ k) hw
        rw [Nat.mul_succ] at ht
        omega⟩ else 0

/-- A complete alphabet enumerates exactly the messages satisfying the row bound. -/
theorem mem_supportedMessages {elems : List F} (he : ∀ a, a ∈ elems) (k c D : ℕ)
    (m : Fin (2 ^ (k + c)) → F) :
    m ∈ supportedMessages elems k c D ↔ RowsSupportLT k D m := by
  have hne : elems.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem (he 0))
  simp only [supportedMessages, hne, Bool.false_eq_true, ↓reduceIte, List.mem_map]
  constructor
  · rintro ⟨v, _, rfl⟩ u w h
    rw [rows_ofRows]
    exact dite_eq_right (not_lt.mpr h)
  · intro h
    have hcap : 2 ^ k * min D (2 ^ c) ≤ 2 ^ (k + c) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (min_le_right _ _)
    refine ⟨m ∘ Fin.castLE hcap, mem_messageList he _, ?_⟩
    refine Eq.trans (congrArg (ofRows k) ?_) (ofRows_rows k m)
    funext u w
    split
    · rfl
    · exact (h u w (by omega)).symm

variable [Fintype F] [DecidableEq F] [Fintype ι]

namespace FoldingRound

variable (R : FoldingRound F ι c) (E : ProductEncoding F c ι)

/-- Every supported candidate of the folded word has a supported preimage at the input
threshold, for this particular word and challenge pair. -/
def HasSupportedPreimages (j A D D' : ℕ) (f : ι → Fin (2 ^ (j + 1)) → F)
    (pre : R.PreChal) (ch : R.Chal) : Prop :=
  ∀ w ∈ candidates E.toEvaluableCode j A (fun y => R.foldColumn pre ch (E.dom y) (f y)),
    RowsSupportLT j D' w →
      ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) f,
        RowsSupportLT (j + 1) D m ∧
        R.foldMessage pre ch (castMsg (Nat.add_right_comm j 1 c) m) = w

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
  choose P hdeg heval using fun u =>
    ReedSolomon.mem_code_iff_eval.mp (E.interleavedWord_mem_code j w u)
  have hP (u) : (P u).degree ≤ d := by
    rw [← Polynomial.degree_lt_succ_iff, hd]
    exact hdeg u
  let S := univ.filter fun x => ∀ u,
    (P u).eval (E.dom x) = R.foldColumn pre ch (E.dom x) (f x) u
  have hS : A ≤ S.card := by
    refine ((mem_candidates _ _ _ _ _).mp hw).trans (card_le_card ?_)
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, fun u =>
      (heval u x).trans (congrFun (mem_filter.mp hx).2 u)⟩
  obtain ⟨Q, hQ, hfold, hloss⟩ :=
    hN (fun v x => f x v) (pre, ch) P hne hP hS
  have hrange (v) : (fun x => (Q v).eval (E.dom x)) ∈ LinearMap.range E.toEvaluableCode.enc := by
    rw [E.range_enc, ← hd]
    exact ReedSolomon.evalOnPoints_mem_code_succ_of_degree_le (hQ v).degree_le
  choose r hr using fun v => LinearMap.mem_range.mp (hrange v)
  let m := ofRows (j + 1) r
  have hm (v x) : E.toEvaluableCode.enc (rows (j + 1) m v) x = (Q v).eval (E.dom x) := by
    rw [show rows (j + 1) m = r from rows_ofRows _ _]
    exact congrFun (hr v) x
  refine ⟨m, (mem_candidates _ _ _ _ _).mpr ?_, rowsSupportLT_two_pow _ _, ?_⟩
  · let mismatch (x : ι) := ∃ v, (Q v).eval (E.dom x) ≠ f x v
    have hb : (S.filter mismatch).card ≤ R.loss := hloss
    have ht := card_filter_add_card_filter_not (s := S) mismatch
    have hgood : A - R.loss ≤ (S.filter fun x => ¬ mismatch x).card := by omega
    refine hgood.trans (card_le_card ?_)
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, funext fun v => (hm v x).trans ?_⟩
    exact by_contra fun h => (mem_filter.mp hx).2 ⟨v, h⟩
  · apply E.toEvaluableCode.interleavedWord_injective (E.enc_injective hcard) j
    funext x
    have hcol := hrow pre ch Q (castMsg (Nat.add_right_comm j 1 c) m) hQ hm x
    refine hcol.symm.trans ?_
    have he : E.toEvaluableCode.interleavedWord (j + 1) m x =
        fun v => (Q v).eval (E.dom x) := funext fun v => hm v x
    change R.foldColumn pre ch (E.dom x) (E.toEvaluableCode.interleavedWord (j + 1) m x) = _
    rw [he]
    exact funext fun u => (hfold x u).symm.trans (heval u x)

end FoldingRound

/-- Search the supported candidates in a round, returning zero if none passes both tests. -/
def supportedRoundExtract (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (j A D : ℕ) (word : ι → Fin (2 ^ (j + 1)) → F) (elems : List F)
    (tr : OracleTranscript (foldRoundSpec R)) (w : Fin (2 ^ (j + c)) → F) :
    Fin (2 ^ (j + 1 + c)) → F :=
  ((supportedMessages elems (j + 1) c D).find? fun m =>
    decide (A - R.loss ≤ #(univ.filter fun y =>
      E.toEvaluableCode.interleavedWord (j + 1) m y = word y) ∧
      R.foldMessage tr.1 tr.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m) = w)).getD 0

/-- The search recovers a supported candidate that folds to the prescribed output whenever
such a candidate exists. -/
theorem supportedRoundExtract_spec (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (j A D : ℕ) (word : ι → Fin (2 ^ (j + 1)) → F) (elems : List F) (he : ∀ a, a ∈ elems)
    (tr : OracleTranscript (foldRoundSpec R)) (w : Fin (2 ^ (j + c)) → F)
    (h : ∃ m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) word,
      RowsSupportLT (j + 1) D m ∧
      R.foldMessage tr.1 tr.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m) = w) :
    let m := supportedRoundExtract R E j A D word elems tr w
    m ∈ candidates E.toEvaluableCode (j + 1) (A - R.loss) word ∧
    RowsSupportLT (j + 1) D m ∧
    R.foldMessage tr.1 tr.2.2.1 (castMsg (Nat.add_right_comm j 1 c) m) = w := by
  simp only [mem_candidates, supportedRoundExtract] at h ⊢
  cases hfind : List.find? _ _ with
  | none =>
    obtain ⟨m, hm, hs, heq⟩ := h
    exact False.elim (List.find?_eq_none.mp hfind m
      ((mem_supportedMessages he _ _ _ _).mpr hs) (decide_eq_true ⟨hm, heq⟩))
  | some m =>
    have htest := List.find?_some hfind
    have hm := of_decide_eq_true htest
    exact ⟨hm.1, (mem_supportedMessages he _ _ _ _).mp (List.mem_of_find?_eq_some hfind), hm.2⟩

/-- Undo the folds in reverse order, searching only the first `width (j + 1)` coefficients
of each input row of round `j`. -/
def supportedLoopExtract (R : FoldingRound F ι c) (E : ProductEncoding F c ι)
    (thr : ℕ → ℕ) (dom : ι → F) (elems : List F) (width : ℕ → ℕ) :
    (j : ℕ) → FoldStmt R (j + c) × (wordSlot F ι k).bundle.Data →
      OracleTranscript (foldLoopSpec R j) → (Fin (2 ^ c) → F) → Fin (2 ^ (j + c)) → F
  | 0, _, _, w => castMsg (Nat.zero_add _).symm w
  | j + 1, x, tr, w =>
    let sp := Generic.Transcript.split (foldRoundSpec R) (fun _ => foldLoopSpec R j) tr
    let x' := (((foldRoundAt (B := (wordSlot F ι k).bundle) R j x.1).eval x.2 sp.1).2.1, x.2)
    supportedRoundExtract R E j (thr j) (width (j + 1)) (foldWord R dom (j + 1) x) elems sp.1
      (supportedLoopExtract R E thr dom elems width j x' sp.2 w)

/-- Outside the bad events, a supported witness lifts through all remaining rounds. -/
theorem supportedLoop_lift {n A d : ℕ} (R : FoldingRound F ι n) (E : ProductEncoding F n ι)
    (dom : ι → F) (hdom : ⇑E.dom = dom)
    (thr : ℕ → ℕ) (ht : thr = foldThr A k R.loss)
    (width : ℕ → ℕ)
    (hl : ∀ j < k, R.SupportedLift E j d (thr j) (width (j + 1)) (width j))
    (elems : List F) (he : ∀ a, a ∈ elems) (o : (wordSlot F ι k).bundle.Data)
    (j : ℕ) (s : FoldStmt R (j + n)) (hlen : s.history.length + j = k)
    (tr : OracleTranscript (foldLoopSpec R j)) (w : Fin (2 ^ n) → F)
    (hcl : (foldLoopEval R j s tr).claim.Holds w)
    (hw : CloseTo E.toEvaluableCode (thr 0)
      (fun y => R.foldList (dom y) (foldLoopEval R j s tr).history (o y)) w)
    (hsupp : RowsSupportLT 0 (width 0) (castMsg (Nat.zero_add n).symm w))
    {mark : ℕ → ℝ≥0∞ → Prop}
    (hb : ¬ (foldLoopBadEvents R E d thr dom mark j (s, o)).Occurs tr) :
    foldRel R E j (thr j) (foldWord R dom j) (s, o)
      (supportedLoopExtract R E thr dom elems width j (s, o) tr w) ∧
    RowsSupportLT j (width j) (supportedLoopExtract R E thr dom elems width j (s, o) tr w) := by
  induction j with
  | zero =>
    refine ⟨?_, hsupp⟩
    apply (foldLoopTail_knowledgeTerminal R E (thr 0) (foldWord R dom 0) (s, o) tr w
      ?_).resolve_right hb
    refine ⟨?_, ?_⟩
    · change castMsg _ w ∈ candidates _ _ _ (fun y => R.foldTo (dom y) 0 s.history (o y))
      simp_rw [show ∀ y, R.foldTo (dom y) 0 s.history (o y) =
        fun _ => R.foldList (dom y) s.history (o y) from fun y => funext (foldTo_zero R _ _ _)]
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
      exact (foldTo_snoc R _ _ hlen p _).symm
    have hg : ¬ foldChalBad R E j d (thr j) (foldWord R dom (j + 1)) (s, o) pre msg ch :=
      fun h => hb' (.inl (splitRoundBadEvents_occurs R E j d (thr j)
        (foldWord R dom (j + 1)) mark (s, o) ⟨pre, msg, ch, ⟨⟩⟩ (.inr (.inl h))))
    let w' := supportedLoopExtract R E thr dom elems width j (s', o) tail w
    have hlift := hl j hj f pre ch (fun h => hg (.inl h)) w' (heq.symm ▸ h.1) hs
    obtain ⟨hmem, hsup, heq'⟩ := supportedRoundExtract_spec R E j (thr j) (width (j + 1))
      f elems he ⟨pre, msg, ch, ⟨⟩⟩ w' hlift
    rw [ht']
    refine ⟨⟨hmem, ?_⟩, hsup⟩
    simp only [AllHold, List.mem_singleton, forall_eq]
    apply (LinearClaim.holds_cast (Nat.add_right_comm j 1 n) _ _).mp
    have hpass : (R.updateClaim pre ch msg (s.claim.cast (Nat.add_right_comm j 1 n))).Holds w' :=
      h.2 _ (List.mem_singleton_self _)
    by_contra hfail
    exact hg (.inr ⟨_, hmem, fun h => hfail h.1, heq'.symm ▸ hpass⟩)

/-- Starting with an empty history recovers a supported witness for the original word. -/
theorem supportedLoop_word {n A d : ℕ} {C : EvaluableCode F n ι}
    (R : FoldingRound F ι n) (E : ProductEncoding F n ι) (hE : E.toEvaluableCode = C)
    (dom : ι → F) (hdom : ⇑E.dom = dom)
    (thr : ℕ → ℕ) (ht : thr = foldThr A k R.loss)
    (width : ℕ → ℕ)
    (hl : ∀ j < k, R.SupportedLift E j d (thr j) (width (j + 1)) (width j))
    (elems : List F) (he : ∀ a, a ∈ elems)
    (x : LinearClaim F (k + n) × (wordSlot F ι k).bundle.Data)
    (tr : OracleTranscript (foldLoopSpec R k)) (w : Fin (2 ^ n) → F)
    (hcl : (foldLoopEval R k ⟨x.1, []⟩ tr).claim.Holds w)
    (hw : CloseTo C (thr 0)
      (fun y => R.foldList (dom y) (foldLoopEval R k ⟨x.1, []⟩ tr).history (x.2 y)) w)
    (hsupp : RowsSupportLT 0 (width 0) (castMsg (Nat.zero_add n).symm w))
    {mark : ℕ → ℝ≥0∞ → Prop}
    (hb : ¬ (foldLoopBadEvents R E d thr dom mark k (⟨x.1, []⟩, x.2)).Occurs tr) :
    wordRel C k A x (supportedLoopExtract R E thr dom elems width k (⟨x.1, []⟩, x.2) tr w) ∧
      RowsSupportLT k (width k)
        (supportedLoopExtract R E thr dom elems width k (⟨x.1, []⟩, x.2) tr w) := by
  subst C
  have h := supportedLoop_lift R E dom hdom thr ht width hl elems he x.2 k ⟨x.1, []⟩
    (Nat.zero_add k) tr w hcl hw hsupp hb
  have heq : foldWord R dom k (⟨x.1, []⟩, x.2) = x.2 := by
    funext y i
    simp [foldWord, FoldingRound.foldTo]
  unfold foldRel CandidateRel at h
  rw [heq, show thr k = A by simp [ht, foldThr]] at h
  exact h

end Whir
