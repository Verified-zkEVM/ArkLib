/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.KnowledgeTree
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Suffix.ArraySoundness

/-!
# Sumcheck transitions in the Binius64 knowledge tree

The schedule fixes which compressed message is pending at a field draw. The
degree-two bound then applies to the execution's accumulated rounds and challenges.

## Main definitions

* `SuffixPrefix.sumcheckClaim`
* `SuffixPrefix.sumcheckState`

## Main statements

* `sumcheckState_empty_iff`
* `SuffixPrefix.Reachable.sumcheckState_polynomial_back`
* `SuffixPrefix.sumcheckState_word_iff`
* `SuffixPrefix.Reachable.field_sumcheck_bound`
* `challenge_values_push_eq_snoc`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening.Suffix

open OracleSpec OracleComp
open scoped ENNReal

variable {F : Type} [SampleableType F] {config : AdditiveFri.Config}

omit [SampleableType F] in
private theorem split_pending_message (messages : Array (CompressedSumcheck.RoundMessage F)) (i : ℕ)
    (hSize : messages.size = i + 1) :
    messages = messages.pop.push (messages[i]'(by omega)) := by
  obtain ⟨previous, last, rfl⟩ := Array.exists_push_of_size_eq_add_one hSize
  have hi : previous.size = i := Nat.succ.inj (by simpa using hSize)
  subst i
  simp

open MvPolynomial RingSwitching.Packing.ProductSumcheck
open scoped NNReal

/-- The executable running sumcheck claim after all the received field challenges.
A message without its challenge does not contribute to the zipped list. -/
def SuffixPrefix.sumcheckClaim [CommRing F] (p : SuffixPrefix F) (target : F) : F :=
  CompressedSumcheck.finalClaim target (p.rounds.toList.zip p.challenges.toList)

/-- The residual sum agrees with the running claim, and any pending compressed message
agrees with the honest round polynomial. -/
def SuffixPrefix.sumcheckState [CommRing F] [BEq F] [LawfulBEq F] (p : SuffixPrefix F)
    (stmt : Opening.Statement F config.challengeCount) (w : SuffixWitness F config) : Prop :=
  p.sumcheckClaim stmt.target = hypercubeSum config.challengeCount (MLE stmt.multiplier * MLE w)
    p.challenges.size (fun j => p.challenges.getD j.val 0) ∧
  ∀ (h : p.challenges.size < config.challengeCount) (msg : CompressedSumcheck.RoundMessage F),
    p.rounds[p.challenges.size]? = some msg →
      msg = CompressedSumcheck.honestMessage ⟨p.challenges.size, h⟩ stmt.multiplier w
        (fun j => p.challenges.getD j.val 0)

omit [SampleableType F] in
/-- At the empty prefix the sumcheck relation is the claimed Boolean product sum. -/
theorem sumcheckState_empty_iff [CommRing F] [BEq F] [LawfulBEq F]
    (stmt : Opening.Statement F config.challengeCount) (w : SuffixWitness F config) :
    (SuffixPrefix.empty F).sumcheckState stmt w ↔
      stmt.target = ∑ y, stmt.multiplier y * w y := by
  simp only [SuffixPrefix.sumcheckState, SuffixPrefix.sumcheckClaim, SuffixPrefix.empty,
    Array.toList_empty, Array.size_empty, List.zip_nil_left, CompressedSumcheck.finalClaim,
      List.foldl_nil]
  have hEmpty : (fun j : Fin 0 => (#[] : Array F).getD j.val 0) = Fin.elim0 :=
    funext fun j => j.elim0
  rw [hEmpty, hypercubeSum_zero]
  simp [eval_mul, MLE_eval_zeroOne]

omit [SampleableType F] in
private theorem zip_push_message (rounds : Array (CompressedSumcheck.RoundMessage F)) (challenges :
  Array F)
    (msg : CompressedSumcheck.RoundMessage F) (hSize : rounds.size = challenges.size) :
    (rounds.push msg).toList.zip challenges.toList = rounds.toList.zip challenges.toList := by
  calc
    _ = (rounds.toList ++ [msg]).zip (challenges.toList ++ []) := by simp
    _ = _ := by rw [List.zip_append (by simpa using hSize)]; simp

omit [SampleableType F] in
/-- Sending a compressed message may strengthen the sumcheck state, but cannot turn a
false residual claim into a true one. -/
theorem SuffixPrefix.Reachable.sumcheckState_polynomial_back [CommRing F] [BEq F] [LawfulBEq F]
    {rest : List Move} {p : SuffixPrefix F} (hp : Reachable F config (.polynomial :: rest) p)
    (stmt : Opening.Statement F config.challengeCount) (w : SuffixWitness F config)
    (msg : CompressedSumcheck.RoundMessage F) (hAfter : (p.push .polynomial msg).sumcheckState stmt
      w) :
    p.sumcheckState stmt w := by
  obtain ⟨pending, hShape, hSize⟩ := hp.sumcheck_shape
  cases hShape
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hSize
  refine ⟨?_, fun _ _ h => ?_⟩
  · have h := hAfter.1
    change CompressedSumcheck.finalClaim stmt.target ((p.rounds.push msg).toList.zip
      p.challenges.toList) =
      _ at h
    rw [zip_push_message _ _ _ hSize] at h
    exact h
  · rw [getElem?_neg p.rounds p.challenges.size (by omega)] at h
    contradiction

omit [SampleableType F] in
/-- Sending an oracle does not change the running sumcheck claim or the pending message. -/
theorem SuffixPrefix.sumcheckState_word_iff [CommRing F] [BEq F] [LawfulBEq F]
    (p : SuffixPrefix F) (stmt : Opening.Statement F config.challengeCount)
    (w : SuffixWitness F config) {n : ℕ} (word : Word F n) :
    (p.push (.word n) word).sumcheckState stmt w ↔ p.sumcheckState stmt w :=
  Iff.rfl

/-- The pending compressed message of any reachable field node obeys the executable
sumcheck collision bound. No folding assumption is needed for this component. -/
theorem SuffixPrefix.Reachable.field_sumcheck_bound [CommRing F] [BEq F] [LawfulBEq F]
    [NoZeroDivisors F] [Fintype F] {rest : List Move} {p : SuffixPrefix F}
    (hp : Reachable F config (.fieldChallenge :: rest) p)
    (stmt : Opening.Statement F config.challengeCount)
    (compatible : SuffixWitness F config → Prop)
    (unique : ∀ ⦃a b⦄, compatible a → compatible b → a = b) :
    let i : Fin config.challengeCount := ⟨p.challenges.size, hp.field_sizes.2⟩
    let last := p.rounds[i.val]'(by
      change p.challenges.size < p.rounds.size
      rw [hp.field_sizes.1]
      exact Nat.lt_succ_self _)
    let earlier : Fin i → F := fun j => p.challenges.getD j.val 0
    let claim :=
      CompressedSumcheck.finalClaim stmt.target (p.rounds.pop.toList.zip p.challenges.toList)
    Pr{let c ← $ᵗ F}[∃ w, compatible w ∧
      ¬ CompressedSumcheck.beforeChallenge i stmt.multiplier w earlier last claim ∧
      Opening.roundTarget stmt.target p.rounds (p.challenges.push c) =
        some (hypercubeSum config.challengeCount (MLE stmt.multiplier * MLE w) (i + 1)
          (Fin.snoc earlier c))] ≤ (((2 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  let i : Fin config.challengeCount := ⟨p.challenges.size, hp.field_sizes.2⟩
  let last := p.rounds[i.val]'(by
    change p.challenges.size < p.rounds.size
    rw [hp.field_sizes.1]
    exact Nat.lt_succ_self _)
  have hPop : p.rounds.pop.size = i.val := by
    simp [i, hp.field_sizes.1]
  have hSplit : p.rounds = p.rounds.pop.push last :=
    split_pending_message p.rounds i.val hp.field_sizes.1
  refine (prEvent_mono _ _ _ ?_).trans
    (prob_roundTarget_push_eq_residual_le i stmt.multiplier stmt.target p.rounds.pop
      p.challenges last hPop rfl compatible unique)
  rintro c ⟨w, hCompatible, hBefore, hAfter⟩
  refine ⟨w, hCompatible, hBefore, ?_⟩
  rw [← hSplit]
  exact hAfter

/-! ### Challenge prefix and residual state -/

omit [SampleableType F] in
/-- Reading challenges after appending a field value extends the challenge tuple by that value. -/
theorem challenge_values_push_eq_snoc [Zero F] (challenges : Array F) (c : F) :
    (fun j : Fin (challenges.size + 1) => (challenges.push c).getD j.val 0) =
      Fin.snoc (fun j : Fin challenges.size => challenges.getD j.val 0) c := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [Array.getD_eq_getD_getElem?]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem_push_lt i.isLt]

omit [SampleableType F] in
private theorem prefix_states_of_field [CommRing F] [BEq F] [LawfulBEq F]
    {rest : List Move} {p : SuffixPrefix F} (hp : SuffixPrefix.Reachable F config
      (.fieldChallenge :: rest) p)
    (stmt : Opening.Statement F config.challengeCount) (w : SuffixWitness F config) (c : F) :
    let i : Fin config.challengeCount := ⟨p.challenges.size, hp.field_sizes.2⟩
    let last := p.rounds[i.val]'(by
      change p.challenges.size < p.rounds.size
      rw [hp.field_sizes.1]
      exact Nat.lt_succ_self _)
    let earlier : Fin i → F := fun j => p.challenges.getD j.val 0
    let claim :=
      CompressedSumcheck.finalClaim stmt.target (p.rounds.pop.toList.zip p.challenges.toList)
    (CompressedSumcheck.beforeChallenge i stmt.multiplier w earlier last claim →
      p.sumcheckState stmt w) ∧
      ((p.push .fieldChallenge c).sumcheckState stmt w →
        CompressedSumcheck.afterChallenge i stmt.multiplier w earlier last claim c) := by
  let i : Fin config.challengeCount := ⟨p.challenges.size, hp.field_sizes.2⟩
  have hLt : i.val < p.rounds.size := by
    change p.challenges.size < p.rounds.size
    rw [hp.field_sizes.1]
    exact Nat.lt_succ_self _
  let last := p.rounds[i.val]
  let claim :=
    CompressedSumcheck.finalClaim stmt.target (p.rounds.pop.toList.zip p.challenges.toList)
  have hPop : p.rounds.pop.size = p.challenges.size := by simp [hp.field_sizes.1]
  have hSplit : p.rounds = p.rounds.pop.push last :=
    split_pending_message p.rounds i.val hp.field_sizes.1
  have hZip : p.rounds.toList.zip p.challenges.toList =
      p.rounds.pop.toList.zip p.challenges.toList :=
    (congrArg (fun rounds : Array (CompressedSumcheck.RoundMessage F) =>
      rounds.toList.zip p.challenges.toList) hSplit).trans (zip_push_message _ _ _ hPop)
  constructor
  · rintro ⟨hClaim, hLast⟩
    refine ⟨?_, fun h msg hMsg => ?_⟩
    · change CompressedSumcheck.finalClaim stmt.target (p.rounds.toList.zip p.challenges.toList) = _
      rw [hZip]
      exact hClaim
    · rw [getElem?_pos p.rounds p.challenges.size hLt] at hMsg
      exact (Option.some.inj hMsg).symm.trans hLast
  · intro hAfter
    have hRun : Opening.roundTarget stmt.target p.rounds (p.challenges.push c) =
        some (last.evaluate claim c) := by
      calc
        _ = Opening.roundTarget stmt.target (p.rounds.pop.push last) (p.challenges.push c) :=
          congrArg (fun rounds =>
            Opening.roundTarget stmt.target rounds (p.challenges.push c)) hSplit
        _ = _ := by
          rw [roundTarget_push _ _ _ _ _ hPop]
          simp [Opening.roundTarget, hPop, claim]
    have hRaw := hAfter.1
    change CompressedSumcheck.finalClaim stmt.target (p.rounds.toList.zip (p.challenges.push
      c).toList) =
      hypercubeSum config.challengeCount (MLE stmt.multiplier * MLE w) (p.challenges.push c).size
        (fun j => (p.challenges.push c).getD j.val 0) at hRaw
    have hRawSize : p.rounds.size = (p.challenges.push c).size := by
      simp [hp.field_sizes.1]
    simp only [Opening.roundTarget, hRawSize, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      at hRun
    change some (CompressedSumcheck.finalClaim stmt.target (p.rounds.toList.zip
      (p.challenges.push c).toList)) = some (last.evaluate claim c) at hRun
    rw [Option.some.inj hRun] at hRaw
    change last.evaluate claim c = hypercubeSum config.challengeCount (MLE stmt.multiplier * MLE w)
      (p.challenges.size + 1) (Fin.snoc (fun j => p.challenges.getD j.val 0) c)
    refine hRaw.trans ((congrArg (fun k =>
      hypercubeSum config.challengeCount (MLE stmt.multiplier * MLE w) k
        (fun j => (p.challenges.push c).getD j.val 0))
        (Array.size_push (xs := p.challenges) c)).trans ?_)
    rw [challenge_values_push_eq_snoc]

/-- A reachable field draw has the sum of the fresh folding error and the degree-two
sumcheck error. The folding invariant must carry back the same compatible witness
when the successor has no folding bad event. -/
theorem SuffixPrefix.Reachable.field_joint_bound [CommRing F] [BEq F] [LawfulBEq F]
    [NoZeroDivisors F] [Fintype F] {rest : List Move} {p : SuffixPrefix F}
    (hp : Reachable F config (.fieldChallenge :: rest) p)
    (stmt : Opening.Statement F config.challengeCount)
    (compatible foldBefore : SuffixWitness F config → Prop)
    (foldAfter : F → SuffixWitness F config → Prop) (badBefore : Prop) (badAfter : F → Prop)
    (unique : ∀ ⦃a b⦄, compatible a → compatible b → a = b)
    (foldBackwards : ∀ c p, compatible p → ¬ badAfter c → foldAfter c p → foldBefore p) :
    Pr{let c ← $ᵗ F}[
      ∃ w, ¬ (badBefore ∨ compatible w ∧ foldBefore w ∧ p.sumcheckState stmt w) ∧
        (badAfter c ∨ compatible w ∧ foldAfter c w ∧
          (p.push .fieldChallenge c).sumcheckState stmt w)] ≤
      Pr{let c ← $ᵗ F}[¬ badBefore ∧ badAfter c] +
        (((2 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  let i : Fin config.challengeCount := ⟨p.challenges.size, hp.field_sizes.2⟩
  have hLt : i.val < p.rounds.size := by
    change p.challenges.size < p.rounds.size
    rw [hp.field_sizes.1]
    exact Nat.lt_succ_self _
  let last := p.rounds[i.val]
  let claim :=
    CompressedSumcheck.finalClaim stmt.target (p.rounds.pop.toList.zip p.challenges.toList)
  refine (prEvent_mono _ _ _ ?_).trans
    (CompressedSumcheck.prob_jointTransition_le i stmt.multiplier (fun j =>
      p.challenges.getD j.val 0)
      last claim compatible foldBefore foldAfter badBefore badAfter unique foldBackwards)
  rintro c ⟨w, hBefore, hAfter⟩
  obtain ⟨hBack, hForth⟩ := prefix_states_of_field hp stmt w c
  refine ⟨w, ?_, ?_⟩
  · exact fun h => hBefore (h.imp id (fun ⟨hc, hf, hs⟩ => ⟨hc, hf, hBack hs⟩))
  · exact hAfter.imp id (fun ⟨hc, hf, hs⟩ => ⟨hc, hf, hForth hs⟩)

omit [SampleableType F] in
/-- Before the query tuple, the residual sum is the product evaluated at the full
challenge vector. No compressed message remains pending. -/
theorem SuffixPrefix.Reachable.sumcheckState_query_iff [CommRing F] [BEq F] [LawfulBEq F]
    {p : SuffixPrefix F} (hp : Reachable F config [] p)
    (stmt : Opening.Statement F config.challengeCount) (w : SuffixWitness F config) :
    let point : Fin config.challengeCount → F := fun j => p.challenges.getD j.val 0
    p.sumcheckState stmt w ↔ p.sumcheckClaim stmt.target =
      stmt.evaluateMultiplier point * Computable.evalTable w point := by
  let point : Fin config.challengeCount → F := fun j => p.challenges.getD j.val 0
  have hCount : p.challenges.size = config.challengeCount := by simpa using hp.field_count
  have hResidual : hypercubeSum config.challengeCount (MLE stmt.multiplier * MLE w)
      p.challenges.size (fun j => p.challenges.getD j.val 0) =
      stmt.evaluateMultiplier point * Computable.evalTable w point := by
    refine (congrArg (fun k =>
      hypercubeSum config.challengeCount (MLE stmt.multiplier * MLE w) k
        (fun j => p.challenges.getD j.val 0)) hCount).trans ?_
    change hypercubeSum config.challengeCount (MLE stmt.multiplier * MLE w)
      config.challengeCount point = _
    rw [hypercubeSum_last, eval_mul, ← Computable.evalTable_eq, ← Computable.evalTable_eq,
      stmt.evaluateMultiplier_eq]
  unfold SuffixPrefix.sumcheckState
  rw [hResidual]
  exact ⟨And.left, fun h => ⟨h, fun hLt => (hLt.ne hCount).elim⟩⟩

end Binius.Binius64.LiftedMultiOpening.Suffix
