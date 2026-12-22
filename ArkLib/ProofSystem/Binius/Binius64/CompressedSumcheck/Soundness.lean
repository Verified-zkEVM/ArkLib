/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck.Correctness
public import ArkLib.Data.Probability.Instances

/-!
# Knowledge soundness of a compressed sumcheck round

The running claim determines the omitted quadratic coefficient. Once the input oracle
fixes the packed witness, agreeing with the next residual sum from an incorrect round
polynomial is a degree-two collision.

## Main definitions

* `RoundMessage.reconstruct`
* `beforeChallenge`
* `afterChallenge`

## Main statements

* `RoundMessage.eval_reconstruct`
* `prob_afterChallenge_of_not_beforeChallenge_le`
* `prob_jointTransition_le`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.CompressedSumcheck

open MvPolynomial Probability OracleSpec OracleComp
open RingSwitching.Packing.ProductSumcheck
open scoped ENNReal NNReal

variable {F : Type} [CommRing F] {n : ℕ}

/-- Interpret the sent coefficients and the running claim as a degree-two polynomial. -/
noncomputable def RoundMessage.reconstruct (msg : RoundMessage F) (claim : F) :
    Polynomial.degreeLE F 2 := by
  refine ⟨Polynomial.C msg.constant + Polynomial.C msg.linear * Polynomial.X +
    Polynomial.C (msg.quadratic claim) * Polynomial.X ^ 2, ?_⟩
  apply Polynomial.mem_degreeLE.mpr
  refine Polynomial.degree_add_le_of_degree_le ?_ ?_
  · refine Polynomial.degree_add_le_of_degree_le ?_ ?_
    · exact Polynomial.degree_C_le.trans (by simp)
    · exact (Polynomial.degree_C_mul_X_le _).trans (by norm_num)
  · exact Polynomial.degree_C_mul_X_pow_le _ _

/-- Polynomial reconstruction agrees with the arithmetic used by the verifier. -/
theorem RoundMessage.eval_reconstruct (msg : RoundMessage F) (claim c : F) :
    (msg.reconstruct claim).val.eval c = msg.evaluate claim c := by
  simp [RoundMessage.reconstruct, RoundMessage.evaluate]
  ring

/-- The round before the challenge is valid if the running claim is the residual sum
and the received compressed message is the corresponding honest one. -/
def beforeChallenge [BEq F] [LawfulBEq F] (i : Fin n) (a p : (Fin n → Fin 2) → F)
    (earlier : Fin i → F) (msg : RoundMessage F) (claim : F) : Prop :=
  claim = hypercubeSum n (MLE a * MLE p) i earlier ∧ msg = honestMessage i a p earlier

/-- After sampling, the verifier's next claim must be the new residual sum. -/
def afterChallenge (i : Fin n) (a p : (Fin n → Fin 2) → F)
    (earlier : Fin i → F) (msg : RoundMessage F) (claim challenge : F) : Prop :=
  msg.evaluate claim challenge = hypercubeSum n (MLE a * MLE p) (i + 1)
    (Fin.snoc earlier challenge)

private theorem beforeChallenge_of_reconstruct_eq [BEq F] [LawfulBEq F]
    (i : Fin n) (a p : (Fin n → Fin 2) → F) (earlier : Fin i → F)
    (msg : RoundMessage F) (claim : F)
    (h : msg.reconstruct claim = (honestMessage i a p earlier).reconstruct
      (hypercubeSum n (MLE a * MLE p) i earlier)) :
    beforeChallenge i a p earlier msg claim := by
  constructor
  · have hEval (x : F) := congrArg (fun q : Polynomial.degreeLE F 2 => q.val.eval x) h
    simp only [RoundMessage.eval_reconstruct] at hEval
    rw [← msg.evaluate_zero_add_evaluate_one claim, hEval 0, hEval 1,
      RoundMessage.evaluate_zero_add_evaluate_one]
  · have h0 := congrArg (fun q : Polynomial.degreeLE F 2 => q.val.coeff 0) h
    have h1 := congrArg (fun q : Polynomial.degreeLE F 2 => q.val.coeff 1) h
    have hC : msg.constant = (honestMessage i a p earlier).constant := by
      simpa [RoundMessage.reconstruct, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow] using h0
    have hL : msg.linear = (honestMessage i a p earlier).linear := by
      simpa [RoundMessage.reconstruct, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C_mul_X_pow] using h1
    generalize honestMessage i a p earlier = honest at *
    cases msg
    cases honest
    simp_all

/-- At a fixed prefix where compatibility determines a unique packed witness, a false
pre-challenge state can enter the post-challenge sumcheck relation only with probability
at most `2 / |F|`. Compatibility may be empty. -/
theorem prob_afterChallenge_of_not_beforeChallenge_le [BEq F] [LawfulBEq F]
    [NoZeroDivisors F] [Fintype F] [SampleableType F] (i : Fin n)
    (a : (Fin n → Fin 2) → F) (earlier : Fin i → F) (msg : RoundMessage F) (claim : F)
    (compatible : ((Fin n → Fin 2) → F) → Prop)
    (unique : ∀ ⦃p q⦄, compatible p → compatible q → p = q) :
    Pr{let c ← $ᵗ F}[∃ p, compatible p ∧ ¬ beforeChallenge i a p earlier msg claim ∧
      afterChallenge i a p earlier msg claim c] ≤
        (((2 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  classical
  by_cases hLive : ∃ p, compatible p ∧ ¬ beforeChallenge i a p earlier msg claim
  · obtain ⟨p, hCompat, hFalse⟩ := hLive
    have hne : msg.reconstruct claim ≠ (honestMessage i a p earlier).reconstruct
        (hypercubeSum n (MLE a * MLE p) i earlier) :=
      fun h => hFalse (beforeChallenge_of_reconstruct_eq i a p earlier msg claim h)
    refine (prEvent_mono _ _ _ ?_).trans (Probability.prob_degreeLE_eval_eq_le hne)
    rintro c ⟨p', hCompat', _, hAfter⟩
    obtain rfl := unique hCompat' hCompat
    rw [RoundMessage.eval_reconstruct, RoundMessage.eval_reconstruct,
      honestMessage_evaluate_residual]
    exact hAfter
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ ?_) zero_le
    rintro c ⟨p, hCompat, hFalse, _⟩
    exact hLive ⟨p, hCompat, hFalse⟩

/-- Combine the compressed sumcheck collision bound with a folding bad event. The
folding relation must hold backwards whenever the successor satisfies it and has no
bad event. The original witness is retained by this backward step. -/
theorem prob_jointTransition_le [BEq F] [LawfulBEq F]
    [NoZeroDivisors F] [Fintype F] [SampleableType F] (i : Fin n)
    (a : (Fin n → Fin 2) → F) (earlier : Fin i → F) (msg : RoundMessage F) (claim : F)
    (compatible foldBefore : ((Fin n → Fin 2) → F) → Prop)
    (foldAfter : F → ((Fin n → Fin 2) → F) → Prop)
    (badBefore : Prop) (badAfter : F → Prop)
    (unique : ∀ ⦃p q⦄, compatible p → compatible q → p = q)
    (foldBackwards : ∀ c p, compatible p → ¬ badAfter c → foldAfter c p → foldBefore p) :
    Pr{let c ← $ᵗ F}[
      ∃ p, ¬ (badBefore ∨ compatible p ∧ foldBefore p ∧ beforeChallenge i a p earlier msg claim) ∧
        (badAfter c ∨ compatible p ∧ foldAfter c p ∧ afterChallenge i a p earlier msg claim c)] ≤
        Pr{let c ← $ᵗ F}[¬ badBefore ∧ badAfter c] +
          (((2 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) := by
  let fresh := fun c => ¬ badBefore ∧ badAfter c
  let collision := fun c => ∃ p, compatible p ∧ ¬ beforeChallenge i a p earlier msg claim ∧
    afterChallenge i a p earlier msg claim c
  refine (prEvent_mono _ _ (fun c => fresh c ∨ collision c) ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add (le_refl _) ?_))
  · intro c
    rintro ⟨p, hFalse, hTrue⟩
    have hBadBefore : ¬ badBefore := fun h => hFalse (Or.inl h)
    by_cases hBadAfter : badAfter c
    · exact Or.inl ⟨hBadBefore, hBadAfter⟩
    · obtain ⟨hCompatible, hFoldAfter, hAfter⟩ := hTrue.resolve_left hBadAfter
      have hFoldBefore := foldBackwards c p hCompatible hBadAfter hFoldAfter
      exact Or.inr ⟨p, hCompatible, fun h => hFalse (Or.inr ⟨hCompatible, hFoldBefore, h⟩), hAfter⟩
  · exact prob_afterChallenge_of_not_beforeChallenge_le i a earlier msg claim compatible unique

end Binius.Binius64.CompressedSumcheck
