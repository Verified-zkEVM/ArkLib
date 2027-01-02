/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Spec
public import ArkLib.ProofSystem.Binius.Binius64.Domain
public import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck.Soundness
import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Collision
import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck

/-!
# Local soundness bounds for Binius64 public evaluation

The public words fix the packed table. A false evaluation can enter the product-sum
relation at the row draw with probability at most `7 / 2^128`. Each compressed
sumcheck challenge contributes at most `2 / 2^128`. The verifier evaluates both
terminal factors on the reversed challenge tuple and performs no FRI queries.

## Main statements

* `prob_headVerify_eq_productSum_le`
* `prob_roundTarget_push_eq_residual_le`
* `verify_eq_some_iff`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.PublicEvaluation

open OracleComp OracleSpec MvPolynomial
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable evalTable_eq)
open scoped BigOperators NNReal ENNReal


/-- For fixed public data and a false claim, the head reaches the product sum of the
tables used by the reverse-order sumcheck with probability at most `7 / 2^128`. -/
theorem prob_headVerify_eq_productSum_le {n : ℕ}
    (zLow : Fin 7 → Ghash) (z : Fin n → Ghash) (packed : (Fin n → Fin 2) → Ghash)
    (claim : Ghash) (columns : RingSwitch.BasisIndex → Ghash)
    (hFalse : claim ≠ RingSwitch.sourceEvaluation (2 ^ n) zLow z Fin.elim0 packed) :
    Pr{let row ← $ᵗ (Fin 7 → Ghash)}[
      RingSwitch.headVerify zLow claim columns row = some
        (∑ b, RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row (b ∘ Fin.rev) *
          packed (b ∘ Fin.rev))] ≤
      (((7 : ℝ≥0) / 2 ^ 128 : ℝ≥0) : ℝ≥0∞) := by
  let honest := RingSwitch.honestColumns (2 ^ n) z Fin.elim0 packed
  by_cases hReadback : claim = RingSwitch.reconstruct zLow columns
  · have hNe : columns ≠ honest := by
      intro hEq
      apply hFalse
      rw [hEq, RingSwitch.reconstruct_honestColumns] at hReadback
      exact hReadback
    have hHonest (row : Fin 7 → Ghash) : RingSwitch.batchColumns honest row =
        ∑ b, RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row (b ∘ Fin.rev) *
          packed (b ∘ Fin.rev) := by
      rw [CompressedSumcheck.sum_product_comp_rev, RingSwitch.batchColumns_honestColumns]
      simp only [mul_comm]
    simp_rw [RingSwitch.headVerify, RingSwitching.PrefixHead.headVerify,
      ite_eq_left hReadback, ← hHonest, Option.some.injEq]
    exact RingSwitch.prob_batchColumns_collision_le hNe
  · apply le_of_eq_of_le _ zero_le
    apply prEvent_eq_zero_of_forall_not
    intro row
    simp [RingSwitch.headVerify, RingSwitching.PrefixHead.headVerify, hReadback]

/-- Reading challenges after appending a field value extends the challenge tuple by that value. -/
theorem challenge_values_push_eq_snoc {F : Type} [Zero F] (challenges : Array F) (c : F) :
    (fun j : Fin (challenges.size + 1) => (challenges.push c).getD j.val 0) =
      Fin.snoc (fun j : Fin challenges.size => challenges.getD j.val 0) c := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [Array.getD_eq_getD_getElem?]
  · simp [Array.getD_eq_getD_getElem?, Array.getElem_push_lt i.isLt]

private theorem roundTarget_push {F : Type} [CommRing F] (target : F)
    (rounds : Array (CompressedSumcheck.RoundMessage F)) (challenges : Array F)
    (msg : CompressedSumcheck.RoundMessage F) (challenge : F)
    (hSize : rounds.size = challenges.size) :
    Opening.roundTarget target (rounds.push msg) (challenges.push challenge) =
      (Opening.roundTarget target rounds challenges).map fun running =>
        msg.evaluate running challenge := by
  simp only [Opening.roundTarget, Array.size_push, hSize, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, Array.toList_push]
  rw [List.zip_append (by simpa using hSize)]
  simp [CompressedSumcheck.finalClaim]

/-- The field draw can repair an invalid pending sumcheck round for the fixed public
word only with probability at most `2 / 2^128`. The tables are reversed so the
executable high-to-low challenge order is the sumcheck's variable order. -/
theorem prob_roundTarget_push_eq_residual_le {n : ℕ} (i : Fin n)
    (a p : (Fin n → Fin 2) → Ghash) (target : Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) (challenges : Array Ghash)
    (msg : CompressedSumcheck.RoundMessage Ghash) (hRounds : rounds.size = i.val)
    (hChallenges : challenges.size = i.val) :
    let aRev := fun b => a (b ∘ Fin.rev)
    let pRev := fun b => p (b ∘ Fin.rev)
    let earlier : Fin i → Ghash := fun j => challenges.getD j.val 0
    let claim := CompressedSumcheck.finalClaim target (rounds.toList.zip challenges.toList)
    Pr{let c ← $ᵗ Ghash}[¬ CompressedSumcheck.beforeChallenge i aRev pRev earlier msg claim ∧
      Opening.roundTarget target (rounds.push msg) (challenges.push c) =
        some (hypercubeSum n (MLE aRev * MLE pRev) (i + 1) (Fin.snoc earlier c))] ≤
      (((2 : ℝ≥0) / 2 ^ 128 : ℝ≥0) : ℝ≥0∞) := by
  let aRev := fun b => a (b ∘ Fin.rev)
  let pRev := fun b => p (b ∘ Fin.rev)
  let earlier : Fin i → Ghash := fun j => challenges.getD j.val 0
  let claim := CompressedSumcheck.finalClaim target (rounds.toList.zip challenges.toList)
  have hSize := hRounds.trans hChallenges.symm
  have hTarget : Opening.roundTarget target rounds challenges = some claim := by
    simp [Opening.roundTarget, hSize, claim]
  have h := CompressedSumcheck.prob_afterChallenge_of_not_beforeChallenge_le i aRev earlier msg
    claim (· = pRev) (fun ⦃_ _⦄ hp hq => hp.trans hq.symm)
  simp only [exists_eq_left, card_ghash, Nat.cast_pow, Nat.cast_ofNat] at h
  simp_rw [roundTarget_push target rounds challenges msg _ hSize, hTarget, Option.map_some,
    Option.some.injEq]
  exact h

private theorem terminal_residual_eq {n : ℕ} (a p : (Fin n → Fin 2) → Ghash)
    (r : Fin n → Ghash) :
    hypercubeSum n (MLE (fun b => a (b ∘ Fin.rev)) * MLE (fun b => p (b ∘ Fin.rev)))
      n r = evalTable p (r ∘ Fin.rev) * evalTable a (r ∘ Fin.rev) := by
  rw [hypercubeSum_last, eval_mul, ← evalTable_eq, ← evalTable_eq,
    CompressedSumcheck.evalTable_comp_rev, CompressedSumcheck.evalTable_comp_rev, mul_comm]

/-- The array verifier accepts exactly when the ring-switching check supplies a
target and the final sumcheck claim equals the residual sum at the full challenge tuple. -/
theorem verify_eq_some_iff (words : Array UInt64) (point : Array Ghash) (row : Fin 7 → Ghash)
    (challenges : Array Ghash) (messages : Messages) (out : Evaluation) (packed : Array Ghash)
    (hPack : RingSwitch.packWitness (packedLog words.size) words = some packed)
    (hPoint : 7 + packedLog words.size ≤ point.size)
    (hSize : challenges.size = packedLog words.size) :
    let n := packedLog words.size
    let z := packedPoint n point
    let p := RingSwitch.packedTable (n := n) packed
    let a := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row
    let r : Fin n → Ghash := fun i => challenges[i.val]?.getD 0
    verify words point row challenges messages = some out ↔
      ∃ target, RingSwitch.headVerify (packingPoint point) messages.claim messages.columns row =
          some target ∧
        Opening.roundTarget target messages.rounds challenges =
          some (hypercubeSum n (MLE (fun b => a (b ∘ Fin.rev)) *
            MLE (fun b => p (b ∘ Fin.rev))) n r) ∧
        out = ⟨evalTable p (r ∘ Fin.rev), evalTable a (r ∘ Fin.rev),
          extensionFactor n point * messages.claim⟩ := by
  intro n z p a r
  rw [terminal_residual_eq]
  exact verify_eq_some_iff_factors words point row challenges messages out packed hPack hPoint hSize

end Binius.Binius64.PublicEvaluation
