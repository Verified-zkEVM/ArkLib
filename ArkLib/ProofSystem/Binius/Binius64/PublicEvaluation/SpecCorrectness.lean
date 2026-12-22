/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Spec
import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck
import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck.Correctness

/-!
# Completeness of Binius64 public evaluation

Reversing the Boolean coordinates puts the public sumcheck in transcript order.
The same permutation reverses the point used to evaluate the terminal factors.

## Main statements

* `exists_prove_verify`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.PublicEvaluation

open RingSwitching.Packing.ProductSumcheck.Computable (evalTable)
open scoped BigOperators

private theorem public_words_fit (wordCount : ℕ) : wordCount ≤ 2 * 2 ^ packedLog wordCount := by
  have h : wordCount - 1 < 2 ^ ((wordCount - 1).log2 + 1) := Nat.lt_log2_self
  rw [pow_succ, Nat.mul_comm] at h
  exact Nat.le_of_pred_lt (by simpa only [packedLog, Nat.pred_eq_sub_one] using h)

/-- Honest public evaluation messages pass the verifier for every point of sufficient
arity and every challenge tuple of the prescribed length. -/
theorem exists_prove_verify (words : Array UInt64) (point : Array Ghash) (row : Fin 7 → Ghash)
    (challenges : Array Ghash) (hPoint : 7 + packedLog words.size ≤ point.size)
    (hSize : challenges.size = packedLog words.size) :
    let n := packedLog words.size
    let z := packedPoint n point
    let r : Fin n → Ghash := fun i => challenges[i.rev.val]?.getD 0
    ∃ packed messages, RingSwitch.packWitness n words = some packed ∧
      prove words point row challenges = some messages ∧
      verify words point row challenges messages = some
        ⟨evalTable (RingSwitch.packedTable packed) r,
          RingSwitch.evaluateMultiplier (2 ^ n) z Fin.elim0 row r,
          extensionFactor n point *
            RingSwitch.sourceEvaluation (2 ^ n) (packingPoint point) z Fin.elim0
              (RingSwitch.packedTable packed)⟩ := by
  intro n z r
  let packed := Array.ofFn fun i : Fin (2 ^ n) =>
    RingSwitch.packWordPair (words[2 * i.val]?.getD 0) (words[2 * i.val + 1]?.getD 0)
  have hPack : RingSwitch.packWitness n words = some packed := by
    simp only [RingSwitch.packWitness, show words.size ≤ 2 * 2 ^ n from public_words_fit _,
      ↓reduceIte, packed]
  have hPackRaw : RingSwitch.packWitness (packedLog words.size) words = some packed := hPack
  let p := RingSwitch.packedTable (n := n) packed
  let a := RingSwitch.multiplierTable (2 ^ n) z Fin.elim0 row
  let claim := RingSwitch.sourceEvaluation (2 ^ n) (packingPoint point) z Fin.elim0 p
  let columns := RingSwitch.honestColumns (2 ^ n) z Fin.elim0 p
  let rounds := CompressedSumcheck.honestRounds (fun b => a (b ∘ Fin.rev))
    (fun b => p (b ∘ Fin.rev)) challenges
  have hGuard : (decide (point.size < 7 + n) || (challenges.size != n)) = false := by
    simp [n, not_lt_of_ge hPoint, hSize]
  have hProve : prove words point row challenges = some ⟨claim, columns, rounds⟩ := by
    unfold prove
    dsimp only
    rw [hGuard]
    simp only [Bool.false_eq_true, ↓reduceIte, hPackRaw, Option.pure_def]
    rfl
  have hHead : RingSwitch.headVerify (packingPoint point) claim columns row =
      some (∑ b, a b * p b) := by
    simpa only [claim, columns, a, mul_comm] using
      RingSwitch.headVerify_honestColumns (2 ^ n) (packingPoint point) z Fin.elim0 row p
  have hFinal := CompressedSumcheck.finalClaim_honest_array (fun b => a (b ∘ Fin.rev))
    (fun b => p (b ∘ Fin.rev)) challenges (show challenges.size = n from hSize)
  simp only [CompressedSumcheck.sum_product_comp_rev,
    CompressedSumcheck.evalTable_comp_rev] at hFinal
  have hReversed : (fun i : Fin n => challenges[i.val]?.getD 0) ∘ Fin.rev = r := rfl
  rw [hReversed] at hFinal
  have hRoundsSize : rounds.size = challenges.size := by
    simp only [rounds, CompressedSumcheck.honestRounds, Array.size_ofFn]
    exact hSize.symm
  have hRun : Opening.roundTarget (∑ b, a b * p b) rounds challenges =
      some (evalTable a r * evalTable p r) := by
    simpa only [Opening.roundTarget, hRoundsSize, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, Option.pure_def] using congrArg some hFinal
  refine ⟨packed, ⟨claim, columns, rounds⟩, hPack, hProve, ?_⟩
  apply (verify_eq_some_iff_factors words point row challenges _ _ packed hPackRaw hPoint hSize).2
  refine ⟨∑ b, a b * p b, hHead, ?_, rfl⟩
  simpa only [mul_comm] using hRun

end Binius.Binius64.PublicEvaluation
