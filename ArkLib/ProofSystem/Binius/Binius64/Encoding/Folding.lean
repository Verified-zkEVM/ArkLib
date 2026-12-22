/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri
import ArkLib.ProofSystem.Binius.Binius64.Domain
import Mathlib.Data.Fintype.BigOperators

/-!
# Folding a Gao–Mateer Reed–Solomon word

Folding neighboring codeword symbols takes an affine combination of neighboring
novel-basis coefficients. The quotient map is $x ↦ x^2 + x$.

## Main definitions

* `pairIndex`
* `foldCoefficients`

## Main statements

* `eval_novel_pair`
* `eval_novel_coefficients_split`
* `eval_novel_foldCoefficients`
* `foldPair_encodeLane`
* `getD_foldWord_encodeLane`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open AdditiveNTT Polynomial
open scoped Binius.Binius64

/-- The coefficient or domain index obtained by appending a low bit. -/
def pairIndex {n : Nat} (i : Fin (2 ^ n)) (b : Fin 2) : Fin (2 ^ (n + 1)) :=
  ⟨2 * i.val + b.val, by
    rw [pow_succ]
    have := i.isLt
    have := b.isLt
    omega⟩

/-- Bind the variable at the low bit of the coefficient index to the folding challenge. -/
def foldCoefficients {n : Nat} (coefficients : Fin (2 ^ (n + 1)) → Ghash)
    (challenge : Ghash) (i : Fin (2 ^ n)) : Ghash :=
  (1 - challenge) * coefficients (pairIndex i 0) + challenge * coefficients (pairIndex i 1)

private theorem getBit_pairIndex_succ {n : Nat} (i : Fin (2 ^ n)) (b : Fin 2) (k : Nat) :
    Nat.getBit (k + 1) (pairIndex i b).val = Nat.getBit k i.val := by
  fin_cases b
  · exact Nat.getBit_eq_succ_getBit_of_mul_two
  · exact Nat.getBit_eq_succ_getBit_of_mul_two_add_one

/-- Removing a low coefficient bit applies the quotient map to the remaining basis factor. -/
theorem eval_novel_pair {n : Nat} (hn : n + 1 ≤ 128) (i : Fin (2 ^ n))
    (b : Fin 2) (x : Ghash) :
    (Xⱼ (ZMod 2) gaoMateerBasis (n + 1) hn (pairIndex i b)).eval x =
      x ^ b.val * (Xⱼ (ZMod 2) gaoMateerBasis n (by omega) i).eval (gaoMateerStep x) := by
  have hb : Nat.getBit 0 (pairIndex i b).val = b.val := by
    unfold pairIndex
    have hh := b.isLt
    simp only [Nat.getBit, Nat.shiftRight_zero, Nat.and_one_is_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hh]
  simp only [Xⱼ, eval_prod, eval_pow]
  rw [Fin.prod_univ_succ]
  simp only [normalizedW_eval_eq_iterate, Fin.val_castLE, Fin.val_zero,
    Function.iterate_zero_apply, Fin.val_succ, hb]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  rw [getBit_pairIndex_succ, Function.iterate_succ_apply]

private theorem sum_pairIndex {n : Nat} (f : Fin (2 ^ (n + 1)) → Ghash) :
    ∑ i, f i = (∑ i : Fin (2 ^ n), f (pairIndex i 0)) + ∑ i : Fin (2 ^ n), f (pairIndex i 1) := by
  let e : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1)) :=
    finProdFinEquiv.trans (finCongr (pow_succ 2 n).symm)
  have he (i : Fin (2 ^ n)) (b : Fin 2) : e (i, b) = pairIndex i b := by
    apply Fin.ext
    change b.val + 2 * i.val = 2 * i.val + b.val
    exact Nat.add_comm _ _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, he, Finset.sum_add_distrib]

/-- The even and odd novel coefficients give the intercept and slope of the source
polynomial when the remaining variable is evaluated at the quotient point. -/
theorem eval_novel_coefficients_split {n : Nat} (hn : n + 1 ≤ 128)
    (coefficients : Fin (2 ^ (n + 1)) → Ghash) (x : Ghash) :
    (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis (n + 1) hn coefficients).eval x =
      (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis n (by omega)
        (fun j => coefficients (pairIndex j 0))).eval (gaoMateerStep x) +
      x * (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis n (by omega)
        (fun j => coefficients (pairIndex j 1))).eval (gaoMateerStep x) := by
  simp only [polynomialFromNovelCoeffs, eval_finsetSum, eval_mul, eval_C]
  rw [sum_pairIndex, Finset.mul_sum]
  simp_rw [eval_novel_pair hn, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
  apply congrArg (_ + ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm]

/-- Evaluating the folded coefficient table combines the two coefficient slices at the
same destination point. -/
theorem eval_novel_foldCoefficients {n : Nat} (hn : n + 1 ≤ 128)
    (coefficients : Fin (2 ^ (n + 1)) → Ghash) (challenge point : Ghash) :
    (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis n (by omega)
      (foldCoefficients coefficients challenge)).eval point =
      (1 - challenge) * (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis n (by omega)
        (fun j => coefficients (pairIndex j 0))).eval point +
      challenge * (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis n (by omega)
        (fun j => coefficients (pairIndex j 1))).eval point := by
  simp only [polynomialFromNovelCoeffs, eval_finsetSum, eval_mul, eval_C]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold foldCoefficients
  ring

/-- Folding one pair of an encoded lane by the Rust-indexed twiddle yields the encoding
of the coefficient table restricted to the folding challenge. -/
theorem foldPair_encodeLane {n logInvRate : Nat} (hDomain : n + 1 + logInvRate < 128)
    (coefficients : Fin (2 ^ (n + 1)) → Ghash) (challenge : Ghash)
    (point : Fin (2 ^ (n + logInvRate))) :
    AdditiveFri.foldPair (gaoMateerTwiddle (n + logInvRate) point.val) challenge
        ((encodeLane hDomain coefficients).getD (2 * point.val) 0)
        ((encodeLane hDomain coefficients).getD (2 * point.val + 1) 0) =
      (encodeLane (logInvRate := logInvRate) (by omega)
        (foldCoefficients coefficients challenge)).getD point.val 0 := by
  let sourceIndex (b : Fin 2) : Fin (2 ^ (n + 1 + logInvRate)) :=
    Fin.cast (by congr 1; omega) (pairIndex point b)
  change AdditiveFri.foldPair _ _
    ((encodeLane hDomain coefficients).getD (sourceIndex 0).val 0)
    ((encodeLane hDomain coefficients).getD (sourceIndex 1).val 0) = _
  rw [getD_encodeLane_eq_eval, getD_encodeLane_eq_eval, getD_encodeLane_eq_eval]
  simp only [sourceIndex, Fin.val_cast, pairIndex, Fin.val_zero, Fin.val_one, add_zero]
  have hLog : n + 1 + logInvRate = n + logInvRate + 1 := by omega
  have hWidth : n + logInvRate + 1 ≤ 128 := by omega
  have hDegree : n + 1 ≤ 128 := by omega
  rw [hLog, gaoMateerPoint_even _ _ hWidth, gaoMateerPoint_odd _ _ hWidth]
  rw [eval_novel_coefficients_split hDegree, eval_novel_coefficients_split hDegree,
    eval_novel_foldCoefficients hDegree]
  have hStep (x : Ghash) : gaoMateerStep (x + 1) = gaoMateerStep x := by
    change gaoMateerStepLinear (x + 1) = gaoMateerStepLinear x
    have hOne : gaoMateerStepLinear 1 = 0 := by
      change gaoMateerStep 1 = 0
      simp [gaoMateerStep_eq, CharTwo.add_self_eq_zero]
    rw [map_add, hOne, add_zero]
  rw [hStep, gaoMateerStep_twiddle _ _ hWidth]
  simp only [mul_comm (gaoMateerTwiddle (n + logInvRate) point.val),
    mul_comm (gaoMateerTwiddle (n + logInvRate) point.val + 1)]
  rw [AdditiveFri.foldPair_evalBooleanPair, AdditiveFri.evalBooleanPair]
  ring

private theorem getElem?_extract_pair {F : Type} (word : Array F) (j b : Nat) (hb : b < 2) :
    (word.extract (j * 2) ((j + 1) * 2))[b]? = word[j * 2 + b]? := by
  have hIndex : (b < min ((j + 1) * 2) word.size - j * 2) ↔
      j * 2 + b < word.size := by omega
  simp only [Array.getElem?_extract, hIndex]
  by_cases h : j * 2 + b < word.size <;> simp [h]

private theorem getD_foldWord_single {F : Type} [CommRing F] (twiddle : Nat → Nat → F)
    (d : Nat) (word : Array F) (challenge : F) (point : Fin (2 ^ d)) :
    (AdditiveFri.foldWord twiddle (d + 1) word #[challenge]).getD point.val 0 =
      AdditiveFri.foldPair (twiddle d point.val) challenge
        (word.getD (2 * point.val) 0) (word.getD (2 * point.val + 1) 0) := by
  simpa [Nat.mul_comm point.val 2] using show
      (AdditiveFri.foldWord twiddle (d + 1) word #[challenge]).getD point.val 0 =
        AdditiveFri.foldPair (twiddle d point.val) challenge
          (word.getD (point.val * 2) 0) (word.getD (point.val * 2 + 1) 0) from by
    simp [AdditiveFri.foldWord, Array.getD_eq_getD_getElem?, point.isLt, AdditiveFri.foldCoset,
      AdditiveFri.foldCosetStep, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      getElem?_extract_pair word point.val 0 (by decide),
      getElem?_extract_pair word point.val 1 (by decide)]

/-- One executable RS fold of an encoded lane agrees with encoding the restricted coefficient
table, at every position of the folded word. -/
theorem getD_foldWord_encodeLane {n logInvRate : Nat} (hDomain : n + 1 + logInvRate < 128)
    (coefficients : Fin (2 ^ (n + 1)) → Ghash) (challenge : Ghash)
    (point : Fin (2 ^ (n + logInvRate))) :
    (AdditiveFri.foldWord gaoMateerTwiddle (n + logInvRate + 1)
      (encodeLane hDomain coefficients) #[challenge]).getD point.val 0 =
      (encodeLane (logInvRate := logInvRate) (by omega)
        (foldCoefficients coefficients challenge)).getD point.val 0 := by
  rw [getD_foldWord_single]
  exact foldPair_encodeLane hDomain coefficients challenge point

private theorem getD_foldInterleaved_single {F : Type} [CommRing F] (d : Nat)
    (word : Array F) (challenge : F) (point : Fin (2 ^ d)) :
    (AdditiveFri.foldInterleaved d word #[challenge]).getD point.val 0 =
      AdditiveFri.evalBooleanPair challenge (word.getD (2 * point.val) 0)
        (word.getD (2 * point.val + 1) 0) := by
  simpa [Nat.mul_comm point.val 2] using show
      (AdditiveFri.foldInterleaved d word #[challenge]).getD point.val 0 =
        AdditiveFri.evalBooleanPair challenge (word.getD (point.val * 2) 0)
          (word.getD (point.val * 2 + 1) 0) from by
    simp [AdditiveFri.foldInterleaved, Array.getD_eq_getD_getElem?, point.isLt,
      AdditiveFri.foldLanes,
      Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      getElem?_extract_pair word point.val 0 (by decide),
      getElem?_extract_pair word point.val 1 (by decide)]

/-- In a two-lane encoding, the interleaving challenge binds the low message variable
before the subsequent Reed–Solomon folds. -/
theorem getD_foldInterleaved_encode_pair {n logInvRate : Nat}
    (hDomain : n + logInvRate < 128) {message codeword : Array Ghash}
    (h : encodeInterleaved n logInvRate 1 message = some codeword) (challenge : Ghash)
    (point : Fin (2 ^ (n + logInvRate))) :
    (AdditiveFri.foldInterleaved (n + logInvRate) codeword #[challenge]).getD point.val 0 =
      (encodeLane hDomain (foldCoefficients (fun i => message.getD i.val 0) challenge)).getD
        point.val 0 := by
  rw [getD_foldInterleaved_single]
  have h₀ := getD_encodeInterleaved hDomain h point (0 : Fin (2 ^ 1))
  have h₁ := getD_encodeInterleaved hDomain h point (1 : Fin (2 ^ 1))
  simp only [pow_one, Fin.val_zero, add_zero, Fin.val_one, Nat.mul_comm point.val 2] at h₀ h₁
  rw [h₀, h₁, getD_encodeLane_eq_eval, getD_encodeLane_eq_eval, getD_encodeLane_eq_eval]
  rw [eval_novel_foldCoefficients (by omega)]
  have hLane (b : Fin 2) :
      laneCoefficients n 1 message b = fun j => message.getD (pairIndex j b).val 0 := by
    funext j
    simp [laneCoefficients, pairIndex, Nat.mul_comm j.val 2]
  simp only [hLane, AdditiveFri.evalBooleanPair]
  ring

end Binius.Binius64.Encoding
