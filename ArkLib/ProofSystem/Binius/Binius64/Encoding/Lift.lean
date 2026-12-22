/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.Folding
import ArkLib.ProofSystem.Binius.Binius64.Domain

/-!
# Lifting a Gao–Mateer Reed–Solomon encoding

Inserting zero low coordinates in the coefficient table repeats each symbol
of its Reed–Solomon encoding on the wider domain.

## Main definitions

* `dropLow`
* `strideCoefficients`

## Main statements

* `eval_strideCoefficients`
* `gaoMateerStep_iterate_point`
* `getD_encodeLane_stride`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 Reed–Solomon implementation][reed-solomon]

[reed-solomon]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/math/src/reed_solomon.rs

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open AdditiveNTT Polynomial
open scoped Binius.Binius64

/-- Drop the `lift` least significant bits of an index. -/
def dropLow {width : Nat} (lift : Nat) (index : Fin (2 ^ (width + lift))) : Fin (2 ^ width) :=
  ⟨index.val / 2 ^ lift, by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
    exact index.isLt⟩

/-- Lift a coefficient table by padding its low `lift` coordinates with zeros. -/
def strideCoefficients {width : Nat} (lift : Nat) (coefficients : Fin (2 ^ width) → Ghash)
    (index : Fin (2 ^ (width + lift))) : Ghash :=
  if index.val % 2 ^ lift = 0 then coefficients (dropLow lift index) else 0

private theorem strideCoefficients_even {width : Nat} (lift : Nat)
    (coefficients : Fin (2 ^ width) → Ghash) (index : Fin (2 ^ (width + lift))) :
    strideCoefficients (lift + 1) coefficients (pairIndex index 0) =
      strideCoefficients lift coefficients index := by
  have hDiv : dropLow (lift + 1) (pairIndex index 0) = dropLow lift index := by
    apply Fin.ext
    simp only [dropLow, pairIndex, Fin.val_zero, Nat.add_zero, pow_succ']
    rw [Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  unfold strideCoefficients
  rw [hDiv]
  simp [pairIndex, pow_succ', Nat.mul_mod_mul_left]

private theorem strideCoefficients_odd {width : Nat} (lift : Nat)
    (coefficients : Fin (2 ^ width) → Ghash) (index : Fin (2 ^ (width + lift))) :
    strideCoefficients (lift + 1) coefficients (pairIndex index 1) = 0 := by
  have hDiv : 2 ∣ 2 ^ (lift + 1) := by rw [pow_succ']; exact dvd_mul_right _ _
  have hOdd : ¬(2 ^ (lift + 1) ∣ 2 * index.val + 1) := by
    intro h
    have hEven := Nat.mod_eq_zero_of_dvd (hDiv.trans h)
    omega
  simp only [strideCoefficients, pairIndex, Fin.val_one, ← Nat.dvd_iff_mod_eq_zero, hOdd,
    ite_false]

/-- Striding the novel-basis coefficients composes evaluation with the iterated quotient map. -/
theorem eval_strideCoefficients {width lift : Nat} (h : width + lift ≤ 128)
    (coefficients : Fin (2 ^ width) → Ghash) (x : Ghash) :
    (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis (width + lift) h
      (strideCoefficients lift coefficients)).eval x =
    (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis width (by omega) coefficients).eval
      (gaoMateerStep^[lift] x) := by
  induction lift generalizing x with
  | zero =>
    have hSame : strideCoefficients 0 coefficients = coefficients := by
      funext index
      have hIndex : dropLow (width := width) 0 index = index := by
        apply Fin.ext
        simp [dropLow]
      simp [strideCoefficients, hIndex, Nat.mod_one]
    rw [hSame]
    rfl
  | succ lift ih =>
    change (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis (width + lift + 1) h
      (strideCoefficients (lift + 1) coefficients)).eval x = _
    rw [eval_novel_coefficients_split (n := width + lift) h]
    simp only [strideCoefficients_even, strideCoefficients_odd]
    have hZero : (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis (width + lift)
        (by omega) (fun _ => 0)).eval (gaoMateerStep x) = 0 := by
      simp [polynomialFromNovelCoeffs]
    rw [hZero, mul_zero, add_zero, ih (by omega), Function.iterate_succ_apply]

private theorem gaoMateerStep_add_one (x : Ghash) :
    gaoMateerStep (x + 1) = gaoMateerStep x := by
  change gaoMateerStepLinear (x + 1) = gaoMateerStepLinear x
  have hOne : gaoMateerStepLinear 1 = 0 := by
    change gaoMateerStep 1 = 0
    simp [gaoMateerStep_eq, CharTwo.add_self_eq_zero]
  rw [map_add, hOne, add_zero]

private theorem gaoMateerStep_point (width index : Nat) (h : width + 1 ≤ 128) :
    gaoMateerStep (gaoMateerPoint (width + 1) index) = gaoMateerPoint width (index / 2) := by
  rcases Nat.mod_two_eq_zero_or_one index with hMod | hMod
  · have hIndex : index = 2 * (index / 2) := by omega
    calc
      _ = gaoMateerStep (gaoMateerPoint (width + 1) (2 * (index / 2))) :=
        congrArg (fun j => gaoMateerStep (gaoMateerPoint (width + 1) j)) hIndex
      _ = _ := by rw [gaoMateerPoint_even _ _ h, gaoMateerStep_twiddle _ _ h]
  · have hIndex : index = 2 * (index / 2) + 1 := by omega
    calc
      _ = gaoMateerStep (gaoMateerPoint (width + 1) (2 * (index / 2) + 1)) :=
        congrArg (fun j => gaoMateerStep (gaoMateerPoint (width + 1) j)) hIndex
      _ = _ := by rw [gaoMateerPoint_odd _ _ h, gaoMateerStep_add_one, gaoMateerStep_twiddle _ _ h]

/-- Each `lift`-fold quotient removes the low `lift` bits of a Gao–Mateer domain index. -/
theorem gaoMateerStep_iterate_point (width lift index : Nat) (h : width + lift ≤ 128) :
    gaoMateerStep^[lift] (gaoMateerPoint (width + lift) index) =
      gaoMateerPoint width (index / 2 ^ lift) := by
  induction lift generalizing index with
  | zero => simp
  | succ lift ih =>
    change gaoMateerStep^[lift + 1] (gaoMateerPoint (width + lift + 1) index) = _
    rw [Function.iterate_succ_apply, gaoMateerStep_point (width + lift) index h,
      ih (index / 2) (by omega), Nat.div_div_eq_div_mul, pow_succ']

/-- The wider codeword repeats each symbol of the smaller codeword `2 ^ lift` times. -/
theorem getD_encodeLane_stride {width invRate lift : Nat} (h : width + lift + invRate < 128)
    (coefficients : Fin (2 ^ width) → Ghash) (index : Fin (2 ^ (width + lift + invRate))) :
    (encodeLane h (strideCoefficients lift coefficients)).getD index.val 0 =
      (encodeLane (logInvRate := invRate) (by omega) coefficients).getD
        (index.val / 2 ^ lift) 0 := by
  let hWidth : width + invRate < 128 := by omega
  let smallIndex : Fin (2 ^ (width + invRate)) :=
    dropLow lift (Fin.cast (by congr 1; omega) index)
  change (encodeLane h (strideCoefficients lift coefficients)).getD index.val 0 =
      (encodeLane hWidth coefficients).getD smallIndex.val 0
  rw [getD_encodeLane_eq_eval h, getD_encodeLane_eq_eval hWidth, eval_strideCoefficients]
  change (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis width _ coefficients).eval
    (gaoMateerStep^[lift] (gaoMateerPoint (width + lift + invRate) index.val)) =
    (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis width _ coefficients).eval
      (gaoMateerPoint (width + invRate) (index.val / 2 ^ lift))
  have hPoint : gaoMateerPoint (width + lift + invRate) index.val =
      gaoMateerPoint (width + invRate + lift) index.val :=
    congrArg (fun n => gaoMateerPoint n index.val) (Nat.add_right_comm width lift invRate)
  rw [hPoint, gaoMateerStep_iterate_point _ _ _ (by omega)]

end Binius.Binius64.Encoding
