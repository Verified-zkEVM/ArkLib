/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri
public import CompPoly.Multilinear.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Folding the lanes of an interleaved Reed–Solomon word

The multilinear evaluation that contracts the lane block at each domain point commutes
with Reed–Solomon encoding.

## Main definitions

* `contractLanes`

## Main statements

* `foldLanes_weighted_sum`
* `getD_foldInterleaved_encode`
* `foldLanes_eq_evalMle`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

open AdditiveNTT CompPoly
open scoped BigOperators Binius.Binius64

namespace Binius.Binius64.Encoding

variable {F : Type} [CommRing F]

/-- Fold the highest variable of the current lane block. -/
private def laneStep (values : Array F) (challenge : F) (n : Nat) : Array F :=
  Array.ofFn fun j : Fin (2 ^ n) =>
    AdditiveFri.evalBooleanPair challenge (values[j.val]?.getD 0) (values[j.val + 2 ^ n]?.getD 0)

private def laneFoldRec (point : Nat → F) : Nat → Array F → F
  | 0, values => values[0]?.getD 0
  | n + 1, values => laneFoldRec point n (laneStep values (point n) n)

private theorem laneFoldRec_eq_range_foldl (point : Nat → F) {m : Nat}
    (n : Nat) (hn : n ≤ m) (values : Array F) :
    ((List.range' (m - n) n).foldl (fun buf k =>
      laneStep buf (point (m - (k + 1))) (m - (k + 1))) values)[0]?.getD 0 =
      laneFoldRec point n values := by
  induction n generalizing values with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons]
    have h₀ : m - (m - (n + 1) + 1) = n := by omega
    have h₁ : m - (n + 1) + 1 = m - n := by omega
    rw [h₀, h₁, laneFoldRec]
    exact ih (by omega) _

private theorem foldLanes_eq_rec (values challenges : Array F) :
    AdditiveFri.foldLanes values challenges =
      laneFoldRec (fun i => challenges[i]?.getD 0) challenges.size values := by
  have h := laneFoldRec_eq_range_foldl (fun i => challenges[i]?.getD 0)
    challenges.size (le_refl _) values
  simpa only [AdditiveFri.foldLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.zero_add, Nat.sub_zero, Nat.add_one_sub_one, Nat.div_one, Nat.sub_self,
    List.forIn_pure_yield_eq_foldl, Id.run_bind, Id.run_pure, laneStep] using h

private def lowerIndex {n : Nat} (j : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨j.val, by rw [pow_succ]; have := j.isLt; omega⟩

private def upperIndex {n : Nat} (j : Fin (2 ^ n)) : Fin (2 ^ (n + 1)) :=
  ⟨j.val + 2 ^ n, by rw [pow_succ]; have := j.isLt; omega⟩

private theorem laneStep_ofFn {n : Nat} (challenge : F) (table : Fin (2 ^ (n + 1)) → F) :
    laneStep (Array.ofFn table) challenge n =
      Array.ofFn (fun j : Fin (2^n) =>
        AdditiveFri.evalBooleanPair challenge (table (lowerIndex j)) (table (upperIndex j))) := by
  unfold laneStep
  apply congrArg Array.ofFn
  funext j
  have hLo : j.val < 2 ^ (n + 1) := (lowerIndex j).isLt
  have hHi : j.val + 2 ^ n < 2 ^ (n + 1) := (upperIndex j).isLt
  simp only [Array.getElem?_ofFn, dite_eq_left hLo, dite_eq_left hHi, Option.getD_some]
  rfl

private theorem evalBooleanPair_weighted_sum {ι : Type*} [Fintype ι]
    (r : F) (w lo hi : ι → F) :
    AdditiveFri.evalBooleanPair r (∑ i, w i * lo i) (∑ i, w i * hi i) =
      ∑ i, w i * AdditiveFri.evalBooleanPair r (lo i) (hi i) := by
  unfold AdditiveFri.evalBooleanPair
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem laneFoldRec_weighted_sum {ι : Type*} [Fintype ι] (point : Nat → F)
    (w : ι → F) (n : Nat) (tables : ι → Fin (2 ^ n) → F) :
    laneFoldRec point n (Array.ofFn fun j => ∑ i, w i * tables i j) =
      ∑ i, w i * laneFoldRec point n (Array.ofFn (tables i)) := by
  induction n with
  | zero => simp [laneFoldRec]
  | succ n ih =>
    simp only [laneFoldRec, laneStep_ofFn, evalBooleanPair_weighted_sum]
    exact ih (fun i j => AdditiveFri.evalBooleanPair (point n) (tables i (lowerIndex j))
      (tables i (upperIndex j)))

/-- Contracting the lane variables commutes with a weighted sum of lane tables. -/
theorem foldLanes_weighted_sum {ι : Type*} [Fintype ι] (challenges : Array F)
    (w : ι → F) (tables : ι → Fin (2 ^ challenges.size) → F) :
    AdditiveFri.foldLanes (Array.ofFn fun j => ∑ i, w i * tables i j) challenges =
      ∑ i, w i * AdditiveFri.foldLanes (Array.ofFn (tables i)) challenges := by
  simp_rw [foldLanes_eq_rec]
  exact laneFoldRec_weighted_sum _ _ _ _

private theorem extract_eq_ofFn {start len : Nat}
    (word : Array F) (hStart : start + len ≤ word.size) :
    word.extract start (start + len) =
      Array.ofFn (fun j : Fin len => word.getD (start + j.val) 0) := by
  apply Array.ext
  · simp [Array.size_extract_of_le hStart]
  · intro j h₁ h₂
    have hj : j < len := by simpa using h₂
    have hRead : start + j < word.size := by omega
    simp [Array.getElem_extract, Array.getD_eq_getD_getElem?, hRead]

/-! ### Lane contraction -/
/-- Bind the lane variables of a coefficient buffer to the supplied challenges. -/
def contractLanes (logDimension : Nat) (message challenges : Array Ghash)
    (index : Fin (2 ^ logDimension)) : Ghash :=
  AdditiveFri.foldLanes (Array.ofFn fun lane =>
    laneCoefficients logDimension challenges.size message lane index) challenges

/-- Folding the lanes of an encoded word gives the encoding of the contracted
coefficient table at every domain point. -/
theorem getD_foldInterleaved_encode {n logInvRate : Nat}
    (hDomain : n + logInvRate < 128) {message codeword : Array Ghash} (challenges : Array Ghash)
    (hEncode : encodeInterleaved n logInvRate challenges.size message = some codeword)
    (point : Fin (2 ^ (n + logInvRate))) :
    (AdditiveFri.foldInterleaved (n + logInvRate) codeword challenges).getD point.val 0 =
      (encodeLane hDomain (contractLanes n message challenges)).getD point.val 0 := by
  let width := 2 ^ challenges.size
  have hSize : codeword.size = 2 ^ (n + logInvRate) * width := by
    simpa [width, pow_add] using size_of_encodeInterleaved hEncode
  have hEnd : (point.val + 1) * width ≤ codeword.size :=
    hSize ▸ Nat.mul_le_mul_right width point.isLt
  have hExtract : codeword.extract (point.val * width) ((point.val + 1) * width) =
      Array.ofFn fun lane : Fin width => codeword.getD (point.val * width + lane.val) 0 := by
    rw [Nat.add_mul, Nat.one_mul]
    exact extract_eq_ofFn codeword (by simpa [Nat.add_mul] using hEnd)
  rw [AdditiveFri.foldInterleaved, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    dite_eq_left point.isLt, Option.getD_some]
  change AdditiveFri.foldLanes (codeword.extract (point.val * width) ((point.val + 1) * width))
    challenges = _
  rw [hExtract]
  have hRead (lane : Fin width) :
      codeword.getD (point.val * width + lane.val) 0 =
        (polynomialFromNovelCoeffs (ZMod 2) gaoMateerBasis n (by omega)
          (laneCoefficients n challenges.size message lane)).eval
          (gaoMateerPoint (n + logInvRate) point.val) :=
    getD_encodeInterleaved_eq_eval hDomain hEncode point lane
  simp_rw [hRead, polynomialFromNovelCoeffs,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [show (fun lane : Fin width =>
      ∑ i, laneCoefficients n challenges.size message lane i *
        (Xⱼ (ZMod 2) gaoMateerBasis n (by omega) i).eval
          (gaoMateerPoint (n + logInvRate) point.val)) =
      (fun lane : Fin width => ∑ i,
        (Xⱼ (ZMod 2) gaoMateerBasis n (by omega) i).eval
          (gaoMateerPoint (n + logInvRate) point.val) *
        laneCoefficients n challenges.size message lane i) by
    funext lane
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]]
  rw [foldLanes_weighted_sum, getD_encodeLane_eq_eval]
  simp only [contractLanes, polynomialFromNovelCoeffs, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

private def laneWeight {n : Nat} (point : Nat → F) (i : Fin (2 ^ n)) : F :=
  ∏ j : Fin n, if i.val.testBit j.val then point j.val else 1 - point j.val

private theorem laneWeight_lowerIndex (point : Nat → F) {n : Nat} (j : Fin (2 ^ n)) :
    laneWeight point (lowerIndex j) = laneWeight point j * (1 - point n) := by
  unfold laneWeight
  rw [Fin.prod_univ_castSucc]
  simp [lowerIndex, Nat.testBit_lt_two_pow j.isLt]
  rfl

private theorem laneWeight_upperIndex (point : Nat → F) {n : Nat} (j : Fin (2 ^ n)) :
    laneWeight point (upperIndex j) = laneWeight point j * point n := by
  have hBit (k : Fin n) : (j.val + 2 ^ n).testBit k.val = j.val.testBit k.val := by
    rw [Nat.add_comm, Nat.testBit_two_pow_add_gt k.isLt]
  have hTop : (j.val + 2 ^ n).testBit n = true := by
    rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow j.isLt]
    rfl
  unfold laneWeight
  rw [Fin.prod_univ_castSucc]
  simp [upperIndex, hBit, hTop]

private theorem sum_split_lanes {n : Nat} (f : Fin (2 ^ (n + 1)) → F) :
    ∑ j, f j = (∑ j : Fin (2 ^ n), f (lowerIndex j)) + ∑ j : Fin (2 ^ n), f (upperIndex j) := by
  let e : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
    finSumFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_two]))
  have hLo (j : Fin (2 ^ n)) : e (.inl j) = lowerIndex j := Fin.ext rfl
  have hHi (j : Fin (2 ^ n)) : e (.inr j) = upperIndex j := by
    apply Fin.ext
    change 2 ^ n + j.val = j.val + 2 ^ n
    exact Nat.add_comm _ _
  rw [← e.sum_comp, Fintype.sum_sum_type]
  simp only [hLo, hHi]

private theorem laneFoldRec_eq_sum_weighted (point : Nat → F) (n : Nat)
    (table : Fin (2 ^ n) → F) :
    laneFoldRec point n (Array.ofFn table) = ∑ j, table j * laneWeight point j := by
  induction n with
  | zero => simp [laneFoldRec, laneWeight]
  | succ n ih =>
    rw [laneFoldRec, laneStep_ofFn, ih, sum_split_lanes]
    simp only [laneWeight_lowerIndex, laneWeight_upperIndex, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold AdditiveFri.evalBooleanPair
    ring

/-- The Rust-order high-to-low lane contraction computes the same multilinear
evaluation as CompPoly's low-to-high evaluator. -/
theorem foldLanes_eq_evalMle (challenges : Array F) (table : Fin (2 ^ challenges.size) → F) :
    AdditiveFri.foldLanes (Array.ofFn table) challenges =
      CMlPolynomialEval.evalMle (Vector.ofFn table)
        (Vector.ofFn fun j : Fin challenges.size => challenges[j.val]?.getD 0) := by
  rw [foldLanes_eq_rec, laneFoldRec_eq_sum_weighted, CMlPolynomialEval.eval_mle_eq_eval,
    CMlPolynomialEval.eval, Vector.dotProduct_eq_root_dotProduct]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Vector.get_ofFn]
  apply congrArg (table i * ·)
  have hBasis := CMlPolynomialEval.lagrangeBasis_getElem
    (w := Vector.ofFn (fun j : Fin challenges.size => challenges[j.val]?.getD 0)) i
  simp only [Fin.getElem_fin] at hBasis
  rw [Vector.get_eq_getElem, hBasis]
  simp only [laneWeight, Vector.getElem_ofFn, BitVec.getLsb_eq_getElem,
    Fin.getElem_fin, BitVec.getElem_ofFin]

end Binius.Binius64.Encoding
