/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.Folding
public import CompPoly.Multilinear.Basic
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.IndexedFold

/-!
# Correctness of Reed–Solomon block folds

An indexed block fold successively restricts low variables of the novel coefficient
table. Restricting every variable leaves a repetition word whose common value is
the multilinear evaluation.

## Main definitions

* `foldCoefficientBlock`
* `challengeVector`

## Main statements

* `getD_foldWord_block_of_encoding`
* `check_repetition_foldWord_of_encoding`
* `foldCoefficientBlock_eq_evalMle`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open AdditiveNTT CompPoly AdditiveFri
open scoped Binius.Binius64

/-- Restrict the low variables in challenge order. -/
def foldCoefficientBlock (n : Nat) :
    (challenges : List Ghash) → (Fin (2 ^ (n + challenges.length)) → Ghash) →
      (Fin (2 ^ n) → Ghash)
  | [], coefficients => coefficients
  | challenge :: rest, coefficients =>
    foldCoefficientBlock n rest (foldCoefficients coefficients challenge)

private theorem foldAt_block_of_encoding {n rate : Nat} (challenges : List Ghash)
    (hDomain : n + challenges.length + rate < 128) (word : Nat → Ghash)
    (coefficients : Fin (2 ^ (n + challenges.length)) → Ghash)
    (hWord : ∀ x : Fin (2 ^ (n + challenges.length + rate)),
      word x.val = (encodeLane hDomain coefficients).getD x.val 0)
    (point : Fin (2 ^ (n + rate))) :
    foldAt gaoMateerTwiddle (n + challenges.length + rate) word
      (fun j => challenges[j]?.getD 0) challenges.length point.val =
      (encodeLane (logInvRate := rate) (by omega)
        (foldCoefficientBlock n challenges coefficients)).getD point.val 0 := by
  induction challenges generalizing word with
  | nil =>
    exact hWord point
  | cons challenge rest ih =>
    have hDepth : n + (challenge :: rest).length + rate = n + rest.length + rate + 1 := by
      simp only [List.length_cons]
      omega
    rw [hDepth, List.length_cons, foldAt_succ_first]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    let next := fun j => foldPair (gaoMateerTwiddle (n + rest.length + rate) j)
      challenge (word (2 * j)) (word (2 * j + 1))
    have hLower : n + rest.length + rate < 128 := by omega
    have hNext (x : Fin (2 ^ (n + rest.length + rate))) :
        next x.val =
          (encodeLane hLower (foldCoefficients coefficients challenge)).getD x.val 0 := by
      let sourceIndex (b : Fin 2) : Fin (2 ^ ((n + rest.length) + 1 + rate)) :=
        Fin.cast (by congr 1; omega) (pairIndex x b)
      change foldPair _ _ (word (sourceIndex 0).val) (word (sourceIndex 1).val) = _
      rw [hWord, hWord]
      exact foldPair_encodeLane hDomain coefficients challenge x
    exact ih hLower next (foldCoefficients coefficients challenge) hNext

/-- The executable block fold yields the encoding of the coefficient table after
the same sequence of low-index restrictions. -/
theorem getD_foldWord_block_of_encoding {n rate : Nat} (challenges : List Ghash)
    (hDomain : n + challenges.length + rate < 128) (word : Array Ghash)
    (coefficients : Fin (2 ^ (n + challenges.length)) → Ghash)
    (hWord : ∀ x : Fin (2 ^ (n + challenges.length + rate)),
      word.getD x.val 0 = (encodeLane hDomain coefficients).getD x.val 0)
    (point : Fin (2 ^ (n + rate))) :
    (foldWord gaoMateerTwiddle (n + challenges.length + rate) word
      challenges.toArray).getD point.val 0 =
      (encodeLane (logInvRate := rate) (by omega)
        (foldCoefficientBlock n challenges coefficients)).getD point.val 0 := by
  have hPoint : point.val < 2 ^ (n + challenges.length + rate - challenges.toArray.size) := by
    simp only [List.size_toArray]
    have hLength : n + challenges.length + rate - challenges.length = n + rate := by omega
    exact hLength.symm ▸ point.isLt
  rw [getD_foldWord_eq_foldAt _ _ _ _ _ hPoint]
  simpa using foldAt_block_of_encoding challenges hDomain (fun j => word.getD j 0)
    coefficients hWord point

private theorem getD_encodeLane_constant {logInvRate : Nat} (hDomain : 0 + logInvRate < 128)
    (coefficients : Fin (2 ^ (0 : Nat)) → Ghash) (point : Fin (2 ^ (0 + logInvRate))) :
    (encodeLane (logDimension := 0) (logInvRate := logInvRate) (by omega)
      coefficients).getD point.val 0 = coefficients 0 := by
  rw [getD_encodeLane_eq_eval hDomain coefficients point]
  simp [polynomialFromNovelCoeffs, Xⱼ]

/-- If all coefficient variables have been restricted, the final FRI fold is a repetition
word and the terminal verifier reads its common value. -/
theorem check_repetition_foldWord_of_encoding {rate : Nat} (challenges : List Ghash)
    (hDomain : 0 + challenges.length + rate < 128) (word : Array Ghash)
    (coefficients : Fin (2 ^ (0 + challenges.length)) → Ghash)
    (hWord : ∀ x : Fin (2 ^ (0 + challenges.length + rate)),
      word.getD x.val 0 = (encodeLane hDomain coefficients).getD x.val 0) :
    checkRepetitionWord (foldWord gaoMateerTwiddle (0 + challenges.length + rate) word
      challenges.toArray) = some (foldCoefficientBlock 0 challenges coefficients 0) := by
  let output := foldWord gaoMateerTwiddle (0 + challenges.length + rate) word challenges.toArray
  let value := foldCoefficientBlock 0 challenges coefficients 0
  have hOutputSize : output.size = 2 ^ (0 + rate) := by simp [output]
  have hVal (i : Fin (2 ^ (0 + rate))) : output.getD i.val 0 = value := by
    have h := getD_foldWord_block_of_encoding (n := 0) challenges
      hDomain word coefficients hWord i
    rw [getD_encodeLane_constant] at h
    exact h
  rw [checkRepetitionWord_eq_some_iff]
  have hElem (j : Nat) (hj : j < output.size) : output[j] = value := by
    have h := hVal ⟨j, by simpa only [hOutputSize] using hj⟩
    simpa [Array.getD_eq_getD_getElem?, hj] using h
  have hZero : 0 < output.size := by rw [hOutputSize]; positivity
  refine ⟨?_, ?_⟩
  · change output[0]? = some value
    rw [getElem?_pos output 0 hZero, hElem 0 hZero]
  · intro symbol hMem
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hMem
    exact hElem i hi

/-- View the challenges of a fully folded block as a vector in challenge order. -/
def challengeVector (challenges : List Ghash) : Vector Ghash (0 + challenges.length) :=
  ⟨challenges.toArray, by simp⟩

private theorem challengeVector_cons (r : Ghash) (rs : List Ghash) :
    challengeVector (r :: rs) = Vector.cons r (challengeVector rs) := by
  apply Vector.toList_inj.mp
  simp [challengeVector, Vector.cons_toList_eq_List_cons]

/-- Restricting every variable of the coefficient table yields its multilinear
evaluation at the challenges. -/
theorem foldCoefficientBlock_eq_evalMle (challenges : List Ghash)
    (coefficients : Fin (2 ^ (0 + challenges.length)) → Ghash) :
    foldCoefficientBlock 0 challenges coefficients 0 =
      CMlPolynomialEval.evalMle (Vector.ofFn coefficients) (challengeVector challenges) := by
  induction challenges with
  | nil => simp [foldCoefficientBlock]
  | cons challenge rest ih =>
    rw [foldCoefficientBlock, challengeVector_cons, CMlPolynomialEval.evalMle_succ,
      Vector.head_cons, Vector.tail_cons]
    have hStep : CMlPolynomialEval.evalMleLayer (n := 0 + rest.length)
        (Vector.ofFn coefficients) challenge =
      Vector.ofFn (foldCoefficients coefficients challenge) := by
      apply Vector.ext
      intro i hi
      simpa only [Vector.get_eq_getElem, Vector.getElem_ofFn, foldCoefficients, pairIndex,
        Fin.val_zero, Fin.val_one, Nat.add_zero] using
        CMlPolynomialEval.evalMleLayer_get (Vector.ofFn coefficients) challenge ⟨i, hi⟩
    rw [hStep]
    exact ih _

end Binius.Binius64.Encoding
