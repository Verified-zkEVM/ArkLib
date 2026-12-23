/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.BlockFolding
public import ArkLib.ProofSystem.Binius.Binius64.Encoding.LaneFolding

/-!
# Evaluation after lane contraction

The lane coordinates occupy the low bits of a coefficient index. Contracting them
first, then restricting the remaining coordinates, evaluates the interleaved table
at the concatenated point.

## Main statements

* `contractLanes_push`
* `foldCoefficientBlock_contractLanes_eq_evalMle`
* `evalMle_contractLanes_eq_evalMle`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open CompPoly

private def restrictLow (challenge : Ghash) (word : Nat → Ghash) (index : Nat) : Ghash :=
  (1 - challenge) * word (2 * index) + challenge * word (2 * index + 1)

private def restrictWord (challenges : List Ghash) (word : Nat → Ghash) : Nat → Ghash :=
  challenges.foldl (fun word challenge => restrictLow challenge word) word

private theorem foldCoefficientBlock_eq_restrictWord (n : Nat) (challenges : List Ghash)
    (word : Nat → Ghash) (coefficients : Fin (2 ^ (n + challenges.length)) → Ghash)
    (hCoeff : ∀ j, coefficients j = word j.val) (i : Fin (2 ^ n)) :
    foldCoefficientBlock n challenges coefficients i = restrictWord challenges word i.val := by
  induction challenges generalizing word with
  | nil => exact hCoeff i
  | cons r rs ih =>
    apply ih (restrictLow r word) (foldCoefficients coefficients r)
    intro j
    simp only [foldCoefficients, hCoeff, restrictLow, pairIndex, Fin.val_zero, Fin.val_one,
      Nat.add_zero]

private theorem restrictWord_shift (challenges : List Ghash) (word : Nat → Ghash)
    (offset : Nat) :
    restrictWord challenges (fun j => word (offset * 2 ^ challenges.length + j)) =
      fun j => restrictWord challenges word (offset + j) := by
  induction challenges generalizing word with
  | nil => simp [restrictWord]
  | cons r rs ih =>
    simp only [restrictWord, List.foldl_cons]
    have step :
        restrictLow r (fun j => word (offset * 2 ^ (r :: rs).length + j)) =
          fun j => restrictLow r word (offset * 2 ^ rs.length + j) := by
      funext j
      simp only [restrictLow, List.length_cons, pow_succ]
      have hEven : offset * (2 ^ rs.length * 2) + 2 * j = 2 * (offset * 2 ^ rs.length + j) := by
        ring
      rw [← Nat.add_assoc, hEven]
    rw [step]
    exact ih (restrictLow r word)

private theorem restrictWord_eq_evalMle (challenges : List Ghash) (word : Nat → Ghash)
    {n : Nat} (point : Vector Ghash n) (hPoint : point.toList = challenges) :
    restrictWord challenges word 0 =
      CMlPolynomialEval.evalMle (Vector.ofFn fun i => word i.val) point := by
  have hArity : 0 + challenges.length = n := by
    simpa using (congrArg List.length hPoint).symm
  cases hArity
  have hp : point = challengeVector challenges :=
    Vector.toList_inj.mp (by simpa [challengeVector] using hPoint)
  subst point
  rw [← foldCoefficientBlock_eq_evalMle]
  exact (foldCoefficientBlock_eq_restrictWord 0 challenges word _ (fun _ => rfl) 0).symm

private theorem contractLanes_eq_restrictWord (n : Nat) (message challenges : Array Ghash)
    (i : Fin (2 ^ n)) :
    contractLanes n message challenges i =
      restrictWord challenges.toList (fun j => message.getD j 0) i.val := by
  rw [contractLanes, foldLanes_eq_evalMle]
  let point : Vector Ghash challenges.size := ⟨challenges, rfl⟩
  have hp :
      (Vector.ofFn fun j : Fin challenges.size => challenges[j.val]?.getD 0) = point := by
    apply Vector.ext
    intro j _
    simp [point]
  rw [hp]
  let word := fun j => message.getD j 0
  change CMlPolynomialEval.evalMle (Vector.ofFn fun lane =>
    word (i.val * 2 ^ challenges.size + lane.val)) point = _
  rw [← restrictWord_eq_evalMle challenges.toList
    (fun j => word (i.val * 2 ^ challenges.size + j)) point rfl]
  simpa [word, Array.getD_eq_getD_getElem?] using
    congrFun (restrictWord_shift challenges.toList word i.val) 0

/-- Appending a challenge to the lane contraction folds each pair of residual coefficients. -/
theorem contractLanes_push {n : Nat} (message challenges : Array Ghash) (r : Ghash)
    (i : Fin (2 ^ n)) :
    contractLanes n message (challenges.push r) i =
      AdditiveFri.evalBooleanPair r (contractLanes (n + 1) message challenges (pairIndex i 0))
        (contractLanes (n + 1) message challenges (pairIndex i 1)) := by
  simp only [contractLanes_eq_restrictWord, restrictWord, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil, restrictLow, AdditiveFri.evalBooleanPair, pairIndex,
      Fin.val_zero,
    Fin.val_one, Nat.add_zero]
  ring

/-- Evaluate the lane-fast coefficient table at a point by contracting the lane challenges
first and then folding the remaining coefficients. -/
theorem foldCoefficientBlock_contractLanes_eq_evalMle
    (message laneChallenges : Array Ghash) (challenges : List Ghash)
    {n : Nat} (point : Vector Ghash n)
    (hPoint : point.toList = laneChallenges.toList ++ challenges) :
    foldCoefficientBlock 0 challenges (fun i =>
      contractLanes challenges.length message laneChallenges
        (Fin.cast (by rw [Nat.zero_add]) i)) 0 =
      CMlPolynomialEval.evalMle (Vector.ofFn fun i => message.getD i.val 0) point := by
  let word := fun j => message.getD j 0
  rw [foldCoefficientBlock_eq_restrictWord 0 challenges
    (restrictWord laneChallenges.toList word) _ (fun j =>
      contractLanes_eq_restrictWord challenges.length message laneChallenges _) 0]
  rw [← restrictWord_eq_evalMle (laneChallenges.toList ++ challenges) word point hPoint]
  rw [restrictWord, restrictWord, restrictWord, List.foldl_append]
  rfl

/-- Lane contraction followed by multilinear evaluation equals evaluation at the
concatenation of the lane challenges and the remaining point. -/
theorem evalMle_contractLanes_eq_evalMle (message lanes : Array Ghash) {n m : ℕ}
    (suffix : Vector Ghash n) (point : Vector Ghash m)
    (hPoint : point.toList = lanes.toList ++ suffix.toList) :
    CMlPolynomialEval.evalMle (Vector.ofFn (contractLanes n message lanes)) suffix =
      CMlPolynomialEval.evalMle (Vector.ofFn fun i => message.getD i.val 0) point := by
  generalize hRs : suffix.toList = rs at hPoint
  have hSize : n = 0 + rs.length := by rw [← hRs]; simp
  subst n
  have hSuffix : suffix = challengeVector rs :=
    Vector.toList_inj.mp (by simpa [challengeVector] using hRs)
  rw [hSuffix, ← foldCoefficientBlock_eq_evalMle]
  exact foldCoefficientBlock_contractLanes_eq_evalMle message lanes rs point hPoint

end Binius.Binius64.Encoding
