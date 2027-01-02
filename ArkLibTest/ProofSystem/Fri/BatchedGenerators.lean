/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.ProofSystem.Fri.Batched.CloseCompleteness
import ArkLib.ProofSystem.Fri.Batched.Generators
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the soundness of batched FRI with concrete generators

The fixture is a four-point coset of `ZMod 17` with one binary fold and final degree bound `1`.
The initial code has degree bound `2`, rate `1 / 2` and minimum distance `3`.

1. The premises of the generator bounds hold at the radius `1 / 8`: it is below the Johnson radius
   `1 - √(1 / 2)`, the [BCIKS20] error is `errorBound (1 / 8) 2 ω = 4 / 17 < 1`, and `1 / 8` is at
   most the relative unique-decoding radius `1 / 4`.
2. `batchedFri_nonAdaptiveSoundness_affineSpace`, `batchedFri_nonAdaptiveSoundness_powers` and
   `batchedFri_nonAdaptiveSoundness_multilinear` instantiate on the fixture with these premises,
   and so do the round statements of the affine-space generator, into the closed language of
   `closeFoldRel`.
3. The combined word of four words has the expected coefficient order: the powers generator at
   `2` gives `15` and the multilinear generator at `[2, 3]` gives `3` (coefficients
   `[1, r₁, r₀, r₀ * r₁]`), by kernel reduction and by compiled evaluation.
4. The batching round is perfectly complete from `batchedProximityRelation` to `closeFoldRel` at
   the radius `1 / 8`.
5. Two words corrupted at the same one of the four domain points are jointly `1 / 4`-close to the
   code, at relative distance exactly `1 / 4` from the zero polynomials, and the batching round
   with the affine-space generator takes them to `closeFoldRel` at radius `1 / 4`.
6. The new statements depend only on the standard axioms.
-/

open Interactive Interactive.Choreo Domain CompPoly ReedSolomon ProximityGap CoreDefinitions Code
open scoped NNReal ENNReal

namespace Fri.BatchedGeneratorsTest

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Uniform challenges in `ZMod 17 = Fin 17`. -/
private instance : SampleableType (ZMod 17) := inferInstanceAs (SampleableType (Fin 17))

/-- A generator of the four-element subgroup of `(ZMod 17)ˣ`. -/
private def root : (ZMod 17)ˣ := ⟨4, 13, by decide, by decide⟩

/-- The four-point coset `3 * {4 ^ i}` of `ZMod 17`. -/
private def domain : SmoothCosetFftDomain 2 (ZMod 17) where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := ⟨3, 6, by decide, by decide⟩

/-- One binary fold: the final fold. -/
private def schedule : Fin 1 → ℕ+ := fun _ ↦ 1

/-- The fold fits in the four-point domain. -/
private theorem scheduleFits : ∑ j, (schedule j : ℕ) ≤ 2 := by decide

/-- The degree bound of the initial code is `2 ^ 1 * 1 = 2`. -/
private theorem initialDegree_eq : 2 ^ (∑ j, (schedule j : ℕ)) * ((1 : ℕ+) : ℕ) = 2 := by
  simp [schedule]

/-- The premises at the radius `1 / 8`: rate `1 / 2`, and the affine-space error `4 / 17 < 1`. -/
private theorem toyParameters :
    (1 / 8 : ℝ≥0) < 1 - sqrtRate 2 (domain : Fin 4 ↪ ZMod 17) ∧
    errorBound (1 / 8) 2 (domain : Fin 4 ↪ ZMod 17) = 4 / 17 ∧
    errorBound (1 / 8) 2 (domain : Fin 4 ↪ ZMod 17) < 1 := by
  have hcut : (1 - (1 / 2 : ℝ≥0)) / 2 = 1 / 4 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_div, NNReal.coe_sub (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)]
    norm_num
  have herr : errorBound (1 / 8) 2 (domain : Fin 4 ↪ ZMod 17) = 4 / 17 := by
    norm_num [errorBound, rateOfLinearCode_eq_min_div, hcut]
  refine ⟨?_, herr, by rw [herr]; norm_num⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_sub (sqrtRate_le_one _ _)]
  have hsq : (sqrtRate 2 (domain : Fin 4 ↪ ZMod 17) : ℝ) ^ 2 = 1 / 2 := by
    rw [sqrtRate_sq]
    norm_num
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at ⊢
  nlinarith

/-- The radius `1 / 8` is at most the relative unique-decoding radius `1 / 4` of the initial code,
whose minimum distance is `3`. -/
private theorem toyUniqueDecoding : (1 / 8 : ℝ≥0) ≤
    Code.relativeUniqueDecodingRadius (code (domain : Fin 4 ↪ ZMod 17) 2).carrier := by
  have hd : Code.dist (code (domain : Fin 4 ↪ ZMod 17) 2).carrier = 3 :=
    dist_eq_of_le (by decide)
  change (1 / 8 : ℝ≥0) ≤ ((Code.dist
    (code (domain : Fin 4 ↪ ZMod 17) 2).carrier : ℝ≥0) - 1) / 2 / 4
  rw [hd]
  have hs : (3 : ℝ≥0) - 1 = 2 := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  norm_num [hs]
  apply NNReal.coe_le_coe.mp
  norm_num

/-- The Johnson premise in the form of the generator theorems. -/
private theorem toyJohnson : (1 / 8 : ℝ≥0) <
    1 - sqrtRate (2 ^ (∑ j, (schedule j : ℕ)) * ((1 : ℕ+) : ℕ))
      (domain : Fin (2 ^ 2) ↪ ZMod 17) := by
  rw [initialDegree_eq]
  exact toyParameters.1

/-- The unique-decoding premise in the form of the generator theorems. -/
private theorem toyUniqueDecoding' : (1 / 8 : ℝ≥0) ≤ Code.relativeUniqueDecodingRadius
    ((code domain (2 ^ (∑ j, (schedule j : ℕ)) * ((1 : ℕ+) : ℕ)) :
      Submodule (ZMod 17) (Fin (2 ^ 2) → ZMod 17)) : Set (Fin (2 ^ 2) → ZMod 17)) := by
  rw [initialDegree_eq]
  exact toyUniqueDecoding

/-- The batching round with the affine-space generator for two words is round-by-round sound into
the closed language of `closeFoldRel`, with error `4 / 17`. -/
example :
    (oracleVerifier (batchRound (AffineSpaceGenerator (ZMod 17) 1))).rbrSoundness
      (batchedProximityLanguage domain schedule 1 (1 / 8))
      (closeFoldRel domain schedule 1 (1 / 8) 0).language
      (fun _ => ((4 / 17 : ℝ≥0) : ℝ≥0∞)) := by
  have h := batchRound_rbrSoundness_affineSpace domain schedule 1 (1 / 8) (m := 1) toyJohnson
  rwa [initialDegree_eq, toyParameters.2.1] at h

/-- The batching round with the affine-space generator for two words is sound into the closed
language of `closeFoldRel`, with error `4 / 17`. -/
example :
    (oracleVerifier (batchRound (AffineSpaceGenerator (ZMod 17) 1))).nonAdaptiveSoundness
      (batchedProximityLanguage domain schedule 1 (1 / 8))
      (closeFoldRel domain schedule 1 (1 / 8) 0).language ((4 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := batchRound_nonAdaptiveSoundness_affineSpace domain schedule 1 (1 / 8) (m := 1)
    toyJohnson
  rwa [initialDegree_eq, toyParameters.2.1] at h

/-- Batched FRI with the affine-space generator for two words, with `l` queries: the batching
error is `4 / 17`. -/
example (l : ℕ) (θ : ℝ) :
    (oracleVerifier (batchedFri domain schedule scheduleFits 1 l
      (AffineSpaceGenerator (ZMod 17) 1))).nonAdaptiveSoundness
      (batchedProximityLanguage domain schedule 1 (1 / 8)) Set.univ
      (((4 / 17 : ℝ≥0) : ℝ≥0∞) + ∑ j, (foldingError (ω := domain) schedule 1 θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ ((1 / 8 : ℝ≥0) : ℝ)) ^ l) := by
  have h := batchedFri_nonAdaptiveSoundness_affineSpace domain schedule scheduleFits 1 l θ
    (1 / 8) (m := 1) toyJohnson
  rwa [initialDegree_eq, toyParameters.2.1] at h

/-- Batched FRI with the powers generator for four words: the batching error is
`3 * 4 / 17`. -/
example (l : ℕ) (θ : ℝ) :
    (oracleVerifier (batchedFri domain schedule scheduleFits 1 l
      (univariatePowersGenerator (ZMod 17) 3))).nonAdaptiveSoundness
      (batchedProximityLanguage domain schedule 1 (1 / 8)) Set.univ
      ((((3 : ℕ) * (4 / 17) : ℝ≥0) : ℝ≥0∞) +
        ∑ j, (foldingError (ω := domain) schedule 1 θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ ((1 / 8 : ℝ≥0) : ℝ)) ^ l) := by
  have h := batchedFri_nonAdaptiveSoundness_powers domain schedule scheduleFits 1 l θ
    (1 / 8) (m := 3) toyJohnson
  rwa [initialDegree_eq, toyParameters.2.1] at h

/-- Batched FRI with the multilinear generator for `2 ^ 2` words, in the unique-decoding regime:
the batching error is `2 * 2 ^ 2 / 17`. -/
example (l : ℕ) (θ : ℝ) :
    (oracleVerifier (batchedFri domain schedule scheduleFits 1 l
      (multilinearBatchGenerator (ZMod 17) 2))).nonAdaptiveSoundness
      (batchedProximityLanguage domain schedule 1 (1 / 8)) Set.univ
      ((((2 : ℕ) * (2 ^ 2 / Fintype.card (ZMod 17)) : ℝ≥0) : ℝ≥0∞) +
        ∑ j, (foldingError (ω := domain) schedule 1 θ j : ℝ≥0∞) +
        ENNReal.ofReal (1 - min θ ((1 / 8 : ℝ≥0) : ℝ)) ^ l) :=
  batchedFri_nonAdaptiveSoundness_multilinear domain schedule scheduleFits 1 l θ (1 / 8) 2
    toyUniqueDecoding'

/-- The closed round statement at radius `0`: the batching round with the multilinear generator
produces an exact codeword from words that are not all codewords with probability at most
`2 * 2 ^ 2 / 17`. The strict language at radius `0` is empty, so this is the content that the
closed language adds. -/
example :
    (oracleVerifier (batchRound (multilinearBatchGenerator (ZMod 17) 2))).nonAdaptiveSoundness
      (batchedProximityLanguage domain schedule 1 0)
      (closeFoldRel domain schedule 1 0 0).language
      ((((2 : ℕ) * (2 ^ 2 / Fintype.card (ZMod 17))) : ℝ≥0) : ℝ≥0∞) :=
  batchRound_nonAdaptiveSoundness_multilinear domain schedule 1 0 2 zero_le

/-! ### Coefficient order of the combined word -/

/-- Four words, constant on `ZMod 17`, with values `1, 2, 3, 4`. -/
private def fourWords : Fin 4 → ZMod 17 → ZMod 17 := fun i _ => (i.val + 1 : ℕ)

/-- Powers at `2`: `1 * 1 + 2 * 2 + 4 * 3 + 8 * 4 = 49 = 15` in `ZMod 17`. -/
example :
    (combineWords (m := 3) (univariatePowersGenerator (ZMod 17) 3 2)).f fourWords 0 0 = 15 := by
  decide +kernel

/-- Multilinear batching at `[2, 3]` has coefficients `[1, r₁, r₀, r₀ * r₁] = [1, 3, 2, 6]`:
`1 * 1 + 3 * 2 + 2 * 3 + 6 * 4 = 37 = 3` in `ZMod 17`. -/
example :
    (combineWords (m := 3) (multilinearBatchGenerator (ZMod 17) 2 ![2, 3])).f
      fourWords 0 0 = 3 := by
  decide +kernel

run_cmd do
  unless (combineWords (m := 3) (univariatePowersGenerator (ZMod 17) 3 2)).f fourWords 0 0 == 15 do
    throwError "The powers combination has the wrong coefficient order."

run_cmd do
  unless (combineWords (m := 3) (multilinearBatchGenerator (ZMod 17) 2 ![2, 3])).f
      fourWords 0 0 == 3 do
    throwError "The tensor monomial combination has the wrong coefficient order."

/-! ### Completeness of the batching round on close inputs -/

/-- The batching round with any generator is perfectly complete from words jointly `1 / 8`-close
to the initial code into FRI's relation on close inputs. -/
example {S : Type} (G : Generator S (Fin 4) (ZMod 17)) :
    PerfectlyComplete (batchRound G) (batchedProximityRelation domain schedule 1 (1 / 8))
      (closeFoldRel domain schedule 1 (1 / 8) 0) :=
  batchRound_closePerfectlyComplete domain schedule 1 (1 / 8) G

/-! ### A jointly corrupted input at radius `1 / 4` -/

/-- Two words that are `1` at the domain point `3` and `0` elsewhere. Both differ from the zero
polynomial at the same domain point, so the stack has one corrupted column out of four. -/
private def corruptedWords : Fin 2 → ZMod 17 → ZMod 17 := fun _ y => if y = 3 then 1 else 0

/-- The zero polynomials, the witness for the corrupted words. -/
private def zeroPolys : Fin 2 → CPolynomial (ZMod 17) := fun _ => 0

/-- The interleaved stack of the corrupted words differs from that of the zero polynomials in
exactly one of the four columns. -/
private theorem corruptedWords_relHammingDist :
    δᵣ(⋈|batchStack domain corruptedWords,
      ⋈|batchStack domain fun i y => (zeroPolys i).eval y) = 1 / 4 := by
  have hzero : (fun (i : Fin 2) (y : ZMod 17) => (zeroPolys i).eval y) = fun _ _ => 0 := by
    funext i y
    simp [zeroPolys]
  have hdist : hammingDist (⋈|batchStack domain corruptedWords)
      (⋈|batchStack domain fun (_ : Fin 2) (_ : ZMod 17) => (0 : ZMod 17)) = 1 := by
    decide +kernel
  rw [hzero]
  simp only [relHammingDist, hdist, Fintype.card_fin]
  norm_num

/-- The corrupted words are jointly `1 / 4`-close to the initial code, with the zero polynomials
as witness. -/
private theorem corruptedWords_mem :
    (((), corruptedWords), zeroPolys) ∈
      batchedProximityRelation (m := 1) domain schedule 1 (1 / 4) := by
  rw [mem_batchedProximityRelation_iff]
  refine ⟨fun i => by simp [zeroPolys, schedule, CPolynomial.natDegree_zero], ?_⟩
  change ((δᵣ(⋈|batchStack domain corruptedWords,
    ⋈|batchStack domain fun i y => (zeroPolys i).eval y) : ℚ≥0) : ℝ≥0) ≤ 1 / 4
  rw [corruptedWords_relHammingDist]
  norm_num [NNRat.cast_div]

open OracleComp in
/-- For every seed of the affine-space generator, the batching round takes the corrupted input to
FRI's relation on close inputs at the positive radius `1 / 4`: the combined word is within relative
distance `1 / 4` of the evaluations of the combined zero polynomial. -/
example :
    ∀ obs ∈ support (Choreo.jointRun (batchRound (AffineSpaceGenerator (ZMod 17) 1)) ()
        corruptedWords zeroPolys),
      obs.2.2 = some obs.2.1.1 ∧ obs.2.1 ∈ closeFoldRel domain schedule 1 (1 / 4) 0 :=
  batchRound_closePerfectlyComplete domain schedule 1 (1 / 4) _ _ _ corruptedWords_mem

end Fri.BatchedGeneratorsTest

/-! ### Axioms -/

/--
info: 'Fri.batchedFri_nonAdaptiveSoundness_of_caError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchedFri_nonAdaptiveSoundness_of_caError_le

/--
info: 'Fri.batchRound_rbrSoundness_of_caError_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchRound_rbrSoundness_of_caError_le

/--
info: 'Fri.batchedFri_nonAdaptiveSoundness_affineSpace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchedFri_nonAdaptiveSoundness_affineSpace

/--
info: 'Fri.batchedFri_nonAdaptiveSoundness_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchedFri_nonAdaptiveSoundness_powers

/--
info: 'Fri.batchedFri_nonAdaptiveSoundness_multilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchedFri_nonAdaptiveSoundness_multilinear

/--
info: 'Fri.batchedFri_nonAdaptiveSoundness_multilinearJohnson' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchedFri_nonAdaptiveSoundness_multilinearJohnson

/--
info: 'Fri.batchRound_closePerfectlyComplete' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchRound_closePerfectlyComplete

/--
info: 'Fri.combineWords_not_mem_closeFoldRel_language' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.combineWords_not_mem_closeFoldRel_language

/--
info: 'Fri.batchRound_nonAdaptiveSoundness_multilinear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.batchRound_nonAdaptiveSoundness_multilinear
