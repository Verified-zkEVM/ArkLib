/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/

import ArkLib.Interactive.Choreo.Projection
import ArkLib.ProofSystem.Fri.CloseCompleteness
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the completeness of FRI

1. The completeness error `completenessError s δ l = 1 - (1 - min 1 (2 ^ s 0 * δ)) ^ l`. A binary
   first fold doubles the radius `1 / 8` to `1 / 4` before the two-query repetition, and the error
   is `7 / 16`. Radii of at least `1 / 2` clip to the error `1`. With no queries, or at radius `0`,
   the error is `0`.
2. At radius `0` the close relations are the exact ones (`closeFoldRel_zero_radius`,
   `closeFinalRel_zero_radius`), and `fri_closeCompleteness` gives completeness with error `0`
   into `finalRel`.
3. A fold check with a single point in its fiber passes even when the point is `0`.
4. The fixture of `ArkLibTest/ProofSystem/Fri/Protocol.lean`: FRI over `ZMod 17` on the
   eight-point coset `3 * ⟨2⟩`, with two binary folds and final degree bound `1`. The input word
   of `p₀ = X ^ 3 + 2 * X + 5` changed at `domain 1` is at relative distance `1 / 8` from `p₀`.
   It is in `closeFoldRel` at radius `1 / 8` and not at radius `0`. `fri_closeCompleteness`
   instantiates on the fixture with two queries and radius `1 / 8`, with error `7 / 16`.
5. The completeness theorems depend only on the standard axioms.
-/

open scoped NNReal ENNReal

/-! ### The completeness error -/

-- A binary first fold amplifies radius 1/8 to 1/4 before the two-query repetition.
example : Fri.completenessError (fun _ : Fin 1 ↦ 1) (1 / 8) 2 = 7 / 16 := by
  apply NNReal.coe_injective
  simp only [Fri.completenessError, NNReal.coe_sub_def, NNReal.coe_pow, NNReal.coe_min,
    NNReal.coe_one, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  norm_num [min_def, max_def]

example : Fri.completenessError (fun _ : Fin 1 ↦ 1) (1 / 2) 3 = 1 := by
  apply NNReal.coe_injective
  simp only [Fri.completenessError, NNReal.coe_sub_def, NNReal.coe_pow, NNReal.coe_min,
    NNReal.coe_one, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  norm_num [min_def, max_def]

example : Fri.completenessError (fun _ : Fin 1 ↦ 1) (3 / 4) 3 = 1 := by
  apply NNReal.coe_injective
  simp only [Fri.completenessError, NNReal.coe_sub_def, NNReal.coe_pow, NNReal.coe_min,
    NNReal.coe_one, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  norm_num [min_def, max_def]

-- Empty repetition has zero error even when clipping makes the success base zero.
example : Fri.completenessError (fun _ : Fin 1 ↦ 1) 2 0 = 0 := by
  simp

example {k : ℕ} (s : Fin (k + 1) → ℕ+) (l : ℕ) :
    Fri.completenessError s 0 l = 0 := by
  simp

/-! ### Radius zero -/

section RadiusZero

open Interactive Interactive.Choreo Domain CompPoly

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F] {n k : ℕ}
  (ω : SmoothCosetFftDomain n F) (s : Fin (k + 1) → ℕ+) (hs : ∑ j, (s j : ℕ) ≤ n) (d : ℕ+)
  (l : ℕ)

-- At radius `0`, completeness on close inputs is perfect completeness into `finalRel`.
example :
    (Choreo.oracleReduction (Fri.fri ω s hs d l)).completeness (Fri.foldRel ω s d 0)
      (Fri.finalRel ω s d) 0 := by
  have h := Fri.fri_closeCompleteness ω s hs d 0 l
  rwa [Fri.closeFoldRel_zero_radius, Fri.closeFinalRel_zero_radius, Fri.completenessError_zero,
    ENNReal.coe_zero] at h

end RadiusZero

-- A singleton folding block may be centered at zero; no nonzero-center premise is needed.
example {F : Type} [Field F] [DecidableEq F] (q : CompPoly.CPolynomial F) (γ : F) :
    RoundConsistency.roundConsistencyCheck γ (fun _ : Fin 1 ↦ (0, q.eval 0))
      ((CompPoly.CPolynomial.FoldingPolynomial.cpolyFold q 1 γ).eval 0) = true := by
  let points : Fin 1 ↪ F := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hp (j : Fin 1) : points j = (0 : F) := rfl
  simpa only [hp, pow_one] using
    RoundConsistency.roundConsistencyCheck_eq_true_of_pow_eq points q 0 γ
      (by intro j; rfl)

/-! ### The fixture -/

namespace Fri.CompletenessTest

open Interactive Interactive.Choreo Domain CompPoly

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Uniform challenges in `ZMod 17 = Fin 17`. -/
private instance : SampleableType (ZMod 17) := inferInstanceAs (SampleableType (Fin 17))

/-- A generator of the eight-element subgroup of `(ZMod 17)ˣ`. -/
private def root : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩

/-- The eight-point coset `3 * {2 ^ i}` of `ZMod 17`. -/
private def domain : SmoothCosetFftDomain 3 (ZMod 17) where
  subgroupDomain :=
    { toFun := fun i ↦ root ^ i.toAdd.val
      map_one' := by decide
      map_mul' := by decide }
  subgroupDomain_inj := by decide
  cosetGenerator := ⟨3, 6, by decide, by decide⟩

/-- Two binary folds: one fold round and the final fold. -/
private def schedule : Fin 2 → ℕ+ := fun _ ↦ 1

/-- The two folds fit in the eight-point domain. -/
private theorem scheduleFits : ∑ j, (schedule j : ℕ) ≤ 3 := by decide

/-- The honest input polynomial, of degree `3 < 2 ^ 2 * 1`. -/
private def p₀ : CPolynomial (ZMod 17) :=
  CPolynomial.X ^ 3 + CPolynomial.C 2 * CPolynomial.X + CPolynomial.C 5

/-- The input word of `p₀` with its value at `domain 1` changed by `1`. -/
private def oneChange : Fin 1 → ZMod 17 → ZMod 17 := fun _ x ↦
  if x = domain 1 then p₀.eval x + 1 else p₀.eval x

/-- One changed position out of eight: the distance from the cubic `p₀` is `1 / 8`. -/
private theorem relHammingDist_oneChange :
    Code.relHammingDist (fun z ↦ oneChange 0 (domain z)) (fun z ↦ p₀.eval (domain z)) =
      1 / 8 := by
  have h : hammingDist (fun z ↦ oneChange 0 (domain z)) (fun z ↦ p₀.eval (domain z)) = 1 := by
    rw [hammingDist, Finset.card_eq_one]
    refine ⟨1, Finset.ext fun z ↦ ?_⟩
    simp only [oneChange, Finset.mem_singleton]
    by_cases hz : z = 1
    · subst hz
      simp
    · have hne : domain z ≠ domain 1 := fun h ↦ hz (CosetFftDomainClass.injective domain h)
      simp [hne, hz]
  rw [Code.relHammingDist, h, Fintype.card_fin]
  norm_num

/-- The degree of `p₀` is `3 < foldingDegree schedule 1 0 = 4`. -/
private theorem natDegree_p₀ : p₀.natDegree < foldingDegree schedule 1 0 := by
  have h : p₀.toPoly = Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X + Polynomial.C 5 := by
    simp [p₀, CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow,
      CPolynomial.C_toPoly, CPolynomial.X_toPoly]
  rw [CPolynomial.natDegree_toPoly, h]
  have : (Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X + Polynomial.C 5 :
      Polynomial (ZMod 17)).natDegree ≤ 3 := by compute_degree
  exact this.trans_lt (by simp [foldingDegree, schedule])

/-- At radius `1 / 8`, the changed word with the witness `p₀` is a close input. -/
example : ((Fin.elim0, oneChange), p₀) ∈ closeFoldRel domain schedule 1 (1 / 8) 0 := by
  rw [mem_closeFoldRel_zero]
  refine ⟨?_, natDegree_p₀⟩
  rw [relHammingDist_oneChange]
  norm_num

/-- At radius `0` the changed word is not an input: radius `0` asks for an exact codeword. -/
example : ((Fin.elim0, oneChange), p₀) ∉ closeFoldRel domain schedule 1 0 0 := by
  rw [mem_closeFoldRel_zero, relHammingDist_oneChange]
  norm_num

/-- The completeness error of the fixture at radius `1 / 8` with two queries is `7 / 16`. -/
private theorem completenessError_fixture : completenessError schedule (1 / 8) 2 = 7 / 16 := by
  apply NNReal.coe_injective
  simp only [completenessError, schedule, NNReal.coe_sub_def, NNReal.coe_pow, NNReal.coe_min,
    NNReal.coe_one, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]
  norm_num [min_def, max_def]

/-- Completeness of FRI on the fixture with two queries, for inputs within `1 / 8` of the code,
with error `7 / 16`. -/
example :
    (Choreo.oracleReduction (fri domain schedule scheduleFits 1 2)).completeness
      (closeFoldRel domain schedule 1 (1 / 8) 0) (closeFinalRel domain schedule 1 (1 / 8))
      ((7 / 16 : ℝ≥0) : ℝ≥0∞) := by
  rw [← completenessError_fixture]
  exact fri_closeCompleteness domain schedule scheduleFits 1 (1 / 8) 2

end Fri.CompletenessTest

/-! ### Axioms -/

/--
info: 'Fri.fri_closeCompleteness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_closeCompleteness

/--
info: 'Fri.fri_closeCompleteOutside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_closeCompleteOutside

/--
info: 'Fri.closeQueryBadEvents_bounded' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.closeQueryBadEvents_bounded

/--
info: 'Fri.fri_completeness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fri.fri_completeness
