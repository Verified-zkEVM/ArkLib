/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
import ArkLib.Data.Lattices.CyclotomicRing.CompressionChain

/-!
# Compression chains and the sliced map over $\mathbb{Z}_{17}[X]/(X^{2^\alpha}+1)$

Three blocks in two slices: the slices hold the blocks `[0, 1)` and `[1, 3)`, every slice input
has two blocks per vector, and the input of slice `0` is padded with a zero block. With one slice
the slice input is the flattened input. Two blocks in three slices leave slice `0` without a block,
so its input is one zero block, and without blocks every slice input is empty. The digit vectors
$(-1, 0)$ and $(0, -1)$ differ by exactly one in `ℓ∞` norm, where the triangle inequality gives
only two. With the all-ones matrix they have the same image, which gives the three collisions of a
two-stage chain: at the matrix input with equal digits, at the first digits and at the last
digits. Two inputs of the sliced all-ones map that differ in slice `1` give the kernel vector
$(-1, 1)$ of the matrix, checked by evaluation, and the binding theorems for the sliced map are
applied to this matrix. With no slice, two different inputs have no differing slice input, so the
hypothesis `0 < slices` cannot be dropped.

Parts of this file were produced with Claude (Anthropic).
-/

namespace CompressionChainTest

open ArkLib.Lattices ArkLib.Lattices.CyclotomicModulus

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-! ### The slices -/

example : [sliceStart 3 2 0, sliceStart 3 2 1, sliceStart 3 2 2] = [0, 1, 3] := by decide

example : sliceStart 3 2 (1 + 1) ≤ 3 := sliceStart_succ_le (by decide : 1 < 2)

/-- Two vectors of three blocks of width one, with entries `10 j + i + 1`. -/
private def t₀ : Fin 2 → Fin 3 → PolyVec ℕ 1 := fun j i _ => 10 * (j : ℕ) + i + 1

/-- The same vectors with block `2` of vector `0` replaced by `0`. -/
private def t₁ : Fin 2 → Fin 3 → PolyVec ℕ 1 := fun j i _ => if j = 0 ∧ i = 2 then 0 else t₀ j i 0

example : List.ofFn (sliceInput (slices := 2) t₀ 0) = [1, 0, 11, 0] := by decide

example : List.ofFn (sliceInput (slices := 2) t₀ 1) = [2, 3, 12, 13] := by decide

/-- With one slice, the slice input is the flattened input. -/
example : List.ofFn (sliceInput (slices := 1) t₀ 0) =
    List.ofFn (PolyVec.flattenBlocks fun j => PolyVec.flattenBlocks (t₀ j)) := by
  decide

private theorem t₀_ne_t₁ : t₀ ≠ t₁ := fun h =>
  absurd (congrFun (congrFun (congrFun h 0) 2) 0) (by decide)

example : ∃ s : Fin 2, sliceInput t₀ s ≠ sliceInput t₁ s :=
  exists_sliceInput_ne (by decide) t₀_ne_t₁

/-- Without slices, two different inputs have no differing slice input. -/
example : ¬ ∃ s : Fin 0, sliceInput t₀ s ≠ sliceInput t₁ s := fun ⟨s, _⟩ => s.elim0

/-- Two blocks in three slices: the slices hold the blocks `[0, 0)`, `[0, 1)` and `[1, 2)`, every
slice input has one block, and the input of slice `0` is that of no block, one zero block. -/
example :
    List.ofFn (fun s : Fin 3 =>
      List.ofFn (sliceInput (fun _ i _ => (i : ℕ) + 1 : Fin 1 → Fin 2 → PolyVec ℕ 1) s)) =
      [[0], [1], [2]] := by
  decide

/-- Without blocks, every slice input is empty. -/
example :
    List.ofFn (fun s : Fin 2 =>
      List.ofFn (sliceInput (fun _ => Fin.elim0 : Fin 1 → Fin 0 → PolyVec ℕ 1) s)) = [[], []] := by
  decide

/-! ### Rings, digits and the all-ones matrix -/

/-- $\mathbb{Z}_{17}[X]/(X^2+1)$, the ring of the matrix maps. -/
private abbrev Φ : CyclotomicModulus (ZMod 17) := powTwoCyclotomic 1

/-- $\mathbb{Z}_{17}[X]/(X^4+1)$, the ring of the first compression stage. -/
private abbrev Φ₁ : CyclotomicModulus (ZMod 17) := powTwoCyclotomic 2

/-- $\mathbb{Z}_{17}[X]/(X+1)$, the ring of the second compression stage. -/
private abbrev Φ₂ : CyclotomicModulus (ZMod 17) := powTwoCyclotomic 0

private theorem one_le_natDegree (α : ℕ) :
    1 ≤ (powTwoCyclotomic (R := ZMod 17) α).φ.natDegree := by
  rw [powTwoCyclotomic_natDegree]
  exact Nat.one_le_two_pow

private theorem coeff_neg_one (α k : ℕ) :
    (-1 : Rq (powTwoCyclotomic (R := ZMod 17) α)).val.coeff k = if k = 0 then -1 else 0 := by
  rw [Rq.neg_val, CompPoly.CPolynomial.coeff_neg, Rq.one_val _ (one_le_natDegree α),
    CompPoly.CPolynomial.coeff_one]
  split_ifs <;> simp_all

private theorem coeffsIn_neg_one {α : ℕ} :
    Rq.CoeffsIn _ negBinary (-1 : Rq (powTwoCyclotomic (R := ZMod 17) α)) := by
  intro k _
  rw [coeff_neg_one]
  split_ifs
  · exact ⟨-1, by decide, by simp⟩
  · exact ⟨0, by decide, by simp⟩

private theorem coeffsIn_zero {α : ℕ} :
    Rq.CoeffsIn _ negBinary (0 : Rq (powTwoCyclotomic (R := ZMod 17) α)) :=
  fun _ _ => ⟨0, by decide, by rw [Rq.zero_val, CompPoly.CPolynomial.coeff_zero, Int.cast_zero]⟩

private theorem neg_one_ne_zero {α : ℕ} : (-1 : Rq (powTwoCyclotomic (R := ZMod 17) α)) ≠ 0 := by
  intro h
  have := congrArg (fun a : Rq (powTwoCyclotomic (R := ZMod 17) α) => a.val.coeff 0) h
  rw [coeff_neg_one, ite_eq_left rfl, Rq.zero_val, CompPoly.CPolynomial.coeff_zero] at this
  exact absurd this (by decide)

/-- The all-ones row maps the digit vectors $(-1, 0)$ and $(0, -1)$ to the same image. -/
private theorem allOnes_mul (α : ℕ) :
    (Matrix.of fun _ _ => 1 : PolyMatrix (Rq (powTwoCyclotomic (R := ZMod 17) α)) 1 2) *ᵥ
        ![-1, 0] =
      (Matrix.of fun _ _ => 1 : PolyMatrix (Rq (powTwoCyclotomic (R := ZMod 17) α)) 1 2) *ᵥ
        ![0, -1] := by
  funext i
  simp [matVecMul_apply, dot_eq_sum, Fin.sum_univ_two]

private def M : PolyMatrix (Rq Φ) 1 2 := Matrix.of fun _ _ => 1

private def x : PolyVec (Rq Φ) 2 := ![-1, 0]

private def x' : PolyVec (Rq Φ) 2 := ![0, -1]

private theorem hx : ∀ i, Rq.CoeffsIn Φ negBinary (x i) := by
  intro i
  fin_cases i
  exacts [coeffsIn_neg_one, coeffsIn_zero]

private theorem hx' : ∀ i, Rq.CoeffsIn Φ negBinary (x' i) := by
  intro i
  fin_cases i
  exacts [coeffsIn_zero, coeffsIn_neg_one]

private theorem x_ne_x' : x ≠ x' := fun h => neg_one_ne_zero (congrFun h 0)

private theorem negBinary_sub_le : ∀ z ∈ negBinary, ∀ z' ∈ negBinary, (z - z').natAbs ≤ 1 := by
  decide

/-! ### The digit difference bound is attained -/

/-- info: 1 -/
#guard_msgs in
#eval vecLInftyNorm Φ (x - x')

/-- info: 2 -/
#guard_msgs in
#eval subLInftyNormBound 1

example : vecLInftyNorm Φ (x - x') ≤ 1 :=
  vecLInftyNorm_sub_le_of_coeffsIn Φ negBinary_sub_le hx hx'

/-! ### Two alphabets -/

/-- Across the alphabets `{0}` and `{-1, 1}` any two elements differ by at most one, while their
union `{-1, 0, 1}` has diameter two. -/
private theorem zero_sub_pm_one_le :
    ∀ z ∈ ({0} : Finset ℤ), ∀ z' ∈ ({-1, 1} : Finset ℤ), (z - z').natAbs ≤ 1 := by
  decide

private theorem coeffsIn_zero_of_singleton :
    Rq.CoeffsIn Φ₂ ({0} : Finset ℤ) (0 : Rq Φ₂) :=
  fun _ _ => ⟨0, by decide, by rw [Rq.zero_val, CompPoly.CPolynomial.coeff_zero, Int.cast_zero]⟩

private theorem coeffsIn_neg_one_of_pm_one :
    Rq.CoeffsIn Φ₂ ({-1, 1} : Finset ℤ) (-1 : Rq Φ₂) := by
  intro k hk
  rw [coeff_neg_one]
  split_ifs with h
  · exact ⟨-1, by decide, by simp⟩
  · simp only [powTwoCyclotomic_natDegree, pow_zero] at hk
    omega

private def y : PolyVec (Rq Φ₂) 2 := 0

private def y' : PolyVec (Rq Φ₂) 2 := ![-1, -1]

/-- With `y` in the alphabet `{0}` and `y'` in `{-1, 1}`, the bound for two alphabets gives
`‖y - y'‖∞ ≤ 1`. One alphabet containing both would be `{-1, 0, 1}`, which gives only `2`. -/
example : vecLInftyNorm Φ₂ (y - y') ≤ 1 :=
  vecLInftyNorm_sub_le_of_coeffsIn Φ₂ zero_sub_pm_one_le (fun _ => coeffsIn_zero_of_singleton)
    (by intro i; fin_cases i <;> exact coeffsIn_neg_one_of_pm_one)

/-- info: 1 -/
#guard_msgs in
#eval vecLInftyNorm Φ₂ (y - y')

/-! ### Binding without compression, for a matrix -/

example : ModuleSIS.relation Φ (lInftyShort Φ 1) M (x - x') = true :=
  ModuleSIS.relation_sub_of_matVecMul_eq Φ negBinary_sub_le (allOnes_mul 1) rfl x_ne_x' hx hx'

/-- info: true -/
#guard_msgs in
#eval ModuleSIS.relation Φ (lInftyShort Φ 1) M (x - x')

/-! ### A two-stage chain: equal digits, different inputs -/

private def K₁ : PolyMatrix (Rq Φ₁) 1 2 := Matrix.of fun _ _ => 1

private def K₂ : PolyMatrix (Rq Φ₂) 1 2 := Matrix.of fun _ _ => 1

/-- The chain rows hold with constant recomposition maps `G₁`, `G₂`: the digits of both stages
are `0`, and the matrix inputs are `x` and `x'`. -/
example :
    IsChainSolution 1 M K₁ K₂
      (chainCollision (x - x') (0 : PolyVec (Rq Φ₁) 2) 0 (0 : PolyVec (Rq Φ₂) 2) 0) :=
  isChainSolution_chainCollision_of_matVecMul Φ Φ₁ Φ₂ negBinary_sub_le (G₁ := fun _ => M *ᵥ x)
    (G₂ := fun _ => K₁ *ᵥ 0) (p := K₂ *ᵥ 0)
    (fun h => x_ne_x' (congrArg Prod.fst h)) rfl rfl rfl (allOnes_mul 1).symm rfl rfl hx
    (fun _ => coeffsIn_zero) (fun _ => coeffsIn_zero) hx' (fun _ => coeffsIn_zero)
    (fun _ => coeffsIn_zero)

/-- info: true -/
#guard_msgs in
#eval match chainCollision (x - x') (0 : PolyVec (Rq Φ₁) 2) 0 (0 : PolyVec (Rq Φ₂) 2) 0 with
  | .inl z => ModuleSIS.relation Φ (lInftyShort Φ 1) M z
  | _ => false

/-! ### A two-stage chain: a collision at the first digits -/

private def ξ₁ : PolyVec (Rq Φ₁) 2 := ![-1, 0]

private def ξ₁' : PolyVec (Rq Φ₁) 2 := ![0, -1]

/-- The chain rows hold with constant recomposition maps: the matrix inputs are `0`, the last
stage digits are `0`, and the first stage digits `ξ₁`, `ξ₁'` have the same image under `K₁`. -/
example :
    IsChainSolution 1 M K₁ K₂
      (chainCollision (0 - 0 : PolyVec (Rq Φ) 2) ξ₁ ξ₁' (0 : PolyVec (Rq Φ₂) 2) 0) :=
  isChainSolution_chainCollision_of_matVecMul Φ Φ₁ Φ₂ negBinary_sub_le (G₁ := fun _ => M *ᵥ 0)
    (G₂ := fun _ => K₁ *ᵥ ξ₁) (p := K₂ *ᵥ 0)
    (fun h => neg_one_ne_zero (congrFun (congrArg (fun y => y.snd.fst) h) 0)) rfl rfl rfl rfl
    (allOnes_mul 2).symm rfl (fun _ => coeffsIn_zero)
    (by intro i; fin_cases i; exacts [coeffsIn_neg_one, coeffsIn_zero])
    (fun _ => coeffsIn_zero) (fun _ => coeffsIn_zero)
    (by intro i; fin_cases i; exacts [coeffsIn_zero, coeffsIn_neg_one]) (fun _ => coeffsIn_zero)

/-- info: true -/
#guard_msgs in
#eval match chainCollision (0 - 0 : PolyVec (Rq Φ) 2) ξ₁ ξ₁' (0 : PolyVec (Rq Φ₂) 2) 0 with
  | .inr (.inl z) => ModuleSIS.relation Φ₁ (lInftyShort Φ₁ 1) K₁ z
  | _ => false

/-! ### A two-stage chain: a collision at the last digits -/

private def ξ₂ : PolyVec (Rq Φ₂) 2 := ![-1, 0]

private def ξ₂' : PolyVec (Rq Φ₂) 2 := ![0, -1]

example :
    IsChainSolution 1 M K₁ K₂
      (chainCollision (0 - 0 : PolyVec (Rq Φ) 2) (0 : PolyVec (Rq Φ₁) 2) 0 ξ₂ ξ₂') :=
  isChainSolution_chainCollision_of_matVecMul Φ Φ₁ Φ₂ negBinary_sub_le (G₁ := fun _ => M *ᵥ 0)
    (G₂ := fun _ => K₁ *ᵥ 0) (p := K₂ *ᵥ ξ₂)
    (fun h => neg_one_ne_zero (congrFun (congrArg (fun y => y.snd.snd) h) 0)) rfl rfl rfl rfl rfl
    (allOnes_mul 0).symm (fun _ => coeffsIn_zero) (fun _ => coeffsIn_zero)
    (by intro i; fin_cases i; exacts [coeffsIn_neg_one, coeffsIn_zero])
    (fun _ => coeffsIn_zero) (fun _ => coeffsIn_zero)
    (by intro i; fin_cases i; exacts [coeffsIn_zero, coeffsIn_neg_one])

/-- info: true -/
#guard_msgs in
#eval match chainCollision (0 - 0 : PolyVec (Rq Φ) 2) (0 : PolyVec (Rq Φ₁) 2) 0 ξ₂ ξ₂' with
  | .inr (.inr z) => ModuleSIS.relation Φ₂ (lInftyShort Φ₂ 1) K₂ z
  | _ => false

/-! ### The sliced map: one vector of three blocks in two slices -/

/-- The all-ones row on slice inputs of two blocks of width one. -/
private def B₁ : PolyMatrix (Rq Φ) 1 (1 * (3 ⌈/⌉ 2 * 1)) := Matrix.of fun _ _ => 1

private def u : Fin 1 → Fin 3 → PolyVec (Rq Φ) 1 := fun _ i _ => ![0, -1, 0] i

private def u' : Fin 1 → Fin 3 → PolyVec (Rq Φ) 1 := fun _ i _ => ![0, 0, -1] i

private theorem hu : ∀ j i k, Rq.CoeffsIn Φ negBinary (u j i k) := by
  intro _ i _
  fin_cases i
  exacts [coeffsIn_zero, coeffsIn_neg_one, coeffsIn_zero]

private theorem hu' : ∀ j i k, Rq.CoeffsIn Φ negBinary (u' j i k) := by
  intro _ i _
  fin_cases i
  exacts [coeffsIn_zero, coeffsIn_zero, coeffsIn_neg_one]

private theorem u_ne_u' : u ≠ u' := fun h =>
  neg_one_ne_zero (congrFun (congrFun (congrFun h 0) 1) 0)

/-- Two slice inputs agree when their two entries do. -/
private theorem sliceInput_ext {v w : PolyVec (Rq Φ) (1 * (3 ⌈/⌉ 2 * 1))}
    (h₀ : v ⟨0, by decide⟩ = w ⟨0, by decide⟩) (h₁ : v ⟨1, by decide⟩ = w ⟨1, by decide⟩) :
    v = w := by
  funext k
  obtain ⟨k, hk⟩ := k
  obtain rfl | rfl : k = 0 ∨ k = 1 := by
    have : (1 * (3 ⌈/⌉ 2 * 1) : ℕ) = 2 := by decide
    omega
  exacts [h₀, h₁]

/-- The sliced all-ones map agrees on `u` and `u'`: slice `0` holds block `0`, where the inputs
agree, and the inputs $(-1, 0)$ and $(0, -1)$ of slice `1` have the same image. -/
private theorem slicedMap_B₁ : slicedMap B₁ u = slicedMap B₁ u' := by
  refine congrArg PolyVec.flattenBlocks (funext fun s => ?_)
  fin_cases s
  · exact congrArg (B₁ *ᵥ ·)
      (sliceInput_ext (v := sliceInput u 0) (w := sliceInput u' 0) rfl rfl)
  · calc B₁ *ᵥ sliceInput u 1
        = B₁ *ᵥ ![-1, 0] :=
          congrArg (B₁ *ᵥ ·) (sliceInput_ext (v := sliceInput u 1) (w := ![-1, 0]) rfl rfl)
      _ = B₁ *ᵥ ![0, -1] := allOnes_mul 1
      _ = B₁ *ᵥ sliceInput u' 1 :=
          congrArg (B₁ *ᵥ ·) (sliceInput_ext (v := sliceInput u' 1) (w := ![0, -1]) rfl rfl).symm

/-- info: true -/
#guard_msgs in
#eval decide (slicedMap B₁ u = slicedMap B₁ u')

/-- info: [true, false] -/
#guard_msgs in
#eval List.ofFn fun s : Fin 2 => decide (sliceInput u s = sliceInput u' s)

/-- info: true -/
#guard_msgs in
#eval decide (List.ofFn (slicedCollision 2 u u') = [-1, 1])

/-- info: true -/
#guard_msgs in
#eval ModuleSIS.relation Φ (lInftyShort Φ 1) B₁ (slicedCollision 2 u u')

example : ModuleSIS.relation Φ (lInftyShort Φ 1) B₁ (slicedCollision 2 u u') = true :=
  ModuleSIS.relation_slicedCollision_of_slicedMap_eq Φ (by decide) negBinary_sub_le rfl
    slicedMap_B₁.symm u_ne_u' hu hu'

example :
    IsChainSolution 1 B₁ K₁ K₂
      (chainCollision (slicedCollision 2 u u') (0 : PolyVec (Rq Φ₁) 2) 0
        (0 : PolyVec (Rq Φ₂) 2) 0) :=
  isChainSolution_chainCollision_of_slicedMap Φ Φ₁ Φ₂ (by decide) negBinary_sub_le
    (G₁ := fun _ => slicedMap B₁ u) (G₂ := fun _ => K₁ *ᵥ 0) (p := K₂ *ᵥ 0)
    (fun h => u_ne_u' (congrArg Prod.fst h))
    rfl rfl rfl slicedMap_B₁.symm rfl rfl hu (fun _ => coeffsIn_zero)
    (fun _ => coeffsIn_zero) hu' (fun _ => coeffsIn_zero) (fun _ => coeffsIn_zero)

/-! ### Axioms -/

/--
info: 'ArkLib.Lattices.CyclotomicModulus.vecLInftyNorm_sub_le_of_coeffsIn' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vecLInftyNorm_sub_le_of_coeffsIn

/--
info: 'ArkLib.Lattices.sliceStart_succ_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceStart_succ_le

/--
info: 'ArkLib.Lattices.exists_sliceInput_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_sliceInput_ne

/--
info: 'ArkLib.Lattices.ModuleSIS.relation_sub_of_matVecMul_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ModuleSIS.relation_sub_of_matVecMul_eq

/--
info: 'ArkLib.Lattices.ModuleSIS.relation_slicedCollision_of_slicedMap_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ModuleSIS.relation_slicedCollision_of_slicedMap_eq

/--
info: 'ArkLib.Lattices.isChainSolution_chainCollision_of_matVecMul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isChainSolution_chainCollision_of_matVecMul

/--
info: 'ArkLib.Lattices.isChainSolution_chainCollision_of_slicedMap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isChainSolution_chainCollision_of_slicedMap

end CompressionChainTest
