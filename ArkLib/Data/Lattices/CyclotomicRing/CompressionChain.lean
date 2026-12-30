/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: XC0R
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic
public import ArkLib.Data.Lattices.ModuleSIS
public import Mathlib.Algebra.Order.Floor.Div

/-!
# Binding of Compression Chains and of the Sliced Matrix Map

A compression chain commits to an input `x` through a matrix map and then compresses the image in
stages. Stage `j` writes the previous image as digits `ξⱼ` through a recomposition map `Gⱼ` and
applies a matrix `Kⱼ` to the digits. With two stages and a public payload `p`, the rows are
$M x = G_1 \xi_1$, $K_1 \xi_1 = G_2 \xi_2$ and $K_2 \xi_2 = p$. Without compression the row is
$M x = p$. The two inputs have coefficients in integer alphabets `A` and `A'`, and the digits
have coefficients in `negBinary`, the alphabet $\{-1, 0\}$.

Two different tuples that satisfy the rows with the same payload give a Module-SIS solution. Take
the last stage whose digits differ: its row gives a kernel vector of `Kⱼ` with centered `ℓ∞` norm
at most one. If all digits agree, the inputs differ and give a kernel vector of the matrix map.
Its `ℓ∞` norm is at most `η`, any bound on $|a - a'|$ for $a \in A$ and $a' \in A'$. With
`A' = A`, `η` bounds the differences of two elements of one alphabet. The alphabet predicate
`CyclotomicModulus.Rq.CoeffsIn` and this bound,
`CyclotomicModulus.vecLInftyNorm_sub_le_of_coeffsIn`, are in
`ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic`. The recomposition maps are arbitrary
functions: the argument uses only that equal digits have equal images.

The matrix map is either a matrix or the sliced map of a matrix `B`. The input of the sliced map is
a family of `polys` vectors of `blocks` blocks each. Slice `s` of `slices` holds the blocks from
$\lfloor s \cdot blocks / slices \rfloor$ up to, but not including,
$\lfloor (s+1) \cdot blocks / slices \rfloor$. Its input lists, vector by vector, the blocks of
the slice padded with zero blocks to $\lceil blocks / slices \rceil$ blocks
(`blocks ⌈/⌉ slices`). The sliced map applies `B` to the input of every slice and stacks the
results. Two different inputs with the same sliced image differ in some slice when there is at
least one slice, and the difference of the two inputs of that slice is a kernel vector of `B`
itself.

The extractors `slicedCollision` and `chainCollision` are computable: they compare digit vectors
and slice inputs by decidable equality and find the slice by the bounded search `Fin.find`.

## Main definitions

* `CyclotomicModulus.lInftyShort`: the `ℓ∞` shortness test for Module-SIS solutions.
* `sliceStart`: the first block of a slice.
* `sliceInput`, `slicedMap`: the zero-padded input of a slice, and the sliced matrix map.
* `slicedCollision`: the kernel vector extracted from two inputs with the same sliced image.
* `negBinary`: the digit alphabet $\{-1, 0\}$.
* `chainCollision`: the collision extracted from two tuples of a two-stage chain.
* `IsChainSolution`: a Module-SIS solution for one of the three matrices of a two-stage chain.

## Main statements

* `exists_sliceInput_ne`: two different inputs differ in the input of some slice, when there is
  at least one slice.
* `ModuleSIS.relation_sub_of_matVecMul_eq`, `ModuleSIS.relation_slicedCollision_of_slicedMap_eq`:
  binding without compression, for a matrix and for the sliced map.
* `isChainSolution_chainCollision_of_matVecMul`, `isChainSolution_chainCollision_of_slicedMap`:
  binding of a two-stage chain, for a matrix and for the sliced map.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]

The binding statements are Lemma 4.3 of [DBKVBGLZT26] at the depths 0 and 2, and the sliced map is
the map of equations (43) to (45) there. See
[the paper page](../../../../docs/kb/papers/DBKVBGLZT26.md) for the correspondence.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace ArkLib.Lattices

/-! ### The `ℓ∞` shortness test -/

namespace CyclotomicModulus

variable {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]

/-- The `ℓ∞` shortness test `‖z‖∞ ≤ η` for Module-SIS solutions. -/
def lInftyShort {cols : ℕ} (η : ℕ) : ModuleSIS.Solution Φ cols → Bool :=
  fun z => decide (vecLInftyNorm Φ z ≤ η)

end CyclotomicModulus

open CyclotomicModulus

/-! ### The sliced matrix map -/

section Slices

variable {P : Type*}

/-- The first block $\lfloor s \cdot blocks / slices \rfloor$ of slice `s`, when `blocks` blocks
are split into `slices` slices. Slice `s` holds the blocks from `sliceStart blocks slices s` up to,
but not including, `sliceStart blocks slices (s + 1)`. -/
def sliceStart (blocks slices s : ℕ) : ℕ := s * blocks / slices

/-- A slice `s < slices` ends at or before the end of the blocks. -/
theorem sliceStart_succ_le {blocks slices s : ℕ} (hs : s < slices) :
    sliceStart blocks slices (s + 1) ≤ blocks :=
  calc (s + 1) * blocks / slices ≤ slices * blocks / slices :=
        Nat.div_le_div_right (Nat.mul_le_mul_right blocks hs)
    _ = blocks := Nat.mul_div_cancel_left blocks (by omega)

/-- No slice has more than `blocks ⌈/⌉ slices` blocks. -/
private theorem sliceStart_succ_le_add {blocks slices : ℕ} (hS : 0 < slices) (s : ℕ) :
    sliceStart blocks slices (s + 1) ≤ sliceStart blocks slices s + blocks ⌈/⌉ slices := by
  have h : (s + 1) * blocks ≤ s * blocks + slices * (blocks ⌈/⌉ slices) := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (le_smul_ceilDiv hS) _
  exact (Nat.div_le_div_right h).trans_eq (Nat.add_mul_div_left _ _ hS)

/-- Every block `i < blocks` lies in some slice `s < slices`. -/
private theorem exists_sliceStart_le_lt {blocks slices i : ℕ} (hS : 0 < slices)
    (hi : i < blocks) :
    ∃ s < slices, sliceStart blocks slices s ≤ i ∧ i < sliceStart blocks slices (s + 1) := by
  have hlast : i < sliceStart blocks slices (slices - 1 + 1) := by
    rwa [Nat.sub_add_cancel hS, sliceStart, Nat.mul_div_cancel_left blocks hS]
  have hex : ∃ s, i < sliceStart blocks slices (s + 1) := ⟨_, hlast⟩
  refine ⟨Nat.find hex, by have := Nat.find_min' hex hlast; omega, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0]
    simp [sliceStart]
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)] at hmin
    exact not_lt.mp hmin

/-- The input of slice `s` for vectors `t j` of `blocks` blocks of width `width`: for each vector
`j`, the blocks of the slice followed by zero blocks, `blocks ⌈/⌉ slices` blocks in all.
The index of an entry is the vector, then the position in the slice, then the entry of the
block. -/
def sliceInput [Zero P] {polys blocks slices width : ℕ}
    (t : Fin polys → Fin blocks → PolyVec P width) (s : Fin slices) :
    PolyVec P (polys * (blocks ⌈/⌉ slices * width)) :=
  PolyVec.flattenBlocks fun j => PolyVec.flattenBlocks fun l : Fin (blocks ⌈/⌉ slices) =>
    if h : sliceStart blocks slices s + l < sliceStart blocks slices ((s : ℕ) + 1) then
      t j ⟨sliceStart blocks slices s + l, h.trans_le (sliceStart_succ_le s.isLt)⟩
    else 0

/-- The sliced map of a matrix `B`: `B` applied to the input of every slice, the images stacked
by slice and then by row. -/
def slicedMap [Mul P] [Add P] [Zero P] {polys blocks slices width rows : ℕ}
    (B : PolyMatrix P rows (polys * (blocks ⌈/⌉ slices * width)))
    (t : Fin polys → Fin blocks → PolyVec P width) : PolyVec P (slices * rows) :=
  PolyVec.flattenBlocks fun s => B *ᵥ sliceInput t s

/-- Two different inputs differ in the input of some slice, for a positive number of slices. -/
theorem exists_sliceInput_ne [Zero P] {polys blocks slices width : ℕ} (hS : 0 < slices)
    {t t' : Fin polys → Fin blocks → PolyVec P width} (h : t ≠ t') :
    ∃ s : Fin slices, sliceInput t s ≠ sliceInput t' s := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
  obtain ⟨s, hs, hle, hlt⟩ := exists_sliceStart_le_lt hS i.isLt
  have hl : i - sliceStart blocks slices s < blocks ⌈/⌉ slices := by
    have := sliceStart_succ_le_add (blocks := blocks) hS s
    omega
  refine ⟨⟨s, hs⟩, fun heq => hi ?_⟩
  have hblock := PolyVec.block_eq_of_flattenBlocks_eq
    (PolyVec.block_eq_of_flattenBlocks_eq heq j) ⟨_, hl⟩
  have hidx : sliceStart blocks slices s + (i - sliceStart blocks slices s) <
      sliceStart blocks slices (s + 1) := by
    omega
  simpa [hidx, hlt, Nat.add_sub_cancel' hle] using hblock

variable [Sub P] [Zero P] [DecidableEq P]

/-- The vector extracted from two inputs: the difference of their inputs of the first slice in
which these differ, or `0` if no slice input differs. -/
def slicedCollision {polys blocks width : ℕ} (slices : ℕ)
    (t t' : Fin polys → Fin blocks → PolyVec P width) :
    PolyVec P (polys * (blocks ⌈/⌉ slices * width)) :=
  if h : ∃ s : Fin slices, sliceInput t s ≠ sliceInput t' s then
    sliceInput t (Fin.find _ h) - sliceInput t' (Fin.find _ h)
  else 0

end Slices

/-! ### Binding without compression -/

section Binding

variable {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ Φ₁ Φ₂ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ] [IsCyclotomic Φ₁] [IsCyclotomic Φ₂]

/-- Two different vectors with the same image under `M` give the Module-SIS solution `x - x'`
for `M`, at any bound `η` on its `ℓ∞` norm. -/
private theorem relation_sub_of_eq {rows cols η : ℕ} {M : PolyMatrix (Rq Φ) rows cols}
    {x x' : PolyVec (Rq Φ) cols} (h : M *ᵥ x = M *ᵥ x') (hne : x ≠ x')
    (hη : vecLInftyNorm Φ (x - x') ≤ η) :
    ModuleSIS.relation Φ (lInftyShort Φ η) M (x - x') = true := by
  have hker : M *ᵥ (x - x') = 0 := by rw [matVecMul_sub, h, sub_self]
  simp [ModuleSIS.relation, lInftyShort, sub_ne_zero.mpr hne, hη, hker]

/-- **Binding without compression, for a matrix.** If `M x = u` and `M x' = u` for two different
vectors whose entries have coefficients in the alphabets `A` and `A'`, and `η` bounds $|a - a'|$
for $a \in A$ and $a' \in A'$, then `x - x'` is a Module-SIS solution for `M` with `ℓ∞` norm at
most `η`. -/
theorem ModuleSIS.relation_sub_of_matVecMul_eq {rows cols η : ℕ} {A A' : Finset ℤ}
    (hA : ∀ z ∈ A, ∀ z' ∈ A', (z - z').natAbs ≤ η) {M : PolyMatrix (Rq Φ) rows cols}
    {x x' : PolyVec (Rq Φ) cols} {u : PolyVec (Rq Φ) rows} (hx : M *ᵥ x = u)
    (hx' : M *ᵥ x' = u) (hne : x ≠ x') (hxA : ∀ i, Rq.CoeffsIn Φ A (x i))
    (hx'A : ∀ i, Rq.CoeffsIn Φ A' (x' i)) :
    ModuleSIS.relation Φ (lInftyShort Φ η) M (x - x') = true :=
  relation_sub_of_eq Φ (hx.trans hx'.symm) hne (vecLInftyNorm_sub_le_of_coeffsIn Φ hA hxA hx'A)

/-- The difference of two slice inputs is at most `η` in `ℓ∞` norm when every block difference
is: the padding blocks of both inputs are zero. -/
private theorem vecLInftyNorm_sliceInput_sub_le {polys blocks slices width η : ℕ}
    {t t' : Fin polys → Fin blocks → PolyVec (Rq Φ) width}
    (h : ∀ j i, vecLInftyNorm Φ (t j i - t' j i) ≤ η) (s : Fin slices) :
    vecLInftyNorm Φ (sliceInput t s - sliceInput t' s) ≤ η := by
  have hsub : sliceInput t s - sliceInput t' s = sliceInput (t - t') s := by
    funext k
    simp only [sliceInput, PolyVec.flattenBlocks, Pi.sub_apply]
    split_ifs <;> simp
  rw [hsub]
  refine vecLInftyNorm_flattenBlocks_le Φ _ fun j =>
    vecLInftyNorm_flattenBlocks_le Φ _ fun l => ?_
  split_ifs
  · exact h _ _
  · simp [vecLInftyNorm, Rq.lInftyNorm, CompPoly.CPolynomial.coeff_zero]

/-- **Binding without compression, for the sliced map.** If the sliced maps of `B` agree on two
different inputs whose entries have coefficients in the alphabets `A` and `A'`, `η` bounds
$|a - a'|$ for $a \in A$ and $a' \in A'$, and there is at least one slice, then
`slicedCollision` is a Module-SIS solution for `B` with `ℓ∞` norm at most `η`. -/
theorem ModuleSIS.relation_slicedCollision_of_slicedMap_eq {polys blocks slices width rows η : ℕ}
    {A A' : Finset ℤ} (hS : 0 < slices) (hA : ∀ z ∈ A, ∀ z' ∈ A', (z - z').natAbs ≤ η)
    {B : PolyMatrix (Rq Φ) rows (polys * (blocks ⌈/⌉ slices * width))}
    {t t' : Fin polys → Fin blocks → PolyVec (Rq Φ) width} {u : PolyVec (Rq Φ) (slices * rows)}
    (ht : slicedMap B t = u) (ht' : slicedMap B t' = u) (hne : t ≠ t')
    (htA : ∀ j i k, Rq.CoeffsIn Φ A (t j i k)) (ht'A : ∀ j i k, Rq.CoeffsIn Φ A' (t' j i k)) :
    ModuleSIS.relation Φ (lInftyShort Φ η) B (slicedCollision slices t t') = true := by
  have hex := exists_sliceInput_ne hS hne
  rw [slicedCollision, dite_eq_left hex]
  exact relation_sub_of_eq Φ (PolyVec.block_eq_of_flattenBlocks_eq (ht.trans ht'.symm) _)
    (Fin.find_spec hex) (vecLInftyNorm_sliceInput_sub_le Φ
      (fun j i => vecLInftyNorm_sub_le_of_coeffsIn Φ hA (htA j i) (ht'A j i)) _)

/-! ### Binding of a two-stage compression chain -/

/-- The digit alphabet $\{-1, 0\}$. -/
def negBinary : Finset ℤ := {-1, 0}

/-- Two digits of `negBinary` differ by at most one. -/
private theorem natAbs_sub_le_one_of_mem_negBinary :
    ∀ z ∈ negBinary, ∀ z' ∈ negBinary, (z - z').natAbs ≤ 1 := by
  decide

/-- The collision extracted from the digits `ξ₁, ξ₂` and `ξ₁', ξ₂'` of two tuples of a two-stage
chain, given a candidate `z` for the inputs: `ξ₂ - ξ₂'` if the last digits differ, otherwise
`ξ₁ - ξ₁'` if the first digits differ, otherwise `z`. -/
def chainCollision {V P₁ P₂ : Type*} [Sub P₁] [Sub P₂] [DecidableEq P₁] [DecidableEq P₂]
    {m₁ m₂ : ℕ} (z : V) (ξ₁ ξ₁' : PolyVec P₁ m₁) (ξ₂ ξ₂' : PolyVec P₂ m₂) :
    V ⊕ PolyVec P₁ m₁ ⊕ PolyVec P₂ m₂ :=
  if ξ₂ = ξ₂' then if ξ₁ = ξ₁' then .inl z else .inr (.inl (ξ₁ - ξ₁'))
  else .inr (.inr (ξ₂ - ξ₂'))

variable {Φ Φ₁ Φ₂} in
/-- A Module-SIS solution for one of the three matrices of a two-stage chain: for `M` with `ℓ∞`
norm at most `η`, or for `K₁` or `K₂` with `ℓ∞` norm at most one. -/
def IsChainSolution {rows cols n₁ m₁ n₂ m₂ : ℕ} (η : ℕ) (M : PolyMatrix (Rq Φ) rows cols)
    (K₁ : PolyMatrix (Rq Φ₁) n₁ m₁) (K₂ : PolyMatrix (Rq Φ₂) n₂ m₂) :
    ModuleSIS.Solution Φ cols ⊕ ModuleSIS.Solution Φ₁ m₁ ⊕ ModuleSIS.Solution Φ₂ m₂ → Prop
  | .inl z => ModuleSIS.relation Φ (lInftyShort Φ η) M z = true
  | .inr (.inl z) => ModuleSIS.relation Φ₁ (lInftyShort Φ₁ 1) K₁ z = true
  | .inr (.inr z) => ModuleSIS.relation Φ₂ (lInftyShort Φ₂ 1) K₂ z = true

/-- **Binding of a two-stage chain, for a matrix.** Let two tuples `(x, ξ₁, ξ₂)` and
`(x', ξ₁', ξ₂')` differ and satisfy the rows `M x = G₁ ξ₁`, `K₁ ξ₁ = G₂ ξ₂` and `K₂ ξ₂ = p` with
the same payload `p`. Let the inputs `x` and `x'` have coefficients in the alphabets `A` and `A'`,
let `η` bound $|a - a'|$ for $a \in A$ and $a' \in A'$, and let the digits have coefficients in
`negBinary`. Then
`chainCollision (x - x') ξ₁ ξ₁' ξ₂ ξ₂'` is a Module-SIS solution for `M` with `ℓ∞` norm at most
`η`, or for `K₁` or `K₂` with `ℓ∞` norm at most one (`IsChainSolution`). Each matrix has its own
cyclotomic modulus, and the recomposition maps `G₁`, `G₂` are arbitrary functions. -/
theorem isChainSolution_chainCollision_of_matVecMul {rows cols n₁ m₁ n₂ m₂ η : ℕ}
    {A A' : Finset ℤ} (hA : ∀ z ∈ A, ∀ z' ∈ A', (z - z').natAbs ≤ η)
    {M : PolyMatrix (Rq Φ) rows cols}
    {G₁ : PolyVec (Rq Φ₁) m₁ → PolyVec (Rq Φ) rows} {K₁ : PolyMatrix (Rq Φ₁) n₁ m₁}
    {G₂ : PolyVec (Rq Φ₂) m₂ → PolyVec (Rq Φ₁) n₁} {K₂ : PolyMatrix (Rq Φ₂) n₂ m₂}
    {p : PolyVec (Rq Φ₂) n₂} {x x' : PolyVec (Rq Φ) cols} {ξ₁ ξ₁' : PolyVec (Rq Φ₁) m₁}
    {ξ₂ ξ₂' : PolyVec (Rq Φ₂) m₂} (hne : (x, ξ₁, ξ₂) ≠ (x', ξ₁', ξ₂'))
    (h₀ : M *ᵥ x = G₁ ξ₁) (h₁ : K₁ *ᵥ ξ₁ = G₂ ξ₂) (h₂ : K₂ *ᵥ ξ₂ = p)
    (h₀' : M *ᵥ x' = G₁ ξ₁') (h₁' : K₁ *ᵥ ξ₁' = G₂ ξ₂') (h₂' : K₂ *ᵥ ξ₂' = p)
    (hx : ∀ i, Rq.CoeffsIn Φ A (x i)) (hξ₁ : ∀ i, Rq.CoeffsIn Φ₁ negBinary (ξ₁ i))
    (hξ₂ : ∀ i, Rq.CoeffsIn Φ₂ negBinary (ξ₂ i)) (hx' : ∀ i, Rq.CoeffsIn Φ A' (x' i))
    (hξ₁' : ∀ i, Rq.CoeffsIn Φ₁ negBinary (ξ₁' i))
    (hξ₂' : ∀ i, Rq.CoeffsIn Φ₂ negBinary (ξ₂' i)) :
    IsChainSolution η M K₁ K₂ (chainCollision (x - x') ξ₁ ξ₁' ξ₂ ξ₂') := by
  unfold chainCollision
  by_cases e₂ : ξ₂ = ξ₂'
  · by_cases e₁ : ξ₁ = ξ₁'
    · rw [ite_eq_left e₂, ite_eq_left e₁]
      subst e₁ e₂
      exact ModuleSIS.relation_sub_of_matVecMul_eq Φ hA h₀ h₀' (fun h => hne (by rw [h])) hx hx'
    · rw [ite_eq_left e₂, ite_eq_right e₁]
      exact ModuleSIS.relation_sub_of_matVecMul_eq Φ₁ natAbs_sub_le_one_of_mem_negBinary h₁
        (h₁'.trans (congrArg G₂ e₂).symm) e₁ hξ₁ hξ₁'
  · rw [ite_eq_right e₂]
    exact ModuleSIS.relation_sub_of_matVecMul_eq Φ₂ natAbs_sub_le_one_of_mem_negBinary h₂ h₂' e₂
      hξ₂ hξ₂'

/-- **Binding of a two-stage chain, for the sliced map.** As
`isChainSolution_chainCollision_of_matVecMul`, with the first row `slicedMap B t = G₁ ξ₁`, the
inputs `t` and `t'` with coefficients in the alphabets `A` and `A'`, and at least one slice:
`chainCollision (slicedCollision slices t t') ξ₁ ξ₁' ξ₂ ξ₂'` is a Module-SIS solution for the
matrix `B` itself with `ℓ∞` norm at most `η`, or for `K₁` or `K₂` with `ℓ∞` norm at most one. -/
theorem isChainSolution_chainCollision_of_slicedMap
    {polys blocks slices width rows n₁ m₁ n₂ m₂ η : ℕ} {A A' : Finset ℤ} (hS : 0 < slices)
    (hA : ∀ z ∈ A, ∀ z' ∈ A', (z - z').natAbs ≤ η)
    {B : PolyMatrix (Rq Φ) rows (polys * (blocks ⌈/⌉ slices * width))}
    {G₁ : PolyVec (Rq Φ₁) m₁ → PolyVec (Rq Φ) (slices * rows)} {K₁ : PolyMatrix (Rq Φ₁) n₁ m₁}
    {G₂ : PolyVec (Rq Φ₂) m₂ → PolyVec (Rq Φ₁) n₁} {K₂ : PolyMatrix (Rq Φ₂) n₂ m₂}
    {p : PolyVec (Rq Φ₂) n₂} {t t' : Fin polys → Fin blocks → PolyVec (Rq Φ) width}
    {ξ₁ ξ₁' : PolyVec (Rq Φ₁) m₁} {ξ₂ ξ₂' : PolyVec (Rq Φ₂) m₂}
    (hne : (t, ξ₁, ξ₂) ≠ (t', ξ₁', ξ₂'))
    (h₀ : slicedMap B t = G₁ ξ₁) (h₁ : K₁ *ᵥ ξ₁ = G₂ ξ₂) (h₂ : K₂ *ᵥ ξ₂ = p)
    (h₀' : slicedMap B t' = G₁ ξ₁') (h₁' : K₁ *ᵥ ξ₁' = G₂ ξ₂') (h₂' : K₂ *ᵥ ξ₂' = p)
    (ht : ∀ j i k, Rq.CoeffsIn Φ A (t j i k)) (hξ₁ : ∀ i, Rq.CoeffsIn Φ₁ negBinary (ξ₁ i))
    (hξ₂ : ∀ i, Rq.CoeffsIn Φ₂ negBinary (ξ₂ i)) (ht' : ∀ j i k, Rq.CoeffsIn Φ A' (t' j i k))
    (hξ₁' : ∀ i, Rq.CoeffsIn Φ₁ negBinary (ξ₁' i))
    (hξ₂' : ∀ i, Rq.CoeffsIn Φ₂ negBinary (ξ₂' i)) :
    IsChainSolution η B K₁ K₂
      (chainCollision (slicedCollision slices t t') ξ₁ ξ₁' ξ₂ ξ₂') := by
  unfold chainCollision
  by_cases e₂ : ξ₂ = ξ₂'
  · by_cases e₁ : ξ₁ = ξ₁'
    · rw [ite_eq_left e₂, ite_eq_left e₁]
      subst e₁ e₂
      exact ModuleSIS.relation_slicedCollision_of_slicedMap_eq Φ hS hA h₀ h₀'
        (fun h => hne (by rw [h])) ht ht'
    · rw [ite_eq_left e₂, ite_eq_right e₁]
      exact ModuleSIS.relation_sub_of_matVecMul_eq Φ₁ natAbs_sub_le_one_of_mem_negBinary h₁
        (h₁'.trans (congrArg G₂ e₂).symm) e₁ hξ₁ hξ₁'
  · rw [ite_eq_right e₂]
    exact ModuleSIS.relation_sub_of_matVecMul_eq Φ₂ natAbs_sub_le_one_of_mem_negBinary h₂ h₂' e₂
      hξ₂ hξ₂'

end Binding

end ArkLib.Lattices
