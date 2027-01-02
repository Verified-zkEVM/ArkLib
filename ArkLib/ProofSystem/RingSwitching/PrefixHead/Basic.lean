/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck.Table
public import ArkLib.ProofSystem.RingSwitching.Packing.TensorPrefix.Table

/-!
# Prefix-and-surplus ring switching: tables and read-back laws

A packed witness is a table `packed : Cube m → L` over an extension field `L` of `K`, of degree
`2 ^ κ`. Only the first `nPack` entries, in low-bit-first order, are used. The source query has
`κ` low coordinates `zLow`, which index the `K`-coordinates of an entry of `L`, and the `m`
coordinates `z` of the packed table. Further `s` surplus coordinates supply a factor evaluated
at zero, which multiplies the vertical tensor element before the row batching.

A `ComputableBasis` records the `K`-coordinates of an element of `L` by explicit functions and
the laws of a `K`-basis. Every definition of this file is computable. The file proves that
the honest columns read back the source evaluation, and that row batching of the honest columns
is a product sum of the packed table with a public multiplier table.

## Main definitions

* `RingSwitching.PrefixHead.ComputableBasis`: computable coordinates of a degree-`2 ^ κ`
  extension.
* `RingSwitching.PrefixHead.prefixWeight`: the vertical equality weight on the supported prefix.
* `RingSwitching.PrefixHead.foldVertical`: the batching of the coordinates of one element.
* `RingSwitching.PrefixHead.honestColumns`: the tensor columns of the honest prover.
* `RingSwitching.PrefixHead.batchColumns`, `RingSwitching.PrefixHead.reconstruct`: the two
  checks of the verifier on the received columns.
* `RingSwitching.PrefixHead.sourceEvaluation`: the claimed evaluation of the source table.
* `RingSwitching.PrefixHead.headVerify`: the verifier decision, with the reduced target.
* `RingSwitching.PrefixHead.multiplierTable`, `RingSwitching.PrefixHead.evaluateMultiplier`: the
  public multiplier of the reduced product-sum claim.

## Main statements

* `RingSwitching.PrefixHead.prefixWeight_fullCube`: on the full cube the weight is the equality
  weight `eqWeight`.
* `RingSwitching.PrefixHead.reconstruct_honestColumns`: the honest columns read back the source
  evaluation.
* `RingSwitching.PrefixHead.batchColumns_honestColumns`: batching the honest columns gives the
  product sum of the packed table and the multiplier.
* `RingSwitching.PrefixHead.headVerify_honestColumns`: the verifier accepts the honest columns
  on a true claim.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace RingSwitching.PrefixHead

open RingSwitching.Packing.ProductSumcheck.Computable (evalTable evalTable_eq)
open RingSwitching.Packing.TensorPrefix.Computable (Cube eqWeight)
open scoped BigOperators

/-! ### Computable basis and prefix weights -/

/-- Computable `K`-coordinates of a degree-`2 ^ κ` extension `L` of `K`. The function `coord`
reads the coordinates, `basis` lists the basis vectors, and the laws say that `coord` is
`K`-linear, dual to `basis`, and reconstructs every element. -/
structure ComputableBasis (K L : Type) [Field K] [Field L] [Algebra K L] (κ : ℕ) where
  /-- The coordinate of an element at a basis index. -/
  coord : L → Fin (2 ^ κ) → K
  /-- The basis vectors. -/
  basis : Fin (2 ^ κ) → L
  /-- Zero has zero coordinates. -/
  coord_zero : ∀ i, coord 0 i = 0
  /-- Coordinates are additive. -/
  coord_add : ∀ x y i, coord (x + y) i = coord x i + coord y i
  /-- Coordinates are `K`-homogeneous. -/
  coord_smul : ∀ (c : K) x i, coord (algebraMap K L c * x) i = c * coord x i
  /-- A basis vector has one nonzero coordinate. -/
  coord_basis : ∀ i j, coord (basis j) i = if i = j then 1 else 0
  /-- Every element is the sum of its coordinates times the basis. -/
  reconstruct : ∀ x, ∑ i, algebraMap K L (coord x i) * basis i = x

variable {K L : Type} [Field K] [Field L] [Algebra K L] {κ m s : ℕ}

/-- The vertical equality-kernel weight at a supported Boolean vertex. -/
def prefixWeight (nPack : ℕ) (z : Fin m → L) (surplus : Fin s → L) (y : Cube m) : L :=
  if (finFunctionFinEquiv y).val < nPack then (∏ i, (1 - surplus i)) * eqWeight y z else 0

/-- A Boolean location beyond the prefix has zero weight. -/
@[simp] theorem prefixWeight_eq_zero_of_le {nPack : ℕ} {y : Cube m} (z : Fin m → L)
    (surplus : Fin s → L) (h : nPack ≤ (finFunctionFinEquiv y).val) :
    prefixWeight nPack z surplus y = 0 := by
  rw [prefixWeight, ite_eq_right (Nat.not_lt.mpr h)]

/-- With the full prefix and no surplus coordinates, the weight is `eqWeight`. -/
theorem prefixWeight_fullCube (z : Fin m → L) (surplus : Fin 0 → L) (y : Cube m) :
    prefixWeight (2 ^ m) z surplus y = eqWeight y z := by
  have h : (finFunctionFinEquiv y).val < 2 ^ m := (finFunctionFinEquiv y).isLt
  rw [prefixWeight, ite_eq_left h]
  simp

namespace ComputableBasis

variable (B : ComputableBasis K L κ)

/-- The coordinate at a fixed index is an additive map. -/
def coordHom (i : Fin (2 ^ κ)) : L →+ K where
  toFun x := B.coord x i
  map_zero' := B.coord_zero i
  map_add' x y := B.coord_add x y i

/-- Coordinates commute with finite sums. -/
theorem coord_sum {ι : Type} (t : Finset ι) (f : ι → L) (i : Fin (2 ^ κ)) :
    B.coord (∑ j ∈ t, f j) i = ∑ j ∈ t, B.coord (f j) i :=
  map_sum (B.coordHom i) f t

end ComputableBasis

/-! ### Vertical folding, honest columns, and read-back laws -/

variable (B : ComputableBasis K L κ)

/-- Batch the coordinates of a vertical tensor element at the row challenge. -/
def foldVertical (challenge : Fin κ → L) (x : L) : L :=
  ∑ u : Fin (2 ^ κ),
    algebraMap K L (B.coord x u) * eqWeight (finFunctionFinEquiv.symm u) challenge

/-- Batching the coordinates of zero gives zero. -/
@[simp] theorem foldVertical_zero (challenge : Fin κ → L) : foldVertical B challenge 0 = 0 := by
  simp [foldVertical, B.coord_zero]

/-- Batching the coordinates is additive. -/
theorem foldVertical_add (challenge : Fin κ → L) (x y : L) :
    foldVertical B challenge (x + y) = foldVertical B challenge x + foldVertical B challenge y := by
  simp only [foldVertical, B.coord_add, map_add, add_mul, Finset.sum_add_distrib]

/-- Batching the coordinates is `K`-homogeneous. -/
theorem foldVertical_smul (challenge : Fin κ → L) (c : K) (x : L) :
    foldVertical B challenge (algebraMap K L c * x) =
      algebraMap K L c * foldVertical B challenge x := by
  simp only [foldVertical, B.coord_smul, map_mul, Finset.mul_sum, mul_assoc]

/-- Batching the coordinates commutes with finite sums. -/
theorem foldVertical_sum {ι : Type} (challenge : Fin κ → L) (t : Finset ι) (f : ι → L) :
    foldVertical B challenge (∑ i ∈ t, f i) = ∑ i ∈ t, foldVertical B challenge (f i) :=
  map_sum (⟨⟨foldVertical B challenge, foldVertical_zero B challenge⟩,
    foldVertical_add B challenge⟩ : L →+ L) f t

/-- The prover's tensor columns. Column `v` is the weighted sum of the `v`-th coordinate of each
packed entry. -/
def honestColumns (nPack : ℕ) (z : Fin m → L) (surplus : Fin s → L) (packed : Cube m → L)
    (v : Fin (2 ^ κ)) : L :=
  ∑ y, algebraMap K L (B.coord (packed y) v) * prefixWeight nPack z surplus y

/-- Transpose and batch the received columns. -/
def batchColumns (columns : Fin (2 ^ κ) → L) (challenge : Fin κ → L) : L :=
  ∑ v, foldVertical B challenge (columns v) * B.basis v

/-- The opening claim reconstructed from the received columns and the low query coordinates. -/
def reconstruct (_B : ComputableBasis K L κ) (zLow : Fin κ → L)
    (columns : Fin (2 ^ κ) → L) : L :=
  ∑ v, eqWeight (finFunctionFinEquiv.symm v) zLow * columns v

/-- Evaluate the source table at the split query, reading unused entries as zero. Each packed
field element supplies the coordinates of one slice of the source table. -/
def sourceEvaluation (nPack : ℕ) (zLow : Fin κ → L) (z : Fin m → L) (surplus : Fin s → L)
    (packed : Cube m → L) : L :=
  ∑ y, prefixWeight nPack z surplus y * foldVertical B zLow (packed y)

/-- Check the supplied evaluation, then return the batched target. -/
def headVerify (zLow : Fin κ → L) [DecidableEq L] (claim : L) (columns : Fin (2 ^ κ) → L)
    (challenge : Fin κ → L) : Option L :=
  if claim = reconstruct B zLow columns then some (batchColumns B columns challenge) else none

/-- The public multiplier as a Boolean table. The surplus factor lies in the weight passed to
`foldVertical`, since row batching is linear only over `K`. -/
def multiplierTable (nPack : ℕ) (z : Fin m → L) (surplus : Fin s → L)
    (challenge : Fin κ → L) (y : Cube m) : L :=
  foldVertical B challenge (prefixWeight nPack z surplus y)

/-- Evaluate the public multiplier at the final opening point. -/
def evaluateMultiplier (nPack : ℕ) (z : Fin m → L) (surplus : Fin s → L)
    (challenge : Fin κ → L) (query : Fin m → L) : L :=
  evalTable (multiplierTable B nPack z surplus challenge) query

/-- The evaluator of the multiplier is the multilinear extension of its table. -/
theorem evaluateMultiplier_eq_eval_mle (nPack : ℕ) (z : Fin m → L) (surplus : Fin s → L)
    (challenge : Fin κ → L) (query : Fin m → L) :
    evaluateMultiplier B nPack z surplus challenge query =
      MvPolynomial.eval query
        (MvPolynomial.MLE (multiplierTable B nPack z surplus challenge)) :=
  evalTable_eq _ _

/-- A Boolean location beyond the prefix has zero multiplier. -/
theorem multiplierTable_eq_zero_of_le {nPack : ℕ} {y : Cube m} (z : Fin m → L)
    (surplus : Fin s → L) (challenge : Fin κ → L) (h : nPack ≤ (finFunctionFinEquiv y).val) :
    multiplierTable B nPack z surplus challenge y = 0 := by
  simp [multiplierTable, prefixWeight_eq_zero_of_le z surplus h]

/-- Batching the honest columns gives the product sum of the packed table and the multiplier. -/
theorem batchColumns_honestColumns (nPack : ℕ) (z : Fin m → L) (surplus : Fin s → L)
    (challenge : Fin κ → L) (packed : Cube m → L) :
    batchColumns B (honestColumns B nPack z surplus packed) challenge =
      ∑ y, packed y * multiplierTable B nPack z surplus challenge y := by
  simp only [batchColumns, honestColumns, foldVertical_sum, foldVertical_smul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [← B.reconstruct (packed y), Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [multiplierTable]
  ring

/-- The honest columns read back the source evaluation. -/
theorem reconstruct_honestColumns (nPack : ℕ) (zLow : Fin κ → L) (z : Fin m → L)
    (surplus : Fin s → L) (packed : Cube m → L) :
    reconstruct B zLow (honestColumns B nPack z surplus packed) =
      sourceEvaluation B nPack zLow z surplus packed := by
  simp only [reconstruct, honestColumns, sourceEvaluation, foldVertical, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-! ### Head verification -/

section Verify

variable [DecidableEq L]

/-- The verifier outputs the batched target on the reconstructed claim. -/
theorem headVerify_reconstruct (zLow : Fin κ → L) (columns : Fin (2 ^ κ) → L)
    (challenge : Fin κ → L) :
    headVerify B zLow (reconstruct B zLow columns) columns challenge =
      some (batchColumns B columns challenge) := by
  simp [headVerify]

/-- An inconsistent reconstruction is rejected. -/
theorem headVerify_eq_none_of_ne (zLow : Fin κ → L) (claim : L) (columns : Fin (2 ^ κ) → L)
    (challenge : Fin κ → L) (h : claim ≠ reconstruct B zLow columns) :
    headVerify B zLow claim columns challenge = none := by
  simp [headVerify, h]

/-- On the honest columns and the true source claim the verifier accepts, and its target is the
product sum of the packed table and the multiplier. -/
theorem headVerify_honestColumns (nPack : ℕ) (zLow : Fin κ → L) (z : Fin m → L)
    (surplus : Fin s → L) (challenge : Fin κ → L) (packed : Cube m → L) :
    headVerify B zLow (sourceEvaluation B nPack zLow z surplus packed)
        (honestColumns B nPack z surplus packed) challenge =
      some (∑ y, packed y * multiplierTable B nPack z surplus challenge y) := by
  rw [← reconstruct_honestColumns, headVerify_reconstruct, batchColumns_honestColumns]

end Verify

end RingSwitching.PrefixHead
