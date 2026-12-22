/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Domain
public import ArkLib.ProofSystem.RingSwitching.PrefixHead.Basic
public import CompPoly.Fields.Binary.BF128Ghash.Impl

/-!
# Binius64 ring switching on a supported prefix

The packed witness is a Boolean table over the GHASH field. The reduction uses only the
first `nPack` entries in low-bit-first order. The source query may have more coordinates than
the packed table. The remaining coordinates supply a factor evaluated at zero; this factor
multiplies the vertical tensor element before row batching.

This module defines the computable polynomial basis `ghashBasis` of `Ghash` over `ZMod 2` and
instantiates the generic computable prefix-and-surplus ring-switching head from
`ArkLib.ProofSystem.RingSwitching.PrefixHead` at `ghashBasis`. All definitions remain 100%
computable for replay and downstream verification.

## Main definitions

* `Binius.Binius64.RingSwitch.ghashBasis`: computable `ZMod 2`-basis of `Ghash`.
* `Binius.Binius64.RingSwitch.packWordPair`, `packWitness`, `packedTable`: 64-bit word packing.
* `Binius.Binius64.RingSwitch.prefixWeight`, `honestColumns`, `foldVertical`, `batchColumns`,
  `reconstruct`, `sourceEvaluation`, `headVerify`, `multiplierTable`, `evaluateMultiplier`:
  `Ghash` instantiations of `RingSwitching.PrefixHead`.

## Main statements

* `Binius.Binius64.RingSwitch.batchColumns_honestColumns`, `reconstruct_honestColumns`,
  `headVerify_honestColumns`: algebraic read-back laws delegated to `RingSwitching.PrefixHead`.
* `Binius.Binius64.RingSwitch.evalTable_packed_eq_evalMle`: agreement with CompPoly's `evalMle`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 ring-switching verifier](https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/verifier/src/ring_switch.rs)

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitch

open CompPoly
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable evalTable_eq evalTable_eq_evalMle)
open RingSwitching.Packing.TensorPrefix.Computable (Cube eqWeight)
open BF128Ghash (ConcreteBF128Ghash ofBitVec)
open scoped BigOperators Binius.Binius64

/-- The concrete polynomial-basis GHASH field. -/
abbrev F := ConcreteBF128Ghash

/-- The column and row indices of the polynomial-basis tensor. -/
abbrev BasisIndex := Fin 128

/-- Pack two witness words into polynomial coordinates. Word `lo` supplies coefficients
0 through 63, and word `hi` supplies coefficients 64 through 127. -/
def packWordPair (lo hi : UInt64) : F :=
  ofBitVec (hi.toBitVec ++ lo.toBitVec)

/-- Pack successive witness words in low-word-first order, padding with zeros up to the
requested length. If the final pair contains only one word, its high word is zero.
Reject if the words do not fit. -/
def packWitness (logLen : ℕ) (words : Array UInt64) : Option (Array F) :=
  if words.size ≤ 2 * 2 ^ logLen then
    some (Array.ofFn fun (i : Fin (2 ^ logLen)) =>
      packWordPair (words[2 * i.val]?.getD 0) (words[2 * i.val + 1]?.getD 0))
  else none

/-- Bit-vector representation of `packWordPair lo hi` is `hi ++ lo`. -/
@[simp] theorem toBitVec_packWordPair (lo hi : UInt64) :
    (packWordPair lo hi).toBitVec = hi.toBitVec ++ lo.toBitVec :=
  BF128Ghash.toBitVec_ofBitVec _

/-- A packed witness that fits has exactly the requested number of field elements. -/
theorem packWitness_size (logLen : ℕ) (words : Array UInt64)
    (h : words.size ≤ 2 * 2 ^ logLen) :
    (packWitness logLen words).map Array.size = some (2 ^ logLen) := by
  simp [packWitness, h]

/-- Read a packed array using its little-endian Boolean index. -/
def packedTable {n : ℕ} (packed : Array F) (y : Cube n) : F :=
  packed[(finFunctionFinEquiv y).val]?.getD 0

/-- Read the polynomial coefficient whose index is the encoded Boolean tuple. -/
def coordinate (x : F) (i : BasisIndex) : Bool :=
  x.toBitVec.getLsbD i.val

/-- The polynomial-basis vector at index `i`. -/
def basisVector (i : BasisIndex) : F :=
  ofBitVec (BitVec.twoPow 128 i.val)

/-- Select a fixed weight by a binary coordinate. Selection is additive in the field input. -/
def coordinateWeight (i : BasisIndex) (w : F) : F →+ F where
  toFun x := if coordinate x i then w else 0
  map_zero' := by simp [coordinate]
  map_add' x y := by
    change (if coordinate (x + y) i then w else 0) =
      (if coordinate x i then w else 0) + (if coordinate y i then w else 0)
    have htwo : w + w = 0 := by
      have h : (2 : F) = 0 := CharP.cast_eq_zero F 2
      rw [← two_mul, h, zero_mul]
    unfold coordinate
    rw [BF128Ghash.toBitVec_add, BitVec.getLsbD_xor]
    cases x.toBitVec.getLsbD i.val <;>
      cases y.toBitVec.getLsbD i.val <;> simp [htwo]

/-- A set coordinate selects the weight; an unset coordinate contributes zero. -/
theorem coordinateWeight_apply (i : BasisIndex) (w x : F) :
    coordinateWeight i w x = if coordinate x i then w else 0 := rfl

/-- The vertical equality-kernel weight at a supported Boolean vertex. -/
abbrev prefixWeight {m s : ℕ} (nPack : ℕ) (z : Fin m → F) (surplus : Fin s → F)
    (y : Cube m) : F :=
  RingSwitching.PrefixHead.prefixWeight nPack z surplus y

/-- A Boolean location beyond the prefix has zero weight. -/
@[simp] theorem prefixWeight_eq_zero_of_le {m s : ℕ} {nPack : ℕ} {y : Cube m}
    (z : Fin m → F) (surplus : Fin s → F) (h : nPack ≤ (finFunctionFinEquiv y).val) :
    prefixWeight nPack z surplus y = 0 :=
  RingSwitching.PrefixHead.prefixWeight_eq_zero_of_le z surplus h

@[simp] private theorem coordinate_zero (i : BasisIndex) : coordinate 0 i = false := by
  simp [coordinate]

/-- A polynomial-basis vector has a single nonzero coordinate, at its own index. -/
@[simp] theorem coordinate_basisVector (u v : BasisIndex) :
    coordinate (basisVector u) v = decide (u = v) := by
  simp [coordinate, basisVector, Fin.val_inj, eq_comm]

private theorem sum_coordinateWeight_basisVector (x : F) :
    (∑ v, coordinateWeight v (basisVector v) x) = x := by
  apply BF128Ghash.toBitVec_injective
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let v : BasisIndex := ⟨i, hi⟩
  have hw :
      coordinateWeight v 1 (∑ u, coordinateWeight u (basisVector u) x) =
        coordinateWeight v 1 x := by
    rw [map_sum, Finset.sum_eq_single v]
    · cases h : coordinate x v <;> simp [coordinateWeight_apply, h]
    · intro u _ huv
      rw [coordinateWeight_apply u]
      split
      · simp [coordinateWeight_apply, huv]
      · exact map_zero _
    · simp
  change (if coordinate (∑ u, coordinateWeight u (basisVector u) x) v then (1 : F) else 0) =
    (if coordinate x v then 1 else 0) at hw
  have hbits : coordinate (∑ u, coordinateWeight u (basisVector u) x) v = coordinate x v := by
    cases h₁ : coordinate (∑ u, coordinateWeight u (basisVector u) x) v <;>
      cases h₂ : coordinate x v <;>
      simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, one_ne_zero, zero_ne_one] at hw <;>
      rfl
  exact hbits

/-! ### Computable GHASH basis and PrefixHead instantiations -/
/-- The computable polynomial basis `{1, X, …, X^127}` of `Ghash` over `ZMod 2`. -/
def ghashBasis : RingSwitching.PrefixHead.ComputableBasis (ZMod 2) F 7 where
  coord x i := if coordinate x i then 1 else 0
  basis i := basisVector i
  coord_zero i := by simp [coordinate_zero]
  coord_add x y i := by
    unfold coordinate
    rw [BF128Ghash.toBitVec_add, BitVec.getLsbD_xor]
    cases x.toBitVec.getLsbD i.val <;> cases y.toBitVec.getLsbD i.val <;> decide
  coord_smul c x i := by
    fin_cases c
    · change (if coordinate (algebraMap (ZMod 2) F 0 * x) i then (1 : ZMod 2) else 0) =
        0 * (if coordinate x i then 1 else 0)
      rw [map_zero, zero_mul, zero_mul]
      simp [coordinate_zero]
    · change (if coordinate (algebraMap (ZMod 2) F 1 * x) i then (1 : ZMod 2) else 0) =
        1 * (if coordinate x i then 1 else 0)
      rw [map_one, one_mul, one_mul]
  coord_basis i j := by
    rw [coordinate_basisVector]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  reconstruct x := by
    have hEq : ∀ i : BasisIndex,
        algebraMap (ZMod 2) F (if coordinate x i then (1 : ZMod 2) else 0) * basisVector i =
          coordinateWeight i (basisVector i) x := by
      intro i
      rw [coordinateWeight_apply]
      cases coordinate x i <;> simp
    simp_rw [hEq]
    exact sum_coordinateWeight_basisVector x

/-- The prover's tensor columns. Each column is the weighted sum of the corresponding bit
of each packed witness entry. -/
abbrev honestColumns {m s : ℕ} (nPack : ℕ) (z : Fin m → F) (surplus : Fin s → F)
    (packed : Cube m → F) (v : BasisIndex) : F :=
  RingSwitching.PrefixHead.honestColumns ghashBasis nPack z surplus packed v

/-- Batch the coordinates of a vertical tensor element at the row challenge. -/
abbrev foldVertical (challenge : Fin 7 → F) (x : F) : F :=
  RingSwitching.PrefixHead.foldVertical ghashBasis challenge x

/-- Transpose and batch the received columns. Summing columns against their basis vectors
gives the same scalar as transposing first and taking the row-weighted inner product. -/
abbrev batchColumns (columns : BasisIndex → F) (challenge : Fin 7 → F) : F :=
  RingSwitching.PrefixHead.batchColumns ghashBasis columns challenge

/-- The opening claim reconstructed from the received columns and the low seven query
coordinates. -/
abbrev reconstruct (zLow : Fin 7 → F) (columns : BasisIndex → F) : F :=
  RingSwitching.PrefixHead.reconstruct ghashBasis zLow columns

/-- Evaluate the source bit table at the split query, interpreting unused entries as zero.
Each packed field element supplies the 128 coefficients of a slice of the bit table. -/
abbrev sourceEvaluation {m s : ℕ} (nPack : ℕ) (zLow : Fin 7 → F) (z : Fin m → F)
    (surplus : Fin s → F) (packed : Cube m → F) : F :=
  RingSwitching.PrefixHead.sourceEvaluation ghashBasis nPack zLow z surplus packed

/-- Check the supplied evaluation, then return the target for the product sumcheck. -/
abbrev headVerify (zLow : Fin 7 → F) (claim : F) (columns : BasisIndex → F)
    (challenge : Fin 7 → F) : Option F :=
  RingSwitching.PrefixHead.headVerify ghashBasis zLow claim columns challenge

/-- The public multiplier as a Boolean table. The surplus factor belongs to the vertical
weight supplied to `foldVertical`, since row batching is only linear over the bit field. -/
abbrev multiplierTable {m s : ℕ} (nPack : ℕ) (z : Fin m → F) (surplus : Fin s → F)
    (challenge : Fin 7 → F) (y : Cube m) : F :=
  RingSwitching.PrefixHead.multiplierTable ghashBasis nPack z surplus challenge y

/-- Evaluate the public multiplier at the final opening point. -/
abbrev evaluateMultiplier {m s : ℕ} (nPack : ℕ) (z : Fin m → F) (surplus : Fin s → F)
    (challenge : Fin 7 → F) (query : Fin m → F) : F :=
  RingSwitching.PrefixHead.evaluateMultiplier ghashBasis nPack z surplus challenge query

/-- The verifier evaluates the multilinear extension of the prover's multiplier table. -/
theorem evaluateMultiplier_eq_eval_mle {m s : ℕ} (nPack : ℕ) (z : Fin m → F)
    (surplus : Fin s → F) (challenge : Fin 7 → F) (query : Fin m → F) :
    evaluateMultiplier nPack z surplus challenge query =
        MvPolynomial.eval query (MvPolynomial.MLE (multiplierTable nPack z surplus challenge)) :=
  RingSwitching.PrefixHead.evaluateMultiplier_eq_eval_mle ghashBasis nPack z surplus challenge query

/-- A Boolean location beyond the prefix has zero multiplier. -/
theorem multiplierTable_eq_zero_of_le {m s : ℕ} {nPack : ℕ} {y : Cube m}
    (z : Fin m → F) (surplus : Fin s → F) (challenge : Fin 7 → F)
    (h : nPack ≤ (finFunctionFinEquiv y).val) :
    multiplierTable nPack z surplus challenge y = 0 :=
  RingSwitching.PrefixHead.multiplierTable_eq_zero_of_le ghashBasis z surplus challenge h

/-- The sumcheck target derived from honest columns is the sum of the packed table times
the prefix multiplier on the Boolean cube. -/
theorem batchColumns_honestColumns {m s : ℕ} (nPack : ℕ) (z : Fin m → F)
    (surplus : Fin s → F) (challenge : Fin 7 → F) (packed : Cube m → F) :
    batchColumns (honestColumns nPack z surplus packed) challenge =
      ∑ y, packed y * multiplierTable nPack z surplus challenge y :=
  RingSwitching.PrefixHead.batchColumns_honestColumns ghashBasis nPack z surplus challenge packed

/-- Honest columns reconstruct the evaluation of the original bit table. -/
theorem reconstruct_honestColumns {m s : ℕ} (nPack : ℕ) (zLow : Fin 7 → F)
    (z : Fin m → F) (surplus : Fin s → F) (packed : Cube m → F) :
    reconstruct zLow (honestColumns nPack z surplus packed) =
      sourceEvaluation nPack zLow z surplus packed :=
  RingSwitching.PrefixHead.reconstruct_honestColumns ghashBasis nPack zLow z surplus packed

/-- A valid column message produces the batched target. -/
theorem headVerify_reconstruct (zLow : Fin 7 → F) (columns : BasisIndex → F)
    (challenge : Fin 7 → F) :
    headVerify zLow (reconstruct zLow columns) columns challenge =
      some (batchColumns columns challenge) :=
  RingSwitching.PrefixHead.headVerify_reconstruct ghashBasis zLow columns challenge

/-- An inconsistent reconstruction is rejected by the head. -/
theorem headVerify_eq_none_of_ne (zLow : Fin 7 → F) (claim : F) (columns : BasisIndex → F)
    (challenge : Fin 7 → F) (h : claim ≠ reconstruct zLow columns) :
    headVerify zLow claim columns challenge = none :=
  RingSwitching.PrefixHead.headVerify_eq_none_of_ne ghashBasis zLow claim columns challenge h

/-- On an honest tensor message and the true source claim, the head accepts and emits the
initial target of the product sumcheck. -/
theorem headVerify_honestColumns {m s : ℕ} (nPack : ℕ) (zLow : Fin 7 → F)
    (z : Fin m → F) (surplus : Fin s → F) (challenge : Fin 7 → F) (packed : Cube m → F) :
    headVerify zLow (sourceEvaluation nPack zLow z surplus packed)
        (honestColumns nPack z surplus packed) challenge =
      some (∑ y, packed y * multiplierTable nPack z surplus challenge y) :=
  RingSwitching.PrefixHead.headVerify_honestColumns ghashBasis nPack zLow z surplus challenge packed

/-- Evaluating a packed table on a padded challenge array agrees with CompPoly's `evalMle`. -/
theorem evalTable_packed_eq_evalMle {n : ℕ} (packed challenges : Array Ghash)
    (hCount : challenges.size = n) :
    evalTable (packedTable packed) (fun (i : Fin n) => challenges[i.val]?.getD 0) =
      CMlPolynomialEval.evalMle (Vector.ofFn fun i => packed.getD i.val 0)
        (⟨challenges, hCount⟩ : Vector Ghash n) := by
  let point := fun (i : Fin n) => challenges[i.val]?.getD 0
  have hPoint : Vector.ofFn point = (⟨challenges, hCount⟩ : Vector Ghash n) := by
    apply Vector.ext
    intro i hi
    simp [point, getElem?_pos challenges i (hCount.symm ▸ hi)]
  rw [← hPoint, evalTable_eq_evalMle]
  congr 1
  apply Vector.ext
  intro i hi
  simp [packedTable, Array.getD_eq_getD_getElem?]

end Binius.Binius64.RingSwitch
