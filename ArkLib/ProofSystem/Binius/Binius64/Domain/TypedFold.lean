/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Domain
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.IndexedFold
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Prelude.Folding

/-!
# Typed Gao–Mateer FRI folding

The indexed GHASH domain agrees with the additive domain underlying Binary Basefold.
The low bit indexes the ordered one-step quotient fiber. The concrete FRI fold agrees
with the abstract fold on arbitrary source words.

## Main definitions

* `indexedFiber`
* `indexedFiberPair`

## Main statements

* `finToSDomain_val_eq_gaoMateerPoint`
* `gaoMateerPoint_injective_on_fin`
* `quotientFiber_finToSDomain`
* `indexedFiber_val`
* `iteratedQuotientMap_finToSDomain_eq_of_div`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64

open AdditiveNTT BinaryBasefold
open scoped Binius.Binius64

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

/-- The reference domain enumerates points in the same order as the executable domain. -/
theorem finToSDomain_val_eq_gaoMateerPoint {dim invRate : Nat}
    (hDom : dim + invRate < 128) (i : Fin 128) (hi : i.val < dim + invRate)
    (index : Fin (2 ^ (dim + invRate - i.val))) :
    (finToSDomain (ZMod 2) gaoMateerBasis hDom i hi index).val =
      gaoMateerPoint (dim + invRate - i.val) index.val := by
  rw [gaoMateerPoint, gaoMateerBasisSum_eq_sum _ (by omega)]
  unfold finToSDomain finToBinaryCoeffs
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
  have hSum :
      ((Finsupp.equivFunOnFinite.symm (fun (j : Fin (dim + invRate - i.val)) =>
        if Nat.getBit j.val index.val = 1 then (1 : ZMod 2) else 0)).sum
        fun j a => a • sDomain_basis (ZMod 2) gaoMateerBasis hDom i hi j) =
      ∑ j, (if Nat.getBit j.val index.val = 1 then (1 : ZMod 2) else 0) •
        sDomain_basis (ZMod 2) gaoMateerBasis hDom i hi j :=
    Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
  rw [hSum]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Algebra.smul_def,
    get_sDomain_basis (ZMod 2) gaoMateerBasis hDom i hi]
  apply Finset.sum_congr rfl
  intro j _
  have hIndex : i.val + j.val < 128 := by have := j.isLt; omega
  have hW := normalizedW_eval_gaoMateerBasis_add i ⟨j.val, by omega⟩ hIndex
  rw [hW, Nat.getBit_eq_testBit]
  cases index.val.testBit j.val <;> simp

/-- Nat indexing of each normalized domain is injective on valid indices. -/
theorem gaoMateerPoint_injective_on_fin (width : Nat) (hWidth : width < 128) (hPos : 0 < width) :
    Function.Injective fun j : Fin (2 ^ width) => gaoMateerPoint width j.val := by
  let hDom : width + 0 < 128 := hWidth
  let e := sDomainFinEquiv (ZMod 2) gaoMateerBasis hDom (0 : Fin 128) (by simpa using hPos)
  change Function.Injective (fun j : Fin (2 ^ (width + 0 - (0 : Fin 128).val)) =>
    gaoMateerPoint (width + 0 - (0 : Fin 128).val) j.val)
  intro a b hab
  apply e.symm.injective
  change finToSDomain (ZMod 2) gaoMateerBasis hDom 0 _ a =
    finToSDomain (ZMod 2) gaoMateerBasis hDom 0 _ b
  apply Subtype.ext
  simp only [finToSDomain_val_eq_gaoMateerPoint]
  exact hab

/-- Attach a fiber index as the low bits of a destination-domain index. -/
def indexedFiber {dim invRate : Nat} {source target : Fin 128} (steps : Nat)
    (hTarget : target.val = source.val + steps) (hLe : target.val ≤ dim)
    (index : Fin (2 ^ (dim + invRate - target.val))) (fiber : Fin (2 ^ steps)) :
    Fin (2 ^ (dim + invRate - source.val)) :=
  Fin.cast (by congr 1; omega) (Nat.joinBits fiber index)

/-- Multi-step fibers are reindexed by concatenating destination and fiber bits. -/
theorem quotientFiber_finToSDomain {dim invRate : Nat} [NeZero invRate]
    (hDom : dim + invRate < 128) (source target : Fin 128) (steps : Nat)
    (hTarget : target.val = source.val + steps) (hLe : target.val ≤ dim)
    (index : Fin (2 ^ (dim + invRate - target.val))) (fiber : Fin (2 ^ steps)) :
    quotientFiber (ZMod 2) gaoMateerBasis source steps hTarget hLe
      (finToSDomain (ZMod 2) gaoMateerBasis hDom target (lt_rounds_add_rate_of_le_rounds hLe) index)
      fiber =
      finToSDomain (ZMod 2) gaoMateerBasis hDom source (by have := NeZero.pos invRate; omega)
        (indexedFiber steps hTarget hLe index fiber) := by
  apply (sDomain_basis (ZMod 2) gaoMateerBasis hDom source
    (by have := NeZero.pos invRate; omega)).repr.injective
  ext j
  rw [quotientFiber_repr_coeff (ZMod 2) gaoMateerBasis source steps hTarget hLe]
  simp only [fiberCoeff, finToSDomain, LinearEquiv.apply_symm_apply,
    Finsupp.equivFunOnFinite_symm_apply_apply, finToBinaryCoeffs, Fin.val_cast, indexedFiber,
    Nat.getBit_joinBits]
  by_cases hj : j.val < steps
  · rw [dite_eq_left hj, ite_eq_left hj]
    rcases Nat.getBit_eq_zero_or_one (k := j.val) (n := fiber.val) with h | h <;> simp [h]
  · rw [dite_eq_right hj, ite_eq_right hj]

/-- The combined index starts at the first symbol of the fiber's contiguous block. -/
theorem indexedFiber_val {dim invRate : Nat} {source target : Fin 128} (steps : Nat)
    (hTarget : target.val = source.val + steps) (hLe : target.val ≤ dim)
    (index : Fin (2 ^ (dim + invRate - target.val))) (fiber : Fin (2 ^ steps)) :
    (indexedFiber steps hTarget hLe index fiber).val = 2 ^ steps * index.val + fiber.val := by
  simp only [indexedFiber, Fin.val_cast, Nat.joinBits]
  rw [← Nat.sum_of_and_eq_zero_is_or (Nat.and_shl_eq_zero_of_lt_two_pow fiber.isLt),
    Nat.shiftLeft_eq, Nat.mul_comm]

/-- The typed quotient map drops the low bits discarded by the executable query index. -/
theorem iteratedQuotientMap_finToSDomain_eq_of_div {dim invRate : Nat} [NeZero invRate]
    (hDomain : dim + invRate < 128)
    {source target : Fin 128} (steps : Nat) (hTarget : target.val = source.val + steps)
    (hTargetLe : target.val ≤ dim)
    (index : Fin (2 ^ (dim + invRate - source.val)))
    (q : Fin (2 ^ (dim + invRate - target.val))) (hq : q.val = index.val / 2 ^ steps) :
    iteratedQuotientMap (ZMod 2) gaoMateerBasis hDomain source hTarget hTargetLe
      (finToSDomain (ZMod 2) gaoMateerBasis hDomain source
        (lt_rounds_add_rate_of_le_rounds (by omega)) index) =
    finToSDomain (ZMod 2) gaoMateerBasis hDomain target
      (lt_rounds_add_rate_of_le_rounds hTargetLe) q := by
  let fiber : Fin (2 ^ steps) := ⟨index.val % 2 ^ steps, Nat.mod_lt _ (by positivity)⟩
  have hIndex : indexedFiber steps hTarget hTargetLe q fiber = index := by
    apply Fin.ext
    rw [indexedFiber_val, hq]
    exact Nat.div_add_mod _ _
  symm
  apply eq_iteratedQuotientMap_of_mem_quotientFiber_range (ZMod 2) gaoMateerBasis
  exact ⟨fiber, by rw [quotientFiber_finToSDomain, hIndex]⟩

/-! ### Indexed fiber pairs and fold agreement -/
/-- The one-step fiber index prepends one low bit. -/
def indexedFiberPair {dim invRate : Nat} {source target : Fin 128}
    (hTarget : target.val = source.val + 1) (hLe : target.val ≤ dim)
    (index : Fin (2 ^ (dim + invRate - target.val))) (bit : Fin 2) :
    Fin (2 ^ (dim + invRate - source.val)) :=
  indexedFiber 1 hTarget hLe index (Fin.cast (pow_one 2).symm bit)

/-- Underlying numeric value of an indexed fiber pair coordinate. -/
@[simp] theorem indexedFiberPair_val {dim invRate : Nat} {source target : Fin 128}
    (hTarget : target.val = source.val + 1) (hLe : target.val ≤ dim)
    (index : Fin (2 ^ (dim + invRate - target.val))) (bit : Fin 2) :
    (indexedFiberPair hTarget hLe index bit).val = 2 * index.val + bit.val := by
  rw [indexedFiberPair, indexedFiber_val, Fin.val_cast, pow_one]

/-- Appending a low bit gives the matching point in the abstract one-step quotient fiber. -/
theorem quotientFiber_finToSDomain_pair {dim invRate : Nat} [NeZero invRate]
    (hDom : dim + invRate < 128) (source target : Fin 128)
    (hTarget : target.val = source.val + 1) (hLe : target.val ≤ dim)
    (index : Fin (2 ^ (dim + invRate - target.val))) (bit : Fin 2) :
    quotientFiber (ZMod 2) gaoMateerBasis source 1 hTarget hLe
      (finToSDomain (ZMod 2) gaoMateerBasis hDom target (lt_rounds_add_rate_of_le_rounds hLe) index)
      (Fin.cast (pow_one 2).symm bit) =
    finToSDomain (ZMod 2) gaoMateerBasis hDom source (by have := NeZero.pos invRate; omega)
      (indexedFiberPair hTarget hLe index bit) :=
  quotientFiber_finToSDomain hDom source target 1 hTarget hLe index (Fin.cast (pow_one 2).symm bit)

/-- Reindex an arbitrary typed word: the one-step `BinaryBasefold.fold` is the Binius64 fold on
the two symbols with indices `2*j` and `2*j+1`. -/
theorem fold_finToSDomain_eq_foldPair {dim invRate : Nat} [NeZero invRate]
    (hDom : dim + invRate < 128) (source target : Fin 128)
    (hTarget : target.val = source.val + 1) (hLe : target.val ≤ dim)
    (word : sDomain (ZMod 2) gaoMateerBasis hDom source → Ghash) (challenge : Ghash)
    (index : Fin (2 ^ (dim + invRate - target.val))) :
    BinaryBasefold.fold (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDom) source hTarget hLe
      word challenge (finToSDomain (ZMod 2) gaoMateerBasis hDom target
        (lt_rounds_add_rate_of_le_rounds hLe) index) =
      AdditiveFri.foldPair (gaoMateerTwiddle (dim + invRate - target.val) index.val) challenge
        (word (finToSDomain (ZMod 2) gaoMateerBasis hDom source
          (by have := NeZero.pos invRate; omega) (indexedFiberPair hTarget hLe index 0)))
        (word (finToSDomain (ZMod 2) gaoMateerBasis hDom source
          (by have := NeZero.pos invRate; omega) (indexedFiberPair hTarget hLe index 1))) := by
  have hFiber₀ := quotientFiber_finToSDomain_pair hDom source target hTarget hLe index 0
  have hFiber₁ := quotientFiber_finToSDomain_pair hDom source target hTarget hLe index 1
  have hPos := NeZero.pos invRate
  have hDim : dim + invRate - source.val = dim + invRate - target.val + 1 := by omega
  have hLimit : dim + invRate - target.val + 1 ≤ 128 := by omega
  have hAt₀ : (finToSDomain (ZMod 2) gaoMateerBasis hDom source (by omega)
      (indexedFiberPair hTarget hLe index 0)).val =
      gaoMateerTwiddle (dim + invRate - target.val) index.val := by
    rw [finToSDomain_val_eq_gaoMateerPoint]
    simp only [indexedFiberPair_val, Fin.val_zero, add_zero, hDim]
    exact gaoMateerPoint_even _ _ hLimit
  have hAt₁ : (finToSDomain (ZMod 2) gaoMateerBasis hDom source (by omega)
      (indexedFiberPair hTarget hLe index 1)).val =
      gaoMateerTwiddle (dim + invRate - target.val) index.val + 1 := by
    rw [finToSDomain_val_eq_gaoMateerPoint]
    simp only [indexedFiberPair_val, Fin.val_one, hDim]
    exact gaoMateerPoint_odd _ _ hLimit
  have hF₀ : Fin.cast (pow_one 2).symm (0 : Fin 2) = 0 := rfl
  have hF₁ : Fin.cast (pow_one 2).symm (1 : Fin 2) = 1 := rfl
  rw [hF₀] at hFiber₀
  rw [hF₁] at hFiber₁
  rw [BinaryBasefold.fold]
  simp only [hFiber₀, hFiber₁, hAt₀, hAt₁, AdditiveFri.foldPair_eq_inverseButterfly]

/-- For arbitrary oracle values, folding in index order agrees with
`BinaryBasefold.iteratedFold`. -/
theorem iteratedFold_finToSDomain_eq_foldAt {dim invRate : Nat} [NeZero invRate]
    (hDom : dim + invRate < 128) (source : Fin 128) (hs : source.val ≤ dim)
    (word : sDomain (ZMod 2) gaoMateerBasis hDom source → Ghash)
    (wordIndexed challengeAt : Nat → Ghash)
    (hIndexed : ∀ index, word (finToSDomain (ZMod 2) gaoMateerBasis hDom source
      (lt_rounds_add_rate_of_le_rounds hs) index) = wordIndexed index.val)
    (steps : Nat) (target : Fin 128) (hTarget : target.val = source.val + steps)
    (hLe : target.val ≤ dim) (index : Fin (2 ^ (dim + invRate - target.val))) :
    BinaryBasefold.iteratedFold (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDom) source steps
      hTarget hLe word (fun j => challengeAt j.val)
      (finToSDomain (ZMod 2) gaoMateerBasis hDom target
        (lt_rounds_add_rate_of_le_rounds hLe) index) =
      AdditiveFri.foldAt gaoMateerTwiddle (dim + invRate - source.val)
        wordIndexed challengeAt steps index.val := by
  induction steps generalizing target with
  | zero =>
    have heq : target = source := Fin.ext (by omega)
    subst target
    rw [iteratedFold_zero_steps]
    simpa only [cast_eq, AdditiveFri.foldAt] using hIndexed index
  | succ steps ih =>
    let mid : Fin 128 := ⟨source.val + steps, by omega⟩
    have hMid : mid.val = source.val + steps := rfl
    have hNext : target.val = mid.val + 1 := by omega
    have hLeMid : mid.val ≤ dim := by omega
    have hWidth : dim + invRate - target.val = dim + invRate - source.val - (steps + 1) := by omega
    rw [iteratedFold_last (ZMod 2) gaoMateerBasis source steps hMid hTarget hLe]
    rw [fold_finToSDomain_eq_foldPair hDom mid target hNext hLe]
    change AdditiveFri.foldPair _ (challengeAt (Fin.last steps).val)
      (BinaryBasefold.iteratedFold (ZMod 2) gaoMateerBasis source steps hMid hLeMid word
        (fun j => challengeAt j.val) (finToSDomain (ZMod 2) gaoMateerBasis hDom mid
        (lt_rounds_add_rate_of_le_rounds hLeMid) (indexedFiberPair hNext hLe index 0)))
      (BinaryBasefold.iteratedFold (ZMod 2) gaoMateerBasis source steps hMid hLeMid word
        (fun j => challengeAt j.val) (finToSDomain (ZMod 2) gaoMateerBasis hDom mid
        (lt_rounds_add_rate_of_le_rounds hLeMid) (indexedFiberPair hNext hLe index 1))) = _
    rw [ih mid hMid hLeMid, ih mid hMid hLeMid]
    simp only [AdditiveFri.foldAt, Fin.val_last, indexedFiberPair_val, Fin.val_zero, Fin.val_one,
      add_zero, hWidth]

/-- Folding the indexed array of an arbitrary typed word by its concrete challenge
array agrees with `BinaryBasefold.iteratedFold` at the corresponding destination index. -/
theorem iteratedFold_finToSDomain_eq_getD_foldWord {dim invRate : Nat} [NeZero invRate]
    (hDom : dim + invRate < 128) (source : Fin 128) (hs : source.val ≤ dim)
    (word : sDomain (ZMod 2) gaoMateerBasis hDom source → Ghash)
    (sourceArray challenges : Array Ghash)
    (hIndexed : ∀ index, word (finToSDomain (ZMod 2) gaoMateerBasis hDom source
      (lt_rounds_add_rate_of_le_rounds hs) index) = sourceArray.getD index.val 0)
    (target : Fin 128) (hTarget : target.val = source.val + challenges.size)
    (hLe : target.val ≤ dim) (index : Fin (2 ^ (dim + invRate - target.val))) :
    BinaryBasefold.iteratedFold (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDom) source
      challenges.size hTarget hLe word (fun j => challenges.getD j.val 0)
      (finToSDomain (ZMod 2) gaoMateerBasis hDom target
        (lt_rounds_add_rate_of_le_rounds hLe) index) =
      (AdditiveFri.foldWord gaoMateerTwiddle (dim + invRate - source.val) sourceArray
        challenges).getD index.val 0 := by
  have hWidth : dim + invRate - source.val - challenges.size = dim + invRate - target.val := by
    omega
  exact (iteratedFold_finToSDomain_eq_foldAt hDom source hs word (fun j => sourceArray.getD j 0)
    (fun j => challenges.getD j 0) hIndexed challenges.size target hTarget hLe index).trans
    (AdditiveFri.getD_foldWord_eq_foldAt gaoMateerTwiddle (dim + invRate - source.val)
      sourceArray challenges index.val (hWidth.symm ▸ index.isLt)).symm

end Binius.Binius64
