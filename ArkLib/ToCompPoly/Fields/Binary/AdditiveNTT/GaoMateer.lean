/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import CompPoly.Fields.Binary.AdditiveNTT.Algorithm
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.List.Iterate
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Gao–Mateer bases in characteristic two

Iterate the map `x ↦ x² + x` from a seed and list the orbit in reverse order.
If the first element is `1`, the resulting vectors are linearly independent over
`𝔽₂`, the normalized subspace polynomials evaluate by iterating the same map,
and binary masks select domain points, folding pairs, and additive-NTT twiddles.
The caller supplies the step and its equation, so the data and proofs can use an
optimized square without fixing a field representation or a seed.

## Main definitions

* `AdditiveNTT.GaoMateer.orbitTable`, `AdditiveNTT.GaoMateer.orbitVector`: reversed orbit of
  `x ↦ x² + x` from a seed.
* `AdditiveNTT.GaoMateer.point`, `AdditiveNTT.GaoMateer.twiddle`: binary-mask domain points and
  additive-NTT twiddles.
* `AdditiveNTT.GaoMateer.orbitSubspaceBasis`: `Module.Basis` of the `𝔽₂`-subspace spanned by
  `orbitVector`.
* `AdditiveNTT.GaoMateer.orbitBasis`: full-rank `Module.Basis (Fin size) (ZMod 2) F` when
  `Module.finrank (ZMod 2) F = size`.

## Main statements

* `AdditiveNTT.GaoMateer.step_twiddle`: the step map sends each twiddle to its halved-domain point.
* `AdditiveNTT.GaoMateer.linearIndependent_orbitVector`: a reversed orbit ending at `1` is
  linearly independent over `𝔽₂`.
* `AdditiveNTT.GaoMateer.W_eval_eq_iterate`, `AdditiveNTT.GaoMateer.normalizedW_eval_eq_iterate`:
  subspace polynomials evaluate by iterating `x ↦ x² + x`.
* `AdditiveNTT.GaoMateer.twiddle_eq_twiddleFactor`: agreement with CompPoly's
  `AdditiveNTT.twiddleFactor`.

## References

* [Gao, S. and Mateer, T., *Additive Fast Fourier Transforms Over Finite Fields*][GM10]
* [Lin, S.-J., Chung, W.-H., and Han, Y. S., *Novel Polynomial Basis and Its Application to
  Reed-Solomon Erasure Codes*][LCH14]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace AdditiveNTT.GaoMateer

variable {F : Type*}

/-! ### Reversed orbit and binary-mask sums -/

/-- List the first `size` terms of the orbit in reverse order. -/
def orbitTable (size : ℕ) (step : F → F) (seed : F) : Array F :=
  (List.iterate step seed size).reverse.toArray

/-- The reversed orbit table has length `size`. -/
@[simp] theorem size_orbitTable (size : ℕ) (step : F → F) (seed : F) :
    (orbitTable size step seed).size = size := by
  simp [orbitTable]

/-- The indexed vectors of the reversed orbit. -/
def orbitVector {size : ℕ} (step : F → F) (seed : F) (i : Fin size) : F :=
  (orbitTable size step seed)[i.val]'((size_orbitTable size step seed).symm ▸ i.isLt)

/-- Entry `i` of the reversed orbit is `step^[size - 1 - i] seed`. -/
theorem orbitVector_eq_iterate {size : ℕ} (step : F → F) (seed : F) (i : Fin size) :
    orbitVector step seed i = step^[size - 1 - i.val] seed := by
  simp only [orbitVector, orbitTable, List.getElem_toArray, List.getElem_reverse,
    List.getElem_iterate, List.length_iterate]

/-- Each positive-index orbit vector folds to the preceding element. -/
theorem orbitVector_succ {n : ℕ} (step : F → F) (seed : F) (i : Fin n) :
    step (orbitVector (size := n + 1) step seed i.succ) =
      orbitVector (size := n + 1) step seed i.castSucc := by
  rw [orbitVector_eq_iterate, orbitVector_eq_iterate]
  have h : (n + 1) - 1 - i.castSucc.val = ((n + 1) - 1 - i.succ.val) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  rw [h, Function.iterate_succ_apply']

/-- Iterating `step` `k ≤ i` times shifts an orbit vector down by `k` indices. -/
theorem iterate_orbitVector_of_le {size : ℕ} (step : F → F) (seed : F)
    (i : Fin size) (k : ℕ) (hk : k ≤ i.val) :
    step^[k] (orbitVector step seed i) =
      orbitVector (size := size) step seed ⟨i.val - k, by omega⟩ := by
  rw [orbitVector_eq_iterate, orbitVector_eq_iterate, ← Function.iterate_add_apply]
  congr 1
  change k + (size - 1 - i.val) = size - 1 - (i.val - k)
  omega

/-- Add the basis elements in an index interval whose bits occur in the mask.
Indices beyond the basis contribute zero. -/
def basisSum [AddMonoid F] {size : ℕ} (basis : Fin size → F)
    (offset width mask : ℕ) : F :=
  ((List.range width).map fun k =>
    if h : offset + k < size then
      if mask.testBit k then basis ⟨offset + k, h⟩ else 0
    else 0).sum

private theorem sum_map_range_eq_sum_range [AddCommMonoid F] (f : ℕ → F) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

/-- On an in-bounds slice `offset + width ≤ size`, `basisSum` equals the `Finset` sum over
`Fin width`. -/
theorem basisSum_eq_sum [AddCommMonoid F] {size offset width : ℕ} (basis : Fin size → F)
    (mask : ℕ) (h : offset + width ≤ size) :
    basisSum basis offset width mask =
      ∑ k : Fin width, if mask.testBit k.val then basis ⟨offset + k.val, by omega⟩
        else 0 := by
  rw [basisSum, sum_map_range_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [dite_eq_left (show offset + k.val < size by omega)]

/-- The domain point selected by the low `logSize` bits of `index`. -/
def point [AddMonoid F] {size : ℕ} (basis : Fin size → F) (logSize index : ℕ) : F :=
  basisSum basis 0 logSize index

/-- The twiddle for `block` in a domain whose first folding pair has `layer`
remaining index bits. Its low bits select from basis elements `1` through `layer`. -/
def twiddle [AddMonoid F] {size : ℕ} (basis : Fin size → F) (layer block : ℕ) : F :=
  basisSum basis 1 layer block

private theorem point_pair [AddCommMonoid F] [One F] {size : ℕ} [NeZero size]
    (basis : Fin size → F) (hZero : basis 0 = 1) (d j b : ℕ) (hb : b < 2)
    (h : d + 1 ≤ size) :
    point basis (d + 1) (2 * j + b) =
      (if b = 1 then 1 else 0) + twiddle basis d j := by
  have hDiv : (2 * j + b) / 2 = j := by omega
  have hMod : (2 * j + b) % 2 = b := by omega
  rw [point, basisSum_eq_sum _ _ (by omega), Fin.sum_univ_succ,
    twiddle, basisSum_eq_sum _ _ (by omega)]
  simp only [Fin.val_zero, Nat.zero_add, Fin.val_succ, Nat.testBit_zero, hMod,
    decide_eq_true_eq, Nat.testBit_add_one, hDiv]
  have hBasisZero : basis ⟨0, by omega⟩ = 1 := hZero
  rw [hBasisZero]
  have hSum : (∑ k : Fin d, if j.testBit k.val then basis ⟨k.val + 1, by omega⟩ else 0) =
      ∑ k : Fin d, if j.testBit k.val then basis ⟨1 + k.val, by omega⟩ else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    have hIndex : (⟨k.val + 1, by omega⟩ : Fin size) = ⟨1 + k.val, by omega⟩ :=
      Fin.ext (Nat.add_comm k.val 1)
    rw [hIndex]
  rw [hSum]

/-- The even point of a folding pair is its additive-NTT twiddle. -/
theorem point_even [AddCommMonoid F] [One F] {size : ℕ} [NeZero size]
    (basis : Fin size → F) (hZero : basis 0 = 1) (d j : ℕ) (h : d + 1 ≤ size) :
    point basis (d + 1) (2 * j) = twiddle basis d j := by
  simpa using point_pair basis hZero d j 0 (by decide) h

/-- The odd point of a folding pair is the twiddle plus one. -/
theorem point_odd [AddCommMonoid F] [One F] {size : ℕ} [NeZero size]
    (basis : Fin size → F) (hZero : basis 0 = 1) (d j : ℕ) (h : d + 1 ≤ size) :
    point basis (d + 1) (2 * j + 1) = twiddle basis d j + 1 := by
  simpa [add_comm] using point_pair basis hZero d j 1 (by decide) h

/-! ### Characteristic-two linearity and `Module.Basis` -/

section CharacteristicTwo

variable [Field F] [CharP F 2] [Algebra (ZMod 2) F]

/-- The step `x ↦ x² + x` acts linearly over the binary field. -/
def stepLinear (step : F → F) (hStep : ∀ x, step x = x ^ 2 + x) : F →ₗ[ZMod 2] F where
  toFun := step
  map_add' x y := by
    simp only [hStep, pow_two, CharTwo.add_mul_self]
    ac_rfl
  map_smul' c x := by
    obtain hc | hc := CharTwo.natCast_cases (ZMod 2) c.val
    · have hc' : c = 0 := by simpa using hc
      simp [hc', hStep]
    · have hc' : c = 1 := by simpa using hc
      simp [hc']

/-- The folding map sends each twiddle to its indexed point in the halved domain. -/
theorem step_twiddle {size : ℕ} (step : F → F) (seed : F)
    (hStep : ∀ x, step x = x ^ 2 + x) (d j : ℕ) (h : d + 1 ≤ size) :
    step (twiddle (orbitVector (size := size) step seed) d j) =
      point (orbitVector (size := size) step seed) d j := by
  rw [twiddle, basisSum_eq_sum _ _ (by omega), point, basisSum_eq_sum _ _ (by omega)]
  change stepLinear step hStep (∑ k : Fin d, _) = ∑ k : Fin d, _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : j.testBit k.val = true
  · simp only [hk, ite_true, Nat.zero_add]
    have hkLt : k.val < d := k.isLt
    let idx : Fin size := ⟨1 + k.val, by omega⟩
    have hIter := iterate_orbitVector_of_le step seed idx 1 (Nat.le_add_right 1 k.val)
    simpa [stepLinear, Function.iterate_one, idx, show 1 + k.val - 1 = k.val by omega] using hIter
  · simp [hk]

variable {size : ℕ} [NeZero size] (step : F → F) (seed : F)
  (hStep : ∀ x, step x = x ^ 2 + x) (hOne : orbitVector step seed (0 : Fin size) = 1)

omit [Algebra (ZMod 2) F] in
include hStep hOne in
/-- Iterating `step` strictly more than `i` times annihilates orbit vector `i` when
`orbitVector 0 = 1`. -/
theorem iterate_orbitVector_of_lt (i : Fin size) (k : ℕ) (hk : i.val < k) :
    step^[k] (orbitVector step seed i) = 0 := by
  have heq : k = (k - i.val - 1) + 1 + i.val := by omega
  conv_lhs => rw [heq]
  rw [Function.iterate_add_apply, iterate_orbitVector_of_le _ _ i i.val (le_refl _)]
  have hIndex : (⟨i.val - i.val, by omega⟩ : Fin size) = 0 := Fin.ext (by simp)
  simp only [hIndex, hOne, Function.iterate_add_apply, Function.iterate_one]
  have hStepOne : step 1 = 0 := by simp [hStep, CharTwo.add_self_eq_zero]
  have hStepZero : step 0 = 0 := by simp [hStep]
  rw [hStepOne, Function.iterate_fixed hStepZero]

include hStep hOne in
private theorem linearIndependent_prefix (n : ℕ) (hn : n ≤ size) :
    LinearIndependent (ZMod 2)
      (fun i : Fin n => orbitVector (size := size) step seed ⟨i.val, by omega⟩) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    let prev (i : Fin n) : F := orbitVector (size := size) step seed ⟨i.val, by omega⟩
    let last : F := orbitVector (size := size) step seed ⟨n, by omega⟩
    have hSnoc : Fin.snoc prev last =
        (fun i : Fin (n + 1) => orbitVector (size := size) step seed ⟨i.val, by omega⟩) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [last]
      · simp [prev]
    rw [← hSnoc, linearIndependent_finSnoc]
    refine ⟨ih (by omega), ?_⟩
    let vanish := stepLinear step hStep ^ n
    have hSpan : Submodule.span (ZMod 2) (Set.range prev) ≤ vanish.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change (stepLinear step hStep ^ n) (prev i) = 0
      rw [pow_apply_eq_iterate]
      exact iterate_orbitVector_of_lt step seed hStep hOne ⟨i.val, by omega⟩ n i.isLt
    intro hLast
    have hVanished := hSpan hLast
    change (stepLinear step hStep ^ n) last = 0 at hVanished
    rw [pow_apply_eq_iterate] at hVanished
    change step^[n] (orbitVector step seed (⟨n, by omega⟩ : Fin size)) = 0 at hVanished
    rw [iterate_orbitVector_of_le _ _ _ n (le_refl _)] at hVanished
    have hIndex : (⟨n - n, by omega⟩ : Fin size) = 0 := Fin.ext (by simp)
    exact one_ne_zero (hOne.symm.trans (by simpa only [hIndex] using hVanished))

include hStep hOne in
/-- A reversed orbit ending at one is linearly independent over the binary field. -/
theorem linearIndependent_orbitVector :
    LinearIndependent (ZMod 2) (orbitVector (size := size) step seed) :=
  linearIndependent_prefix step seed hStep hOne size le_rfl

include hStep hOne in
/-- The `Module.Basis` of the `𝔽₂`-subspace spanned by the reversed orbit vectors. -/
noncomputable def orbitSubspaceBasis :
    Module.Basis (Fin size) (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (orbitVector (size := size) step seed))) :=
  Module.Basis.span (linearIndependent_orbitVector step seed hStep hOne)

include hStep hOne in
/-- Each basis vector of `orbitSubspaceBasis` coerces to the corresponding `orbitVector`. -/
@[simp] theorem orbitSubspaceBasis_apply (i : Fin size) :
    ((orbitSubspaceBasis step seed hStep hOne i :
        Submodule.span (ZMod 2) (Set.range (orbitVector (size := size) step seed))) : F) =
      orbitVector step seed i := by
  simp [orbitSubspaceBasis]

include hStep hOne in
/-- When `size` matches `Module.finrank (ZMod 2) F`, the reversed orbit forms a `Module.Basis`
of `F` over `𝔽₂`. -/
noncomputable def orbitBasis [FiniteDimensional (ZMod 2) F]
    (hRank : Module.finrank (ZMod 2) F = size) :
    Module.Basis (Fin size) (ZMod 2) F := by
  have hli := linearIndependent_orbitVector (size := size) step seed hStep hOne
  have hspan :
      Submodule.span (ZMod 2) (Set.range (orbitVector (size := size) step seed)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hRank]
  exact Module.Basis.mk hli (le_of_eq hspan.symm)

include hStep hOne in
/-- Each basis vector of `orbitBasis` is the corresponding `orbitVector`. -/
@[simp] theorem orbitBasis_apply [FiniteDimensional (ZMod 2) F]
    (hRank : Module.finrank (ZMod 2) F = size) (i : Fin size) :
    orbitBasis step seed hStep hOne hRank i = orbitVector step seed i := by
  simp [orbitBasis]

end CharacteristicTwo

/-! ### Normalized subspace polynomials -/

section SubspacePolynomials

open _root_.Polynomial

variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
variable {size : ℕ} [NeZero size] (basis : Fin size → F)
  [Fact (LinearIndependent (ZMod 2) basis)]
variable (step : F → F) (hStep : ∀ x, step x = x ^ 2 + x)
  (hOne : ∀ i, step^[i.val] (basis i) = 1)

include hStep hOne in
/-- If each basis element evaluates to one at its index, evaluating the subspace polynomial
is the same as iterating the step that many times. -/
theorem W_eval_eq_iterate (i : Fin size) (x : F) :
    (W (ZMod 2) basis i).eval x = step^[i.val] x := by
  classical
  let : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne size)
  revert x
  induction i using Fin.induction with
  | zero => simp [W₀_eq_X]
  | succ i ih =>
    intro x
    have hi : i.castSucc.val + 1 < n + 1 := i.succ.isLt
    have hIndex : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      rw [Fin.val_add_one' _ hi]
      rfl
    have hW := W_linear_comp_decomposition (ZMod 2) basis i.castSucc hi X
    rw [hIndex] at hW
    simp only [comp_X, ZMod.card] at hW
    have hBeta : (W (ZMod 2) basis i.castSucc).eval (basis i.castSucc) = 1 := by
      rw [ih, hOne]
    rw [hW, eval_sub, eval_pow, eval_mul, eval_pow, eval_C, hBeta, ih]
    simp [hStep, CharTwo.sub_eq_add, Function.iterate_succ_apply']

include hStep hOne in
/-- Under the same condition, the subspace polynomial is already normalized. -/
theorem normalizedW_eval_eq_iterate (i : Fin size) (x : F) :
    (normalizedW (ZMod 2) basis i).eval x = step^[i.val] x := by
  have hBeta : (W (ZMod 2) basis i).eval (basis i) = 1 := by
    rw [W_eval_eq_iterate basis step hStep hOne, hOne]
  rw [normalizedW, eval_mul, eval_C, hBeta, div_one, one_mul,
    W_eval_eq_iterate basis step hStep hOne]

end SubspacePolynomials

/-! ### Additive-NTT twiddle agreement -/

section OrbitTwiddles

open _root_.Polynomial

variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
variable {size : ℕ} [NeZero size] (step : F → F) (hStep : ∀ x, step x = x ^ 2 + x)

include hStep in
/-- Normalized vanishing evaluation at orbit basis element `i + j` recovers basis element `j`. -/
theorem normalizedW_eval_orbitVector_add (seed : F)
    (hZero : orbitVector (size := size) step seed 0 = 1)
    (i j : Fin size) (h : i.val + j.val < size) :
    (normalizedW (ZMod 2) (orbitVector (size := size) step seed) i).eval
      (orbitVector (size := size) step seed ⟨i.val + j.val, h⟩) =
      orbitVector (size := size) step seed j := by
  let : Fact (LinearIndependent (ZMod 2) (orbitVector (size := size) step seed)) :=
    ⟨linearIndependent_orbitVector step seed hStep hZero⟩
  have hOne : ∀ k : Fin size,
      step^[k.val] (orbitVector (size := size) step seed k) = 1 := fun k => by
    have hk := iterate_orbitVector_of_le (size := size) step seed k k.val (le_refl _)
    have hZeroIdx : (⟨k.val - k.val, by omega⟩ : Fin size) = 0 := Fin.ext (by simp)
    rw [hZeroIdx] at hk
    exact hk.trans hZero
  rw [normalizedW_eval_eq_iterate (orbitVector (size := size) step seed) step hStep hOne,
    iterate_orbitVector_of_le _ _ _ i.val (Nat.le_add_right i.val j.val)]
  congr 1
  apply Fin.ext
  exact Nat.add_sub_cancel_left i.val j.val

include hStep in
/-- CompPoly's additive-NTT twiddle agrees with `twiddle` on an orbit basis ending at `1`. -/
theorem twiddle_eq_twiddleFactor (seed : F)
    (hZero : orbitVector (size := size) step seed 0 = 1)
    {logDimension logInvRate : ℕ} (hDomain : logDimension + logInvRate < size)
    (i : Fin size) (hi : i.val < logDimension)
    (block : Fin (2 ^ (logDimension + logInvRate - i.val - 1))) :
    twiddle (orbitVector (size := size) step seed) (logDimension + logInvRate - i.val - 1)
        block.val =
      AdditiveNTT.twiddleFactor (ZMod 2) (orbitVector (size := size) step seed)
        hDomain i hi block := by
  rw [twiddle, basisSum_eq_sum _ _ (by omega), AdditiveNTT.twiddleFactor]
  apply Finset.sum_congr rfl
  intro k _
  have hIndex : i.val + (1 + k.val) < size := by omega
  change (if block.val.testBit k.val then
      orbitVector (size := size) step seed ⟨1 + k.val, by omega⟩ else 0) =
    (if Nat.getBit k.val block.val = 1 then
      (AdditiveNTT.normalizedW (ZMod 2) (orbitVector (size := size) step seed) i).eval
        (orbitVector (size := size) step seed ⟨i.val + 1 + k.val, by omega⟩) else 0)
  have hW := normalizedW_eval_orbitVector_add step hStep seed hZero i ⟨1 + k.val, by omega⟩ hIndex
  have hBasis : orbitVector (size := size) step seed ⟨i.val + 1 + k.val, by omega⟩ =
      orbitVector (size := size) step seed ⟨i.val + (1 + k.val), hIndex⟩ := by
    congr 1
    apply Fin.ext
    exact Nat.add_assoc i.val 1 k.val
  rw [hBasis, hW, Nat.getBit_eq_testBit]
  cases block.val.testBit k.val <;> rfl

end OrbitTwiddles

end AdditiveNTT.GaoMateer
