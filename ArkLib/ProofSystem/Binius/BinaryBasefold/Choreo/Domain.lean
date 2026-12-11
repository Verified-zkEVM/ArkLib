/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.Algebra
public import CompPoly.Fields.Binary.AdditiveNTT.Coset
public import Mathlib.Algebra.CharP.Two

/-!
# The domains of Binary Basefold and the fold of honest words

This file proves the facts about the domains `S⁽ⁱ⁾`, the maps `q⁽ⁱ⁾` and the fold of [DP24],
Section 4, that the completeness of Binary Basefold needs. They are stated for the computable
definitions of `ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.Algebra`, under two hypotheses:
the field has characteristic `2`, and `Wᵢ(βᵢ) ≠ 0` for the levels in question, that is, `βᵢ` does
not lie in `Uᵢ = ⟨β₀, …, β_{i-1}⟩`. An `F₂`-basis `β` of `L`, as in the paper, satisfies the second
hypothesis at every level below the dimension. Numbered references are to the May 2026 revision of
[DP24] (ePrint 2024/504).

The chain of facts is the paper's.

* `Wᵢ` is `F₂`-linear (§2.3), and `W_{i+1}(X) = Wᵢ(X) · (Wᵢ(X) + Wᵢ(βᵢ))`. These facts come from
  CompPoly's `AdditiveNTT.Coset`, through `subspaceVanishing_eq_vanishing`.
* Lemma 4.2: `q⁽ⁱ⁾ ∘ Ŵᵢ = Ŵ_{i+1}`. Since `Ŵ_{i+1}(βᵢ) = 0`, the map `q⁽ⁱ⁾` sends the point of
  `S⁽ⁱ⁾` with the coordinates `(vᵢ, v_{i+1}, …)` to the point of `S⁽ⁱ⁺¹⁾` with the coordinates
  `(v_{i+1}, …)`.
* The two points of a fiber of `q⁽ⁱ⁾` differ by `Ŵᵢ(βᵢ) = 1`.
* Lemma 4.14: folding the values of `P⁽ⁱ⁾ = ∑_j a_j X⁽ⁱ⁾_j` on the fibers of `q⁽ⁱ⁾` by `r` gives
  the values of `P⁽ⁱ⁺¹⁾ = ∑_j a'_j X⁽ⁱ⁺¹⁾_j`, with the folded coefficients `a' = foldStep r a`. By
  induction, the iterated fold of Definition 4.8 on the fiber of a point gives the value at the
  point of the polynomial with the coefficients folded `m` times.

## Main statements

* `subspaceVanishing_eq_vanishing`, `normalizedVanishing_eq_normalized`: `Wᵢ` and `Ŵᵢ` of
  `ArkLib.ProofSystem.Binius.BinaryBasefold.Choreo.Algebra` are CompPoly's
  `AdditiveNTT.Coset.vanishing` and `AdditiveNTT.Coset.normalized`.
* `subspaceVanishing_add`: `Wᵢ` is additive in characteristic `2`.
* `quotientMap_normalizedVanishing`: Lemma 4.2, `q⁽ⁱ⁾(Ŵᵢ(x)) = Ŵ_{i+1}(x)`.
* `quotientMap_domainPoint`: `q⁽ⁱ⁾` drops the coordinate `i` of a domain point.
* `quotientMap_fiberPoint_two_mul`, `quotientMap_fiberPoint_two_mul_add_one`,
  `fiberPoint_two_mul_add_one_sub`: the fiber points `2u` and `2u + 1` over `m + 1` levels lie
  over the fiber point `u` over `m` levels, and differ by `1`.
* `fiberPoint_blockPos`: the point of the fiber of `v` at `blockPos v i` is the point of `v`.
* `foldFiber_novelEval`: Lemma 4.14 on one fiber.
* `iteratedFold_novelEval`: the iterated fold on the fiber of `v` of the values of a polynomial in
  the novel basis is the value at `v` of the polynomial with the folded coefficients.

## Implementation notes

* **Subspace polynomials come from CompPoly.** CompPoly's `AdditiveNTT.Coset` proves the recursion
  and the additivity of `Wᵢ` and `Ŵᵢ` for its computable `vanishing` and `normalized`, and
  `CompPoly.Fields.Binary.AdditiveNTT.CosetBridge` connects those to the polynomials `W` and
  `normalizedW` of the additive NTT (`vanishing_eq_eval_W`, `normalized_eq_eval_normalizedW`).
  This file proves one equation, `subspaceVanishing_eq_vanishing`, and derives the facts about
  `subspaceVanishing` and `normalizedVanishing` from the `AdditiveNTT.Coset` lemmas through it.
  The coordinate fibers, the fold and the level-relative novel basis evaluation are specific to
  Basefold and are proved here.
* **Challenges.** The challenges of the iterated fold are given as a sequence `ρ : ℕ → L`. The
  challenge of level `j` is `ρ j`, the prefix of the first `i` challenges is
  `fun j : Fin i => ρ j`, and the challenges of the `m` levels from `i` are
  `fun j : Fin m => ρ (i + j)`. This keeps casts between `Fin` types out of the statements.

## References

* [Diamond, B. E. and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary Towers*][DP24]
-/

@[expose] public section

namespace Binius.BinaryBasefold.Choreo

variable {L : Type} [Field L] (β : ℕ → L)

/-! ### Subspace polynomials, through CompPoly's coset transform -/

/-- **The bounded span point is CompPoly's span point**: below `2 ^ i`, `spanPoint β i m`, the sum
over the bits `j < i` of `m`, is `AdditiveNTT.Coset.point β m`, the sum over the bits `j < m`. -/
theorem spanPoint_eq_point {i m : ℕ} (hm : m < 2 ^ i) :
    spanPoint β i m = AdditiveNTT.Coset.point β m :=
  (AdditiveNTT.Coset.point_eq_sum β hm).symm

/-- **The subspace vanishing polynomial is CompPoly's** `AdditiveNTT.Coset.vanishing`. The two
products run over the same `2 ^ i` points of `Uᵢ`, enumerated in the same order. The lemmas below
derive the facts about `Wᵢ` from those of `AdditiveNTT.Coset`. -/
theorem subspaceVanishing_eq_vanishing (i : ℕ) (x : L) :
    subspaceVanishing β i x = AdditiveNTT.Coset.vanishing β i x :=
  Finset.prod_congr rfl fun _ hm => by rw [spanPoint_eq_point β (Finset.mem_range.mp hm)]

/-- **The normalized subspace vanishing polynomial is CompPoly's**
`AdditiveNTT.Coset.normalized`. -/
theorem normalizedVanishing_eq_normalized (i : ℕ) (x : L) :
    normalizedVanishing β i x = AdditiveNTT.Coset.normalized β i x := by
  rw [normalizedVanishing, AdditiveNTT.Coset.normalized, subspaceVanishing_eq_vanishing,
    subspaceVanishing_eq_vanishing]

/-- `W₀(x) = x`. -/
@[simp]
theorem subspaceVanishing_zero (x : L) : subspaceVanishing β 0 x = x := by
  rw [subspaceVanishing_eq_vanishing, AdditiveNTT.Coset.vanishing_zero]

/-- `Wᵢ(0) = 0`, since `0 ∈ Uᵢ`. -/
@[simp]
theorem subspaceVanishing_apply_zero (i : ℕ) : subspaceVanishing β i 0 = 0 := by
  simpa [subspaceVanishing_eq_vanishing] using
    AdditiveNTT.Coset.vanishing_point β (m := 0) (Nat.two_pow_pos i)

/-- **The recursion of the subspace polynomials**: `W_{i+1}(x) = Wᵢ(x) · Wᵢ(x - βᵢ)`, since
`U_{i+1} = Uᵢ ∪ (Uᵢ + βᵢ)` (`AdditiveNTT.Coset.vanishing_succ`). -/
theorem subspaceVanishing_succ (i : ℕ) (x : L) :
    subspaceVanishing β (i + 1) x = subspaceVanishing β i x * subspaceVanishing β i (x - β i) := by
  simp only [subspaceVanishing_eq_vanishing, AdditiveNTT.Coset.vanishing_succ]

variable [CharP L 2]

/-- **`Wᵢ` is additive** in characteristic `2` ([DP24], §2.3: `Wᵢ` is `F₂`-linear), by
`AdditiveNTT.Coset.vanishing_add`. -/
theorem subspaceVanishing_add (i : ℕ) (x y : L) :
    subspaceVanishing β i (x + y) = subspaceVanishing β i x + subspaceVanishing β i y := by
  simp only [subspaceVanishing_eq_vanishing, AdditiveNTT.Coset.vanishing_add]

/-- In characteristic `2`, `W_{i+1}(x) = Wᵢ(x) · (Wᵢ(x) + Wᵢ(βᵢ))`
(`AdditiveNTT.Coset.vanishing_succ'`). -/
theorem subspaceVanishing_succ_eq (i : ℕ) (x : L) :
    subspaceVanishing β (i + 1) x =
      subspaceVanishing β i x * (subspaceVanishing β i x + subspaceVanishing β i (β i)) := by
  simp only [subspaceVanishing_eq_vanishing, AdditiveNTT.Coset.vanishing_succ']

omit [CharP L 2] in
/-- `W_{i+1}(βᵢ) = 0`, since `βᵢ ∈ U_{i+1}`. -/
theorem subspaceVanishing_succ_self (i : ℕ) : subspaceVanishing β (i + 1) (β i) = 0 := by
  rw [subspaceVanishing_succ, sub_self, subspaceVanishing_apply_zero, mul_zero]

/-- `Ŵᵢ` is additive in characteristic `2` (`AdditiveNTT.Coset.normalized_add`). -/
theorem normalizedVanishing_add (i : ℕ) (x y : L) :
    normalizedVanishing β i (x + y) = normalizedVanishing β i x + normalizedVanishing β i y := by
  simp only [normalizedVanishing_eq_normalized, AdditiveNTT.Coset.normalized_add]

omit [CharP L 2] in
/-- `Ŵ_{i+1}(βᵢ) = 0`. -/
theorem normalizedVanishing_succ_self (i : ℕ) : normalizedVanishing β (i + 1) (β i) = 0 := by
  rw [normalizedVanishing, subspaceVanishing_succ_self, zero_div]

omit [CharP L 2] in
/-- **The normalization**: `Ŵᵢ(βᵢ) = 1` when `Wᵢ(βᵢ) ≠ 0`. -/
theorem normalizedVanishing_self {i : ℕ} (hc : subspaceVanishing β i (β i) ≠ 0) :
    normalizedVanishing β i (β i) = 1 :=
  div_self hc

/-- **[DP24], Lemma 4.2**: `q⁽ⁱ⁾(Ŵᵢ(x)) = Ŵ_{i+1}(x)`, when `Wᵢ(βᵢ) ≠ 0`. -/
theorem quotientMap_normalizedVanishing {i : ℕ} (hc : subspaceVanishing β i (β i) ≠ 0) (x : L) :
    quotientMap β i (normalizedVanishing β i x) = normalizedVanishing β (i + 1) x := by
  have key : subspaceVanishing β i (β i) ^ 2 * (subspaceVanishing β i x /
      subspaceVanishing β i (β i)) * (subspaceVanishing β i x / subspaceVanishing β i (β i) + 1) =
        subspaceVanishing β i x * (subspaceVanishing β i x + subspaceVanishing β i (β i)) := by
    field_simp
  rw [quotientMap, normalizedVanishing, normalizedVanishing, subspaceVanishing_succ_eq β i x,
    ← key]
  ring

/-- `q⁽ⁱ⁾` is additive in characteristic `2`. -/
theorem quotientMap_add (i : ℕ) (x y : L) :
    quotientMap β i (x + y) = quotientMap β i x + quotientMap β i y := by
  simp only [quotientMap]
  linear_combination (subspaceVanishing β i (β i) ^ 2 / subspaceVanishing β (i + 1) (β (i + 1)) *
    x * y) * (CharTwo.two_eq_zero : (2 : L) = 0)

omit [CharP L 2] in
/-- `q⁽ⁱ⁾(0) = 0`. -/
@[simp]
theorem quotientMap_zero (i : ℕ) : quotientMap β i 0 = 0 := by
  simp [quotientMap]

/-! ### Domain points and fibers -/

omit [CharP L 2] in
/-- A domain point at level `i` reads only the coordinates `k ≥ i`. -/
theorem domainPoint_congr {i n : ℕ} {v v' : Fin n → Fin 2} (h : ∀ k : Fin n, i ≤ k → v k = v' k) :
    domainPoint β i v = domainPoint β i v' :=
  Finset.sum_congr rfl fun k _ => by
    by_cases hk : i ≤ (k : ℕ)
    · rw [h k hk]
    · simp [hk]

/-- **`q⁽ⁱ⁾` drops the coordinate `i`**: it maps the point of `S⁽ⁱ⁾` with the coordinates
`(vᵢ, v_{i+1}, …)` to the point of `S⁽ⁱ⁺¹⁾` with the coordinates `(v_{i+1}, …)`, when
`Wᵢ(βᵢ) ≠ 0` ([DP24], Lemma 4.2 and Corollary 4.5). -/
theorem quotientMap_domainPoint {i n : ℕ} (hc : subspaceVanishing β i (β i) ≠ 0)
    (v : Fin n → Fin 2) :
    quotientMap β i (domainPoint β i v) = domainPoint β (i + 1) v := by
  let q : L →+ L := AddMonoidHom.mk' (quotientMap β i) (quotientMap_add β i)
  change q (domainPoint β i v) = _
  rw [domainPoint, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : (k : ℕ) = i
  · have hβk : β k = β i := by rw [hk]
    have hnot : ¬ (i + 1 ≤ (k : ℕ) ∧ v k = 1) := fun h => by omega
    simp only [hnot, ↓reduceIte]
    split_ifs
    · change quotientMap β i _ = 0
      rw [quotientMap_normalizedVanishing β hc, hβk, normalizedVanishing_succ_self]
    · exact quotientMap_zero β i
  · have hiff : (i ≤ (k : ℕ) ∧ v k = 1) ↔ (i + 1 ≤ (k : ℕ) ∧ v k = 1) := by omega
    simp only [hiff]
    split_ifs
    · exact quotientMap_normalizedVanishing β hc _
    · exact quotientMap_zero β i

omit [CharP L 2] in
/-- With no levels, `setBlock` changes nothing. -/
@[simp]
theorem setBlock_zero {n : ℕ} (v : Fin n → Fin 2) (i : ℕ) (u : Fin (2 ^ 0)) :
    setBlock v i 0 u = v := by
  funext k
  simp only [setBlock, Nat.add_zero, show ¬(i ≤ (k : ℕ) ∧ (k : ℕ) < i) by omega, ↓reduceIte]

omit [CharP L 2] in
/-- The fiber over `0` levels is the point itself. -/
@[simp]
theorem fiberPoint_zero {n : ℕ} (v : Fin n → Fin 2) (i : ℕ) (u : Fin (2 ^ 0)) :
    fiberPoint β v i 0 u = domainPoint β i v := by
  rw [fiberPoint, setBlock_zero]

omit [CharP L 2] in
/-- Above position `i`, the fiber point `2u` or `2u + 1` over `m + 1` levels from `i` has the
coordinates of the fiber point `u` over `m` levels from `i + 1`. -/
theorem setBlock_two_mul {n : ℕ} (v : Fin n → Fin 2) (i m : ℕ) (u : Fin (2 ^ m))
    (b : ℕ) (hb : b < 2) (hu : 2 * (u : ℕ) + b < 2 ^ (m + 1)) (k : Fin n) (hk : i + 1 ≤ k) :
    setBlock v i (m + 1) ⟨2 * u + b, hu⟩ k = setBlock v (i + 1) m u k := by
  simp only [setBlock]
  have hiff : (i ≤ (k : ℕ) ∧ (k : ℕ) < i + (m + 1)) ↔ (i + 1 ≤ (k : ℕ) ∧ (k : ℕ) < i + 1 + m) := by
    omega
  have hbit : (2 * (u : ℕ) + b).testBit (k - i) = (u : ℕ).testBit (k - (i + 1)) := by
    rw [show (k : ℕ) - i = k - (i + 1) + 1 by omega]
    interval_cases b
    · exact testBit_two_mul_succ _ _
    · exact testBit_two_mul_add_one_succ _ _
  simp only [hiff, hbit]

/-- **The fiber points `2u` and `2u + 1` lie over the fiber point `u`**: `q⁽ⁱ⁾` maps the point `2u`
of the fiber of `v` over `m + 1` levels from `i` to the point `u` of the fiber of `v` over `m`
levels from `i + 1`, when `Wᵢ(βᵢ) ≠ 0`. The same holds for `2u + 1`
(`quotientMap_fiberPoint_two_mul_add_one`). -/
theorem quotientMap_fiberPoint_two_mul {n i m : ℕ} (hc : subspaceVanishing β i (β i) ≠ 0)
    (v : Fin n → Fin 2) (u : Fin (2 ^ m)) (hu : 2 * (u : ℕ) + 0 < 2 ^ (m + 1)) :
    quotientMap β i (fiberPoint β v i (m + 1) ⟨2 * u + 0, hu⟩) = fiberPoint β v (i + 1) m u := by
  rw [fiberPoint, quotientMap_domainPoint β hc, fiberPoint]
  exact domainPoint_congr β fun k hk => setBlock_two_mul v i m u 0 (by omega) hu k hk

/-- The fiber point `2u + 1` lies over the fiber point `u`, as `2u` does
(`quotientMap_fiberPoint_two_mul`). -/
theorem quotientMap_fiberPoint_two_mul_add_one {n i m : ℕ}
    (hc : subspaceVanishing β i (β i) ≠ 0) (v : Fin n → Fin 2) (u : Fin (2 ^ m))
    (hu : 2 * (u : ℕ) + 1 < 2 ^ (m + 1)) :
    quotientMap β i (fiberPoint β v i (m + 1) ⟨2 * u + 1, hu⟩) = fiberPoint β v (i + 1) m u := by
  rw [fiberPoint, quotientMap_domainPoint β hc, fiberPoint]
  exact domainPoint_congr β fun k hk => setBlock_two_mul v i m u 1 (by omega) hu k hk

omit [CharP L 2] in
/-- **The two points of a fiber differ by `1`**: the fiber points `2u + 1` and `2u` over `m + 1`
levels from `i` differ only in the coordinate `i`, by `Ŵᵢ(βᵢ) = 1`, when `i < n` and
`Wᵢ(βᵢ) ≠ 0`. -/
theorem fiberPoint_two_mul_add_one_sub {n i m : ℕ} (hi : i < n)
    (hc : subspaceVanishing β i (β i) ≠ 0) (v : Fin n → Fin 2) (u : Fin (2 ^ m))
    (hu₀ : 2 * (u : ℕ) + 0 < 2 ^ (m + 1)) (hu₁ : 2 * (u : ℕ) + 1 < 2 ^ (m + 1)) :
    fiberPoint β v i (m + 1) ⟨2 * u + 1, hu₁⟩ - fiberPoint β v i (m + 1) ⟨2 * u + 0, hu₀⟩ = 1 := by
  rw [fiberPoint, fiberPoint, domainPoint, domainPoint, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨i, hi⟩]
  · simp only [setBlock, le_refl, true_and, Nat.sub_self, show i < i + (m + 1) by omega,
      ↓reduceIte, testBit_two_mul_zero, testBit_two_mul_add_one_zero, Nat.add_zero,
      Bool.false_eq_true, Fin.isValue, zero_ne_one, sub_zero]
    exact normalizedVanishing_self β hc
  · intro k _ hk
    have hk' : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
    have hsame :
        setBlock v i (m + 1) ⟨2 * u + 1, hu₁⟩ k = setBlock v i (m + 1) ⟨2 * u + 0, hu₀⟩ k := by
      simp only [setBlock]
      by_cases hblock : i ≤ (k : ℕ) ∧ (k : ℕ) < i + (m + 1)
      · have h₁ := testBit_two_mul_add_one_succ (u : ℕ) (k - i - 1)
        have h₀ := testBit_two_mul_succ (u : ℕ) (k - i - 1)
        rw [show k - i - 1 + 1 = (k : ℕ) - i by omega] at h₀ h₁
        simp only [hblock, and_self, ↓reduceIte, h₁, Nat.add_zero, h₀]
      · simp only [hblock, ↓reduceIte]
    rw [hsame, sub_self]
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [CharP L 2] in
/-- Bit `j < m` of the block of `v` from position `i` is the coordinate `i + j` of `v`, when the
block fits, `i + m ≤ n`. -/
theorem testBit_blockIndex {n : ℕ} (v : Fin n → Fin 2) (i : ℕ) :
    ∀ (m : ℕ) (hm : i + m ≤ n) (j : ℕ) (hj : j < m),
      (blockIndex v i m).testBit j = decide (v ⟨i + j, by omega⟩ = 1)
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, hm, j, hj => by
    have ih := testBit_blockIndex v i m (by omega)
    have hlt := blockIndex_lt v i m
    have hsucc : blockIndex v i (m + 1) =
        blockIndex v i m + (v ⟨i + m, by omega⟩ : ℕ) * 2 ^ m := by
      rw [blockIndex, Finset.sum_range_succ]
      simp only [show i + m < n by omega, ↓reduceDIte]
      rfl
    rw [hsucc]
    rcases Fin.exists_fin_two.mp ⟨v ⟨i + m, by omega⟩, rfl⟩ with h | h
    · rw [h, Fin.val_zero, zero_mul, Nat.add_zero]
      rcases Nat.lt_or_ge j m with hjm | hjm
      · exact ih j hjm
      · obtain rfl : j = m := by omega
        rw [Nat.testBit_lt_two_pow hlt, h]
        decide
    · rw [h, Fin.val_one, one_mul, Nat.add_comm]
      rcases Nat.lt_or_ge j m with hjm | hjm
      · rw [Nat.testBit_two_pow_add_gt hjm]
        exact ih j hjm
      · obtain rfl : j = m := by omega
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt, h]
        decide

omit [CharP L 2] in
/-- **The point of `v` in its own fiber**: the fiber point at `blockPos v i` is the point of `v`,
when the block fits, `i + m ≤ n`. -/
theorem fiberPoint_blockPos {n i m : ℕ} (hm : i + m ≤ n) (v : Fin n → Fin 2) :
    fiberPoint β v i m (blockPos v i) = domainPoint β i v := by
  rw [fiberPoint]
  congr 1
  funext k
  simp only [setBlock]
  by_cases hk : i ≤ (k : ℕ) ∧ (k : ℕ) < i + m
  · have hkk : (⟨i + (k - i), by omega⟩ : Fin n) = k := Fin.ext (by simp only; omega)
    have hbit : ((blockPos v i : Fin (2 ^ m)) : ℕ).testBit (k - i) = decide (v k = 1) := by
      rw [show ((blockPos v i : Fin (2 ^ m)) : ℕ) = blockIndex v i m from rfl,
        testBit_blockIndex v i m hm (k - i) (by omega), hkk]
    simp only [hk, and_self, ↓reduceIte, hbit]
    rcases Fin.exists_fin_two.mp ⟨v k, rfl⟩ with h | h <;> simp [h]
  · simp only [hk, ↓reduceIte]

/-! ### Folding honest words -/

omit [CharP L 2] in
/-- **`novelEval` is linear in the coefficients.** -/
theorem novelEval_linear (i m : ℕ) (c₁ c₂ : L) (a b : ℕ → L) (x : L) :
    novelEval β i m (fun j => c₁ * a j + c₂ * b j) x =
      c₁ * novelEval β i m a x + c₂ * novelEval β i m b x := by
  induction m generalizing i a b x with
  | zero => rfl
  | succ m ih =>
    simp only [novelEval]
    rw [ih (i + 1) (fun j => a (2 * j)) (fun j => b (2 * j)),
      ih (i + 1) (fun j => a (2 * j + 1)) (fun j => b (2 * j + 1))]
    ring

omit [CharP L 2] in
/-- **[DP24], Lemma 4.14, on one fiber.** Let `x₀` and `x₁` be two points with `x₁ - x₀ = 1` and
`q⁽ⁱ⁾(x₀) = q⁽ⁱ⁾(x₁) = y`. Folding the values of `P⁽ⁱ⁾ = ∑_j a_j X⁽ⁱ⁾_j` at `x₀` and `x₁` by `r`
gives the value at `y` of the polynomial `∑_j a'_j X⁽ⁱ⁺¹⁾_j` with the folded coefficients
`a' = foldStep r a`. -/
theorem foldFiber_novelEval {i m : ℕ} (r x₀ x₁ y : L) (a : ℕ → L) (hx : x₁ - x₀ = 1)
    (h₀ : quotientMap β i x₀ = y) (h₁ : quotientMap β i x₁ = y) :
    foldFiber r x₀ x₁ (novelEval β i (m + 1) a x₀) (novelEval β i (m + 1) a x₁) =
      novelEval β (i + 1) m (foldStep r a) y := by
  have hlin := novelEval_linear β (i + 1) m (1 - r) r (fun j => a (2 * j))
    (fun j => a (2 * j + 1)) y
  simp only [novelEval, h₀, h₁, foldFiber]
  rw [show foldStep r a = fun j => (1 - r) * a (2 * j) + r * a (2 * j + 1) from rfl, hlin]
  linear_combination ((1 - r) * novelEval β (i + 1) m (fun j => a (2 * j)) y +
    r * novelEval β (i + 1) m (fun j => a (2 * j + 1)) y) * hx

omit [CharP L 2] in
/-- Folding the coefficients by the first `i + 1` terms of a sequence is folding them by the
first `i` terms and then by term `i`. -/
theorem foldCoeffs_succ_prefix (ρ : ℕ → L) (a : ℕ → L) (i : ℕ) :
    foldCoeffs (i + 1) (fun j : Fin (i + 1) => ρ j) a =
      foldStep (ρ i) (foldCoeffs i (fun j : Fin i => ρ j) a) := by
  have h : (fun j : Fin (i + 1) => ρ j) = Fin.snoc (fun j : Fin i => ρ j) (ρ i) := by
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp
  rw [h, foldCoeffs_snoc]

/-- **The iterated fold of honest words**, [DP24], Lemma 4.14 iterated. Let `ρ` be the sequence of
challenges, and `P = ∑_j a_j X⁽ⁱ⁾_j` the polynomial with the coefficients `a` folded by the first
`i` challenges. Folding the values of `P` on the fiber of `v` over `m` levels from `i`, by the
challenges `ρ i, …, ρ (i + m - 1)` of these levels, gives the value at the point of `v` in
`S⁽ⁱ⁺ᵐ⁾` of the polynomial with the coefficients folded by the first `i + m` challenges.

The hypotheses: the field has characteristic `2`, the levels fit in the coordinates
(`i + m ≤ n`), and `Wⱼ(βⱼ) ≠ 0` at the levels `i ≤ j < i + m`. -/
theorem iteratedFold_novelEval {n : ℕ} (v : Fin n → Fin 2) (ρ a : ℕ → L) (M : ℕ) :
    ∀ (m i : ℕ), i + m ≤ n → (∀ j, i ≤ j → j < i + m → subspaceVanishing β j (β j) ≠ 0) →
      iteratedFold β v i (fun j : Fin m => ρ (i + j))
          (fun u => novelEval β i (M + m) (foldCoeffs i (fun j : Fin i => ρ j) a)
            (fiberPoint β v i m u)) =
        novelEval β (i + m) M (foldCoeffs (i + m) (fun j : Fin (i + m) => ρ j) a)
          (domainPoint β (i + m) v)
  | 0, i, _, _ => by
    simp only [iteratedFold, fiberPoint_zero]
    rfl
  | m + 1, i, hn, hc => by
    have hci : subspaceVanishing β i (β i) ≠ 0 := hc i le_rfl (by omega)
    have ih := iteratedFold_novelEval v ρ a M m (i + 1) (by omega)
      fun j hj hj' => hc j (by omega) (by omega)
    have htail : Fin.tail (fun j : Fin (m + 1) => ρ (i + j)) = fun j : Fin m => ρ (i + 1 + j) := by
      funext j
      simp only [Fin.tail, Fin.val_succ]
      congr 1
      omega
    simp only [iteratedFold]
    rw [htail]
    have hfold : (fun u : Fin (2 ^ m) =>
        foldFiber (ρ (i + ((0 : Fin (m + 1)) : ℕ)))
          (fiberPoint β v i (m + 1) ⟨2 * u, by have := u.isLt; rw [Nat.pow_succ]; omega⟩)
          (fiberPoint β v i (m + 1) ⟨2 * u + 1, by have := u.isLt; rw [Nat.pow_succ]; omega⟩)
          (novelEval β i (M + (m + 1)) (foldCoeffs i (fun j : Fin i => ρ j) a)
            (fiberPoint β v i (m + 1) ⟨2 * u, by have := u.isLt; rw [Nat.pow_succ]; omega⟩))
          (novelEval β i (M + (m + 1)) (foldCoeffs i (fun j : Fin i => ρ j) a)
            (fiberPoint β v i (m + 1) ⟨2 * u + 1, by have := u.isLt; rw [Nat.pow_succ]; omega⟩))) =
        fun u => novelEval β (i + 1) (M + m) (foldCoeffs (i + 1) (fun j : Fin (i + 1) => ρ j) a)
          (fiberPoint β v (i + 1) m u) := by
      funext u
      have hu₀ : 2 * (u : ℕ) + 0 < 2 ^ (m + 1) := by have := u.isLt; rw [Nat.pow_succ]; omega
      have hu₁ : 2 * (u : ℕ) + 1 < 2 ^ (m + 1) := by have := u.isLt; rw [Nat.pow_succ]; omega
      rw [foldCoeffs_succ_prefix, Fin.val_zero, Nat.add_zero]
      exact foldFiber_novelEval β (m := M + m) _ _ _ _ _
        (fiberPoint_two_mul_add_one_sub β (by omega) hci v u hu₀ hu₁)
        (quotientMap_fiberPoint_two_mul β hci v u hu₀)
        (quotientMap_fiberPoint_two_mul_add_one β hci v u hu₁)
    rw [hfold, ih, show i + 1 + m = i + (m + 1) by omega]

end Binius.BinaryBasefold.Choreo
