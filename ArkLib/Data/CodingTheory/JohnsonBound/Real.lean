/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: set-system bounds in `Finset`, the list bound for any code via `Code.agree`.
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Johnson.lean
-/
module

public import ArkLib.Data.CodingTheory.Basic.Distance
public import ArkLib.Data.Finset.PairwiseIntersection
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Johnson bound in real form

Let the ambient type have `n > 0` elements, and let `r, η ≥ 0`. Take a nonempty finite family
of sets, each with at least `(√r + η) n` elements, any two of which meet in at most `r n`
elements. Then the family has `|L|` members with

`|L| (2 η √r + η²) ≤ 1 - r`.

The family must be nonempty: the empty family meets both conditions, and `0 ≤ 1 - r` fails for
`r > 1`. For `r, η > 0` the bound gives `|L| ≤ 1 / (2 η √r)`, which also holds for the empty
family. The proof rounds the two thresholds to the integers `⌈(√r + η) n⌉₊` and `⌊r n⌋₊` and
applies the division-free incidence count `Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le`.

The first form holds at `r = 0`, where it reads `|L| η² ≤ 1`: sets of at least `η n` elements
that are pairwise disjoint. The second form needs `r > 0`, because `1 / 0 = 0` in Lean. No upper
bound on `η` is assumed. If `(√r + η) n > n`, no set is large enough, so the family is empty.

`Code.finset_card_le_johnson` applies the bound to codewords. If distinct codewords agree in at
most `D ≤ r n` coordinates, at most `1 / (2 η √r)` of them agree with a received word in at least
`(√r + η) n` coordinates. The alphabet and the code are arbitrary. For the exact integral bound
`⌊n max(A - D, 0) / (A² - n D)⌋` when `n D < A²`, see `Code.finset_card_le_pairwiseJohnson`.

## Main statements

* `Finset.card_mul_johnson_le_of_inter_card_le`: `|L| (2 η √r + η²) ≤ 1 - r` for a nonempty
  family, with `r, η ≥ 0`.
* `Finset.card_le_johnson_of_inter_card_le`: `|L| ≤ 1 / (2 η √r)`, with `r, η > 0`.
* `Code.finset_card_le_johnson`: the same bound for a finite family of codewords.

## References

* [Johnson, S. M., *A new upper bound for error-correcting codes*][Joh62]
-/

@[expose] public section

namespace Finset

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- **Johnson bound, real form, for a nonempty family.** Let the ambient type have `n > 0`
elements and let `r, η ≥ 0`. If every set `T b` with `b ∈ L` has at least `(√r + η) n` elements
and the sets of distinct members meet in at most `r n` elements, then
`|L| (2 η √r + η²) ≤ 1 - r`.

The statement covers `r = 0`, where it reads `|L| η² ≤ 1`. -/
theorem card_mul_johnson_le_of_inter_card_le (L : Finset β) (T : β → Finset ι) {r η : ℝ}
    (hn : 0 < Fintype.card ι) (hr : 0 ≤ r) (hη : 0 ≤ η) (hL : L.Nonempty)
    (hclose : ∀ b ∈ L, (√r + η) * Fintype.card ι ≤ (T b).card)
    (hpair : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → ((T b ∩ T b').card : ℝ) ≤ r * Fintype.card ι) :
    (L.card : ℝ) * (2 * η * √r + η ^ 2) ≤ 1 - r := by
  set n := Fintype.card ι
  set a := ⌈(√r + η) * n⌉₊
  set m := ⌊r * n⌋₊
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : ∀ b ∈ L, a ≤ (T b).card := fun b hb ↦ Nat.ceil_le.mpr (hclose b hb)
  have hcount : L.card * (a * a - n * m) ≤ n * (a - m) :=
    card_mul_sq_sub_card_mul_le_of_inter_card_le L T a m ha
      fun b hb b' hb' hne ↦ Nat.le_floor (hpair b hb b' hb' hne)
  have hL1 : (1 : ℝ) ≤ L.card := by exact_mod_cast card_pos.mpr hL
  obtain ⟨b, hb⟩ := hL
  have han : a ≤ n := (ha b hb).trans (card_le_univ _)
  have hanR : (a : ℝ) ≤ n := by exact_mod_cast han
  have hm : (m : ℝ) ≤ r * n := Nat.floor_le (mul_nonneg hr hnR.le)
  have hsq : (r + (2 * η * √r + η ^ 2)) * n ^ 2 ≤ (a : ℝ) ^ 2 := by
    rw [show r + (2 * η * √r + η ^ 2) = (√r + η) ^ 2 by
      rw [add_sq, Real.sq_sqrt hr]; ring, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) 2
  -- Both subtractions in the incidence count are exact, since n m ≤ a² ≤ n a.
  have hnma : n * m ≤ a * a := by
    have hgap : (0 : ℝ) ≤ (2 * η * √r + η ^ 2) * n ^ 2 := by positivity
    have : (n : ℝ) * m ≤ a * a := by
      linarith only [mul_le_mul_of_nonneg_left hm hnR.le, hsq, hgap]
    exact_mod_cast this
  have hma : m ≤ a :=
    Nat.le_of_mul_le_mul_left (hnma.trans (Nat.mul_le_mul_right a han)) hn
  have hreal : (L.card : ℝ) * (a * a - n * m) ≤ n * (a - m) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcount
    push_cast [Nat.cast_sub hnma, Nat.cast_sub hma] at h
    exact h
  -- The coefficient of m after rearranging is (|L| - 1) n, which is nonnegative.
  have hupper : (L.card : ℝ) * a ^ 2 ≤ n * a + (L.card - 1) * n * (r * n) := by
    have hmul := mul_le_mul_of_nonneg_left hm (mul_nonneg (sub_nonneg.mpr hL1) hnR.le)
    linarith only [hreal, hmul]
  apply le_of_mul_le_mul_right _ (pow_pos hnR 2)
  linarith only [hupper, mul_le_mul_of_nonneg_left hanR hnR.le,
    mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) L.card)]

/-- **Johnson bound, real form.** Let the ambient type have `n > 0` elements and let
`r, η > 0`. If every set `T b` with `b ∈ L` has at least `(√r + η) n` elements and the sets of
distinct members meet in at most `r n` elements, then `|L| ≤ 1 / (2 η √r)`.

The family may be empty. -/
theorem card_le_johnson_of_inter_card_le (L : Finset β) (T : β → Finset ι) {r η : ℝ}
    (hn : 0 < Fintype.card ι) (hr : 0 < r) (hη : 0 < η)
    (hclose : ∀ b ∈ L, (√r + η) * Fintype.card ι ≤ (T b).card)
    (hpair : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → ((T b ∩ T b').card : ℝ) ≤ r * Fintype.card ι) :
    (L.card : ℝ) ≤ 1 / (2 * η * √r) := by
  rw [le_div_iff₀ (by positivity : 0 < 2 * η * √r)]
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp
  · have h := card_mul_johnson_le_of_inter_card_le L T hn hr.le hη.le hL hclose hpair
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg η))
      (Nat.cast_nonneg L.card)).trans (h.trans (sub_le_self _ hr.le))

end Finset

namespace Code

/-- **Johnson bound for a finite family of codewords.** Let the code `C` have `n > 0`
coordinates, and let distinct codewords agree in at most `D` coordinates, where `D ≤ r n` and
`r, η > 0`. If every member of `T` is a codeword that agrees with `received` in at least
`A ≥ (√r + η) n` coordinates, then `|T| ≤ 1 / (2 η √r)`.

The alphabet and the code may be infinite. -/
theorem finset_card_le_johnson {ι alphabet : Type*} [Fintype ι] [DecidableEq alphabet]
    (C : Set (ι → alphabet)) (received : ι → alphabet) (D A : ℕ) {r η : ℝ}
    (hn : 0 < Fintype.card ι) (hr : 0 < r) (hη : 0 < η)
    (hD : (D : ℝ) ≤ r * Fintype.card ι)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → agree c c' ≤ D)
    (hA : (√r + η) * Fintype.card ι ≤ A)
    (T : Finset (ι → alphabet)) (hT : ∀ c ∈ T, c ∈ C ∧ A ≤ agree c received) :
    (T.card : ℝ) ≤ 1 / (2 * η * √r) := by
  classical
  let S (c : ι → alphabet) := Finset.univ.filter fun i ↦ c i = received i
  apply Finset.card_le_johnson_of_inter_card_le T S hn hr hη
  · intro c hc
    exact hA.trans (Nat.cast_le.mpr (hT c hc).2)
  · intro c hc c' hc' hne
    refine le_trans (Nat.cast_le.mpr ?_) hD
    refine le_trans (Finset.card_le_card ?_) (hpair c (hT c hc).1 c' (hT c' hc').1 hne)
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm⟩

end Code
