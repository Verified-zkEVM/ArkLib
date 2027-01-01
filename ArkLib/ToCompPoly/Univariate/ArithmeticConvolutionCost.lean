/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.ToCompPoly.Univariate.ArithmeticPolynomialCost
public import CompPoly.Univariate.Raw.Size

/-!
# Exact profiles of raw convolution

Each pair of stored coefficients occurs in one convolution window. Metadata counts one tick per
term, one per output coefficient, and one terminal tick. Canonical multiplication separately
charges the final trim.

Parts of this file were produced with Codex.
-/

@[expose] public section

namespace CompPoly.Arithmetic
open OracleComp OracleSpec

namespace Convolution

/-- List `(i, k - i)` for `len` consecutive left indices starting at `lo`. Subtraction
truncates at zero. In `window`, each index satisfies `i ≤ k`. -/
def terms (k lo len : ℕ) : List (ℕ × ℕ) :=
  (List.range' lo len).map fun i ↦ (i, k - i)

/-- At coefficient `k`, keep exactly those products whose two indices are in bounds. -/
def window (m n k : ℕ) : List (ℕ × ℕ) :=
  terms k (k + 1 - n) (min (k + 1) m - (k + 1 - n))

/-- Window `k` contains exactly the pairs of stored indices whose sum is `k`. -/
theorem mem_window_iff {m n k i j : ℕ} :
    (i, j) ∈ window m n k ↔ i < m ∧ j < n ∧ i + j = k := by
  simp only [window, terms, List.mem_map, List.mem_range', one_mul, Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨t, ht, rfl⟩, rfl, rfl⟩
    omega
  · intro h
    exact ⟨i, ⟨i - (k + 1 - n), by omega, by omega⟩, rfl, by omega⟩

/-- Keep the raw padding. An empty left array gives no entries. For nonempty left and
empty right arrays there are `m - 1` empty windows. -/
def windows (m n : ℕ) : List (List (ℕ × ℕ)) :=
  if m = 0 then [] else List.ofFn fun k : Fin (n + m - 1) ↦ window m n k

/-- A row visits each left index at most once and in increasing order. -/
theorem pairwise_window (m n k : ℕ) :
    (window m n k).Pairwise fun a b ↦ a.1 < b.1 := by
  rw [window, terms, List.pairwise_map]
  exact List.pairwise_lt_range' 1 Nat.zero_lt_one

/-- Each stored pair occurs exactly once across all the output windows, padding included. -/
theorem flatten_windows_perm (m n : ℕ) :
    (windows m n).flatten.Perm (List.range m ×ˢ List.range n) := by
  by_cases hm : m = 0
  · simp [windows, hm]
  rw [windows, ite_eq_right hm, List.ofFn_eq_map, ← List.flatMap_def]
  refine (List.perm_ext_iff_of_nodup (List.nodup_flatMap.mpr ⟨?_, ?_⟩)
    (List.nodup_range.product List.nodup_range)).mpr ?_
  · intro k _
    exact (pairwise_window m n k).imp fun h e ↦ h.ne (congrArg Prod.fst e)
  · apply (List.nodup_finRange _).imp
    rintro k k' h ⟨i, j⟩ h₁ h₂
    exact h (Fin.ext ((mem_window_iff.mp h₁).2.2.symm.trans (mem_window_iff.mp h₂).2.2))
  · rintro ⟨i, j⟩
    simp only [List.mem_flatMap, List.mem_finRange, true_and, mem_window_iff,
      List.mem_product, List.mem_range]
    constructor
    · rintro ⟨k, hi, hj, _⟩
      exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩
      exact ⟨⟨i + j, by omega⟩, hi, hj, rfl⟩

end Convolution

section Operations
variable {F : Type} [Zero F] [Add F] [Sub F] [Mul F] [Inv F] [DecidableEq F]

/-- Each term of a convolution window reads two coefficients and charges its multiply, add,
and control tick. -/
theorem profileArithmetic_convolutionEntry (p q : CPolynomial.Raw F) (k lo n : ℕ)
    (kind : ArithmeticCostKind) :
    (profileArithmetic (convolutionEntry p q k lo n)).2 kind =
      if kind = .coefficientRead then 2 * n
      else if kind = .add ∨ kind = .mul ∨ kind = .metadata then n else 0 := by
  induction n with
  | zero => simp [convolutionEntry]
  | succ n ih =>
    cases kind <;>
      simp [convolutionEntry, profileArithmetic_bind, profileArithmetic_map,
        arithmeticCost, ArithmeticOp.costKind, Nat.mul_succ] at ih ⊢ <;> omega

end Operations

section Semiring
variable {F : Type} [Semiring F] [Sub F] [Inv F] [DecidableEq F]

/-- Raw multiplication charges one addition, one multiplication, two reads and one tick per pair
of stored coefficients. Metadata also counts one tick per output position and one terminal tick. -/
theorem profileArithmetic_mulRaw (p q : CPolynomial.Raw F) :
    (profileArithmetic (mulRaw p q)).2 =
      fun kind ↦ if kind = .add ∨ kind = .mul then p.size * q.size
        else if kind = .coefficientRead then 2 * (p.size * q.size)
        else if kind = .metadata then
          p.size * q.size + (if p.size = 0 then 0 else q.size + p.size - 1) + 1
        else 0 := by
  funext kind
  by_cases hp : p.size = 0
  · cases kind <;> simp [mulRaw, hp, arithmeticCost, ArithmeticOp.costKind]
  have h : ((List.finRange (q.size + p.size - 1)).map
      (fun k ↦ min (k.val + 1) p.size - (k.val + 1 - q.size))).sum = p.size * q.size := by
    simpa only [Convolution.windows, ite_eq_right hp, List.ofFn_eq_map, List.length_flatten,
      List.map_map, Function.comp_def, Convolution.window, Convolution.terms, List.length_map,
      List.length_range', List.length_product, List.length_range] using
      (Convolution.flatten_windows_perm p.size q.size).length_eq
  cases kind <;>
    simp [mulRaw, hp, profileArithmetic_certifiedOfFn, profileArithmetic_convolutionEntry,
      List.sum_map_mul_left, h, Nat.add_assoc]

/-- A convolution with at most one left coefficient has linear primitive bounds. -/
theorem profileArithmetic_mulRaw_le_of_size_le_one (p q : CPolynomial.Raw F) (hp : p.size ≤ 1)
    (kind : ArithmeticCostKind) :
    (profileArithmetic (mulRaw p q)).2 kind ≤
      if kind = .add ∨ kind = .mul then q.size
      else if kind = .coefficientRead then 3 * q.size + 1
      else if kind = .metadata then 2 * q.size + 4 else 0 := by
  have hm := Nat.mul_le_mul_right q.size hp
  by_cases h0 : p.size = 0 <;> cases kind <;> simp [profileArithmetic_mulRaw, h0] <;> omega

/-- A convolution with at most two left coefficients has linear primitive bounds. -/
theorem profileArithmetic_mulRaw_le_of_size_le_two (p q : CPolynomial.Raw F) (hp : p.size ≤ 2)
    (kind : ArithmeticCostKind) :
    (profileArithmetic (mulRaw p q)).2 kind ≤
      if kind = .add then 2 * q.size + 1
      else if kind = .mul then 2 * q.size
      else if kind = .coefficientRead then 6 * q.size + 4
      else if kind = .metadata then 4 * q.size + 8 else 0 := by
  have hm := Nat.mul_le_mul_right q.size hp
  by_cases h0 : p.size = 0 <;> cases kind <;> simp [profileArithmetic_mulRaw, h0] <;> omega

end Semiring
end CompPoly.Arithmetic
