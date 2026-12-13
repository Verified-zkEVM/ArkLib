/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: column-first interleaved words, agreement by `Code.agree`, codes as sets.
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Interleaved.lean
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Johnson.lean
-/
module

public import ArkLib.Data.CodingTheory.InterleavedCode
public import ArkLib.Data.CodingTheory.JohnsonBound.Real
public import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius

/-!
# Agreement lists of interleaved codes

An interleaved word `O : InterleavedWord A κ ι` is a matrix with one column `O i : κ → A` for
each coordinate `i` and one row for each `k : κ`. It is a word over the alphabet `κ → A`, so
`Code.agree U O` counts the coordinates where every row of `U` agrees with the same row of `O`.
Agreeing in at least `a` coordinates is the same as agreeing row by row on a common set of at
least `a` coordinates (`Code.le_agree_iff_exists_rowwise`).

`Code.interleavedAgreementList C a O` is the finite set of interleaved codewords of a code `C`
that agree with `O` in at least `a` coordinates. The threshold is closed: a codeword with exactly
`a` agreements is in the list. For `n > 0` coordinates and a real radius `γ`, the list at
threshold `⌈(1 - γ) n⌉₊` is the closed ball of relative radius `γ` around `O`
(`Code.mem_interleavedAgreementList_ceil_iff`). The ball `Code.relHammingBallInterleavedCode`
uses strict distance and excludes its boundary.

Let `n > 0` and `r, η > 0`. If distinct interleaved codewords agree in at most `D ≤ r n`
coordinates and `a ≥ (√r + η) n`, the list has at most `1 / (2 η √r)` members
(`Code.card_interleavedAgreementList_le_johnson`). This is the real Johnson bound
`Code.finset_card_le_johnson` of `ArkLib.Data.CodingTheory.JohnsonBound.Real`, applied to the
interleaved code.
The Reed–Solomon instance is in
`ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.InterleavedJohnson`.

The list is noncomputable, because membership in an arbitrary code `C` is not decidable.

## Main definitions

* `Code.interleavedAgreementList C a O`: the interleaved codewords of `C` with at least `a`
  agreements with `O`.

## Main statements

* `Code.mem_interleavedAgreementList` and `Code.mem_interleavedAgreementList_iff_exists`:
  membership through the agreement count and through a common agreement set.
* `Code.interleavedAgreementList_subset_of_le`: the list at a higher threshold is a subset of
  the list at a lower threshold.
* `Code.interleavedAgreementList_eq_empty_of_card_lt`: the list is empty above `n`.
* `Code.mem_interleavedAgreementList_ceil_iff`: the list at threshold `⌈(1 - γ) n⌉₊` is the
  closed ball of relative radius `γ`.
* `Code.agree_le_of_mem_interleavedCodeSet`: interleaving keeps the pairwise agreement bound of
  the base code.
* `Code.card_interleavedAgreementList_le_johnson`: the Johnson bound for the list.

## References

* [Johnson, S. M., *A new upper bound for error-correcting codes*][Joh62]
-/

@[expose] public section

namespace Code

section Agreement

variable {ι κ A : Type*} [Fintype ι] [Fintype κ] [DecidableEq A]

/-- **Agreement on a common set.** The interleaved words `U` and `O` agree in at least `a`
coordinates exactly when some set of at least `a` coordinates carries agreement in every row. -/
theorem le_agree_iff_exists_rowwise {U O : InterleavedWord A κ ι} {a : ℕ} :
    a ≤ agree U O ↔ ∃ S : Finset ι, a ≤ S.card ∧ ∀ i ∈ S, ∀ k, U i k = O i k := by
  let : DecidablePred (fun i ↦ U i = O i) := fun i ↦ Fintype.decidablePiFintype (U i) (O i)
  constructor
  · intro h
    refine ⟨Finset.univ.filter fun i ↦ U i = O i, h, ?_⟩
    exact fun i hi ↦ congrFun (Finset.mem_filter.mp hi).2
  · rintro ⟨S, hS, h⟩
    refine hS.trans (Finset.card_le_card ?_)
    exact fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext (h i hi)⟩

/-- **Interleaving keeps the pairwise agreement bound.** If distinct codewords of `C` agree in at
most `D` coordinates, so do distinct interleaved codewords of `C`. -/
theorem agree_le_of_mem_interleavedCodeSet {C : Set (ι → A)} {D : ℕ}
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → agree c c' ≤ D) {U V : InterleavedWord A κ ι}
    (hU : U ∈ interleavedCodeSet C) (hV : V ∈ interleavedCodeSet C) (hne : U ≠ V) :
    agree U V ≤ D := by
  obtain ⟨k, hk⟩ : ∃ k, U.transpose k ≠ V.transpose k := by
    by_contra! heq
    exact hne (Matrix.ext fun i k ↦ congrFun (heq k) i)
  obtain ⟨S, hS, h⟩ := le_agree_iff_exists_rowwise.mp (le_refl (agree U V))
  refine hS.trans ((Finset.card_le_card ?_).trans (hpair _ (hU k) _ (hV k) hk))
  exact fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi k⟩

end Agreement

section List

variable {ι κ A : Type*} [Fintype ι] [Fintype κ] [Fintype A] [DecidableEq A]

open Classical in
/-- **The agreement list** of the interleaved word `O` at threshold `a`: the interleaved
codewords of `C` that agree with `O` in at least `a` coordinates.

It is noncomputable, because membership in an arbitrary code `C` is not decidable. -/
noncomputable def interleavedAgreementList (C : Set (ι → A)) (a : ℕ)
    (O : InterleavedWord A κ ι) : Finset (InterleavedWord A κ ι) :=
  Finset.univ.filter fun U ↦ U ∈ interleavedCodeSet C ∧ a ≤ agree U O

/-- A member of the list is an interleaved codeword with at least `a` agreements. -/
@[simp]
theorem mem_interleavedAgreementList (C : Set (ι → A)) (a : ℕ) (O U : InterleavedWord A κ ι) :
    U ∈ interleavedAgreementList C a O ↔ U ∈ interleavedCodeSet C ∧ a ≤ agree U O := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ U))

/-- A member of the list is an interleaved codeword that agrees with `O` in every row on a common
set of at least `a` coordinates. -/
theorem mem_interleavedAgreementList_iff_exists (C : Set (ι → A)) (a : ℕ)
    (O U : InterleavedWord A κ ι) :
    U ∈ interleavedAgreementList C a O ↔
      U ∈ interleavedCodeSet C ∧ ∃ S : Finset ι, a ≤ S.card ∧ ∀ i ∈ S, ∀ k, U i k = O i k := by
  rw [mem_interleavedAgreementList, le_agree_iff_exists_rowwise]

/-- The list at a higher threshold is a subset of the list at a lower threshold. -/
theorem interleavedAgreementList_subset_of_le (C : Set (ι → A)) {a a' : ℕ} (h : a ≤ a')
    (O : InterleavedWord A κ ι) :
    interleavedAgreementList C a' O ⊆ interleavedAgreementList C a O := by
  intro U hU
  obtain ⟨hC, ha⟩ := (mem_interleavedAgreementList C a' O U).mp hU
  exact (mem_interleavedAgreementList C a O U).mpr ⟨hC, h.trans ha⟩

/-- Above the number `n` of coordinates the list is empty. -/
theorem interleavedAgreementList_eq_empty_of_card_lt (C : Set (ι → A)) {a : ℕ}
    (h : Fintype.card ι < a) (O : InterleavedWord A κ ι) :
    interleavedAgreementList C a O = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro U hU
  exact h.not_ge (((mem_interleavedAgreementList C a O U).mp hU).2.trans agree_le_card)

/-- **The list at a relative radius.** For `n > 0` coordinates and a real `γ`, the list at
threshold `⌈(1 - γ) n⌉₊` consists of the interleaved codewords within relative distance at most
`γ` of `O`. Distance exactly `γ` is allowed. -/
theorem mem_interleavedAgreementList_ceil_iff (C : Set (ι → A)) (hn : 0 < Fintype.card ι)
    (γ : ℝ) (O U : InterleavedWord A κ ι) :
    U ∈ interleavedAgreementList C ⌈(1 - γ) * Fintype.card ι⌉₊ O ↔
      U ∈ interleavedCodeSet C ∧ (δᵣ(O, U) : ℝ) ≤ γ := by
  have hnR : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mem_interleavedAgreementList, Nat.ceil_le]
  have h := relHammingDist_le_one_sub_div_iff hn (c := U) (y := O)
    (x := (1 - γ) * Fintype.card ι)
  rw [mul_div_cancel_right₀ _ hnR, sub_sub_cancel] at h
  exact and_congr_right' h.symm

/-- **Johnson bound for interleaved agreement lists.** Let there be `n > 0` coordinates and let
`r, η > 0`. If distinct interleaved codewords of `C` agree in at most `D ≤ r n` coordinates and
the threshold is `a ≥ (√r + η) n`, then the list of every interleaved word has at most
`1 / (2 η √r)` members.

`Code.agree_le_of_mem_interleavedCodeSet` supplies the agreement hypothesis from the base code. -/
theorem card_interleavedAgreementList_le_johnson (C : Set (ι → A)) (D a : ℕ) {r η : ℝ}
    (hn : 0 < Fintype.card ι) (hr : 0 < r) (hη : 0 < η)
    (hD : (D : ℝ) ≤ r * Fintype.card ι)
    (hpair : ∀ U ∈ interleavedCodeSet (κ := κ) C, ∀ V ∈ interleavedCodeSet (κ := κ) C, U ≠ V →
      agree U V ≤ D)
    (ha : (√r + η) * Fintype.card ι ≤ a) (O : InterleavedWord A κ ι) :
    ((interleavedAgreementList C a O).card : ℝ) ≤ 1 / (2 * η * √r) := by
  exact finset_card_le_johnson (interleavedCodeSet C) O D a hn hr hη hD hpair ha _
    fun U hU ↦ (mem_interleavedAgreementList C a O U).mp hU

end List

end Code
