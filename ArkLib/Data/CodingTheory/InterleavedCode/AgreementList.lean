/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: column-first `Code.InterleavedWord`s, agreement counted by `Code.agree`,
codes given as sets, and the list bound restated through `Code.finset_card_le_johnson`.
Source: leanVM (https://github.com/leanEthereum/leanVM), commit
273ee9794677b73d2051d8882ae478e30afbd937, files
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Interleaved.lean and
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

If distinct interleaved codewords agree in at most `D ≤ r n` coordinates and `a ≥ (√r + η) n`,
the list has at most `1 / (2 η √r)` members (`Code.card_interleavedAgreementList_le_johnson`).
The Reed–Solomon instance is in
`ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.InterleavedJohnson`.

The list is noncomputable, because membership in an arbitrary code `C` is not decidable.

## Main definitions

* `Code.interleavedAgreementList C a O`: the interleaved codewords of `C` with at least `a`
  agreements with `O`.

## Main statements

* `Code.mem_interleavedAgreementList` and `Code.mem_interleavedAgreementList_iff_exists`:
  membership through the agreement count and through a common agreement set.
* `Code.interleavedAgreementList_subset_of_le`: the list shrinks as the threshold grows.
* `Code.interleavedAgreementList_eq_empty_of_card_lt`: the list is empty above `n`.
* `Code.mem_interleavedAgreementList_ceil_iff`: the list at threshold `⌈(1 - γ) n⌉₊` is the
  closed ball of relative radius `γ`.
* `Code.agree_le_of_mem_interleavedCodeSet`: interleaving keeps the pairwise agreement bound of
  the base code.
* `Code.card_interleavedAgreementList_le_johnson`: the Johnson bound for the list.
-/

@[expose] public section

namespace Code

section Agreement

variable {ι κ A : Type*} [Fintype ι] [Fintype κ] [DecidableEq A]

/-- **Agreement on a common set.** The interleaved words `U` and `O` agree in at least `a`
coordinates exactly when some set of at least `a` coordinates carries agreement in every row. -/
theorem le_agree_iff_exists_rowwise {U O : InterleavedWord A κ ι} {a : ℕ} :
    a ≤ agree U O ↔ ∃ S : Finset ι, a ≤ S.card ∧ ∀ i ∈ S, ∀ k, U i k = O i k := by
  sorry

/-- **Interleaving keeps the pairwise agreement bound.** If distinct codewords of `C` agree in at
most `D` coordinates, so do distinct interleaved codewords of `C`: two distinct interleaved
codewords differ in some row, and they agree at most where that row does. -/
theorem agree_le_of_mem_interleavedCodeSet {C : Set (ι → A)} {D : ℕ}
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → agree c c' ≤ D) {U V : InterleavedWord A κ ι}
    (hU : U ∈ interleavedCodeSet C) (hV : V ∈ interleavedCodeSet C) (hne : U ≠ V) :
    agree U V ≤ D := by
  sorry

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
  sorry

/-- A member of the list is an interleaved codeword that agrees with `O` in every row on a common
set of at least `a` coordinates. -/
theorem mem_interleavedAgreementList_iff_exists (C : Set (ι → A)) (a : ℕ)
    (O U : InterleavedWord A κ ι) :
    U ∈ interleavedAgreementList C a O ↔
      U ∈ interleavedCodeSet C ∧ ∃ S : Finset ι, a ≤ S.card ∧ ∀ i ∈ S, ∀ k, U i k = O i k := by
  sorry

/-- A larger threshold gives a smaller list. -/
theorem interleavedAgreementList_subset_of_le (C : Set (ι → A)) {a a' : ℕ} (h : a ≤ a')
    (O : InterleavedWord A κ ι) :
    interleavedAgreementList C a' O ⊆ interleavedAgreementList C a O := by
  sorry

/-- Above the number `n` of coordinates the list is empty. -/
theorem interleavedAgreementList_eq_empty_of_card_lt (C : Set (ι → A)) {a : ℕ}
    (h : Fintype.card ι < a) (O : InterleavedWord A κ ι) :
    interleavedAgreementList C a O = ∅ := by
  sorry

/-- **The list at a relative radius.** For `n > 0` coordinates and a real `γ`, the list at
threshold `⌈(1 - γ) n⌉₊` consists of the interleaved codewords within relative distance at most
`γ` of `O`. Distance exactly `γ` is allowed. -/
theorem mem_interleavedAgreementList_ceil_iff (C : Set (ι → A)) (hn : 0 < Fintype.card ι)
    (γ : ℝ) (O U : InterleavedWord A κ ι) :
    U ∈ interleavedAgreementList C ⌈(1 - γ) * Fintype.card ι⌉₊ O ↔
      U ∈ interleavedCodeSet C ∧ (δᵣ(O, U) : ℝ) ≤ γ := by
  sorry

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
  sorry

end List

end Code
