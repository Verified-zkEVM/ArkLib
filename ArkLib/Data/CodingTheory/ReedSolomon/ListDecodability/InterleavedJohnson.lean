/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: column-first `Code.InterleavedWord`s and `Code.interleavedAgreementList`,
uniqueness stated through `Code.agree`, and namespace `ReedSolomon`.
Source: leanVM (https://github.com/leanEthereum/leanVM), commit
273ee9794677b73d2051d8882ae478e30afbd937, files
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Interleaved.lean and
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Johnson.lean
-/
module

public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
public import ArkLib.Data.CodingTheory.InterleavedCode.AgreementList
public import ArkLib.Data.CodingTheory.ReedSolomon

/-!
# The Johnson bound for interleaved Reed–Solomon codes

Consider the Reed–Solomon code `ReedSolomon.code domain (D + 1)` of polynomials of degree at most
`D` on `n` points, and its interleaving with rows indexed by `κ`. Two distinct codewords agree in
at most `D` coordinates, so the reduced rate `ρ₋ = D / n` (`HiddenDerivative.johnsonRhoMinus`)
bounds their relative agreement. The Johnson bound then says that for `η > 0`, at most
`1 / (2 η √ρ₋)` interleaved codewords agree with a fixed interleaved word in every row on a common
set of at least `(√ρ₋ + η) n` coordinates.

`ReedSolomon.card_interleavedAgreementList_johnsonAgreement_le` states this at the threshold
`⌈HiddenDerivative.johnsonAgreement n D η * n⌉₊`, which corresponds to the relative radius
`1 - √ρ₋ - η`. The words are column-first, as in `Code.InterleavedWord`, and the row type is an
arbitrary finite type.

No upper bound on `η` is assumed. Beyond `η = 1 - √ρ₋` the threshold exceeds `n`, so the list is
empty. The rate `(D + 1) / n` of the code would also be a valid choice of `r`, but it gives a
weaker bound. The degree must be positive (`0 < D`): at `ρ₋ = 0` the expression `1 / (2 η √ρ₋)` is
`0` in Lean. For `D = 0` use `Finset.card_mul_johnson_le_of_inter_card_le` with `r = 0`.

## Main statements

* `ReedSolomon.eq_of_mem_interleavedCodeSet_of_agree`: two interleaved codewords of degree below
  `k` that agree in every row on `k` coordinates are equal. The coordinate type may be infinite.
* `ReedSolomon.agree_lt_of_mem_interleavedCodeSet`: distinct interleaved codewords of degree
  below `k` agree in fewer than `k` coordinates.
* `ReedSolomon.card_interleavedAgreementList_code_le_johnson`: the bound `1 / (2 η √ρ₋)` at any
  threshold `a ≥ (√ρ₋ + η) n`.
* `ReedSolomon.card_interleavedAgreementList_johnsonAgreement_le`: the same bound at the threshold
  `⌈johnsonAgreement n D η * n⌉₊` over `Fin n`.

## References

* [Joh62]
-/

@[expose] public section

namespace ReedSolomon

open Code

section Uniqueness

variable {F : Type*} [Field F] {ι κ : Type*}

/-- **Interleaved uniqueness.** Two interleaved codewords of the Reed–Solomon code of degree
below `k` that agree in every row on a set of at least `k` coordinates are equal.

The coordinate type need not be finite. -/
theorem eq_of_mem_interleavedCodeSet_of_agree (domain : ι ↪ F) {k : ℕ}
    {U V : InterleavedWord F κ ι} (hU : U ∈ interleavedCodeSet (code domain k : Set (ι → F)))
    (hV : V ∈ interleavedCodeSet (code domain k : Set (ι → F))) (S : Finset ι)
    (hS : k ≤ S.card) (h : ∀ i ∈ S, ∀ r, U i r = V i r) : U = V := by
  ext i r
  obtain ⟨P, hP, hPU⟩ := mem_code_iff_eval.mp (hU r)
  obtain ⟨Q, hQ, hQV⟩ := mem_code_iff_eval.mp (hV r)
  have hk : (k : WithBot ℕ) ≤ S.card := by exact_mod_cast hS
  have hPQ : P = Q :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq S domain.injective.injOn
      (hP.trans_le hk) (hQ.trans_le hk) fun j hj ↦ by
        rw [hPU, hQV]
        exact h j hj r
  exact (hPU i).symm.trans (hPQ ▸ hQV i)

/-- **Distinct interleaved codewords agree in fewer than `k` coordinates**, for the Reed–Solomon
code of degree below `k`. -/
theorem agree_lt_of_mem_interleavedCodeSet [Fintype ι] [Fintype κ] [DecidableEq F]
    (domain : ι ↪ F) {k : ℕ} {U V : InterleavedWord F κ ι}
    (hU : U ∈ interleavedCodeSet (code domain k : Set (ι → F)))
    (hV : V ∈ interleavedCodeSet (code domain k : Set (ι → F))) (hne : U ≠ V) :
    agree U V < k := by
  apply lt_of_not_ge
  intro hk
  obtain ⟨S, hS, h⟩ := le_agree_iff_exists_rowwise.mp hk
  exact hne (eq_of_mem_interleavedCodeSet_of_agree domain hU hV S hS h)

end Uniqueness

section Johnson

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Johnson bound for interleaved Reed–Solomon codes.** Take the code of polynomials of degree
at most `D ≥ 1` on `n > 0` points, with reduced rate `ρ₋ = D / n`, and let `η > 0`. If the
threshold is `a ≥ (√ρ₋ + η) n`, every interleaved word has at most `1 / (2 η √ρ₋)` interleaved
codewords that agree with it in at least `a` coordinates. -/
theorem card_interleavedAgreementList_code_le_johnson (domain : ι ↪ F) {D a : ℕ} {η : ℝ}
    (hD : 0 < D) (hn : 0 < Fintype.card ι) (hη : 0 < η)
    (ha : (√((D : ℝ) / Fintype.card ι) + η) * Fintype.card ι ≤ a)
    (O : InterleavedWord F κ ι) :
    ((interleavedAgreementList (code domain (D + 1) : Set (ι → F)) a O).card : ℝ) ≤
      1 / (2 * η * √((D : ℝ) / Fintype.card ι)) := by
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  refine card_interleavedAgreementList_le_johnson _ D a hn (by positivity) hη ?_ ?_ ha O
  · rw [div_mul_cancel₀ _ hnR.ne']
  · intro U hU V hV hne
    exact Nat.lt_succ_iff.mp (agree_lt_of_mem_interleavedCodeSet domain hU hV hne)

/-- **Johnson bound at the threshold `⌈johnsonAgreement n D η * n⌉₊`.** For the Reed–Solomon code
of polynomials of degree at most `D ≥ 1` on `n > 0` points and `η > 0`, every interleaved word
has at most `1 / (2 η √(johnsonRhoMinus n D))` interleaved codewords that agree with it in at
least `⌈johnsonAgreement n D η * n⌉₊` coordinates. -/
theorem card_interleavedAgreementList_johnsonAgreement_le {n : ℕ} (domain : Fin n ↪ F) {D : ℕ}
    {η : ℝ} (hD : 0 < D) (hn : 0 < n) (hη : 0 < η) (O : InterleavedWord F κ (Fin n)) :
    ((interleavedAgreementList (code domain (D + 1) : Set (Fin n → F))
        ⌈HiddenDerivative.johnsonAgreement n D η * n⌉₊ O).card : ℝ) ≤
      1 / (2 * η * √(HiddenDerivative.johnsonRhoMinus n D)) := by
  have h := card_interleavedAgreementList_code_le_johnson domain hD (by simpa using hn) hη
    (a := ⌈HiddenDerivative.johnsonAgreement n D η * n⌉₊) (by
      simpa [HiddenDerivative.johnsonAgreement, HiddenDerivative.johnsonRhoMinus] using
        Nat.le_ceil (HiddenDerivative.johnsonAgreement n D η * n)) O
  simpa [HiddenDerivative.johnsonRhoMinus] using h

end Johnson

end ReedSolomon
