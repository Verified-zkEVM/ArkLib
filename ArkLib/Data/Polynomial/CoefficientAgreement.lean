/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: namespace `Polynomial`, finite domains, counts through `Polynomial.ofFn`
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Counting.lean
-/
module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.Fintype.Card
import ArkLib.Data.Polynomial.PointCollision
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Agreement of polynomials given by coefficient vectors

A vector `c : Fin J → R` is the coefficient vector of the polynomial
`Polynomial.ofFn J c = ∑ i, c i X ^ i`, of degree less than `J`. Over a finite integral domain `R`
this file counts the points at which such polynomials vanish or agree. These are the counts behind
the batching and folding steps of a round-by-round soundness analysis such as WHIR's.

* **Batching.** A discrepancy vector `d : Fin J → R` that is not identically zero gives a nonzero
  polynomial of degree less than `J`, so the power batch `∑ t, d t * λ ^ t` vanishes at no more than
  `J - 1` challenges `λ`.
* **Folding.** Two distinct coefficient vectors of length `d + 1` give distinct polynomials of
  degree at most `d`, which agree at no more than `d` points. A Sum-check round message of degree
  two is written in Horner form `c₀ + x (c₁ + x c₂)`. Two distinct such messages agree at no more
  than `2` points.

The counts need no sampling instance on `R`. The probability form of the batching count for a
sampled challenge is `CoreDefinitions.prob_dotProduct_powerBatchGenerator_eq_zero_le` in
`ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading`.

## Main statements

* `Polynomial.eval_ofFn`: `Polynomial.ofFn J c` evaluates to `∑ i, c i * x ^ i`.
* `Polynomial.card_powerBatch_eq_zero_le`: a nonzero discrepancy vector of length `J` has a
  vanishing power batch at no more than `J - 1` challenges.
* `Polynomial.card_polyEval_eq_le`: two distinct coefficient vectors of length `d + 1` agree as
  polynomials at no more than `d` points.
* `Polynomial.card_quadratic_eq_le`: two distinct quadratics in Horner form agree at no more than
  `2` points.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/Counting.lean` at commit `273ee9794`,
  the source of these counts.
-/

@[expose] public section

namespace Polynomial

open Finset

section Semiring

variable {R : Type*} [Semiring R] [DecidableEq R]

/-- The polynomial with coefficient vector `c` evaluates at `x` to `∑ i, c i * x ^ i`. -/
theorem eval_ofFn {J : ℕ} (c : Fin J → R) (x : R) :
    (ofFn J c).eval x = ∑ i : Fin J, c i * x ^ (i : ℕ) := by
  simp only [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]

end Semiring

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [Fintype R] [DecidableEq R]

/-- **Batching count.** Over a finite integral domain `R`, a discrepancy vector `d : Fin J → R` that
is not identically zero has `∑ t, d t * λ ^ t = 0` at no more than `J - 1` values of `λ`. -/
theorem card_powerBatch_eq_zero_le {J : ℕ} (d : Fin J → R) (h : ∃ t, d t ≠ 0) :
    (univ.filter fun l : R ↦ ∑ t : Fin J, d t * l ^ (t : ℕ) = 0).card ≤ J - 1 := by
  obtain ⟨t, ht⟩ := h
  have hne : ofFn J d ≠ 0 := by
    intro heq
    have hc := ofFn_coeff_eq_val_of_lt d t.isLt
    rw [heq, coeff_zero] at hc
    exact ht hc.symm
  have hd := Nat.le_pred_of_lt (ofFn_natDegree_lt (Nat.zero_lt_of_lt t.isLt) d)
  refine card_le_of_eval_eq hne hd (by simp) _ fun x hx ↦ ?_
  rw [eval_ofFn, eval_zero]
  exact (mem_filter.mp hx).2

/-- **Low-degree agreement count.** Over a finite integral domain `R`, two distinct coefficient
vectors `c ≠ c'` of length `d + 1` give polynomials `∑ i, c i X ^ i` and `∑ i, c' i X ^ i` that
agree at no more than `d` points. -/
theorem card_polyEval_eq_le {d : ℕ} (c c' : Fin (d + 1) → R) (hne : c ≠ c') :
    (univ.filter fun x : R ↦ ∑ i : Fin (d + 1), c i * x ^ (i : ℕ) =
        ∑ i : Fin (d + 1), c' i * x ^ (i : ℕ)).card ≤ d := by
  have hdeg (v : Fin (d + 1) → R) : (ofFn (d + 1) v).natDegree ≤ d :=
    Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos d) v)
  refine card_le_of_eval_eq ((injective_ofFn _).ne hne) (hdeg c) (hdeg c') _ fun x hx ↦ ?_
  rw [eval_ofFn, eval_ofFn]
  exact (mem_filter.mp hx).2

/-- **Quadratic agreement count.** Over a finite integral domain `R`, two distinct polynomials of
degree at most `2`, given by their coefficient vectors `c ≠ c'` in Horner form `c₀ + x (c₁ + x c₂)`,
agree at no more than `2` points. -/
theorem card_quadratic_eq_le (c c' : Fin 3 → R) (hne : c ≠ c') :
    (univ.filter fun x : R ↦
        c 0 + x * (c 1 + x * c 2) = c' 0 + x * (c' 1 + x * c' 2)).card ≤ 2 := by
  have hform (e : Fin 3 → R) (x : R) :
      e 0 + x * (e 1 + x * e 2) = ∑ i : Fin 3, e i * x ^ (i : ℕ) := by
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  simpa only [hform] using card_polyEval_eq_le (d := 2) c c' hne

end Domain

end Polynomial
