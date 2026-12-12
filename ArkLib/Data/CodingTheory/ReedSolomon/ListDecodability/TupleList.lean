/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: degree bounds as `degree ≤ d`, agreement through `Polynomial.evalTuple` and
`ReedSolomon.interleavedCommonAgreementSet`, and the Johnson count through
`Code.pairwiseJohnsonListBound`. The affine-combiner definitions of the source are ArkLib's
`ReedSolomon.affineMultiplier`, `ReedSolomon.IsInterleavedLossWitness` and
`ReedSolomon.IsInterleavedAffineExceptional`, and are not repeated here.
Source: leanVM (https://github.com/leanEthereum/leanVM), commit
273ee9794677b73d2051d8882ae478e30afbd937, file
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerDefs.lean
-/
module

public import ArkLib.Data.CodingTheory.JohnsonBound.Pairwise
public import ArkLib.Data.CodingTheory.ReedSolomon.Agreement
public import ArkLib.Data.Polynomial.PointCollision

/-!
# Lists of polynomial tuples

Fix a finite field `F`, an evaluation domain `domain : ι ↪ F` of `n` points and a finite row type
`κ`. A *tuple* is `P : κ → F[X]`, of degree at most `d` when every row `P r` is.

* `ReedSolomon.tupleList domain w a d` is the finite set of tuples of degree at most `d` whose
  evaluation `Polynomial.evalTuple domain P` agrees with the column-first word `w : ι → κ → F` in
  at least `a` coordinates.
* `ReedSolomon.pairList domain f g a d` is the finite set of pairs of tuples of degree at most `d`
  that agree with the row-first words `f g : κ → ι → F` on a common set of at least `a`
  coordinates. Agreement must hold in every row of both tuples
  (`ReedSolomon.interleavedCommonAgreementSet`).

The lists count tuples, not codewords. For `d ≥ n` evaluation on the domain is not injective, and
distinct tuples can give the same codeword.

`ReedSolomon.card_pairList_le_pairwiseJohnson` bounds the pair list by the Johnson count
`⌊n (a - d) / (a² - n d)⌋` when `n d < a²`. Two distinct pairs of degree at most `d` agree in at
most `d` common coordinates (`ReedSolomon.card_inter_interleavedCommonAgreementSet_le`), and the
incidence count `Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le` gives the bound. The degree
may be `0`.

The lists are noncomputable: they are the finite sets of solutions to a predicate over
polynomials, extracted from a proof of finiteness.

## Main definitions

* `ReedSolomon.tupleList`: tuples close to one interleaved word.
* `ReedSolomon.pairList`: pairs of tuples close to two interleaved words on a common set.

## Main statements

* `Polynomial.finite_setOf_degree_le` and `Polynomial.finite_setOf_forall_degree_le`: over a
  finite semiring there are finitely many polynomials, and tuples, of degree at most `d`.
* `ReedSolomon.mem_tupleList` and `ReedSolomon.mem_pairList`: membership.
* `ReedSolomon.card_pairList_le_pairwiseJohnson`: the Johnson count for the pair list.

## References

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26], Lemma 3.2
-/

@[expose] public section

namespace Polynomial

/-- Over a finite semiring there are finitely many polynomials of degree at most `d`. -/
theorem finite_setOf_degree_le {R : Type*} [Semiring R] [Finite R] (d : ℕ) :
    {P : R[X] | P.degree ≤ d}.Finite := by
  refine Set.Finite.of_finite_image (f := fun P : R[X] ↦ fun i : Fin (d + 1) ↦ P.coeff i)
    (Set.toFinite _) fun P hP Q hQ h ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_
  by_cases hi : i ≤ d
  · exact congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
  · have hd : d < i := lt_of_not_ge hi
    change P.degree ≤ d at hP
    change Q.degree ≤ d at hQ
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_le_of_degree_le hP).trans_lt hd),
      coeff_eq_zero_of_natDegree_lt ((natDegree_le_of_degree_le hQ).trans_lt hd)]

/-- Over a finite semiring there are finitely many tuples, indexed by a finite type, whose
coordinates have degree at most `d`. -/
theorem finite_setOf_forall_degree_le {R κ : Type*} [Semiring R] [Finite R] [Finite κ] (d : ℕ) :
    {P : κ → R[X] | ∀ r, (P r).degree ≤ d}.Finite := by
  exact Set.Finite.pi' (t := fun _ : κ ↦ {P : R[X] | P.degree ≤ d})
    fun _ ↦ finite_setOf_degree_le d

end Polynomial

namespace ReedSolomon

open Polynomial

variable {F : Type*} [Field F] [Finite F] [DecidableEq F] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The tuple list.** The tuples of degree at most `d` whose evaluation on `domain` agrees with
the column-first word `w` in at least `a` coordinates.

It is noncomputable: it is extracted from a proof that the set is finite. -/
noncomputable def tupleList (domain : ι ↪ F) (w : ι → κ → F) (a d : ℕ) : Finset (κ → F[X]) :=
  Set.Finite.toFinset
    (s := {P : κ → F[X] | (∀ r, (P r).degree ≤ d) ∧ a ≤ Code.agree (evalTuple domain P) w})
    ((finite_setOf_forall_degree_le d).subset fun _ hP ↦ hP.1)

/-- A member of the tuple list has degree at most `d` and at least `a` agreements with `w`. -/
@[simp]
theorem mem_tupleList (domain : ι ↪ F) (w : ι → κ → F) (a d : ℕ) (P : κ → F[X]) :
    P ∈ tupleList domain w a d ↔
      (∀ r, (P r).degree ≤ d) ∧ a ≤ Code.agree (evalTuple domain P) w := by
  simp [tupleList]

/-- **The pair list.** The pairs of tuples of degree at most `d` that agree with the row-first
words `f` and `g` in every row on a common set of at least `a` coordinates.

It is noncomputable: it is extracted from a proof that the set is finite. -/
noncomputable def pairList (domain : ι ↪ F) (f g : κ → ι → F) (a d : ℕ) :
    Finset ((κ → F[X]) × (κ → F[X])) :=
  Set.Finite.toFinset
    (s := {p : (κ → F[X]) × (κ → F[X]) | (∀ r, (p.1 r).degree ≤ d) ∧
      (∀ r, (p.2 r).degree ≤ d) ∧ a ≤ (interleavedCommonAgreementSet domain f g p.1 p.2).card})
    (((finite_setOf_forall_degree_le d).prod (finite_setOf_forall_degree_le d)).subset
      fun _ hp ↦ ⟨hp.1, hp.2.1⟩)

/-- A member of the pair list is a pair of tuples of degree at most `d` with at least `a` common
agreements with `(f, g)`. -/
@[simp]
theorem mem_pairList (domain : ι ↪ F) (f g : κ → ι → F) (a d : ℕ)
    (p : (κ → F[X]) × (κ → F[X])) :
    p ∈ pairList domain f g a d ↔
      (∀ r, (p.1 r).degree ≤ d) ∧ (∀ r, (p.2 r).degree ≤ d) ∧
        a ≤ (interleavedCommonAgreementSet domain f g p.1 p.2).card := by
  simp [pairList]

/-- **Johnson count for the pair list.** If `n d < a²`, at most
`⌊n (a - d) / (a² - n d)⌋` pairs of tuples of degree at most `d` agree with `(f, g)` in every row
on a common set of at least `a` coordinates. The degree may be `0`. -/
theorem card_pairList_le_pairwiseJohnson (domain : ι ↪ F) (f g : κ → ι → F) (a d : ℕ)
    (hgap : Fintype.card ι * d < a * a) :
    (pairList domain f g a d).card ≤ Code.pairwiseJohnsonListBound (Fintype.card ι) d a := by
  classical
  rw [Code.pairwiseJohnsonListBound, Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hgap)]
  refine Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le (pairList domain f g a d)
    (fun p ↦ interleavedCommonAgreementSet domain f g p.1 p.2) a d ?_ ?_
  · exact fun p hp ↦ ((mem_pairList domain f g a d p).mp hp).2.2
  · intro p hp q hq hne
    rw [mem_pairList] at hp hq
    exact card_inter_interleavedCommonAgreementSet_le domain f g hp.1 hp.2.1 hq.1 hq.2.1 hne

end ReedSolomon
