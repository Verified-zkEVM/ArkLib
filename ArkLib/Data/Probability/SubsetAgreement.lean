/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Data.Probability.Uniform
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Agreement of polynomials at a uniform point of a subset

A verifier may draw its challenge from a subset of the ring instead of the whole ring. This file
bounds the probability that two polynomials of degree at most `d` agree at such a challenge. The
subset is the image of an injection `ι : Ch ↪ R` from a finite type `Ch`, the challenge `c : Ch`
is uniform, and the polynomials are compared at `ι c`. The bound is `d / |Ch|` in each case below.
At `Ch = R` and `ι = Function.Embedding.refl R` the semiring bound for different sums is
`Probability.prob_agreement_of_sum_ne` in `ArkLib.Data.Probability.Instances`, which that file
proves as this specialization.

The proof splits into two cases.

* **Over a commutative ring without zero divisors**, two distinct polynomials of degree at most `d`
  differ by a nonzero polynomial with at most `d` roots, and `ι` maps the agreements in `Ch`
  injectively into these roots (`Probability.prob_degreeLE_eval_embedding_eq_le`). The ring need
  not be finite.
* **Over a commutative semiring whose elements are all `0` or `1`**, two polynomials that differ
  at some point `r` agree at no point when `d = 0`, since they are constants, and agree at most at
  the one point other than `r` when `d ≥ 1`
  (`Probability.prob_eval_embedding_eq_le_of_eq_zero_or_eq_one`).

A finite commutative semiring satisfying `IsDomain R` falls under one of the two cases: either some
`a` has `a + 1 = 0`, and `R` is a ring, or every element is `0` or `1`
(`IsDomain.exists_add_one_eq_zero_or_forall_eq_zero_or_eq_one`). The semiring bounds follow
(`Probability.prob_eval_embedding_eq_le_of_eval_ne`,
`Probability.prob_agreement_embedding_of_sum_ne`). They sample from `Ch` and ask only `[Finite R]`
of the ring, where the bound over all of `R` samples from `R` with `[Fintype R]`
`[SampleableType R]`.

## Main definitions

This file adds no definitions. The statements use VCVio's uniform sampler `$ᵗ Ch` on a type with a
`SampleableType` instance, and Mathlib's injections `Ch ↪ R`.

## Main results

* `IsDomain.exists_add_one_eq_zero_or_forall_eq_zero_or_eq_one`: a finite commutative semiring
  satisfying `IsDomain R` has an additive inverse of `1`, or has only the elements `0` and `1`.
* `Probability.prob_degreeLE_eval_embedding_eq_le`: the ring case, for distinct polynomials.
* `Probability.prob_eval_embedding_eq_le_of_eq_zero_or_eq_one`: the two-element case, for
  polynomials that differ at some point.
* `Probability.prob_eval_embedding_eq_le_of_eval_ne`: the semiring case, for polynomials that
  differ at some point.
* `Probability.prob_agreement_embedding_of_sum_ne`: the semiring case, for polynomials whose sums
  over a finite set differ.

## References

* The design record `docs/design/interaction-rebuild/D21-sumcheck-codecs.md`, sections 5.1 and
  6.1.
-/

@[expose] public section

open Finset
open scoped ENNReal NNReal

/-- **A finite commutative semiring satisfying `IsDomain R` is a ring or has two elements.**
Either some `a` has `a + 1 = 0`, which makes `R` a commutative ring with `-x = a * x`, or every
element of `R` is `0` or `1`. The two cases can hold together, as in `ZMod 2`. If `1` has no
additive inverse, the second case forces `1 + 1 = 1`. -/
theorem IsDomain.exists_add_one_eq_zero_or_forall_eq_zero_or_eq_one (R : Type) [CommSemiring R]
    [IsDomain R] [Finite R] : (∃ a : R, a + 1 = 0) ∨ ∀ a : R, a = 0 ∨ a = 1 := by
  classical
  have := Fintype.ofFinite R
  -- Multiplication by a nonzero `a` permutes `R` and preserves the sum `s` of all elements.
  -- If `s = 0`, the sum of the elements other than `1` is an additive inverse of `1`. Otherwise
  -- `a * s = s` cancels to `a = 1` for every nonzero `a`.
  let s : R := ∑ x : R, x
  have hs (a : R) (ha : a ≠ 0) : a * s = s := by
    rw [show a * s = ∑ x : R, a * x by simp [s, mul_sum]]
    exact Fintype.sum_bijective (a * ·)
      ⟨fun _ _ h => mul_left_cancel₀ ha h,
        Finite.surjective_of_injective (fun _ _ h => mul_left_cancel₀ ha h)⟩
      (a * ·) id (fun _ => rfl)
  by_cases hz : s = 0
  · left
    refine ⟨∑ x ∈ (univ : Finset R).erase 1, x, ?_⟩
    rw [sum_erase_add _ _ (mem_univ 1)]
    exact hz
  · right
    intro a
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr (mul_right_cancel₀ hz (by simpa using hs a ha))

namespace Probability

variable {R Ch : Type} [Fintype Ch] [SampleableType Ch]

/-- **Agreement on a subset, ring case.** Over a commutative ring `R` without zero divisors, two
distinct polynomials `p` and `q` of degree at most `d` agree at `ι c`, for a uniform `c` in a
finite type `Ch` with an injection `ι : Ch ↪ R`, with probability at most `d / |Ch|`. At
`Ch = R` and the identity this is the bound of `prob_degreeLE_eval_eq_le`. -/
lemma prob_degreeLE_eval_embedding_eq_le [CommRing R] [NoZeroDivisors R] (ι : Ch ↪ R) {d : ℕ}
    {p q : Polynomial.degreeLE R d} (hne : p ≠ q) :
    Pr{let c ← $ᵗ Ch}[p.val.eval (ι c) = q.val.eval (ι c)] ≤
      (((d : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞) := by
  classical
  have : Nontrivial R := by
    by_contra h
    have : Subsingleton R := not_nontrivial_iff_subsingleton.mp h
    exact hne (Subsingleton.elim _ _)
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have hr : p.val - q.val ≠ 0 := sub_ne_zero.mpr fun h => hne (Subtype.ext h)
  have hp := Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.property)
  have hq := Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp q.property)
  rw [SampleableType.prEvent_uniformSample, ENNReal.coe_div (by simp), ENNReal.coe_natCast,
    ENNReal.coe_natCast]
  gcongr
  -- `ι` maps the agreements in `Ch` injectively into the roots of `p - q`.
  rw [← card_map ι]
  refine (Polynomial.card_le_degree_of_subset_roots (p := p.val - q.val) fun x hx => ?_).trans
    ((Polynomial.natDegree_sub_le _ _).trans (max_le hp hq))
  obtain ⟨c, hc, rfl⟩ := mem_map.mp hx
  exact (Polynomial.mem_roots hr).mpr (by simpa [sub_eq_zero] using (mem_filter.mp hc).2)

/-- **Agreement on a subset, two-element case.** Over a commutative semiring `R` whose elements
are all `0` or `1`, two polynomials `p` and `q` of degree at most `d` that differ at some point
agree at `ι c`, for a uniform `c` in a finite type `Ch` with an injection `ι : Ch ↪ R`, with
probability at most `d / |Ch|`. -/
lemma prob_eval_embedding_eq_le_of_eq_zero_or_eq_one [CommSemiring R]
    (hR : ∀ a : R, a = 0 ∨ a = 1) (ι : Ch ↪ R) {d : ℕ} {p q : Polynomial.degreeLE R d}
    (hne : ∃ r, p.val.eval r ≠ q.val.eval r) :
    Pr{let c ← $ᵗ Ch}[p.val.eval (ι c) = q.val.eval (ι c)] ≤
      (((d : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞) := by
  classical
  obtain ⟨r, hr⟩ := hne
  rw [SampleableType.prEvent_uniformSample, ENNReal.coe_div (by simp), ENNReal.coe_natCast,
    ENNReal.coe_natCast]
  gcongr
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- Degree `0`: `p` and `q` are constants that differ at `r`, hence everywhere.
    have hp : p.val = Polynomial.C (p.val.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp p.property)
    have hq : q.val = Polynomial.C (q.val.coeff 0) :=
      Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp q.property)
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro c _ hc
    apply hr
    rw [hp, hq, Polynomial.eval_C, Polynomial.eval_C] at hc ⊢
    exact hc
  · -- Positive degree: every agreement is the one element of `R` other than `r`.
    refine (card_le_one.mpr fun a ha b hb => ι.injective ?_).trans hd
    have ha' : ι a ≠ r := fun h => hr (h ▸ (mem_filter.mp ha).2)
    have hb' : ι b ≠ r := fun h => hr (h ▸ (mem_filter.mp hb).2)
    rcases hR (ι a) with h₁ | h₁ <;> rcases hR (ι b) with h₂ | h₂ <;>
      rcases hR r with h₃ | h₃
    all_goals first
      | exact h₁.trans h₂.symm
      | exact absurd (h₁.trans h₃.symm) ha'
      | exact absurd (h₂.trans h₃.symm) hb'

/-- **Agreement on a subset, semiring case.** Over a finite commutative semiring `R` satisfying
`IsDomain R`, two polynomials `p` and `q` of degree at most `d` that differ at some point agree at
`ι c`, for a uniform `c` in a finite type `Ch` with an injection `ι : Ch ↪ R`, with probability at
most `d / |Ch|`. -/
lemma prob_eval_embedding_eq_le_of_eval_ne [CommSemiring R] [IsDomain R] [Finite R]
    (ι : Ch ↪ R) {d : ℕ} {p q : Polynomial.degreeLE R d}
    (hne : ∃ r, p.val.eval r ≠ q.val.eval r) :
    Pr{let c ← $ᵗ Ch}[p.val.eval (ι c) = q.val.eval (ι c)] ≤
      (((d : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞) := by
  rcases IsDomain.exists_add_one_eq_zero_or_forall_eq_zero_or_eq_one R with ⟨a, ha⟩ | hb
  · -- `R` is a ring with `-x = a * x`.
    let : CommRing R :=
      { (inferInstance : CommSemiring R) with
        neg x := a * x
        zsmul := @zsmulRec R _ _ ⟨fun x => a * x⟩ (fun n x => n • x)
        zsmul_zero' x := zero_nsmul x
        zsmul_succ' n x := by
          change (n + 1) • x = n • x + x
          simpa only [add_comm] using succ_nsmul' x n
        neg_add_cancel x := by
          change a * x + x = 0
          calc
            a * x + x = (a + 1) * x := by rw [add_mul, one_mul]
            _ = 0 := by rw [ha, zero_mul] }
    apply prob_degreeLE_eval_embedding_eq_le
    rintro rfl
    obtain ⟨r, hr⟩ := hne
    exact hr rfl
  · exact prob_eval_embedding_eq_le_of_eq_zero_or_eq_one hb ι hne

/-- **Agreement on a subset of polynomials with different sums.** Over a finite commutative
semiring `R` satisfying `IsDomain R`, two polynomials `p` and `q` of degree at most `d` whose sums
over a finite set `S` differ agree at `ι c`, for a uniform `c` in a finite type `Ch` with an
injection `ι : Ch ↪ R`, with probability at most `d / |Ch|`. At `Ch = R` and the identity it is
`prob_agreement_of_sum_ne`, which asks `[Fintype R] [SampleableType R]` for the sampler on `R`. -/
lemma prob_agreement_embedding_of_sum_ne [CommSemiring R] [IsDomain R] [Finite R]
    (ι : Ch ↪ R) {d : ℕ} (S : Finset R) (p q : Polynomial.degreeLE R d)
    (hne : (∑ x ∈ S, p.val.eval x) ≠ ∑ x ∈ S, q.val.eval x) :
    Pr{let c ← $ᵗ Ch}[p.val.eval (ι c) = q.val.eval (ι c)] ≤
      (((d : ℝ≥0) / Fintype.card Ch : ℝ≥0) : ℝ≥0∞) :=
  prob_eval_embedding_eq_le_of_eval_ne ι <| by
    by_contra! h
    exact hne (sum_congr rfl fun x _ => h x)

end Probability
