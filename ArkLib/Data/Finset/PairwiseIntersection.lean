/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

/-!
# Pairwise-intersection incidence bound

Let the ambient type have `n` elements.
Take a finite family of sets, each with at least `A` elements.
Assume pairwise intersections have at most `D` elements.
Then the family has `|T|` members with `|T| * (A² - nD) ≤ n * (A - D)`, subtracting in `ℕ`.

The proof is the elementary Cauchy–Schwarz count.
It comes from the Reed–Solomon weighted Johnson development at commit
`a5aa2677fee4e3a79d6bb05136631cce4a08587d`.
It has no field, polynomial, or geometric hypotheses.

A second statement counts a family whose members share labels.
Sets with distinct labels meet in at most `D` elements, and each label has at most `M` members.
The family then has at most `⌊n (A - D) / (A² - nD)⌋ · M` members.
The real-valued form without the floor follows.

The same count bounds a family of functions from below: if any two of them agree in few points, then
at some point the family takes many distinct values.

## Main statements

* `Finset.card_mul_sq_sub_card_mul_le_of_inter_card_le`: the division-free Johnson count.
* `Finset.card_le_div_mul_of_fiber_card_le_of_inter_card_le`: the Johnson count for labelled
  members, with the floor of the Johnson factor.
* `Finset.card_le_of_fiber_card_le_of_inter_card_le`: the same count in real arithmetic.
* `Finset.exists_card_mul_card_le_card_image_mul`: a family of functions with few pairwise
  agreements takes many values at some point.
-/

@[expose] public section

namespace Finset

/-- Exact Cauchy--Schwarz incidence bound for an indexed family of finite sets.

`T` is the finite family of indices and `S x` is the set attached to `x`. The ambient type `ι`
has cardinality `n = Fintype.card ι`. Every family member has at least `A` elements, while two
members with distinct indices intersect in at most `D` elements. Both differences use natural
subtraction, so the bound also holds when the agreement gap or denominator truncates to zero. -/
theorem card_mul_sq_sub_card_mul_le_of_inter_card_le
    -- The ambient finite type and the type indexing the family need not carry other structure.
    {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    -- `T` chooses the family members and `S` assigns their finite subsets of the ambient type.
    (T : Finset κ) (S : κ → Finset ι) (A D : ℕ)
    -- Each member is large, while distinct indexed members have small pairwise intersection.
    (hclose : ∀ x ∈ T, A ≤ (S x).card)
    (hpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ((S x) ∩ (S y)).card ≤ D) :
    -- This exact integral inequality is the division-free Johnson counting conclusion.
    T.card * (A * A - Fintype.card ι * D) ≤ Fintype.card ι * (A - D) := by
  classical
  by_cases hden : A * A ≤ Fintype.card ι * D
  · simp [Nat.sub_eq_zero_of_le hden]
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have hDA : D ≤ A := by
    have hAn : A ≤ Fintype.card ι := (hclose x hx).trans (Finset.card_le_univ _)
    by_contra h
    exact hden ((Nat.mul_le_mul_left A (Nat.le_of_lt (Nat.lt_of_not_ge h))).trans
      (Nat.mul_le_mul_right D hAn))
  let L : ℝ := T.card
  let n : ℝ := Fintype.card ι
  let a : ℝ := A
  let d : ℝ := D
  let Z : ℝ := ∑ x ∈ T, ((S x).card : ℝ)
  let Q : ℝ := ∑ x ∈ T, ∑ y ∈ T, (((S x) ∩ (S y)).card : ℝ)
  have hsum : Z = ∑ i : ι, ((T.filter fun x => i ∈ S x).card : ℝ) := by
    dsimp only [Z]
    calc
      (∑ x ∈ T, ((S x).card : ℝ)) =
          ∑ x ∈ T, ∑ i : ι, if i ∈ S x then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro x hx
            symm
            simp
      _ = ∑ i : ι, ∑ x ∈ T, if i ∈ S x then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ i : ι, ((T.filter fun x => i ∈ S x).card : ℝ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact Finset.sum_boole (R := ℝ) (fun x => i ∈ S x) T
  have hsquares :
      (∑ i : ι, ((T.filter fun x => i ∈ S x).card : ℝ) ^ 2) = Q := by
    dsimp only [Q]
    symm
    calc
      (∑ x ∈ T, ∑ y ∈ T, (((S x) ∩ (S y)).card : ℝ)) =
          ∑ x ∈ T, ∑ y ∈ T, ∑ i : ι,
            if i ∈ S x ∩ S y then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y hy
              have h := Finset.sum_boole (R := ℝ)
                (fun i : ι => i ∈ S x ∩ S y) Finset.univ
              have hf : (Finset.univ.filter fun i : ι => i ∈ S x ∩ S y) = S x ∩ S y := by
                ext i
                simp
              rw [hf] at h
              exact h.symm
      _ = ∑ x ∈ T, ∑ i : ι, ∑ y ∈ T,
            if i ∈ S x ∩ S y then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [Finset.sum_comm]
      _ = ∑ i : ι, ∑ x ∈ T, ∑ y ∈ T,
            if i ∈ S x ∩ S y then (1 : ℝ) else 0 := by
              rw [Finset.sum_comm]
      _ = ∑ i : ι, ∑ x ∈ T, ∑ y ∈ T,
            (if i ∈ S x then (1 : ℝ) else 0) *
              (if i ∈ S y then (1 : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro x hx
              apply Finset.sum_congr rfl
              intro y hy
              simp only [Finset.mem_inter]
              by_cases hix : i ∈ S x <;> by_cases hiy : i ∈ S y <;> simp [hix, hiy]
      _ = ∑ i : ι,
            (∑ x ∈ T, if i ∈ S x then (1 : ℝ) else 0) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [sq, Finset.sum_mul_sum]
      _ = ∑ i : ι, ((T.filter fun x => i ∈ S x).card : ℝ) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.sum_boole (R := ℝ) (fun x => i ∈ S x) T]
  have hZlower : L * a ≤ Z := by
    have h := Finset.sum_le_sum (fun x hx => show (A : ℝ) ≤ (S x).card by
      exact_mod_cast hclose x hx)
    simpa [L, a, Z] using h
  have hQupper : Q ≤ Z + L * (L - 1) * d := by
    have hrow : ∀ x ∈ T,
        (∑ y ∈ T, (((S x) ∩ (S y)).card : ℝ)) ≤
          (S x).card + (L - 1) * d := by
      intro x hx
      rw [(Finset.add_sum_erase T
        (fun y => (((S x) ∩ (S y)).card : ℝ)) hx).symm]
      have herase :
          (∑ y ∈ T.erase x, (((S x) ∩ (S y)).card : ℝ)) ≤ (L - 1) * d := by
        have hterms : ∀ y ∈ T.erase x,
            ((((S x) ∩ (S y)).card : ℕ) : ℝ) ≤ d := by
          intro y hy
          dsimp only [d]
          exact_mod_cast hpair x hx y (Finset.mem_of_mem_erase hy)
            (Ne.symm (Finset.ne_of_mem_erase hy))
        have h := Finset.sum_le_card_nsmul (T.erase x)
          (fun y => (((S x) ∩ (S y)).card : ℝ)) d hterms
        rw [nsmul_eq_mul] at h
        have hcard : ((T.erase x).card : ℝ) = L - 1 := by
          rw [Finset.card_erase_of_mem hx]
          have hone : 1 ≤ T.card := Finset.card_pos.mpr ⟨x, hx⟩
          push_cast [Nat.cast_sub hone]
          simp [L]
        simpa [hcard] using h
      simpa using add_le_add_left herase ((S x).card : ℝ)
    calc
      Q ≤ ∑ x ∈ T, (((S x).card : ℝ) + (L - 1) * d) := by
        exact Finset.sum_le_sum hrow
      _ = Z + L * (L - 1) * d := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp [L, Z]
        ring
  have hCauchy : Z ^ 2 ≤ n * Q := by
    have h := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset ι))
      (f := fun i => ((T.filter fun x => i ∈ S x).card : ℝ))
    rw [← hsum, hsquares] at h
    simpa [n] using h
  have hLnonneg : 0 ≤ L := by positivity
  have hAnonneg : 0 ≤ a := by positivity
  have hnnonneg : 0 ≤ n := by positivity
  have hdnonneg : 0 ≤ d := by positivity
  have hreal : L * (a ^ 2 - n * d) ≤ n * (a - d) := by
    by_cases hLzero : L = 0
    · have hda : d ≤ a := by
        dsimp only [d, a]
        exact_mod_cast hDA
      rw [hLzero, zero_mul]
      exact mul_nonneg hnnonneg (sub_nonneg.mpr hda)
    have hLpos : 0 < L := lt_of_le_of_ne hLnonneg (Ne.symm hLzero)
    by_cases hsmall : L * a ≤ n
    · have hLone : 1 ≤ L := by
        have : 1 ≤ T.card := Nat.one_le_iff_ne_zero.mpr (by
          intro h
          apply hLzero
          simp [L, h])
        dsimp only [L]
        exact_mod_cast this
      have hfirst : 0 ≤ a * (n - L * a) :=
        mul_nonneg hAnonneg (sub_nonneg.mpr hsmall)
      have hsecond : 0 ≤ n * d * (L - 1) :=
        mul_nonneg (mul_nonneg hnnonneg hdnonneg) (sub_nonneg.mpr hLone)
      nlinarith only [hsmall, hfirst, hsecond]
    · have hlarge : n < L * a := lt_of_not_ge hsmall
      have hmono : (L * a) ^ 2 - n * (L * a) ≤ Z ^ 2 - n * Z := by
        have hzsub : 0 ≤ Z - L * a := sub_nonneg.mpr hZlower
        have hzsum : 0 ≤ Z + L * a - n := by nlinarith
        have hfactor : 0 ≤ (Z - L * a) * (Z + L * a - n) :=
          mul_nonneg hzsub hzsum
        nlinarith only [hfactor]
      have hkey : Z ^ 2 - n * Z ≤ n * (L * (L - 1) * d) := by
        calc
          Z ^ 2 - n * Z ≤ n * Q - n * Z := sub_le_sub_right hCauchy _
          _ ≤ n * (Z + L * (L - 1) * d) - n * Z :=
            sub_le_sub_right (mul_le_mul_of_nonneg_left hQupper hnnonneg) _
          _ = n * (L * (L - 1) * d) := by ring
      have hmulgoal :
          L * (L * (a ^ 2 - n * d)) ≤ L * (n * (a - d)) := by
        nlinarith only [hmono.trans hkey]
      exact le_of_mul_le_mul_left hmulgoal hLpos
  have hcastDen :
      ((A * A - Fintype.card ι * D : ℕ) : ℝ) = a ^ 2 - n * d := by
    rw [Nat.cast_sub (Nat.le_of_lt (Nat.lt_of_not_ge hden))]
    simp [a, n, d, pow_two]
  have hcastGap : ((A - D : ℕ) : ℝ) = a - d := by
    rw [Nat.cast_sub hDA]
  exact_mod_cast (show
    (T.card : ℝ) * (A * A - Fintype.card ι * D : ℕ) ≤
      (Fintype.card ι : ℝ) * (A - D : ℕ) by
    rw [hcastDen, hcastGap]
    simpa [L, n] using hreal)

/-- A Johnson count for a family whose members are grouped by a label, with the floor of the
Johnson factor.

Let `n` be the size of the ambient type and assume `n D < A²`.
Each member `c ∈ C` has a set `S c` of at least `A` elements.
Members with distinct labels have sets meeting in at most `D` elements.
Each label is shared by at most `M` members.
Then `C` has at most `⌊n (A - D) / (A² - n D)⌋ · M` members.
The division and the subtractions are in `ℕ`, so the quotient is the floor.
If `A < D`, no set of `A` elements exists in the ambient type and `C` is empty. -/
theorem card_le_div_mul_of_fiber_card_le_of_inter_card_le {α β ι : Type*} [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (C : Finset α) (π : α → β) (S : α → Finset ι) {A D M : ℕ}
    (hden : Fintype.card ι * D < A * A) (hclose : ∀ c ∈ C, A ≤ (S c).card)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, π c ≠ π c' → (S c ∩ S c').card ≤ D)
    (hfiber : ∀ c ∈ C, (C.filter fun c' ↦ π c' = π c).card ≤ M) :
    C.card ≤ Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D) * M := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, -⟩
  · simp
  have : Nonempty α := ⟨c₀⟩
  -- Each label class has at most `M` members.
  set T := C.image π
  have hCT : C.card ≤ M * T.card := card_le_mul_card_image C M fun p hp ↦ by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
    exact hfiber c hc
  -- One representative per label gives a family with small pairwise intersections.
  have hrep : ∀ p ∈ T, ∃ c ∈ C, π c = p := fun p hp ↦ mem_image.mp hp
  choose! rep hrepC hrepπ using hrep
  have hJ := card_mul_sq_sub_card_mul_le_of_inter_card_le T (S ∘ rep) A D
    (fun p hp ↦ hclose _ (hrepC p hp)) fun p hp p' hp' hne ↦
      hpair _ (hrepC p hp) _ (hrepC p' hp') (by rwa [hrepπ p hp, hrepπ p' hp'])
  -- The number of labels is a natural number, so it is at most the floor.
  have hT : T.card ≤ Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D) :=
    (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hden)).mpr hJ
  calc C.card ≤ M * T.card := hCT
    _ ≤ M * (Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D)) :=
        Nat.mul_le_mul_left M hT
    _ = _ := Nat.mul_comm _ _

/-- A Johnson count for a family whose members are grouped by a label.

Let `n` be the size of the ambient type and assume `D ≤ A` and `n D < A²`.

Each member `c ∈ C` has a set `S c` of at least `A` elements.

Members with distinct labels have sets meeting in at most `D` elements.

Each label is shared by at most `M` members.

Then `C` has at most `n (A - D) / (A² - n D) · M` members, in real arithmetic.
`Finset.card_le_div_mul_of_fiber_card_le_of_inter_card_le` gives the stronger bound with the floor
of the Johnson factor. -/
theorem card_le_of_fiber_card_le_of_inter_card_le {α β ι : Type*} [DecidableEq β] [Fintype ι]
    [DecidableEq ι] (C : Finset α) (π : α → β) (S : α → Finset ι) {A D M : ℕ} (hDA : D ≤ A)
    (hden : Fintype.card ι * D < A * A) (hclose : ∀ c ∈ C, A ≤ (S c).card)
    (hpair : ∀ c ∈ C, ∀ c' ∈ C, π c ≠ π c' → (S c ∩ S c').card ≤ D)
    (hfiber : ∀ c ∈ C, (C.filter fun c' ↦ π c' = π c).card ≤ M) :
    (C.card : ℝ) ≤ Fintype.card ι * ((A : ℝ) - D) / ((A : ℝ) * A - Fintype.card ι * D) * M := by
  have h := card_le_div_mul_of_fiber_card_le_of_inter_card_le C π S hden hclose hpair hfiber
  have hcast : ((Fintype.card ι * (A - D) : ℕ) : ℝ) / ((A * A - Fintype.card ι * D : ℕ) : ℝ) =
      Fintype.card ι * ((A : ℝ) - D) / ((A : ℝ) * A - Fintype.card ι * D) := by
    push_cast [Nat.cast_sub hden.le, Nat.cast_sub hDA]
    rfl
  calc (C.card : ℝ)
      ≤ ((Fintype.card ι * (A - D) / (A * A - Fintype.card ι * D) : ℕ) : ℝ) * M := by
        exact_mod_cast h
    _ ≤ _ := by
        rw [← hcast]
        exact mul_le_mul_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg M)

/-- **A family of functions with few pairwise agreements takes many values at some point.**

Let `w c`, for `c ∈ T`, be functions on a nonempty finite set `A`, any two of which agree in at
most `k` points of `A`. Then at some `a ∈ A` the family takes at least
`|T| |A| / (|A| + k |T|)` distinct values. -/
theorem exists_card_mul_card_le_card_image_mul {κ α β : Type*} [DecidableEq β] (T : Finset κ)
    {A : Finset α} (hA : A.Nonempty) (w : κ → α → β) {k : ℕ}
    (hw : ∀ c ∈ T, ∀ d ∈ T, c ≠ d → (A.filter fun a ↦ w c a = w d a).card ≤ k) :
    ∃ a ∈ A, T.card * A.card ≤ (T.image fun c ↦ w c a).card * (A.card + k * T.card) := by
  classical
  -- `coll a` counts the ordered pairs of members of `T` that agree at `a`.
  let coll : α → ℕ := fun a ↦ ∑ c ∈ T, (T.filter fun d ↦ w d a = w c a).card
  have hrow : ∀ c ∈ T, ∑ d ∈ T, (A.filter fun a ↦ w d a = w c a).card ≤
      A.card + k * T.card := by
    intro c hc
    rw [← Finset.add_sum_erase T _ hc]
    refine add_le_add (card_filter_le _ _) ?_
    calc
      ∑ d ∈ T.erase c, (A.filter fun a ↦ w d a = w c a).card
          ≤ (T.erase c).card • k := sum_le_card_nsmul _ _ _ fun d hd ↦
            hw d (mem_of_mem_erase hd) c hc (ne_of_mem_erase hd)
      _ ≤ k * T.card := by
        rw [smul_eq_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left k card_erase_le
  have hsum : ∑ a ∈ A, coll a ≤ T.card * (A.card + k * T.card) := by
    calc
      ∑ a ∈ A, coll a = ∑ c ∈ T, ∑ d ∈ T, (A.filter fun a ↦ w d a = w c a).card := by
        simp only [coll, card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun c _ ↦ sum_comm
      _ ≤ T.card * (A.card + k * T.card) := sum_le_card_nsmul _ _ _ hrow
  -- Some point has at most the average number of agreeing pairs.
  obtain ⟨a, ha, hcoll⟩ : ∃ a ∈ A, coll a * A.card ≤ T.card * (A.card + k * T.card) := by
    apply exists_le_of_sum_le hA
    rw [← sum_mul, sum_const, smul_eq_mul, Nat.mul_comm A.card]
    exact Nat.mul_le_mul_right _ hsum
  refine ⟨a, ha, ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  -- Cauchy--Schwarz over the values taken at `a`.
  have hCS : T.card ^ 2 ≤ (T.image fun c ↦ w c a).card * coll a := by
    have h := sq_sum_le_card_mul_sum_sq (s := T.image fun c ↦ w c a)
      (f := fun z ↦ (T.filter fun d ↦ w d a = z).card)
    rw [← card_eq_sum_card_image] at h
    refine h.trans_eq (congrArg _ ?_)
    simpa only [coll, smul_eq_mul, ← pow_two] using
      (sum_comp (s := T) (fun z ↦ (T.filter fun d ↦ w d a = z).card) fun c ↦ w c a).symm
  refine Nat.le_of_mul_le_mul_left ?_ hT.card_pos
  calc
    T.card * (T.card * A.card) = T.card ^ 2 * A.card := by ring
    _ ≤ (T.image fun c ↦ w c a).card * coll a * A.card := Nat.mul_le_mul_right _ hCS
    _ = (T.image fun c ↦ w c a).card * (coll a * A.card) := by ring
    _ ≤ (T.image fun c ↦ w c a).card * (T.card * (A.card + k * T.card)) :=
      Nat.mul_le_mul_left _ hcoll
    _ = T.card * ((T.image fun c ↦ w c a).card * (A.card + k * T.card)) := by ring

end Finset
