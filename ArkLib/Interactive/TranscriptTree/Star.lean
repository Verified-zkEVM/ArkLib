/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.TranscriptTree.NodeShape
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# The error of the star shape

The star shape `NodeShape.star A k` asks for a centre and, for every coordinate `u`, `k u - 1`
neighbours that agree with the centre away from `u`. This file characterizes its qualified sets and
bounds its error under the uniform draw by `∑ u, (k u - 1) / |A u|`. This is the bound of
coordinate-wise special soundness ([FMN24], Lemma 2.31), with a threshold `k u` and an alphabet
`A u` for every coordinate.

The bound is a counting argument, with no probability. The *line* through a vector `x` along a
coordinate `u` is the set of vectors that agree with `x` away from `u`. A set `S` of vectors is
qualified for the star exactly when some `x ∈ S` is a *centre*: for every coordinate `u`, the line
through `x` along `u` holds at least `k u - 1` points of `S` other than `x`. If no point of `S` is a
centre, every `x ∈ S` has a coordinate `u` whose line through `x` holds at most `k u - 1` points of
`S`.
Group the points of `S` by such a coordinate. The lines along `u` partition the vectors into
`∏ v ≠ u, |A v|` lines, and each line holds at most `k u - 1` points of the group along `u`. So
`|S| ≤ ∑ u, (k u - 1) ∏ v ≠ u, |A v|`, and dividing by `∏ v, |A v|` gives the bound.

## Main statements

* `NodeShape.star_good_iff`: the good families of the star, spelled out.
* `NodeShape.star_good_injective`: a good family of the star is injective.
* `NodeShape.star_qualified_iff`: a set is qualified for the star exactly when it has a centre.
* `NodeShape.card_le_of_not_exists_centre`: the counting lemma. A finite set of vectors without a
  centre has at most `∑ u, (k u - 1) ∏ v ≠ u, |A v|` elements.
* `NodeShape.star_error_le`: under the uniform draw, the error of `star A k` is at most
  `∑ u, (k u - 1) / |A u|`.
* `NodeShape.star_const_error_le`: for `ℓ` coordinates over one alphabet `C` with one threshold
  `k`, the error is at most `ℓ (k - 1) / |C|`.

## Implementation notes

`NodeShape.star` needs `[FinEnum U]` to enumerate its children. The error bounds also take a
`[Fintype U]` instance, and their sums over the coordinates range over it. For `U = Fin n`, the
sums then use Mathlib's `Fintype (Fin n)` instance rather than the one derived from `FinEnum`, so
they match the sums of `CoordinateWise.Block.error`. The two instances are propositionally equal,
since `Fintype U` is a subsingleton, but their sums are not syntactically equal.

Thresholds `0` and `1` ask for no neighbour along their coordinate, and contribute `0` to the
bound, since `k u - 1` is natural subtraction.

## References

* [Fenzi, G., Moghaddas, H., and Nguyen, N. K., *Lattice-Based Polynomial Commitments: Towards
    Asymptotic and Concrete Efficiency*][FMN24]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open OracleComp
open scoped ENNReal Finset

namespace NodeShape

variable {U : Type} {A : U → Type}

/-- The good families of the star, spelled out: every neighbour along `u` differs from the centre at
`u` and agrees with it away from `u`, and the neighbours along `u` take pairwise distinct values
at `u`. -/
theorem star_good_iff [FinEnum U] {k : U → ℕ} {c : (star A k).Index → (u : U) → A u} :
    (star A k).good c ↔
      (∀ u (j : Fin (k u - 1)), c (some ⟨u, j⟩) u ≠ c none u ∧
        ∀ v, v ≠ u → c (some ⟨u, j⟩) v = c none v) ∧
      ∀ u, Function.Injective fun j : Fin (k u - 1) => c (some ⟨u, j⟩) u :=
  Iff.rfl

/-- **A good family of the star is injective.** A neighbour differs from the centre at its
coordinate. Two neighbours along one coordinate differ there. A neighbour along `u` and a neighbour
along `v ≠ u` differ at `v`, where the first agrees with the centre and the second does not. -/
theorem star_good_injective [FinEnum U] {k : U → ℕ} {c : (star A k).Index → (u : U) → A u}
    (hc : (star A k).good c) : Function.Injective c := by
  obtain ⟨hnb, hinj⟩ := hc
  rintro (_ | ⟨u, j⟩) (_ | ⟨u', j'⟩) h
  · rfl
  · exact absurd (congrFun h u').symm (hnb u' j').1
  · exact absurd (congrFun h u) (hnb u j).1
  · by_cases hu : u = u'
    · subst hu
      obtain rfl := hinj u (congrFun h u)
      rfl
    · exact absurd ((congrFun h u').symm.trans ((hnb u j).2 u' (Ne.symm hu))) (hnb u' j').1

/-- A set of at least `n` elements contains the image of an injective family indexed by
`Fin n`. -/
private theorem exists_injective_fin_of_le_encard {α : Type} {s : Set α} {n : ℕ}
    (h : (n : ℕ∞) ≤ s.encard) : ∃ f : Fin n → α, Function.Injective f ∧ ∀ j, f j ∈ s := by
  obtain ⟨T, hTs, hT⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hT
  have hcard : hfin.toFinset.card = n := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [hT] at this
    exact_mod_cast this.symm
  let e := (hfin.toFinset.equivFinOfCardEq hcard).symm
  exact ⟨fun j => (e j : α), Subtype.val_injective.comp e.injective,
    fun j => hTs (hfin.mem_toFinset.mp (e j).property)⟩

/-- **A set is qualified for the star exactly when it has a centre**: a point `x ∈ S` such that,
for every coordinate `u`, at least `k u - 1` points of `S` other than `x` agree with `x` away
from `u`. -/
theorem star_qualified_iff [FinEnum U] (k : U → ℕ) (S : Set ((u : U) → A u)) :
    (star A k).Qualified S ↔ ∃ x ∈ S, ∀ u,
      ((k u - 1 : ℕ) : ℕ∞) ≤ (S ∩ {y | y ≠ x ∧ ∀ v, v ≠ u → y v = x v}).encard := by
  constructor
  · rintro ⟨c, ⟨hnb, hinj⟩, hS⟩
    refine ⟨c none, hS none, fun u => ?_⟩
    have hg : Function.Injective fun j : Fin (k u - 1) => c (some ⟨u, j⟩) :=
      fun j j' h => hinj u (congrFun h u)
    calc ((k u - 1 : ℕ) : ℕ∞) = ENat.card (Fin (k u - 1)) := by simp
      _ ≤ (Set.range fun j : Fin (k u - 1) => c (some ⟨u, j⟩)).encard := hg.encard_range.ge
      _ ≤ _ := Set.encard_le_encard ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨hS _, fun h => (hnb u j).1 (congrFun h u), (hnb u j).2⟩
  · rintro ⟨x, hx, h⟩
    choose f hf hfS using fun u => exists_injective_fin_of_le_encard (h u)
    refine ⟨fun i => Option.elim i x fun p => f p.1 p.2,
      star_good_iff.mpr ⟨fun u j => ?_, fun u j j' hjj' => ?_⟩, ?_⟩
    · obtain ⟨-, hne, hagree⟩ := hfS u j
      refine ⟨fun hu => hne (funext fun v => ?_), hagree⟩
      by_cases hv : v = u
      · subst hv
        exact hu
      · exact hagree v hv
    · refine hf u (funext fun v => ?_)
      by_cases hv : v = u
      · subst hv
        exact hjj'
      · exact ((hfS u j).2.2 v hv).trans ((hfS u j').2.2 v hv).symm
    · rintro (_ | ⟨u, j⟩)
      · exact hx
      · exact (hfS u j).1

/-- **The counting lemma of the star.** If no point of a finite set `S` of vectors is a centre
(for every coordinate `u`, at least `k u - 1` points of `S` other than `x` agreeing with `x` away
from `u`), then `S` has at most `∑ u, (k u - 1) ∏ v ≠ u, |A v|` elements.

Every `x ∈ S` has a coordinate `u` whose line through `x` holds at most `k u - 1` points of `S`.
Grouped by such a coordinate, the points along `u` lie on at most `∏ v ≠ u, |A v|` lines, with
at most `k u - 1` points on each. -/
theorem card_le_of_not_exists_centre [Fintype U] [DecidableEq U] [∀ u, Fintype (A u)]
    [∀ u, DecidableEq (A u)] (k : U → ℕ) (S : Finset ((u : U) → A u))
    (hS : ¬ ∃ x ∈ S, ∀ u, k u - 1 ≤ #{y ∈ S | y ≠ x ∧ ∀ v, v ≠ u → y v = x v}) :
    #S ≤ ∑ u, (k u - 1) * ∏ v ∈ Finset.univ.erase u, Fintype.card (A v) := by
  simp only [not_exists, not_and, not_forall, not_le] at hS
  -- Every point has a coordinate whose line through it holds at most `k u - 1` points of `S`.
  have hline : ∀ x ∈ S, ∃ u, #{y ∈ S | ∀ v, v ≠ u → y v = x v} ≤ k u - 1 := by
    intro x hx
    obtain ⟨u, hu⟩ := hS x hx
    refine ⟨u, ?_⟩
    calc #{y ∈ S | ∀ v, v ≠ u → y v = x v}
        ≤ #(insert x {y ∈ S | y ≠ x ∧ ∀ v, v ≠ u → y v = x v}) := by
          refine Finset.card_le_card fun y hy => ?_
          obtain ⟨hyS, hyl⟩ := Finset.mem_filter.mp hy
          by_cases hyx : y = x
          · rw [hyx]
            exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS, hyx, hyl⟩)
      _ ≤ #{y ∈ S | y ≠ x ∧ ∀ v, v ≠ u → y v = x v} + 1 := Finset.card_insert_le _ _
      _ ≤ k u - 1 := hu
  rcases isEmpty_or_nonempty U with hU | hU
  · rw [Finset.eq_empty_of_forall_notMem fun x hx => (hline x hx).elim fun u _ => isEmptyElim u]
    exact Nat.zero_le _
  choose! g hg using hline
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_le_sum fun u _ => ?_
  -- The line through a vector along `u` is determined by its coordinates other than `u`.
  let line : ((w : U) → A w) → (v : {v // v ≠ u}) → A v := fun x v => x v
  calc #{x ∈ S | g x = u}
      ≤ (k u - 1) * #({x ∈ S | g x = u}.image line) := by
        refine Finset.card_le_mul_card_image _ _ fun l hl => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨hxS, hxu⟩ := Finset.mem_filter.mp hx
        calc #{y ∈ {x ∈ S | g x = u} | line y = line x}
            ≤ #{y ∈ S | ∀ v, v ≠ g x → y v = x v} := by
              refine Finset.card_le_card fun y hy => ?_
              obtain ⟨hyS, hyl⟩ := Finset.mem_filter.mp hy
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyS).1, fun v hv => ?_⟩
              rw [hxu] at hv
              exact congrFun hyl ⟨v, hv⟩
          _ ≤ k (g x) - 1 := hg x hxS
          _ = k u - 1 := by rw [hxu]
    _ ≤ (k u - 1) * Fintype.card ((v : {v // v ≠ u}) → A v) :=
        Nat.mul_le_mul_left _ (Finset.card_le_univ _)
    _ = (k u - 1) * ∏ v ∈ Finset.univ.erase u, Fintype.card (A v) := by
        rw [Fintype.card_pi]
        congr 1
        exact (Finset.prod_subtype (Finset.univ.erase u) (p := fun v => v ≠ u) (fun v => by simp)
          fun v => Fintype.card (A v)).symm

/-- **The error of the star under the uniform draw is at most `∑ u, (k u - 1) / |A u|`**, the
bound of coordinate-wise special soundness with a threshold and an alphabet per coordinate (see the
module docstring). A set that is not qualified has no centre (`star_qualified_iff`), so it has
at most `∑ u, (k u - 1) ∏ v ≠ u, |A v|` elements (`card_le_of_not_exists_centre`). The bound holds
for every sampler instance of the vectors, since every such sampler is uniform. -/
theorem star_error_le [FinEnum U] [Fintype U] [∀ u, Fintype (A u)]
    [SampleableType ((u : U) → A u)] (k : U → ℕ) :
    (star A k).error ($ᵗ ((u : U) → A u)) ≤
      ∑ u, ((k u - 1 : ℕ) : ℝ≥0∞) / Fintype.card (A u) := by
  classical
  refine (error_le_iff _ _ _).mpr fun S hS => ?_
  let : MeasurableSpace ((u : U) → A u) := ⊤
  obtain ⟨x₀⟩ := SampleableType.nonempty ((u : U) → A u)
  have hne (u : U) : Fintype.card (A u) ≠ 0 := by
    have : Nonempty (A u) := ⟨x₀ u⟩
    exact Fintype.card_ne_zero
  let T : Finset ((u : U) → A u) := Finset.univ.filter (· ∈ S)
  have hTS : (T : Set ((u : U) → A u)) = S := by
    ext x
    simp [T]
  have hcount := card_le_of_not_exists_centre k T ?_
  · refine (SampleableType.evalDist_uniformSample_le_of_encard_le S
      (∑ u, (k u - 1) * ∏ v ∈ Finset.univ.erase u, Fintype.card (A v)) ?_).trans (le_of_eq ?_)
    · rw [← hTS, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hcount
    · rw [Fintype.card_pi, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hP : ((∏ v ∈ Finset.univ.erase u, Fintype.card (A v) : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun v _ => hne v)
      rw [← div_eq_mul_inv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ u), Nat.cast_mul,
        Nat.cast_mul]
      exact ENNReal.mul_div_mul_right _ _ hP (ENNReal.natCast_ne_top _)
  · rintro ⟨x, hx, hcentre⟩
    refine hS ((star_qualified_iff k S).mpr ⟨x, by simpa [T] using hx, fun u => ?_⟩)
    have hline : S ∩ {y | y ≠ x ∧ ∀ v, v ≠ u → y v = x v} =
        ↑({y ∈ T | y ≠ x ∧ ∀ v, v ≠ u → y v = x v}) := by
      ext y
      simp [T]
      tauto
    rw [hline, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hcentre u

/-- **A homogeneous star**: for `ℓ` coordinates over one alphabet `C` with one threshold `k`, the
error under the uniform draw is at most `ℓ (k - 1) / |C|`. -/
theorem star_const_error_le {C : Type} [Fintype C] {ℓ : ℕ} [SampleableType (Fin ℓ → C)]
    (k : ℕ) :
    (star (fun _ : Fin ℓ => C) fun _ => k).error ($ᵗ (Fin ℓ → C)) ≤
      ((ℓ * (k - 1) : ℕ) : ℝ≥0∞) / Fintype.card C := by
  refine (star_error_le (A := fun _ : Fin ℓ => C) fun _ => k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    mul_div_assoc]

end NodeShape

end Interactive
