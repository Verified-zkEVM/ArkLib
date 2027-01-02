/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Data.FinEnum.Option
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.EvalDist.Monad.Measure

/-!
# Node shapes

A special-soundness extractor reads, at each challenge of a protocol, several children of a tree of
transcripts. The *shape* of that challenge says how many children there are and which families of
challenges the extractor accepts as their labels.

* For `k`-special soundness ([ACK21], Definition 7) the children are `k` transcripts with pairwise
  distinct challenges.
* For coordinate-wise special soundness ([FMN24]) the challenge is a vector, and
  the children are a centre and, for every coordinate `u`, `k u - 1` neighbours that agree with the
  centre away from `u` and take pairwise distinct new values at `u`.
* Attema, Fehr and Resch ([AFR23], Definition 4) take a finite nonempty challenge set `C` and
  describe the accepted sets of challenges by a *monotone structure* `Γ`: an upward-closed family
  of subsets of `C`. Their parameter `κ_Γ` is the largest fraction `|S| / |C|` over the subsets
  `S` of `C` outside `Γ`.

`NodeShape C` is the shape of one challenge with challenge type `C`: an index type `Index` for the
children, with a computable enumeration, and a predicate `good` on families `Index → C`.
`NodeShape.threshold` and `NodeShape.star` are the shapes of the first two items above, with an
alphabet `A u` and a threshold `k u` per coordinate for the star.

## Relation to monotone structures

`NodeShape.Qualified` and `NodeShape.error` generalize the definitions of [AFR23]. A set is
qualified when it contains a good family. The qualified sets are upward closed
(`NodeShape.Qualified.mono`), so they form a monotone structure. The challenge type may be any
type, and `NodeShape.error Γ draw` measures the unqualified sets under any challenge distribution
`draw : ProbComp C`.

The definitions of [AFR23] are the case of a finite nonempty `C` with the uniform draw `$ᵗ C`.
There the probability of a set `S` is `|S| / |C|`, so `NodeShape.error Γ ($ᵗ C)` is the
parameter `κ_Γ` of [AFR23] (Definition 4 and Theorem 1) for the monotone structure of qualified
sets. `NodeShape.threshold_error_le` bounds the error in this case. Under other draws the two
numbers may differ: the threshold shape `2` on `Bool` has `κ_Γ = 1/2`, while its error under the
draw `pure true` is `1`.

The error is only the numerical parameter. The extraction theorem of [AFR23] (Theorem 1) turns
`Γ`-special soundness into knowledge soundness with an error determined by `κ_Γ`. It needs
computational hypotheses: the threshold `t_Γ` must be polynomially bounded, sampling from the
challenges outside a set `S` with `|S| < t_Γ` must take polynomial time, and the extractor gets
rewinding access to the prover. This file states no such theorem.

## Main definitions

* `NodeShape C`: an index type with a `FinEnum` instance, and the good families of challenges.
* `NodeShape.single`: one child, any challenge.
* `NodeShape.threshold C k`: `k` pairwise distinct challenges.
* `NodeShape.star A k`: a centre and, along every coordinate `u`, `k u - 1` neighbours.
* `NodeShape.nest Γ₁ Γ₂`: a good family for `Γ₁` and, below each of its members, one for `Γ₂`.
* `NodeShape.map e Γ`: transport along an equivalence of challenge types.
* `NodeShape.Qualified Γ S`: the set `S` contains a good family.
* `NodeShape.error Γ draw`: the supremum, over the unqualified sets `S`, of the probability that
  `draw` lands in `S`.

## Main statements

* `NodeShape.Qualified.mono`: qualified sets are upward closed.
* `NodeShape.single_qualified_iff`, `NodeShape.threshold_qualified_iff`,
  `NodeShape.nest_qualified_iff`, `NodeShape.map_qualified_iff`: the qualified sets of the
  combinators.
* `NodeShape.error_le_iff`: the error is at most `κ` exactly when every unqualified set has
  probability at most `κ`.
* `NodeShape.error_congr`: the error reads the draw only through its distribution.
* `NodeShape.single_error`: the error of `single` is `0`.
* `NodeShape.threshold_error_le`: under the uniform draw, the error of `threshold C k` is at most
  `(k - 1) / |C|`.
* `NodeShape.map_error`: transporting a shape and its draw along an equivalence keeps the error.
* `NodeShape.nest_error_le`: under independent draws, the error of `nest Γ₁ Γ₂` is at most the sum
  of the errors of `Γ₁` and `Γ₂`.

The errors of the star (`NodeShape.star_error_le`) and of the coordinate-wise layouts are in
`ArkLib.Interactive.TranscriptTree.Star` and `ArkLib.Interactive.TranscriptTree.Layout`.

## Implementation notes

The index type carries the number of children, so no arity field and no arithmetic identity
about it exist. The star indexes its children by `none` (the centre) and `some ⟨u, j⟩` (the
`j`-th neighbour along `u`), so an extractor reads the neighbours along `u` by pattern matching.

The index type comes with a `FinEnum` instance, registered as an instance. Every transcript tree
is then finite, as in the papers, and its leaves can be listed in a fixed order
(`TranscriptTree.leaves`). A `Fintype` instance alone would not let a computable function pick the
first leaf with a property. The combinators use Mathlib's `FinEnum` instances for `PUnit`, `Fin`,
`Option`, `Sigma` and products. `star` needs `[FinEnum U]` on the coordinates, which also supplies
the decidable equality of coordinates.

The error is a value, not a predicate `ErrorLE Γ draw κ`. The sets are measured under the
discrete measurable space `⊤`, as the round-by-round definitions do. `error` is the one
`noncomputable` definition of the file, because it is a supremum in `ℝ≥0∞` over all sets of
challenges.

## References

* [Attema, T., Cramer, R., and Kohl, L., *A Compressed Σ-Protocol Theory for Lattices*, CRYPTO
    2021, ePrint 2021/307][ACK21]
* [Attema, T., Fehr, S., and Resch, N., *Generalized Special-Sound Interactive Proofs and their
    Knowledge Soundness*, TCC 2023, ePrint 2023/818][AFR23]
* [Fenzi, G., Moghaddas, H., and Nguyen, N. K., *Lattice-Based Polynomial Commitments: Towards
    Asymptotic and Concrete Efficiency*][FMN24]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

open OracleComp
open scoped ENNReal

/-- **The shape of one challenge** with challenge type `C`: the index type of the children of a
tree node, with a computable enumeration, and the families of challenges that an extractor
accepts as the labels of those children. -/
structure NodeShape (C : Type) : Type 1 where
  /-- The indices of the children. -/
  Index : Type
  /-- The enumeration of the indices, in the order in which trees list their children. -/
  [enum : FinEnum Index]
  /-- The families of challenges that qualify as the labels of the children. -/
  good : (Index → C) → Prop

attribute [instance] NodeShape.enum

namespace NodeShape

variable {C C₁ C₂ : Type}

/-- One child, with any challenge. A tree whose nodes all have this shape is one transcript. -/
def single (C : Type) : NodeShape C where
  Index := PUnit
  good _ := True

/-- **`k` pairwise distinct challenges**: the shape of `k`-special soundness. -/
def threshold (C : Type) (k : ℕ) : NodeShape C where
  Index := Fin k
  good := Function.Injective

/-- **A star on a vector challenge**: a centre (index `none`) and, for every coordinate `u`,
`k u - 1` neighbours (indices `some ⟨u, j⟩`) that agree with the centre away from `u` and take
pairwise distinct values at `u`, all different from the centre's. This is the shape of
coordinate-wise special soundness with an alphabet `A u` and a threshold `k u` per coordinate. It
has `1 + ∑ u, (k u - 1)` children. -/
def star {U : Type} [FinEnum U] (A : U → Type) (k : U → ℕ) :
    NodeShape ((u : U) → A u) where
  Index := Option ((u : U) × Fin (k u - 1))
  good c :=
    (∀ u (j : Fin (k u - 1)), c (some ⟨u, j⟩) u ≠ c none u ∧
      ∀ v, v ≠ u → c (some ⟨u, j⟩) v = c none v) ∧
    ∀ u, Function.Injective fun j : Fin (k u - 1) => c (some ⟨u, j⟩) u

/-- **Nesting**: a good family of first components for `Γ₁` and, below each of its members, a
good family of second components for `Γ₂`. It is the tree of two consecutive challenges, read as
one challenge in `C₁ × C₂`. -/
def nest (Γ₁ : NodeShape C₁) (Γ₂ : NodeShape C₂) : NodeShape (C₁ × C₂) where
  Index := Γ₁.Index × Γ₂.Index
  good c := ∃ c₁ : Γ₁.Index → C₁, Γ₁.good c₁ ∧ (∀ i j, (c (i, j)).1 = c₁ i) ∧
    ∀ i, Γ₂.good fun j => (c (i, j)).2

/-- Transport a shape along an equivalence of challenge types. The indices stay the same. -/
def map (e : C₁ ≃ C₂) (Γ : NodeShape C₁) : NodeShape C₂ where
  Index := Γ.Index
  good c := Γ.good (e.symm ∘ c)

/-- **A qualified set** of challenges contains a good family. The qualified sets of a shape are
upward closed (`Qualified.mono`), so they form a monotone structure. -/
def Qualified (Γ : NodeShape C) (S : Set C) : Prop :=
  ∃ c : Γ.Index → C, Γ.good c ∧ ∀ i, c i ∈ S

/-- A superset of a qualified set is qualified. -/
theorem Qualified.mono {Γ : NodeShape C} {S T : Set C} (h : Γ.Qualified S) (hST : S ⊆ T) :
    Γ.Qualified T :=
  let ⟨c, hc, hS⟩ := h
  ⟨c, hc, fun i => hST (hS i)⟩

/-- A set is qualified for `single` exactly when it is nonempty. -/
theorem single_qualified_iff (S : Set C) : (single C).Qualified S ↔ S.Nonempty :=
  ⟨fun ⟨c, _, h⟩ => ⟨c ⟨⟩, h ⟨⟩⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, trivial, fun _ => hx⟩⟩

/-- A set is qualified for `threshold C k` exactly when it has `k` distinct elements. -/
theorem threshold_qualified_iff (k : ℕ) (S : Set C) :
    (threshold C k).Qualified S ↔ ∃ f : Fin k ↪ C, ∀ i, f i ∈ S :=
  ⟨fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h⟩, fun ⟨f, h⟩ => ⟨f, f.injective, h⟩⟩

/-- **A set is qualified for a nested shape** exactly when the first components whose fibre is
qualified for `Γ₂` form a qualified set for `Γ₁`. -/
theorem nest_qualified_iff {Γ₁ : NodeShape C₁} {Γ₂ : NodeShape C₂} {S : Set (C₁ × C₂)} :
    (nest Γ₁ Γ₂).Qualified S ↔ Γ₁.Qualified {x | Γ₂.Qualified {y | (x, y) ∈ S}} := by
  constructor
  · rintro ⟨c, ⟨c₁, h₁, hfst, h₂⟩, hS⟩
    refine ⟨c₁, h₁, fun i => ⟨fun j => (c (i, j)).2, h₂ i, fun j => ?_⟩⟩
    have := hS (i, j)
    rwa [← hfst i j]
  · rintro ⟨c₁, h₁, h⟩
    choose c₂ h₂ hS using h
    exact ⟨fun p => (c₁ p.1, c₂ p.1 p.2), ⟨c₁, h₁, fun _ _ => rfl, h₂⟩, fun p => hS p.1 p.2⟩

/-- **A set is qualified for a transported shape** exactly when its preimage is qualified for the
original shape. -/
theorem map_qualified_iff (e : C₁ ≃ C₂) (Γ : NodeShape C₁) (S : Set C₂) :
    (map e Γ).Qualified S ↔ Γ.Qualified (e ⁻¹' S) := by
  constructor
  · rintro ⟨c, hc, hS⟩
    exact ⟨e.symm ∘ c, hc, fun i => by
      change e (e.symm (c i)) ∈ S
      rw [Equiv.apply_symm_apply]
      exact hS i⟩
  · rintro ⟨c, hc, hS⟩
    refine ⟨e ∘ c, ?_, fun i => hS i⟩
    change Γ.good (e.symm ∘ e ∘ c)
    rwa [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]

/-! ### The error of a shape -/

/-- **The error of a shape** under the challenge distribution `draw`: the supremum, over the sets
`S` of challenges that are not qualified, of the probability that `draw` lands in `S`. For a
finite nonempty challenge type and the uniform draw, it is the largest fraction `|S| / |C|` of an
unqualified set (see the module docstring). When every set is qualified, as for `threshold C 0`,
there is no unqualified set and the error is `0`. Sets are measured under the discrete measurable
space. -/
noncomputable def error (Γ : NodeShape C) (draw : ProbComp C) : ℝ≥0∞ :=
  letI : MeasurableSpace C := ⊤
  ⨆ (S : Set C) (_ : ¬ Γ.Qualified S), 𝒟[draw] S

/-- **The error is at most `κ`** exactly when every unqualified set has probability at most
`κ`. -/
theorem error_le_iff (Γ : NodeShape C) (draw : ProbComp C) (κ : ℝ≥0∞) :
    Γ.error draw ≤ κ ↔
      letI : MeasurableSpace C := ⊤
      ∀ S : Set C, ¬ Γ.Qualified S → 𝒟[draw] S ≤ κ := by
  simp only [error, iSup_le_iff]

/-- **The error reads the draw only through its distribution**: two draws with the same output
measure, on the discrete measurable space, give the same error. -/
theorem error_congr (Γ : NodeShape C) {d₁ d₂ : ProbComp C}
    (h : letI : MeasurableSpace C := ⊤; 𝒟[d₁] = 𝒟[d₂]) : Γ.error d₁ = Γ.error d₂ := by
  let : MeasurableSpace C := ⊤
  exact congrArg (fun μ : MeasureTheory.Measure C => ⨆ (S : Set C) (_ : ¬ Γ.Qualified S), μ S) h

/-- The probability of an unqualified set is at most the error. -/
theorem le_error (Γ : NodeShape C) (draw : ProbComp C) {S : Set C} (hS : ¬ Γ.Qualified S) :
    (letI : MeasurableSpace C := ⊤; 𝒟[draw] S) ≤ Γ.error draw :=
  (error_le_iff Γ draw _).mp le_rfl S hS

/-- **The error of `single` is `0`**: its only unqualified set is empty. -/
@[simp]
theorem single_error (draw : ProbComp C) : (single C).error draw = 0 := by
  refine le_antisymm ((error_le_iff _ _ _).mpr fun S hS => ?_) zero_le
  rw [single_qualified_iff, Set.not_nonempty_iff_eq_empty] at hS
  rw [hS]
  exact le_of_eq (MeasureTheory.measure_empty)

/-- **The error of `threshold C k` under the uniform draw is at most `(k - 1) / |C|`.** A set
without `k` distinct elements has at most `k - 1` elements. -/
theorem threshold_error_le [SampleableType C] [Fintype C] (k : ℕ) :
    (threshold C k).error ($ᵗ C) ≤ ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card C := by
  refine (error_le_iff _ _ _).mpr fun S hS => ?_
  let _ : MeasurableSpace C := ⊤
  refine SampleableType.evalDist_uniformSample_le_of_encard_le S (k - 1) ?_
  by_contra hlt
  rw [not_le] at hlt
  have hk : (k : ℕ∞) ≤ S.encard :=
    le_trans (by exact_mod_cast (by omega : k ≤ k - 1 + 1)) (Order.add_one_le_of_lt hlt)
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq hk
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hT
  have hcard : hfin.toFinset.card = k := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [hT] at this
    exact_mod_cast this.symm
  refine hS ((threshold_qualified_iff k S).mpr
    ⟨(hfin.toFinset.equivFinOfCardEq hcard).symm.toEmbedding.trans (Function.Embedding.subtype _),
      fun i => hTS ?_⟩)
  exact hfin.mem_toFinset.mp ((hfin.toFinset.equivFinOfCardEq hcard).symm i).property

/-- **Transport keeps the error.** Transporting a shape along an equivalence `e` and drawing the
challenge by applying `e` to a draw gives the same error: `e` maps the unqualified sets of one shape
onto those of the other. -/
theorem map_error (e : C₁ ≃ C₂) (Γ : NodeShape C₁) (draw : ProbComp C₁) :
    (map e Γ).error (e <$> draw) = Γ.error draw := by
  let : MeasurableSpace C₁ := ⊤
  let : MeasurableSpace C₂ := ⊤
  have hpre (S : Set C₂) : 𝒟[e <$> draw] S = 𝒟[draw] (e ⁻¹' S) :=
    evalDist_map_apply_of_discrete draw e MeasurableSet.of_discrete
  refine le_antisymm ((error_le_iff _ _ _).mpr fun S hS => ?_)
    ((error_le_iff _ _ _).mpr fun S hS => ?_)
  · exact (hpre S).trans_le (le_error Γ draw ((map_qualified_iff e Γ S).not.mp hS))
  · have hS' : e ⁻¹' (e.symm ⁻¹' S) = S := by
      ext x
      simp
    have hmap : ¬ (map e Γ).Qualified (e.symm ⁻¹' S) := by
      rwa [map_qualified_iff, hS']
    calc 𝒟[draw] S = 𝒟[e <$> draw] (e.symm ⁻¹' S) := by rw [hpre, hS']
      _ ≤ (map e Γ).error (e <$> draw) := le_error _ _ hmap

/-- **The error of a nested shape is at most the sum of the errors** when the two challenges are
drawn independently. If a set `S` of pairs is not qualified for `nest Γ₁ Γ₂`, the first
components whose fibre is qualified for `Γ₂` form a set that is not qualified for `Γ₁`
(`nest_qualified_iff`). The first draw lands in that set with probability at most `Γ₁.error d₁`.
Outside it, the fibre is not qualified for `Γ₂`, and the second draw lands in it with probability
at most `Γ₂.error d₂`. -/
theorem nest_error_le (Γ₁ : NodeShape C₁) (Γ₂ : NodeShape C₂) (d₁ : ProbComp C₁)
    (d₂ : ProbComp C₂) :
    (nest Γ₁ Γ₂).error (do let x ← d₁; let y ← d₂; pure (x, y)) ≤
      Γ₁.error d₁ + Γ₂.error d₂ := by
  refine (error_le_iff _ _ _).mpr fun S hS => ?_
  let : MeasurableSpace C₁ := ⊤
  let : MeasurableSpace C₂ := ⊤
  let : MeasurableSpace (C₁ × C₂) := ⊤
  rw [nest_qualified_iff] at hS
  refine evalDist_bind_apply_le_add_of_bad d₁ (fun x => d₂ >>= fun y => pure (x, y))
    Measurable.of_discrete (bad := {x | Γ₂.Qualified {y | (x, y) ∈ S}}) MeasurableSet.of_discrete
    (event := S) MeasurableSet.of_discrete (le_error Γ₁ d₁ hS) fun x hx => ?_
  have hmap : (d₂ >>= fun y => pure (x, y)) = Prod.mk x <$> d₂ :=
    (map_eq_bind_pure_comp _ (Prod.mk x) d₂).symm
  rw [hmap]
  exact (evalDist_map_apply_of_discrete d₂ (Prod.mk x) (s := S) MeasurableSet.of_discrete).trans_le
    (le_error Γ₂ d₂ hx)

end NodeShape

end Interactive
