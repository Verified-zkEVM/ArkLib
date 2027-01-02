/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aryaethn, Quang Dao
-/
module

public import ArkLib.Interactive.TranscriptTree.Star
public import ArkLib.Security.CoordinateWise.Layout
import ArkLib.Security.CoordinateWise.LayoutBlockFinder

/-!
# Blocks and layouts as node shapes

A block of a vector challenge (`CoordinateWise.Block`) asks for a star, and a layout
(`CoordinateWise.Layout`) asks for a tree that branches as a star of each block in turn
([DBKVBGLZT26]). This file reads both as node shapes. The shape of a block is the star shape of
its alphabets and thresholds, and the shape of a layout nests the shapes of its blocks in order.
Their qualified sets are the sets that contain a star (`Block.IsStar`) or a tree
(`Layout.IsTree`), and their errors under the uniform draw are at most `Block.error` and
`Layout.error`. The bound for a block is the bound of coordinate-wise special soundness ([FMN24],
Lemma 2.31) with a threshold per coordinate.

## Main definitions

* `CoordinateWise.Block.nodeShape`: the star shape of a block.
* `CoordinateWise.Block.indexEquiv`: the children of a block node, as positions in
  `Fin B.arity` and as indices of the star shape.
* `CoordinateWise.Layout.blocksNodeShape`: the shapes of a family of blocks, nested in order.
* `CoordinateWise.Layout.nodeShape`: the shapes of the blocks of a layout, nested in order and
  transported to the points of the layout.

## Main statements

* `CoordinateWise.Block.nodeShape_qualified_iff`: a set is qualified for the shape of a block
  exactly when it contains a star of the block.
* `CoordinateWise.Block.nodeShape_error_le`: under the uniform draw, the error of the shape of a
  block is at most `Block.error`.
* `CoordinateWise.Layout.nodeShape_qualified_iff`: a set is qualified for the shape of a layout
  exactly when it contains a tree of the layout.
* `CoordinateWise.Layout.nodeShape_error_le`: under the uniform draw, the error of the shape of a
  layout is at most `Layout.error`, the sum of the errors of its blocks.

## Implementation notes

`Layout.nodeShape` recurses on the number of blocks through `Layout.blocksNodeShape`. With no
block it is `single`, and otherwise it nests the shape of the first block with the shape of the
other blocks and transports the result along `Fin.consEquiv`. The error bound of a layout follows
from `NodeShape.nest_error_le` and `NodeShape.map_error`, because the uniform draw of the points of
a layout has the distribution of the uniform draw of the first block's points followed by an
independent uniform draw of the other blocks' points.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]
* [Fenzi, G., Moghaddas, H., and Nguyen, N. K., *Lattice-Based Polynomial Commitments: Towards
    Asymptotic and Concrete Efficiency*][FMN24]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

open Interactive OracleComp
open scoped ENNReal NNReal

namespace CoordinateWise

namespace Block

variable (B : Block)

/-- **The node shape of a block**: the star shape of its alphabets and thresholds. A set of points
is qualified for it exactly when it contains a star of the block
(`Block.nodeShape_qualified_iff`). -/
def nodeShape : NodeShape B.Point := NodeShape.star B.Alphabet B.threshold

/-- The children of a block node, as positions in `Fin B.arity` and as indices of the star shape:
position `0` is the centre, and the other positions list the neighbours coordinate by
coordinate. -/
def indexEquiv : Fin B.arity ≃ B.nodeShape.Index :=
  (finSuccEquiv _).trans (Equiv.optionCongr finSigmaFinEquiv.symm)

/-- **A set is qualified for the shape of a block** exactly when it contains a star of the
block. A good family of the star shape is injective (`NodeShape.star_good_injective`), so it
lists `1 + ∑ u, (k u - 1)` distinct points. -/
theorem nodeShape_qualified_iff (S : Set B.Point) :
    B.nodeShape.Qualified S ↔ ∃ c : Fin B.arity → B.Point, B.IsStar c ∧ ∀ i, c i ∈ S := by
  constructor
  · rintro ⟨c, hc, hS⟩
    have hnb := (NodeShape.star_good_iff.mp hc).1
    refine ⟨c ∘ B.indexEquiv, ⟨(NodeShape.star_good_injective hc).comp B.indexEquiv.injective,
      B.indexEquiv.symm none, fun u => ?_⟩, fun i => hS _⟩
    have hnbr : Function.Injective fun j : Fin (B.threshold u - 1) =>
        B.indexEquiv.symm (some ⟨u, j⟩) := fun j j' h =>
      eq_of_heq (Sigma.mk.inj (Option.some.inj (B.indexEquiv.symm.injective h))).2
    refine ⟨Finset.univ.image fun j => B.indexEquiv.symm (some ⟨u, j⟩), ?_, ?_, ?_⟩
    · rw [Finset.mem_image]
      rintro ⟨j, -, h⟩
      exact Option.some_ne_none _ (B.indexEquiv.symm.injective h)
    · rw [Finset.card_image_of_injective _ hnbr, Finset.card_univ, Fintype.card_fin]
    · intro i hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      change CoordEq u (c (B.indexEquiv (B.indexEquiv.symm none)))
        (c (B.indexEquiv (B.indexEquiv.symm (some ⟨u, j⟩))))
      rw [congrArg c (B.indexEquiv.apply_symm_apply none),
        congrArg c (B.indexEquiv.apply_symm_apply (some ⟨u, j⟩))]
      exact ⟨(hnb u j).1.symm, fun v hv => ((hnb u j).2 v hv).symm⟩
  · rintro ⟨c, ⟨hinj, e, hJ⟩, hS⟩
    choose J heJ hJcard hJ using hJ
    have hf (u : Fin B.width) (j : Fin (B.threshold u - 1)) :
        CoordEq u (c e) (c ((J u).orderEmbOfFin (hJcard u) j)) :=
      hJ u _ (Finset.orderEmbOfFin_mem _ _ _)
    refine ⟨fun i => Option.elim i (c e) fun p => c ((J p.1).orderEmbOfFin (hJcard p.1) p.2),
      NodeShape.star_good_iff.mpr ⟨fun u j => ⟨(hf u j).1.symm, fun v hv => ((hf u j).2 v hv).symm⟩,
        fun u j j' h => ?_⟩, ?_⟩
    · refine ((J u).orderEmbOfFin (hJcard u)).injective (hinj (funext fun v => ?_))
      by_cases hv : v = u
      · subst hv
        exact h
      · exact ((hf u j).2 v hv).symm.trans ((hf u j').2 v hv)
    · rintro (_ | ⟨u, j⟩)
      · exact hS e
      · exact hS _

/-- **The error of the shape of a block under the uniform draw is at most `Block.error`**, the sum
`∑ u, (k u - 1) / |X u|` (`NodeShape.star_error_le`). -/
theorem nodeShape_error_le [∀ u, Fintype (B.Alphabet u)] [SampleableType B.Point] :
    B.nodeShape.error ($ᵗ B.Point) ≤ ((B.error : ℝ≥0) : ℝ≥0∞) := by
  have hne (u : Fin B.width) : Nonempty (B.Alphabet u) :=
    have ⟨x⟩ := SampleableType.nonempty B.Point
    ⟨x u⟩
  rw [B.coe_error hne]
  exact NodeShape.star_error_le B.threshold

end Block

namespace Layout

/-- The node shape of the blocks `bs`, nested in order: `single` with no block, and otherwise the
shape of the first block nested with the shape of the other blocks, transported to the points of
all blocks along `Fin.consEquiv`. -/
def blocksNodeShape : (n : ℕ) → (bs : Fin n → Block) → NodeShape ((b : Fin n) → (bs b).Point)
  | 0, _ => NodeShape.single _
  | n + 1, bs => NodeShape.map (Fin.consEquiv fun b => (bs b).Point)
      (NodeShape.nest (bs 0).nodeShape (blocksNodeShape n fun b => bs b.succ))

variable (L : Layout)

/-- **The node shape of a layout**: the shapes of its blocks, nested in order. A set of points is
qualified for it exactly when it contains a tree of the layout
(`Layout.nodeShape_qualified_iff`). -/
def nodeShape : NodeShape L.Point := blocksNodeShape L.depth L.block

/-- A family of points of the blocks `bs`, indexed by paths, is a tree: the part of a leaf at block
`b` depends only on the path up to `b`, and below every prefix the children at block `b` form a
star of block `b`. `Layout.IsTree` is this condition read through `Layout.pathEquiv`. -/
private def IsPathTree {n : ℕ} (bs : Fin n → Block)
    (c : ((b : Fin n) → Fin (bs b).arity) → (b : Fin n) → (bs b).Point) : Prop :=
  (∀ (p p' : (b : Fin n) → Fin (bs b).arity) (b : Fin n), (∀ b', b' ≤ b → p b' = p' b') →
      c p b = c p' b) ∧
  ∀ (p : (b : Fin n) → Fin (bs b).arity) (b : Fin n),
    (bs b).IsStar (fun j => c (Function.update p b j) b)

/-- A tree of the blocks `bs` with at least one block is a star of the first block and, below each
of its members, a tree of the other blocks. -/
private theorem exists_isPathTree_succ_iff {n : ℕ} (bs : Fin (n + 1) → Block)
    (S : Set ((b : Fin (n + 1)) → (bs b).Point)) :
    (∃ s : Fin (bs 0).arity → (bs 0).Point, (bs 0).IsStar s ∧ ∀ i,
      ∃ t : ((b : Fin n) → Fin (bs b.succ).arity) → (b : Fin n) → (bs b.succ).Point,
        IsPathTree (fun b => bs b.succ) t ∧
          ∀ q, Fin.cons (α := fun b => (bs b).Point) (s i) (t q) ∈ S) ↔
    ∃ c, IsPathTree bs c ∧ ∀ p, c p ∈ S := by
  constructor
  · rintro ⟨s, hs, hsS⟩
    choose t ht htS using hsS
    refine ⟨fun p => Fin.cons (α := fun b => (bs b).Point) (s (p 0)) (t (p 0) (Fin.tail p)),
      ⟨fun p p' b hb => ?_, fun p b => ?_⟩, fun p => htS (p 0) (Fin.tail p)⟩
    · have h0 : p 0 = p' 0 := hb 0 (Fin.zero_le _)
      induction b using Fin.cases with
      | zero => simp only [Fin.cons_zero, h0]
      | succ b =>
        simp only [Fin.cons_succ]
        rw [← h0]
        refine (ht (p 0)).1 _ _ b fun b' hb' => hb b'.succ (Fin.succ_le_succ_iff.mpr hb')
    · induction b using Fin.cases with
      | zero =>
        convert hs using 1
        funext j
        simp
      | succ b =>
        have h := (ht (p 0)).2 (Fin.tail p) b
        convert h using 1
        funext j
        simp only [Fin.cons_succ, Fin.tail_update_succ]
        rw [Function.update_of_ne (Fin.succ_ne_zero b).symm]
  · rintro ⟨c, hc, hS⟩
    let p₀ : (b : Fin n) → Fin (bs b.succ).arity := fun b => ⟨0, (bs b.succ).arity_pos⟩
    have h0 (i : Fin (bs 0).arity) (q : (b : Fin n) → Fin (bs b.succ).arity) :
        c (Fin.cons i p₀) 0 = c (Fin.cons i q) 0 :=
      hc.1 _ _ 0 fun b' hb' => by
        rw [Fin.le_zero_iff.mp hb']
        simp
    refine ⟨fun i => c (Fin.cons i p₀) 0, ?_, fun i => ⟨fun q => Fin.tail (c (Fin.cons i q)),
      ⟨fun q q' b hb => ?_, fun q b => ?_⟩, fun q => ?_⟩⟩
    · have h := hc.2 (Fin.cons ⟨0, (bs 0).arity_pos⟩ p₀) 0
      convert h using 1
      funext j
      rw [Fin.update_cons_zero]
    · refine hc.1 _ _ b.succ fun b' hb' => ?_
      induction b' using Fin.cases with
      | zero => simp
      | succ b' => simpa using hb b' (Fin.succ_le_succ_iff.mp hb')
    · have h := hc.2 (Fin.cons i q) b.succ
      convert h using 1
      funext j
      simp only [Fin.tail, Fin.cons_update]
    · beta_reduce
      rw [h0 i q]
      simpa only [Fin.cons_self_tail] using hS (Fin.cons i q)

/-- A set is qualified for the nested shape of the blocks `bs` exactly when it contains a tree of
the blocks, indexed by paths. -/
private theorem blocksNodeShape_qualified_iff :
    ∀ (n : ℕ) (bs : Fin n → Block) (S : Set ((b : Fin n) → (bs b).Point)),
      (blocksNodeShape n bs).Qualified S ↔ ∃ c, IsPathTree bs c ∧ ∀ p, c p ∈ S
  | 0, bs, S => (NodeShape.single_qualified_iff S).trans
      ⟨fun ⟨x, hx⟩ => ⟨fun _ => x, ⟨fun _ _ b => b.elim0, fun _ b => b.elim0⟩, fun _ => hx⟩,
        fun ⟨c, _, hc⟩ => ⟨_, hc finZeroElim⟩⟩
  | n + 1, bs, S => by
    refine (NodeShape.map_qualified_iff _ _ S).trans ?_
    refine NodeShape.nest_qualified_iff.trans ?_
    refine ((bs 0).nodeShape_qualified_iff _).trans ?_
    refine Iff.trans ?_ (exists_isPathTree_succ_iff bs S)
    refine exists_congr fun s => and_congr_right fun _ => forall_congr' fun i => ?_
    exact blocksNodeShape_qualified_iff n (fun b => bs b.succ) _

/-- **A set is qualified for the shape of a layout** exactly when it contains a tree of the
layout. -/
theorem nodeShape_qualified_iff (S : Set L.Point) :
    L.nodeShape.Qualified S ↔ ∃ c : Fin L.arity → L.Point, L.IsTree c ∧ ∀ i, c i ∈ S := by
  refine (blocksNodeShape_qualified_iff L.depth L.block S).trans ⟨?_, ?_⟩
  · rintro ⟨c, hc, hS⟩
    refine ⟨c ∘ L.pathEquiv.symm, ?_, fun i => hS _⟩
    change IsPathTree L.block ((c ∘ L.pathEquiv.symm) ∘ L.pathEquiv)
    rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  · rintro ⟨c, hc, hS⟩
    exact ⟨c ∘ L.pathEquiv, hc, fun p => hS _⟩

/-- The error of the nested shape of the blocks `bs` under the uniform draw is at most the sum of
the errors of the blocks. -/
private theorem blocksNodeShape_error_le :
    ∀ (n : ℕ) (bs : Fin n → Block) [∀ b u, Fintype ((bs b).Alphabet u)]
      [SampleableType ((b : Fin n) → (bs b).Point)],
      (blocksNodeShape n bs).error ($ᵗ ((b : Fin n) → (bs b).Point)) ≤
        ∑ b, (((bs b).error : ℝ≥0) : ℝ≥0∞)
  | 0, bs, _, _ => (NodeShape.single_error _).trans_le zero_le
  | n + 1, bs, _, _ => by
    obtain ⟨x⟩ := SampleableType.nonempty ((b : Fin (n + 1)) → (bs b).Point)
    have : ∀ b u, Nonempty ((bs b).Alphabet u) := fun b u => ⟨x b u⟩
    let : SampleableType (bs 0).Point := SampleableType.piOfFintype _
    let : SampleableType ((b : Fin n) → (bs b.succ).Point) := by
      classical
      exact SampleableType.piOfFintype _
    have hdist : (letI : MeasurableSpace ((b : Fin (n + 1)) → (bs b).Point) := ⊤;
        𝒟[$ᵗ ((b : Fin (n + 1)) → (bs b).Point)] =
          𝒟[Fin.consEquiv (fun b => (bs b).Point) <$>
            ($ᵗ (bs 0).Point >>= fun y =>
              $ᵗ ((b : Fin n) → (bs b.succ).Point) >>= fun z => pure (y, z))]) := by
      let : MeasurableSpace ((b : Fin (n + 1)) → (bs b).Point) := ⊤
      rw [← SampleableType.uniformSample_prod_eq_bind, SampleableType.evalDist_uniformSample]
      exact (SampleableType.evalDist_ofEquiv _).symm
    change (NodeShape.map (Fin.consEquiv fun b => (bs b).Point)
      (NodeShape.nest (bs 0).nodeShape (blocksNodeShape n fun b => bs b.succ))).error _ ≤ _
    rw [NodeShape.error_congr _ hdist, NodeShape.map_error, Fin.sum_univ_succ]
    exact (NodeShape.nest_error_le _ _ _ _).trans
      (add_le_add ((bs 0).nodeShape_error_le) (blocksNodeShape_error_le n fun b => bs b.succ))

/-- **The error of the shape of a layout under the uniform draw is at most `Layout.error`**, the
sum of the errors of its blocks. -/
theorem nodeShape_error_le [∀ b u, Fintype ((L.block b).Alphabet u)] [SampleableType L.Point] :
    L.nodeShape.error ($ᵗ L.Point) ≤ ((L.error : ℝ≥0) : ℝ≥0∞) := by
  rw [Layout.error, NNRat.cast_sum, ENNReal.ofNNReal_finsetSum]
  exact blocksNodeShape_error_le L.depth L.block

end Layout

end CoordinateWise
