/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: aryaethn
-/
module

public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.LayoutBlockFinder
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.LayoutVecTree
public import VCVio.CryptoFoundations.CoordinateFork.BlockTreeFinder

/-!
  # The tree finder of a layout

  VCVio's `OracleComp.blockTreeFinder` searches a sequence of blocks for an accepting challenge
  tree. Every round draws a uniform centre and runs the finder on the later rounds below it. Then
  at every coordinate `u` it draws neighbours that differ from the centre at `u` alone, until
  `k u - 1` of them have a successful search on the later rounds below them. The rounds of
  `CoordinateWise.Layout.treeFinder L` are the blocks of a layout `L` of [DBKVBGLZT26], read in
  order.

  `CoordinateWise.Layout.isTreeFinder_treeFinder` gives its tree-finder contract in the terms of the
  layout: every node of a returned tree is a star of its block (`Block.IsStar`), the error is
  `Layout.error`, the sum of the block errors, and the expected number of acceptance-oracle calls is
  at most `Layout.arity`, the number of leaves. VCVio's contract has the error
  `1 - ∏ b, (1 - κ b)` for the block errors `κ b`, which is at most their sum. The sampler of the
  points of every block makes every alphabet nonempty (`SampleableType.nonempty`), which is the
  hypothesis of `Block.coe_error`: the divisions of `Block.error` in `ℚ≥0` agree with those in
  `ℝ≥0∞`. The leaves of a returned tree form a tree of the layout
  (`CoordinateWise.Layout.isTree_of_mem_support_runFinder_treeFinder`).

  ## Computability

  `Layout.treeFinder` is computable given computable samplers of the points: VCVio sequences the
  coordinates of a block in the order of their `FinEnum` instance (`Fin` has one) and lists every
  alphabet in the order of its `FinEnum` instance, which the caller passes as an instance
  argument.

  ## Main results

  - `CoordinateWise.Layout.treeFinder`: VCVio's multi-round block finder on the blocks of a layout.
  - `CoordinateWise.Layout.isTreeFinder_treeFinder`: the contract at error `Layout.error` and cost
    `Layout.arity`, with the stars of the blocks as node predicate.
  - `CoordinateWise.Layout.isTree_of_mem_support_runFinder_treeFinder`: a returned tree is a tree of
    the layout with accepted leaves.

  ## References

  * [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
      Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
      Scheme*][DBKVBGLZT26]
-/

@[expose] public section

open OracleComp Rewinding

open scoped ENNReal NNReal

namespace CoordinateWise.Layout

variable (L : Layout) [∀ b u, Fintype ((L.block b).Alphabet u)]
  [∀ b u, DecidableEq ((L.block b).Alphabet u)] [∀ b u, FinEnum ((L.block b).Alphabet u)]
  [∀ b, SampleableType (L.block b).Point]

/-- The tree finder of a layout: VCVio's multi-round block finder `OracleComp.blockTreeFinder`,
with one round per block of the layout, in order. It draws its coins from `unifSpec` and queries
the acceptance oracle `accSpec` on the leaves it tries. It returns either `none` or a `VecTree` with
`(L.block b).arity` children at every node of depth `b`. -/
def treeFinder : OracleComp (unifSpec + accSpec fun b => (L.block b).Point)
    (Option (VecTree (fun b => (L.block b).Point) fun b => (L.block b).arity)) :=
  blockTreeFinder L.depth (fun b => Fin (L.block b).width) (fun b => (L.block b).Alphabet)
    fun b => (L.block b).threshold

/-- **The contract of the tree finder of a layout.** Against every acceptance function `f`: every
node of a returned tree is a star of its block and `f` accepts every leaf; the acceptance rate `ε`
of `f` and the probability `p` that the finder returns a tree satisfy `ε ≤ κ + (1 - κ) p` for the
error `κ = Layout.error L`; and the expected number of acceptance-oracle calls is at most
`Layout.arity L`.

The error is the sum of the block errors. `OracleComp.isTreeFinder_blockTreeFinder` gives the
sharper error `1 - ∏ b, (1 - (L.block b).error)`, which is below `1` whenever every block error
is, even when their sum is not. -/
theorem isTreeFinder_treeFinder :
    IsTreeFinder (fun b => (L.block b).arity) (fun b => (L.block b).IsStar) L.treeFinder
      ((L.error : ℝ≥0) : ℝ≥0∞) (L.arity : ℝ≥0∞) := by
  have hcost : (∏ b, (blockArity (L.block b).threshold : ℝ≥0∞)) = (L.arity : ℝ≥0∞) := by
    rw [arity, Nat.cast_prod]
    rfl
  have hne (b : Fin L.depth) (u : Fin (L.block b).width) : Nonempty ((L.block b).Alphabet u) :=
    have ⟨x⟩ := SampleableType.nonempty (L.block b).Point
    ⟨x u⟩
  refine (isTreeFinder_blockTreeFinder L.depth (fun b => Fin (L.block b).width)
    (fun b => (L.block b).Alphabet) fun b => (L.block b).threshold).mono
      (fun b ch hch => ((L.block b).isStar_iff_isBlockSpecialSound ch).mpr hch.2) ?_ hcost.le
  calc _ ≤ ∑ b, blockError (S := (L.block b).Alphabet) (L.block b).threshold :=
        blockTreeError_le_sum _ _
    _ = ∑ b, (((L.block b).error : ℝ≥0) : ℝ≥0∞) :=
        Finset.sum_congr rfl fun b _ => ((L.block b).coe_error (hne b)).symm
    _ = _ := by rw [error, NNRat.cast_sum, ENNReal.ofNNReal_finsetSum]

omit [∀ b u, Fintype ((L.block b).Alphabet u)] in
/-- **A returned tree is a tree of the layout.** Every tree that the tree finder of a layout returns
against an acceptance function `f`, read through `Layout.pathEquiv`, is a tree of the layout
(`Layout.IsTree`) whose leaves `f` accepts. -/
theorem isTree_of_mem_support_runFinder_treeFinder (f : L.Point → Bool)
    {z : Option (VecTree (fun b => (L.block b).Point) fun b => (L.block b).arity) × ℕ}
    (hz : z ∈ support (runFinder L.treeFinder f))
    {t : VecTree (fun b => (L.block b).Point) fun b => (L.block b).arity} (ht : z.1 = some t) :
    L.IsTree (fun i => t.leaf (L.pathEquiv.symm i)) ∧
      ∀ i, f (t.leaf (L.pathEquiv.symm i)) = true := by
  obtain ⟨hstruct, hacc⟩ := (L.isTreeFinder_treeFinder).sound f z hz t ht
  exact ⟨(L.isTree_iff_vecTree _).mpr ⟨t, hstruct, fun p => by simp⟩, fun i => hacc _⟩

end CoordinateWise.Layout
