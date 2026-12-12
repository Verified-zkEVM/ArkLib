/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.LayoutTreeFinder
import ArkLibTest.OracleReduction.Security.CoordinateWiseSpecialSoundness.BlockStructure

/-!
# The tree finder of a layout: concrete tests

The fixtures are those of the structure test: coordinates over `ZMod 5` and `ZMod 3` with
thresholds `(3, 2)`, as one block (`flatLayout`, `4` leaves) and as two blocks of one coordinate
each (`nestedLayout`, `3 * 2 = 6` leaves). Both have the error `2/5 + 1/3 = 11/15`, below one.

* The tree finder of each layout meets its contract at error `11/15`, with cost `4` for the flat
  layout and `6` for the nested one, evaluated from the statement of
  `Layout.isTreeFinder_treeFinder`. The points of every block of both layouts have the computable
  sampler of their `FinEnum` instance.
* The tree finder is computable and is run on every outcome of its coins against the function that
  accepts every point: every outcome is a tree found with one call per leaf.
* The leaves of a returned tree form a tree of the layout, so they are never the family
  `collapsedTree`, which repeats a label below a prefix.
* The acceptance function accepts every leaf of a returned tree, so against the function that
  rejects every point the finder returns no tree.
* The file pins the axioms of `Layout.isTreeFinder_treeFinder`,
  `Layout.isTree_of_mem_support_runFinder_treeFinder` and `Block.isFinder_blockFinder`.
-/

open CoordinateWise CoordinateWiseLayoutTest OracleComp Rewinding

open scoped ENNReal NNReal

namespace CoordinateWiseTreeFinderTest

/-- The error of the flat layout is `2/5 + 1/3 = 11/15`. -/
theorem flatLayout_error : flatLayout.error = 11 / 15 := by
  simp only [Layout.error, Block.error, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two]
  have h5 : Fintype.card (alph 0) = 5 := by decide
  have h3 : Fintype.card (alph 1) = 3 := by decide
  simp only [k, h5, h3]
  norm_num

/-- The error of the nested layout is the same sum. -/
theorem nestedLayout_error : nestedLayout.error = 11 / 15 :=
  (Layout.error_nested_eq_error_flat 2 alph k).trans flatLayout_error

/-- The error `11/15` read in `ℝ≥0∞`. -/
theorem coe_eleven_fifteenths : (((11 / 15 : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = 11 / 15 := by
  rw [NNRat.cast_div, NNRat.cast_ofNat, NNRat.cast_ofNat, ENNReal.coe_div (by norm_num)]
  rfl

/-- The points of every block of both layouts have the computable sampler of their `FinEnum`
instance. -/
example : (∀ b, SampleableType (flatLayout.block b).Point) ×
    (∀ b, SampleableType (nestedLayout.block b).Point) :=
  (fun _ => inferInstance, fun _ => inferInstance)

/-- The tree finder of the flat layout meets its contract at error `11/15` and cost `4`. -/
example [∀ b, SampleableType (flatLayout.block b).Point] :
    IsTreeFinder (fun b => (flatLayout.block b).arity) (fun b => (flatLayout.block b).IsStar)
      flatLayout.treeFinder (11 / 15) 4 := by
  have h := flatLayout.isTreeFinder_treeFinder
  rwa [flatLayout_error, coe_eleven_fifteenths, show flatLayout.arity = 4 by decide,
    Nat.cast_ofNat] at h

/-- The tree finder of the nested layout meets its contract at error `11/15` and cost `6`. -/
example [∀ b, SampleableType (nestedLayout.block b).Point] :
    IsTreeFinder (fun b => (nestedLayout.block b).arity) (fun b => (nestedLayout.block b).IsStar)
      nestedLayout.treeFinder (11 / 15) 6 := by
  have h := nestedLayout.isTreeFinder_treeFinder
  rwa [nestedLayout_error, coe_eleven_fifteenths, show nestedLayout.arity = 6 by decide,
    Nat.cast_ofNat] at h

/-- The leaves of a tree that the tree finder of the nested layout returns are never
`collapsedTree`. -/
example [∀ b, SampleableType (nestedLayout.block b).Point] (f : nestedLayout.Point → Bool)
    {z : Option (VecTree (fun b => (nestedLayout.block b).Point)
      fun b => (nestedLayout.block b).arity) × ℕ}
    (hz : z ∈ support (runFinder nestedLayout.treeFinder f))
    {t : VecTree (fun b => (nestedLayout.block b).Point) fun b => (nestedLayout.block b).arity}
    (ht : z.1 = some t) :
    (fun i => t.leaf (nestedLayout.pathEquiv.symm i)) ≠ collapsedTree := by
  intro h
  have htree := (nestedLayout.isTree_of_mem_support_runFinder_treeFinder f hz ht).1
  rw [h] at htree
  revert htree
  unfold Layout.IsTree
  decide +kernel

/-- Against the acceptance function that rejects every point, the tree finder of the nested layout
returns no tree. -/
example [∀ b, SampleableType (nestedLayout.block b).Point]
    {z : Option (VecTree (fun b => (nestedLayout.block b).Point)
      fun b => (nestedLayout.block b).arity) × ℕ}
    (hz : z ∈ support (runFinder nestedLayout.treeFinder fun _ => false)) : z.1 = none := by
  cases ht : z.1 with
  | none => rfl
  | some t =>
    have h := (nestedLayout.isTree_of_mem_support_runFinder_treeFinder _ hz ht).2 ⟨0, by decide⟩
    simp at h

/-! The tree finder of each layout, run on every outcome of its coins against the function that
accepts every point: every outcome is a tree found with one call per leaf, `4` for the flat layout
and `6` for the nested one. -/

/-- info: (true, true) -/
#guard_msgs in
#eval ((samplerOutcomes (runFinder flatLayout.treeFinder fun _ => true)).all
    fun z => z.1.isSome && z.2 == 4,
  (samplerOutcomes (runFinder nestedLayout.treeFinder fun _ => true)).all
    fun z => z.1.isSome && z.2 == 6)

end CoordinateWiseTreeFinderTest

/--
info: 'CoordinateWise.Layout.isTreeFinder_treeFinder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CoordinateWise.Layout.isTreeFinder_treeFinder

/--
info: 'CoordinateWise.Layout.isTree_of_mem_support_runFinder_treeFinder' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CoordinateWise.Layout.isTree_of_mem_support_runFinder_treeFinder

/--
info: 'CoordinateWise.Block.isFinder_blockFinder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CoordinateWise.Block.isFinder_blockFinder
