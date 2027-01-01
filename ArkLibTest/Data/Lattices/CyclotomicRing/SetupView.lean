/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Data.Lattices.CyclotomicRing.SetupView

/-!
# Overlapping views of four coefficients

A one-entry matrix and an exact-fit two-entry matrix share their first entry.

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLib.Lattices.SetupView

open CyclotomicModulus OracleComp
open scoped Rq

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Entry := Rq (powTwoCyclotomic (R := ZMod 5) 1)

example (s : Fin 4 → ZMod 5) :
    read 1 1 1 (by decide) s 0 0 = read 1 1 2 (by decide) s 0 0 := by
  apply (Rq.powTwoCoeffEquiv 1).injective
  funext k
  change (read 1 1 1 _ s 0 0).val.coeff k.val = (read 1 1 2 _ s 0 0).val.coeff k.val
  rw [read_coeff, read_coeff]
  rfl

example :
    (do let s ← $ᵗ (Fin 4 → ZMod 5); pure (read 1 1 2 (by decide) s)) =ᵈ
      ($ᵗ (PolyMatrix Entry 1 2) : ProbComp _) := by
  refine (read_uniform (split (R := ZMod 5) 1 1 2 (N := 4) (by decide))
    (fun A _ ↦ pure A)).trans ?_
  apply evalDistEq_iff_evalDist_eq.mpr
  let : MeasurableSpace (PolyMatrix Entry 1 2) := ⊤
  exact (evalDist_bind_congr _ _ pure fun _ ↦ evalDist_bind_const _ _).trans (by simp)

/-- info: [[4, 0], [2, 3]] -/
#guard_msgs in
#eval show List (List ℕ) from
  let s : Fin 4 → ZMod 5 := ![0, 1, 2, 3]
  let M : PolyMatrix Entry 1 1 := Matrix.of fun _ _ ↦ (Rq.powTwoCoeffEquiv 1).symm ![4, 0]
  let e := split (R := ZMod 5) 1 1 1 (N := 4) (by decide)
  let t := e.symm (M, (e s).2)
  let B := read 1 1 2 (by decide) t
  List.ofFn fun j ↦ List.ofFn fun k ↦ (Rq.powTwoCoeffEquiv 1 (B 0 j) k).val

/--
info: 'ArkLib.Lattices.SetupView.read_uniform' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_uniform

end ArkLib.Lattices.SetupView
