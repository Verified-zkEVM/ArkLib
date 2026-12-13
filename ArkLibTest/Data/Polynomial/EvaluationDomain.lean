/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.Polynomial.CyclicAccumulator
import Mathlib.Algebra.Field.ZMod

/-!
# Evaluation domain acceptance tests

Over `ZMod 5`, the element `2` is a primitive fourth root of unity. The tests check the node order
and point set of the roots-of-unity domain, the specialization of products and vanishing to that
domain, the nodal evaluation on and off the domain, and executable interpolation.
-/

namespace ArkLibTest.EvaluationDomain

open Polynomial

private abbrev F := ZMod 5

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem primitive : IsPrimitiveRoot (2 : F) 4 := by
  apply (IsPrimitiveRoot.iff (by decide)).mpr
  constructor
  · decide
  · intro l hl hlt
    have h : ∀ i : Fin 4, 0 < i.val → (2 : F) ^ i.val ≠ 1 := by decide
    exact h ⟨l, hlt⟩ hl

private def domain : EvaluationDomain F 4 := EvaluationDomain.primitiveRoot 2 primitive

private def subgroup : FiniteDomainQuotient.Domain F :=
  FiniteDomainQuotient.rootsOfUnityDomain 2 primitive (by decide)

example : List.ofFn domain.node = [1, 2, 4, 3] := by decide

example : rootsOfUnityPoints (2 : F) primitive = {1, 2, 3, 4} := by decide

example (f : F → F) : ∏ x ∈ domain.points, f x = ∏ i : Fin 4, f (2 ^ (i : ℕ)) :=
  domain.prod_points f

example (p : F[X]) : domain.Vanishes p ↔ ZeroOn (rootsOfUnityPoints (2 : F) primitive) p :=
  domain.vanishes_iff_zeroOn p

-- The nodal evaluation `z ^ 4 - 1` vanishes on the domain and not at the point `0` outside it.
/-- info: true -/
#guard_msgs in
#eval decide (∀ x ∈ rootsOfUnityPoints (2 : F) primitive, subgroup.evalNodal x = 0)

/-- info: true -/
#guard_msgs in
#eval decide (subgroup.evalNodal 0 = 4)

private def values : Fin 4 → F := ![3, 0, 1, 4]

private def interpolant : CompPoly.CPolynomial F :=
  EvaluationDomain.Computable.interpolate domain values

-- Executable interpolation reproduces the node values.
/-- info: true -/
#guard_msgs in
#eval decide (List.ofFn (fun i => interpolant.eval (domain.node i)) = [3, 0, 1, 4])

end ArkLibTest.EvaluationDomain
