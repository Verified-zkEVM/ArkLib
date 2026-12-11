/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.Polynomial.CyclicAccumulator
import Mathlib.Algebra.Field.ZMod

/-!
# Evaluation domain and cyclic accumulator acceptance tests

Over `ZMod 5`, the element `2` is a primitive fourth root of unity. The tests check the point set
of the roots-of-unity domain, its certified nodal evaluation, the reindexing of products over the
point set, executable interpolation, and the degree budget of the recurrence residual.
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

example : (rootsOfUnityPoints (2 : F) primitive).card = 4 :=
  EvaluationDomain.card_points _

example : rootsOfUnityPoints (2 : F) primitive = {1, 2, 3, 4} := by decide

-- The certified evaluation `z ^ 4 - 1` is the nodal polynomial of the point set.
example (z : F) : subgroup.evalNodal z = (Lagrange.nodal subgroup.points id).eval z :=
  subgroup.evalNodal_eq z

example (f : F → F) : ∏ x ∈ domain.points, f x = ∏ i : Fin 4, f (2 ^ (i : ℕ)) :=
  domain.prod_points f

example (p : F[X]) : domain.Vanishes p ↔ ZeroOn (rootsOfUnityPoints (2 : F) primitive) p :=
  domain.vanishes_iff_zeroOn p

-- The recurrence residual of an accumulator of degree less than `4` against a numerator of
-- degree at most `5` and a denominator of degree at most `2` has degree at most `3 + 5`.
example (N Q Z : F[X]) (hN : N.natDegree ≤ 5) (hQ : Q.natDegree ≤ 2) (hZ : Z ∈ degreeLT F 4) :
    (CyclicAccumulator.recurrenceResidual 2 N Q Z).natDegree ≤ 8 :=
  CyclicAccumulator.natDegree_recurrenceResidual_le 2 hN hQ hZ

private def values : Fin 4 → F := ![3, 0, 1, 4]

private def interpolant : CompPoly.CPolynomial F :=
  EvaluationDomain.Computable.interpolate domain values

private def evaluationDomainRuntimeChecks : IO Unit := do
  unless (decide (∀ x ∈ rootsOfUnityPoints (2 : F) primitive, subgroup.evalNodal x = 0)) do
    throw (IO.userError "The nodal evaluation must vanish on every root of unity")
  unless (subgroup.evalNodal 0 = 4) do
    throw (IO.userError "Unexpected nodal value at zero")
  unless (List.ofFn (fun i => interpolant.eval (domain.node i)) = [3, 0, 1, 4]) do
    throw (IO.userError "Executable interpolation must reproduce the node values")
  IO.println "Evaluation domain runtime checks passed."

/-- info: Evaluation domain runtime checks passed. -/
#guard_msgs in
#eval evaluationDomainRuntimeChecks

end ArkLibTest.EvaluationDomain
