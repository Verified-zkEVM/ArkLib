/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import SumcheckRuntime

/-!
# Proofs about the fixtures of the Sum-check runtime

`scripts/SumcheckRuntime.lean` (`lake exe sumcheck-runtime`) runs the two-round Sum-check over
`ZMod 17` on the quadratic `q = x² + 3xy + 2y² + 5` and the domain `{0, 1, 2}`. This module proves
facts about the same fixtures. The theorems here verify the initial claims and state the loop's
soundness at this instance; the compiled checks verify the concrete runs.

## Main results

* `SumcheckRuntimeTest.initial_mem`: the claim `15` that the honest run starts from is true.
* `SumcheckRuntimeTest.false_not_mem`: the claim `14` that the rejecting run starts from is false.
* `SumcheckRuntimeTest.nonAdaptiveSoundness`: from a false claim, every prover makes the loop
  verifier output a true final claim with probability at most `2 · 2 / 17`.
* `SumcheckRuntimeTest.quadratic_final_value`: `q(4, 4) = 16`, computed from Mathlib's evaluation
  of the polynomial rather than CompPoly's.

## Implementation notes

The language memberships reduce to sums of evaluations of a CompPoly polynomial, which the kernel
computes (`decide +kernel`). The final value goes through `CPoly.polyRingEquiv` to a Mathlib
polynomial and `norm_num`, independently of CompPoly's evaluation.
-/

namespace SumcheckRuntimeTest

open scoped ENNReal NNReal
open CPoly Interactive Sumcheck Sumcheck.Summand SumcheckRuntime

/-- The initial claim of the honest run holds: `q` sums to `15` over `{0, 1, 2}²` in `ZMod 17`. -/
theorem initial_mem : ((15, ()), quadratic) ∈ S.language D 2 := by
  change ∑ x : Fin 2 → Fin 3, quadratic.val.eval (D ∘ x) = 15
  decide +kernel

/-- The initial claim of the rejecting run is false: the sum of `q` is `15`, not `14`. -/
theorem false_not_mem : ((14, ()), quadratic) ∉ S.language D 2 := by
  change ¬ ∑ x : Fin 2 → Fin 3, quadratic.val.eval (D ∘ x) = 14
  decide +kernel

/-- **Soundness of the runtime's loop**: `Sumcheck.Summand.sumcheck_nonAdaptiveSoundness` at the
runtime's instance, with error `2 · 2 / 17` for two rounds of degree `2` over `ZMod 17`. -/
theorem nonAdaptiveSoundness :
    (Choreo.oracleVerifier (S.sumcheck D 2)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (sumcheckProtocolSpec F 2 2)⟩)
      (S.language D 2) (S.language D 0)
      ((2 : ℝ≥0∞) * (((2 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) := by
  exact_mod_cast S.sumcheck_nonAdaptiveSoundness D 2

/-- Mathlib's evaluation of the quadratic at the challenges `(4, 4)` is `16`, the final claim that
the runtime expects. -/
theorem quadratic_final_value : quadratic.val.eval ![4, 4] = 16 := by
  rw [CPoly.eval_equiv]
  change (CPoly.polyRingEquiv (n := 2) (R := F) quadratic.val).eval ![4, 4] = 16
  norm_num [quadratic, _root_.map_add, _root_.map_mul, _root_.map_pow, CPoly.coe_polyRingEquiv,
    CPoly.CMvPolynomial.fromCMvPolynomial_X, CPoly.CMvPolynomial.fromCMvPolynomial_C]
  decide

end SumcheckRuntimeTest
