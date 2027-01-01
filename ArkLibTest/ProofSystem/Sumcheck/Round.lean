/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import ArkLib.ProofSystem.Sumcheck.Round
import Mathlib.Data.ZMod.Basic

/-!
# A false Sum-check claim that passes the round sum check

Over `ZMod 5` on the singleton domain `{0}`, the zero polynomial has sum zero. The constant
message `1` passes the sum check for the false target `1`.
-/

namespace Sumcheck.RoundTest

open Polynomial

noncomputable section

private abbrev F := ZMod 5

private def domain : Fin 1 ↪ F :=
  ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

private def inputPoly : F⦃≤ 0⦄[X] := ⟨0, by simp⟩

private def sentPoly : F⦃≤ 0⦄[X] := ⟨1, by simp [Polynomial.mem_degreeLE]⟩

/-- The original zero polynomial does not satisfy the claimed sum one. -/
theorem input_sum_fails :
    ¬ (∑ x ∈ Finset.univ.map domain, inputPoly.val.eval x) = (1 : F) := by
  change ¬ (∑ x ∈ Finset.univ.map domain, (0 : F[X]).eval x) = (1 : F)
  simpa using (show (0 : F) ≠ 1 by decide)

/-- The dishonest constant message nevertheless satisfies the verifier's sum guard. -/
theorem message_sum_passes :
    ∑ x ∈ Finset.univ.map domain, sentPoly.val.eval x = (1 : F) := by
  simp [sentPoly, domain]

end

end Sumcheck.RoundTest
