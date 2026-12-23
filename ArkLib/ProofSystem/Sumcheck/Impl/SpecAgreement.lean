/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Impl.IndexedProjection
public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound

/-!
# The computable round message agrees with the specification

`Sumcheck.Impl.Computable.indexedMessage` computes the honest round message on CompPoly's
carriers. `Sumcheck.Spec.SingleRound.projectedRoundPolynomial` defines the same message on Mathlib
polynomials. `toMessage_indexedMessage` states that the first denotes the second, when the domain
is an embedding of `Fin m`.
-/

@[expose] public section

open MvPolynomial CPoly

namespace Sumcheck.Impl.Computable

variable {F : Type} [Field F] [DecidableEq F]

/-- The computable round message denotes the round polynomial of the specification: the sum of
the restrictions of the polynomial over the suffix points of the domain `D`. -/
theorem toMessage_indexedMessage {n deg m : ℕ} (D : Fin m ↪ F) (i : Fin n)
    (c : Fin i.castSucc → F) (p : CMvPolynomial n F) (hp : ∀ j, p.degreeOf j ≤ deg) :
    Sumcheck.Impl.Representation.toMessage F deg
        (Sumcheck.Impl.Computable.indexedMessage (⇑D) i c p hp) =
      Sumcheck.Spec.SingleRound.projectedRoundPolynomial F n deg D i c
        (Sumcheck.Impl.Computable.toRestrictDegree p hp) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    apply Subtype.ext
    rw [Sumcheck.Impl.Representation.toMessage_val]
    change (Sumcheck.Impl.Computable.indexedRoundPolynomial (⇑D) i c p).toPoly =
      ∑ x ∈ (Finset.univ.map D) ^ᶠ (n + 1 - 1 - i),
        (fromCMvPolynomial p).evalExcept i (Sumcheck.Spec.SingleRound.roundSuffix F (n + 1) i c x)
    rw [Sumcheck.Impl.Computable.indexedRoundPolynomial_toPoly]
    classical
    rw [Finset.map_eq_image, Fintype.piFinset_image, Fintype.piFinset_univ,
      Finset.sum_image fun b _ b' _ h ↦ funext fun i ↦ D.injective (congrFun h i)]
    rfl

end Sumcheck.Impl.Computable

end
