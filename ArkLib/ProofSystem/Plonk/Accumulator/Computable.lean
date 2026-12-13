/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Plonk.Accumulator.Residual
public import ArkLib.ProofSystem.Plonk.Encoding.Computable

/-! # Executable Plonk accumulators

Coefficient arrays compute the numerator and the denominator. Their interpretations agree with
the mathematical polynomials. `CyclicAccumulator.Computable` computes the honest accumulator and
its two residuals.
-/

@[expose] public section

namespace Plonk.Computable

open CompPoly
open scoped BigOperators

variable {F : Type} [Field F] [BEq F] [LawfulBEq F] {n : ℕ}

/-- Compute the numerator product from the three wire polynomials. -/
def accumulatorNumerator (a : Fin 3 → CPolynomial F) (k : Fin 3 → F) (β γ : F) :
    CPolynomial F :=
  ∏ c, (a c + CPolynomial.C (β * k c) * CPolynomial.X + CPolynomial.C γ)

/-- Compute the denominator product from the wire and permutation polynomials. -/
def accumulatorDenominator (a s : Fin 3 → CPolynomial F) (β γ : F) : CPolynomial F :=
  ∏ c, (a c + CPolynomial.C β * s c + CPolynomial.C γ)

/-- The executable numerator agrees with any degree-bounded representatives of its wires. -/
theorem accumulatorNumerator_toPoly (a : Fin 3 → CPolynomial F)
    (p : Fin 3 → Polynomial.degreeLT F n) (ha : ∀ c, (a c).toPoly = (p c).val)
    (k : Fin 3 → F) (β γ : F) :
    (accumulatorNumerator a k β γ).toPoly = Plonk.accumulatorNumerator p k β γ := by
  simp [accumulatorNumerator, Plonk.accumulatorNumerator, ha]

/-- The executable denominator agrees with degree-bounded wire and permutation representatives. -/
theorem accumulatorDenominator_toPoly (a s : Fin 3 → CPolynomial F)
    (p t : Fin 3 → Polynomial.degreeLT F n)
    (ha : ∀ c, (a c).toPoly = (p c).val) (hs : ∀ c, (s c).toPoly = (t c).val)
    (β γ : F) :
    (accumulatorDenominator a s β γ).toPoly = Plonk.accumulatorDenominator p t β γ := by
  simp [accumulatorDenominator, Plonk.accumulatorDenominator, ha, hs]

end Plonk.Computable
