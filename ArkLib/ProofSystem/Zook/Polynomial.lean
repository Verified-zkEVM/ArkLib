/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Defs

/-! # ZOOK: univariate polynomials with coefficients in a module

`M_{<d}[X]` of [CFW26] is the type of coefficient vectors `Fin d → M`. A polynomial is evaluated at
a ring element through the right action.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open scoped RightActions

variable {R M : Type} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M] {d : ℕ}

/-- `M_{<d}[X]`: the coefficients of a univariate polynomial of degree less than `d`. -/
abbrev UniPoly (M : Type) (d : ℕ) : Type := Fin d → M

/-- `ĥ(x) = ∑ᵢ cᵢ · xⁱ`. -/
def UniPoly.eval (h : UniPoly M d) (x : R) : M :=
  ∑ i : Fin d, h i <• x ^ i.val

theorem UniPoly.eval_zero (x : R) : (0 : UniPoly M d).eval x = 0 := by
  simp [UniPoly.eval]

theorem UniPoly.eval_add (h h' : UniPoly M d) (x : R) :
    (h + h').eval x = h.eval x + h'.eval x := by
  simp [UniPoly.eval, smul_add, Finset.sum_add_distrib]

end Zook

end Whir

end
