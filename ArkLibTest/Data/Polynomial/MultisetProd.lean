/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Merlin Conrad
-/

import ArkLib.Data.Polynomial.MultisetProd
import Mathlib.Algebra.Field.ZMod

/-!
# Multiset product polynomial acceptance tests

Check that the univariate multiset product polynomial `∏ a ∈ s, (X - C a)` has the expected empty
and insert behaviour, that its roots recover the source multiset with exact natural multiplicities
over integral domains (including the field `ZMod 7`, i.e. in positive characteristic), that it is
never zero there, and that the multiset-to-polynomial map is injective.
-/

open Polynomial Polynomial.MultisetProd

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- The empty multiset gives the constant polynomial `1`.
example : multisetProdPoly (0 : Multiset ℚ) = 1 := multisetProdPoly_zero

-- Inserting `a` into `s` multiplies by the linear factor `X - C a`.
example (s : Multiset ℚ) (a : ℚ) :
    multisetProdPoly (a ::ₘ s) = (X - C a) * multisetProdPoly s :=
  multisetProdPoly_cons a s

-- Over `ℚ` the roots recover the multiset with exact multiplicities (here `2` twice).
example : (multisetProdPoly ((1 : ℚ) ::ₘ (2 : ℚ) ::ₘ (2 : ℚ) ::ₘ 0)).roots =
    (1 : ℚ) ::ₘ (2 : ℚ) ::ₘ (2 : ℚ) ::ₘ 0 :=
  roots_multisetProdPoly _

-- The same holds over the field `ZMod 7`, i.e. in positive characteristic.
example : (multisetProdPoly ((3 : ZMod 7) ::ₘ (3 : ZMod 7) ::ₘ 0)).roots =
    (3 : ZMod 7) ::ₘ (3 : ZMod 7) ::ₘ 0 :=
  roots_multisetProdPoly _

-- Over an integral domain the product polynomial is never zero.
example : multisetProdPoly ((1 : ℚ) ::ₘ (2 : ℚ) ::ₘ 0) ≠ 0 :=
  multisetProdPoly_ne_zero _

-- The multiset-to-polynomial map is injective over `ℚ` and over `ZMod 7`.
example : Function.Injective (multisetProdPoly (R := ℚ)) := multisetProdPoly_injective

example : Function.Injective (multisetProdPoly (R := ZMod 7)) := multisetProdPoly_injective
