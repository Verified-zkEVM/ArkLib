/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, scaraven, Tom Wambsgans, XC0R
-/

import ArkLib.Data.Polynomial.GrandProduct
import Mathlib.Algebra.Field.ZMod

/-!
# Grand products of linear fingerprints: acceptance tests

Multiplicities remain visible in characteristic two. In dimension zero the collision count is
attained: a singleton and the empty multiset agree at exactly one of the two points. A `β` equal
to a fingerprint weight makes unequal multisets agree everywhere, so the count needs independent
coordinates. A padding leaf is never zero, the zero tuple's included, so a padded product still
determines its tuples.
-/

open MvPolynomial

example (t : Vector (ZMod 2) 16) :
    grandProductPoly ({t, t} : Multiset _) ≠ grandProductPoly (0 : Multiset _) := by
  intro h
  have hc := congrArg Multiset.card (grandProductPoly_injective h)
  simp at hc

example (t : Vector (ZMod 2) 16) :
    grandProductPoly ({t} : Multiset _) ≠ grandProductPoly ({t, t} : Multiset _) := by
  intro h
  have hc := congrArg Multiset.card (grandProductPoly_injective h)
  simp at hc

-- With `β` equal to the fingerprint weight, unequal multisets agree at every point.
example (a : ZMod 2) :
    MvPolynomial.eval (fun i : Option (Fin 1) ↦ i.elim a fun _ ↦ a)
        (grandProductPoly ({#v[1]} : Multiset (Vector (ZMod 2) 1))) =
      MvPolynomial.eval (fun i : Option (Fin 1) ↦ i.elim a fun _ ↦ a)
        (grandProductPoly ({#v[1], #v[1]} : Multiset (Vector (ZMod 2) 1))) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, eval₂_grandProductPoly, eval₂_grandProductPoly]
  simp

example {F : Type} [Field F] (M N : Multiset (Vector F 16)) {cap : ℕ}
    (hM : M.card ≤ cap) (hN : N.card ≤ cap) :
    (grandProductPoly M - grandProductPoly N).totalDegree ≤ cap :=
  totalDegree_grandProduct_difference_le M N hM hN

-- Padding by zero tuples or by any other tuples keeps the tuples readable.
example (t u d : Vector (ZMod 2) 16) (h : t ≠ u) :
    paddedProductPoly {0, d} {t} ≠ paddedProductPoly {d, d} {u} := fun hp ↦
  h (by simpa using paddedProductPoly_eq hp)

-- The collision count is attained in dimension zero: `{()}` and `∅` agree at one of the two
-- points, and the bound `1 * 2 ^ 0` is `1`.
example : (Finset.univ.filter fun x : Option (Fin 0) → ZMod 2 ↦
      MvPolynomial.eval x (grandProductPoly ({#v[]} : Multiset (Vector (ZMod 2) 0))) =
        MvPolynomial.eval x (grandProductPoly (0 : Multiset (Vector (ZMod 2) 0)))).card =
    1 * Fintype.card (ZMod 2) ^ 0 := by
  refine le_antisymm (card_grandProduct_collision_le _ _ (by simp) (by simp) (by simp)) ?_
  refine Finset.one_le_card.mpr ⟨fun _ ↦ 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [grandProductPoly, fingerprintFactorPoly, fingerprintPoly]
