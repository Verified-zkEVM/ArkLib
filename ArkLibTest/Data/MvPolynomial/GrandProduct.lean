/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, scaraven, Tom Wambsgans, XC0R

Derived-source notice:
Copyright 2026 Succinct Labs, Benedikt Bunz, and William Wang
Licensed under the Apache License, Version 2.0.
Copyright (c) 2026 leanEthereum
Copyright (c) 2026 leanerVM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, scaraven, Tom Wambsgans
Modified for ArkLib: classic test file, `open MvPolynomial`, comments rewritten, examples added.
Source:
https://github.com/leanEthereum/leanVM/blob/c5d7cdbbe949ffa795ff31eab884b24ef903a3fe/formal/lean_vm/tests/LeanVMTests/Protocol/GrandProductPoly.lean
-/

import ArkLib.Data.MvPolynomial.GrandProduct
import Mathlib.Algebra.Field.ZMod

/-!
# Grand products of linear fingerprints: acceptance tests

Multiplicities remain visible in characteristic two, also between multisets of the same size.
A padding leaf is never zero, the zero tuple's included, so a padded product still determines its
tuples.

In dimension zero the collision count is attained: a singleton and the empty multiset agree at
exactly one of the two points. Over `ZMod 2` the multisets `{#v[1]}` and `{#v[1], #v[1]}` agree
on the diagonal $\beta = A_0$. Over `ZMod 3` the same multisets agree on the whole diagonal,
three of the 9 points. On the full grid they agree at no more than 6 of the 9 points. On the
diagonal the agreement rate is $1$, above the full-grid bound $2/3$, so the count needs $\beta$
independent of the weights. The padded count is attained at $\mathrm{cap} = 2$ over `ZMod 3`,
with one padding leaf on each side. There the products agree at exactly 6 of the 9 points.

The collision count assumes `IsDomain`, and it needs it. Over `ZMod 6`, which has zero divisors,
the multisets `{#v[0], #v[1]}` and `{#v[3], #v[4]}` have the same grand product $X^2 - A_0 X$.
They agree at all 36 points of the full grid, more than the $2 \cdot 6^1 = 12$ points that the
count allows.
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

-- Same size, different multiplicities: `{t, t, u}` and `{t, u, u}` have different grand products.
example (t u : Vector (ZMod 2) 16) (h : t ≠ u) :
    grandProductPoly ({t, t, u} : Multiset _) ≠ grandProductPoly ({t, u, u} : Multiset _) := by
  intro hp
  have hc := congrArg (Multiset.count t) (grandProductPoly_injective hp)
  simp [h] at hc

-- Over `ZMod 2`, the multisets agree at every point of the diagonal `β = A_0`.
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

-- Over `ZMod 3`, with the tuples of the `ZMod 2` example: the multisets agree at every point of
-- the diagonal `β = A_0`, three of the `9` points. On the full grid they agree at no more than
-- `2 * 3 ^ 1 = 6` points, a fraction of `2 / 3`, so the count is a full-grid statement.
example :
    (∀ a : ZMod 3,
      MvPolynomial.eval (fun i : Option (Fin 1) ↦ i.elim a fun _ ↦ a)
          (grandProductPoly ({#v[1]} : Multiset (Vector (ZMod 3) 1))) =
        MvPolynomial.eval (fun i : Option (Fin 1) ↦ i.elim a fun _ ↦ a)
          (grandProductPoly ({#v[1], #v[1]} : Multiset (Vector (ZMod 3) 1)))) ∧
    (Finset.univ.filter fun x : Option (Fin 1) → ZMod 3 ↦
      MvPolynomial.eval x (grandProductPoly ({#v[1]} : Multiset (Vector (ZMod 3) 1))) =
        MvPolynomial.eval x (grandProductPoly {#v[1], #v[1]})).card ≤
      2 * Fintype.card (ZMod 3) ^ 1 := by
  refine ⟨fun a ↦ ?_, card_grandProduct_collision_le _ _ ?_ (by simp) (by simp)⟩
  · rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, eval₂_grandProductPoly,
      eval₂_grandProductPoly]
    simp
  · intro h
    have hc := congrArg Multiset.card h
    simp at hc

-- Padding `{[1]}` on both sides, data `{[0]}` and `{[1]}`, over `ZMod 3`. The products differ by
-- `A_0 * (1 - A_0)`, so they agree exactly at the `6` points with `A_0 = 0` or `A_0 = 1`.
example : (Finset.univ.filter fun x : Option (Fin 1) → ZMod 3 ↦
      MvPolynomial.eval x (paddedProductPoly ({#v[1]} : Multiset (Vector (ZMod 3) 1)) {#v[0]}) =
        MvPolynomial.eval x (paddedProductPoly {#v[1]} {#v[1]})).card = 6 := by
  have h (x : Option (Fin 1) → ZMod 3) (t : ZMod 3) :
      MvPolynomial.eval x (paddedProductPoly ({#v[1]} : Multiset (Vector (ZMod 3) 1)) {#v[t]}) =
        (1 - x (some 0)) * (x none - x (some 0) * t) := by
    simp [paddedProductPoly, padProductPoly, padLeafPoly, grandProductPoly, fingerprintFactorPoly,
      fingerprintPoly]
  simp only [h]
  decide

-- The padded count at the same inputs: `cap = 2` counts the padding leaf, and the bound
-- `2 * 3 ^ 1 = 6` is the count above.
example : (Finset.univ.filter fun x : Option (Fin 1) → ZMod 3 ↦
      MvPolynomial.eval x (paddedProductPoly ({#v[1]} : Multiset (Vector (ZMod 3) 1)) {#v[0]}) =
        MvPolynomial.eval x (paddedProductPoly {#v[1]} {#v[1]})).card ≤
      2 * Fintype.card (ZMod 3) ^ 1 :=
  card_paddedProduct_collision_le (by decide) (by simp) (by simp)

-- Without `IsDomain` the count fails. Over `ZMod 6`, the grand products of `{#v[0], #v[1]}` and
-- `{#v[3], #v[4]}` are `X * (X - A_0)` and `(X - 3 * A_0) * (X - 4 * A_0)`, equal there because
-- `7 = 1` and `12 = 0`. They agree at all `36` points, more than the bound `2 * 6 ^ 1 = 12`.
example : (Finset.univ.filter fun x : Option (Fin 1) → ZMod 6 ↦
      MvPolynomial.eval x (grandProductPoly ({#v[0], #v[1]} : Multiset (Vector (ZMod 6) 1))) =
        MvPolynomial.eval x (grandProductPoly {#v[3], #v[4]})).card = 36 ∧
    2 * Fintype.card (ZMod 6) ^ 1 < 36 := by
  have h (x : Option (Fin 1) → ZMod 6) (t u : ZMod 6) :
      MvPolynomial.eval x (grandProductPoly ({#v[t], #v[u]} : Multiset (Vector (ZMod 6) 1))) =
        (x none - x (some 0) * t) * (x none - x (some 0) * u) := by
    simp [grandProductPoly, fingerprintFactorPoly, fingerprintPoly]
  refine ⟨?_, by decide⟩
  simp only [h]
  decide
