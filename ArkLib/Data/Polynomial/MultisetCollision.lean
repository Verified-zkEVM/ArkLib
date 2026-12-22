/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Merlin Conrad
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Collision bound for multiset polynomial evaluations

This file formalizes the collision bound for two distinct multisets of polynomials over a finite
field. The bound states that the number of evaluation points where two distinct multisets agree
is bounded by the maximum of their cardinalities.

## Main statements

* `Multiset.card_le_of_eval_eq`: two distinct multisets of polynomials agree on at most
  `max s.card t.card` points over a finite field.
-/

@[expose] public section

namespace Multiset

variable {F : Type*} [Field F] [Fintype F]

/-- **Collision bound for multiset polynomial evaluations.**

Given two distinct multisets `s` and `t` of polynomials over a finite field `F`, the number of
evaluation points `r : F` where the polynomial products agree is bounded by `max s.card t.card`.

The proof uses the fact that if two distinct multisets have equal polynomial products at a point,
then their difference is a nonzero polynomial with bounded degree, which can have at most that
many roots.
-/
theorem card_le_of_eval_eq (s t : Multiset (Polynomial F)) (hne : s ≠ t) :
    Finset.card (Finset.filter (fun r : F => (s.map (fun p => p.eval r)).prod = 
                                          (t.map (fun p => p.eval r)).prod) Finset.univ) ≤ 
    max s.card t.card := by
  sorry

end Multiset