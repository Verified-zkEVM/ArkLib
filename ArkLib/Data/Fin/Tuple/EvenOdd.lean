/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Coratger
-/
module

public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Even and odd entries of a `Fin (n * 2)`-indexed family

A family indexed by `Fin (n * 2)` splits into its even-indexed entries and its odd-indexed
entries, each a family indexed by `Fin n`. Interleaving two `Fin n`-indexed families is the
inverse operation. The names follow `Stream'.even`, `Stream'.odd` and `Stream'.interleave`.

Since `2 ^ (m + 1)` unfolds definitionally to `2 ^ m * 2`, these apply to
`Fin (2 ^ (m + 1))`-indexed families without casts.

## Main definitions

* `Fin.evens`, `Fin.odds`: the entries `0, 2, 4, …` and the entries `1, 3, 5, …`.
* `Fin.interleave`: the entries `u 0, v 0, u 1, v 1, …`.

## Main statements

* `Fin.evens_interleave`, `Fin.odds_interleave`, `Fin.interleave_evens_odds`: splitting and
  interleaving are mutually inverse.
* `Fin.exists_eq_evens_or_eq_odds`: every entry is an even entry or an odd entry.
-/

@[expose] public section

namespace Fin

variable {M : Type*} {n : ℕ}

/-- The entries `0, 2, 4, …` of a `Fin (n * 2)`-indexed family. -/
def evens (v : Fin (n * 2) → M) (i : Fin n) : M :=
  v ⟨2 * i, by omega⟩

/-- The entries `1, 3, 5, …` of a `Fin (n * 2)`-indexed family. -/
def odds (v : Fin (n * 2) → M) (i : Fin n) : M :=
  v ⟨2 * i + 1, by omega⟩

/-- The entries `u 0, v 0, u 1, v 1, …`, alternating between two `Fin n`-indexed families. -/
def interleave (u v : Fin n → M) (j : Fin (n * 2)) : M :=
  if (j : ℕ) % 2 = 0 then u ⟨j / 2, by omega⟩ else v ⟨j / 2, by omega⟩

theorem evens_apply (v : Fin (n * 2) → M) (i : Fin n) : evens v i = v ⟨2 * i, by omega⟩ :=
  rfl

theorem odds_apply (v : Fin (n * 2) → M) (i : Fin n) : odds v i = v ⟨2 * i + 1, by omega⟩ :=
  rfl

/-- The even entries recover the first input to interleaving. -/
@[simp]
theorem evens_interleave (u v : Fin n → M) : evens (interleave u v) = u := by
  funext i
  simp [evens, interleave]

/-- The odd entries recover the second input to interleaving. -/
@[simp]
theorem odds_interleave (u v : Fin n → M) : odds (interleave u v) = v := by
  funext i
  have h : (2 * (i : ℕ) + 1) % 2 ≠ 0 := by omega
  simp only [odds, interleave, h, ite_false]
  congr
  omega

/-- Interleaving the even and odd entries recovers the family. -/
@[simp]
theorem interleave_evens_odds (v : Fin (n * 2) → M) : interleave (evens v) (odds v) = v := by
  funext j
  unfold interleave evens odds
  split <;> congr 1 <;> ext <;> simp <;> omega

/-- Every entry is an even entry or an odd entry. -/
theorem exists_eq_evens_or_eq_odds (v : Fin (n * 2) → M) (j : Fin (n * 2)) :
    ∃ i, v j = evens v i ∨ v j = odds v i := by
  refine ⟨⟨j / 2, by omega⟩, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · exact Or.inl (congrArg v (Fin.ext (by simp only; omega)))
  · exact Or.inr (congrArg v (Fin.ext (by simp only; omega)))

end Fin
