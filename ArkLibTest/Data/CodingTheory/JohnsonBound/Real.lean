/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.CodingTheory.JohnsonBound.Real

/-!
# Real Johnson bound acceptance cases

The first example instantiates the nondivided bound at `r = 0`, where it reads `|L| η² ≤ 1` for
pairwise disjoint sets of at least `η n` points. The second applies the divided bound to an empty
family. The last checks the incidence count behind both on four disjoint pairs of points.
-/

open Finset

namespace JohnsonRealTest

/-- **The case `r = 0`.** Pairwise disjoint sets of at least `η n` points number at most `1 / η²`,
with no division by `√r`. -/
example {ι β : Type*} [Fintype ι] [DecidableEq ι] (L : Finset β) (T : β → Finset ι) {η : ℝ}
    (hn : 0 < Fintype.card ι) (hη : 0 ≤ η) (hL : L.Nonempty)
    (hclose : ∀ b ∈ L, η * Fintype.card ι ≤ (T b).card)
    (hdisj : ∀ b ∈ L, ∀ b' ∈ L, b ≠ b' → T b ∩ T b' = ∅) :
    (L.card : ℝ) * η ^ 2 ≤ 1 := by
  have h := card_mul_johnson_le_of_inter_card_le L T hn le_rfl hη hL
    (by simpa using hclose) (fun b hb b' hb' hne ↦ by simp [hdisj b hb b' hb' hne])
  simpa using h

/-- The divided bound holds for an empty family. -/
example {ι β : Type*} [Fintype ι] [DecidableEq ι] (T : β → Finset ι) {r η : ℝ}
    (hn : 0 < Fintype.card ι) (hr : 0 < r) (hη : 0 < η) :
    ((∅ : Finset β).card : ℝ) ≤ 1 / (2 * η * √r) :=
  card_le_johnson_of_inter_card_le ∅ T hn hr hη (by simp) (by simp)

/-- Four sets `{0, 1}`, `{2, 3}`, `{4, 5}` and `{6, 7}` in `Fin 8`. -/
def pairs : Fin 4 → Finset (Fin 8) := fun j ↦ {⟨2 * j, by omega⟩, ⟨2 * j + 1, by omega⟩}

/-- The four sets are pairwise disjoint and have two points each: the case `r = 0`, `η = 1/4`
at `n = 8`, where the bound `|L| η² ≤ 1` allows up to `16` sets. -/
example : (∀ j, (pairs j).card = 2) ∧ ∀ j j', j ≠ j' → pairs j ∩ pairs j' = ∅ := by
  decide

end JohnsonRealTest
