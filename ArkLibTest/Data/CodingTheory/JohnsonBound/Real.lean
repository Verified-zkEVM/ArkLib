/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.CodingTheory.JohnsonBound.Real

/-!
# Real Johnson bound acceptance cases

This file tests the results of `ArkLib.Data.CodingTheory.JohnsonBound.Real`, ported from leanVM.

The first example instantiates the nondivided bound at `r = 0`, where it reads `|L| η² ≤ 1` for
a nonempty family of pairwise disjoint sets of at least `η n` points. The second applies the
divided bound to an empty family. The last applies the nondivided bound to four disjoint pairs of
points in `Fin 8` at `r = 0` and `η = 1/4`.
-/

open Finset

namespace JohnsonRealTest

/-- **The case `r = 0`.** A nonempty family of pairwise disjoint sets of at least `η n` points
satisfies `|L| η² ≤ 1`, with no division by `√r`. For `η > 0` this says `|L| ≤ 1 / η²`. -/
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

/-- Each of the four sets has two points. -/
theorem card_pairs (j : Fin 4) : (pairs j).card = 2 := by
  revert j
  decide

/-- The four sets are pairwise disjoint. -/
theorem inter_pairs (j j' : Fin 4) (h : j ≠ j') : pairs j ∩ pairs j' = ∅ := by
  revert j j'
  decide

/-- **The nondivided bound on four disjoint pairs.** At `r = 0` and `η = 1/4` in `Fin 8`, every
set has `(√0 + 1/4) 8 = 2` points and distinct sets meet in `0 · 8 = 0` points, so the four sets
satisfy `4 (2 (1/4) √0 + (1/4)²) ≤ 1 - 0`. The bound allows up to `16` such sets. -/
example : ((Finset.univ : Finset (Fin 4)).card : ℝ) * (2 * (1 / 4) * √0 + (1 / 4) ^ 2) ≤ 1 - 0 :=
  card_mul_johnson_le_of_inter_card_le Finset.univ pairs (by decide) le_rfl (by norm_num)
    Finset.univ_nonempty
    (fun j _ ↦ by rw [card_pairs, Fintype.card_fin]; norm_num)
    (fun j _ j' _ hne ↦ by rw [inter_pairs j j' hne]; simp)

end JohnsonRealTest
