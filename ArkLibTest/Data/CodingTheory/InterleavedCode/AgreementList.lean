/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.CodingTheory.InterleavedCode.AgreementList

/-!
# Interleaved agreement-list acceptance cases

This file tests the results of `ArkLib.Data.CodingTheory.InterleavedCode.AgreementList`, ported
from leanVM.

Words have four coordinates over `ZMod 5`, with two rows. A codeword with exactly the threshold
number of agreements is in the list, so the list is a closed ball. Above the number of
coordinates the list is empty. With no rows the list contains only the received word.
-/

open Code

namespace InterleavedAgreementListTest

/-- The received word: column `i` is `(i, 0)`. -/
def O : InterleavedWord (ZMod 5) (Fin 2) (Fin 4) := !![0, 0; 1, 0; 2, 0; 3, 0]

/-- A word that differs from `O` in the second row of the last column only. -/
def U : InterleavedWord (ZMod 5) (Fin 2) (Fin 4) := !![0, 0; 1, 0; 2, 0; 3, 1]

-- `U` and `O` agree in exactly three coordinates.
/-- info: 3 -/
#guard_msgs in
#eval agree U O

/-- `U` and `O` agree in exactly three coordinates. -/
theorem agree_U_O : agree U O = 3 := by decide +kernel

/-- **Exact equality at the threshold.** With every word a codeword, `U` has exactly `3`
agreements and is in the list at threshold `3`. -/
example : U ∈ interleavedAgreementList Set.univ 3 O := by
  rw [mem_interleavedAgreementList, agree_U_O]
  exact ⟨fun _ ↦ Set.mem_univ _, le_rfl⟩

/-- A word whose rows each agree with the matching row of `O` three times, but in different
columns: only columns `0` and `1` agree in both rows. -/
def V : InterleavedWord (ZMod 5) (Fin 2) (Fin 4) := !![0, 0; 1, 0; 0, 0; 3, 1]

/-- The first row of `V` agrees with the first row of `O` in three coordinates. -/
example : agree (V.transpose 0) (O.transpose 0) = 3 := by decide +kernel

/-- The second row of `V` agrees with the second row of `O` in three coordinates. -/
example : agree (V.transpose 1) (O.transpose 1) = 3 := by decide +kernel

/-- `V` and `O` agree in both rows only in columns `0` and `1`. -/
theorem agree_V_O : agree V O = 2 := by decide +kernel

/-- **Simultaneous agreement.** Although each row of `V` agrees with `O` three times, the rows
agree on a common set of only two columns, so `V` is not in the list at threshold `3`. -/
example : V ∉ interleavedAgreementList Set.univ 3 O := by
  rw [mem_interleavedAgreementList, agree_V_O]
  omega

/-- The same membership at relative radius `1/4`: the list at `⌈(1 - 1/4) 4⌉₊ = 3` is the
closed ball, so `U` at distance exactly `1/4` is inside. -/
example : (δᵣ(O, U) : ℝ) ≤ 1 / 4 := by
  have hceil : ⌈(1 - (1 / 4 : ℝ)) * Fintype.card (Fin 4)⌉₊ = 3 := by norm_num
  have hU : U ∈ interleavedAgreementList Set.univ
      ⌈(1 - (1 / 4 : ℝ)) * Fintype.card (Fin 4)⌉₊ O := by
    rw [hceil, mem_interleavedAgreementList, agree_U_O]
    exact ⟨fun _ ↦ Set.mem_univ _, le_rfl⟩
  exact ((mem_interleavedAgreementList_ceil_iff _ (by decide) _ O U).mp hU).2

/-- **Above `n`.** No word agrees with `O` in five of its four coordinates. -/
example (C : Set (Fin 4 → ZMod 5)) : interleavedAgreementList C 5 O = ∅ :=
  interleavedAgreementList_eq_empty_of_card_lt C (by decide) O

/-- **Empty rows.** With no rows every word equals `O`, agrees with it everywhere, and is a
codeword of every code, so the list at any threshold up to `4` is `{O}`. -/
example (C : Set (Fin 4 → ZMod 5)) (O₀ : InterleavedWord (ZMod 5) (Fin 0) (Fin 4)) {a : ℕ}
    (ha : a ≤ 4) : interleavedAgreementList C a O₀ = {O₀} := by
  ext V
  obtain rfl : V = O₀ := Subsingleton.elim V O₀
  simp only [mem_interleavedAgreementList, Finset.mem_singleton, iff_true]
  exact ⟨fun k ↦ isEmptyElim k, by simpa [agree] using ha⟩

end InterleavedAgreementListTest
