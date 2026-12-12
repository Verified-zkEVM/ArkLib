/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.InterleavedJohnson
import Mathlib.Algebra.Field.ZMod

/-!
# Interleaved Reed–Solomon Johnson acceptance cases

This file tests the results of
`ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.InterleavedJohnson`, ported from leanVM.

The code is the Reed–Solomon code of degree at most `1` on the four points `0, 1, 2, 3` of
`ZMod 5`, so the reduced rate is `ρ₋ = 1/4` and `√ρ₋ = 1/2`. With `η = 1/4` the threshold
`(√ρ₋ + η) n` is exactly `3`, and the bound `1 / (2 η √ρ₋)` is `4`. The examples apply the bound
at that threshold, with two rows and with no rows, and check that the list is empty when `η = 1`
puts the threshold above `n = 4`. With `η = 1/8` and rows indexed by `Bool`, the threshold `5/2`
rounds up to `3` and the bound is `8`.
-/

open Code ReedSolomon ReedSolomon.HiddenDerivative

namespace InterleavedJohnsonTest

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The evaluation points `0, 1, 2, 3` of `ZMod 5`. -/
def dom : Fin 4 ↪ ZMod 5 := ⟨fun i ↦ (i.val : ZMod 5), by decide⟩

private theorem sqrt_quarter : √((1 : ℕ) / (Fintype.card (Fin 4) : ℝ)) = 1 / 2 := by
  rw [show ((1 : ℕ) : ℝ) / (Fintype.card (Fin 4) : ℝ) = (1 / 2) ^ 2 by simp; norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- **Exact equality at the threshold.** The threshold `3` equals `(√ρ₋ + η) n`, and the list
has at most `4` members. -/
example (O : InterleavedWord (ZMod 5) (Fin 2) (Fin 4)) :
    ((interleavedAgreementList (code dom 2 : Set (Fin 4 → ZMod 5)) 3 O).card : ℝ) ≤ 4 := by
  have h := card_interleavedAgreementList_code_le_johnson (D := 1) (a := 3) (η := 1 / 4) dom
    (by decide) (by decide) (by norm_num) (by rw [sqrt_quarter]; norm_num) O
  rw [sqrt_quarter] at h
  exact h.trans_eq (by norm_num)

/-- **Empty rows.** The bound also holds with no rows, where the list is at most one word. -/
example (O : InterleavedWord (ZMod 5) (Fin 0) (Fin 4)) :
    ((interleavedAgreementList (code dom 2 : Set (Fin 4 → ZMod 5))
        ⌈johnsonAgreement 4 1 (1 / 4) * 4⌉₊ O).card : ℝ) ≤
      1 / (2 * (1 / 4) * √(johnsonRhoMinus 4 1)) :=
  card_interleavedAgreementList_johnsonAgreement_le dom (by decide) (by decide) (by norm_num) O

private theorem sqrt_johnsonRhoMinus : √(johnsonRhoMinus 4 1) = 1 / 2 := by
  rw [show johnsonRhoMinus 4 1 = (1 / 2) ^ 2 by norm_num [johnsonRhoMinus]]
  exact Real.sqrt_sq (by norm_num)

/-- **Rounding between integers.** With `η = 1/8` the threshold `(√ρ₋ + η) n = 5/2` rounds up to
`3`, and the list over rows indexed by `Bool` has at most `1 / (2 η √ρ₋) = 8` members. -/
example (O : InterleavedWord (ZMod 5) Bool (Fin 4)) :
    ⌈johnsonAgreement 4 1 (1 / 8) * 4⌉₊ = 3 ∧
      ((interleavedAgreementList (code dom 2 : Set (Fin 4 → ZMod 5)) 3 O).card : ℝ) ≤ 8 := by
  have hceil : ⌈johnsonAgreement 4 1 (1 / 8) * 4⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num), johnsonAgreement, sqrt_johnsonRhoMinus]
    norm_num
  have h := card_interleavedAgreementList_johnsonAgreement_le dom (D := 1) (η := 1 / 8)
    (by decide) (by decide) (by norm_num) O
  rw [Nat.cast_ofNat, hceil, sqrt_johnsonRhoMinus] at h
  exact ⟨hceil, h.trans_eq (by norm_num)⟩

/-- At the zero received word, the zero codeword is in the list at threshold `3`. -/
example : (0 : InterleavedWord (ZMod 5) Bool (Fin 4)) ∈
    interleavedAgreementList (code dom 2 : Set (Fin 4 → ZMod 5)) 3 0 := by
  rw [mem_interleavedAgreementList, agree_self (u := (0 : InterleavedWord (ZMod 5) Bool (Fin 4)))]
  refine ⟨fun _ ↦ ?_, by simp⟩
  exact Submodule.zero_mem _

/-- **Above `n`.** With `η = 1` the threshold `⌈(√ρ₋ + 1) 4⌉₊` exceeds `4`, so the list is
empty, consistent with any bound. -/
example (O : InterleavedWord (ZMod 5) (Fin 2) (Fin 4)) :
    interleavedAgreementList (code dom 2 : Set (Fin 4 → ZMod 5))
      ⌈johnsonAgreement 4 1 1 * 4⌉₊ O = ∅ := by
  refine interleavedAgreementList_eq_empty_of_card_lt _ ?_ O
  rw [Fintype.card_fin, Nat.lt_ceil]
  have : 0 < √(johnsonRhoMinus 4 1) := Real.sqrt_pos.mpr (by norm_num [johnsonRhoMinus])
  simp only [johnsonAgreement]
  push_cast
  linarith

/-- Distinct interleaved codewords of degree at most `1` agree in at most one coordinate. -/
example (U V : InterleavedWord (ZMod 5) (Fin 2) (Fin 4))
    (hU : U ∈ interleavedCodeSet (code dom 2 : Set (Fin 4 → ZMod 5)))
    (hV : V ∈ interleavedCodeSet (code dom 2 : Set (Fin 4 → ZMod 5))) (hne : U ≠ V) :
    agree U V ≤ 1 :=
  Nat.lt_succ_iff.mp (Interleaved.agree_lt_of_mem_interleavedCodeSet hU hV hne)

end InterleavedJohnsonTest
