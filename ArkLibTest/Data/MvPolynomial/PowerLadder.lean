/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Data.MvPolynomial.PowerLadder
import Mathlib.Data.ZMod.Basic

/-!
# Off-cube evaluations with a shared power ladder

The tables of two and four consecutive powers of 3 use the same ladder over `ZMod 17`.
The two coordinates differ so that reversing the bits changes the result.

Parts of this file were produced with OpenAI Codex.
-/

open MvPolynomial

namespace ArkLibTest.PowerLadder

private abbrev F := ZMod 17

example : eval ![2] (MLE' (fun i : Fin (2 ^ 1) ↦ (3 : F) ^ i.val)) = 5 := by
  simp only [MLE', MLE_eval, eqTilde_eq_prod, Function.comp_apply, finFunctionFinEquiv_apply]
  decide +kernel

example : eval ![2, 4] (MLE' (fun i : Fin (2 ^ 2) ↦ (3 : F) ^ i.val)) = 12 := by
  simp only [MLE', MLE_eval, eqTilde_eq_prod, Function.comp_apply, finFunctionFinEquiv_apply]
  decide +kernel

example : (∏ i : Fin 2, (1 + (![2, 4] : Fin 2 → F) i * ((3 : F) ^ (2 ^ i.val : ℕ) - 1))) =
    12 := by decide

end ArkLibTest.PowerLadder
