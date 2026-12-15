/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.ProofSystem.RingSwitching.Lift.PowerLadder
import Mathlib.Data.ZMod.Basic

/-!
# Off-cube evaluations with a shared power ladder

The tables of two and four consecutive powers of 3 use the same ladder over `ZMod 17`.
The two coordinates differ so that reversing the bits changes the result.

Parts of this file were produced with OpenAI Codex.
-/

open MvPolynomial RingSwitching.Lift

namespace ArkLibTest.PowerLadder

private abbrev F := ZMod 17

private def ladder : Fin 2 → F := ![3, 9]

private theorem ladder_eq : ∀ j, ladder j = (3 : F) ^ (2 ^ j.val : ℕ) := by
  decide

example : eval ![2] (MLE' (fun i : Fin (2 ^ 1) ↦ (3 : F) ^ i.val)) = 5 := by
  rw [eval_MLE'_pow_eq_prod 3 ladder ladder_eq (by decide), Fin.prod_univ_one]
  decide

example : eval ![2, 4] (MLE' (fun i : Fin (2 ^ 2) ↦ (3 : F) ^ i.val)) = 12 := by
  rw [eval_MLE'_pow_eq_prod 3 ladder ladder_eq (by decide), Fin.prod_univ_two]
  decide

end ArkLibTest.PowerLadder
