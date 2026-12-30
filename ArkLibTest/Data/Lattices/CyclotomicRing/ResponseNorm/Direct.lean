/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
import ArkLib.Data.Lattices.CyclotomicRing.ResponseNorm.Direct

/-!
# Direct response norm examples

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLib.Lattices.CyclotomicModulus.ResponseNorm

private def signedDigits : Fin 2 → Fin 2 → ℤ := ![![1, -1], ![-1, -1]]

example : energy 3 signedDigits = (20 : ℕ) := by
  apply energy_eq_of_direct (B := fun _ => 1) (q := 37) (Smax := 25)
  · decide
  · decide
  · decide
  · decide

private def fieldDigits (_ : Unit) : Fin 2 → ZMod 17 := ![16, 1]

example : energy 3 (fun u a ↦ (fieldDigits u a).valMinAbs) = (4 : ℕ) :=
  energy_eq_of_centered_direct fieldDigits (B := fun _ ↦ 1) (Smax := 16)
    (by decide) (by decide) (by decide) (by decide)

example :
    (∑ u, (recompose 3 signedDigits u : ZMod 17) ^ 2 = 3) ∧
    3 ≤ (10 : ℕ) ∧ 10 < (17 : ℕ) ∧
    (∀ u a, (signedDigits u a).natAbs ≤ 1) ∧
    17 ≤ directBound 2 3 (fun _ : Fin 2 => 1) ∧
    energy 3 signedDigits ≠ 3 := by
  decide

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

example (Φ : CyclotomicModulus (ZMod 5)) [IsCyclotomic Φ]
    (h : 1 ≤ Φ.φ.natDegree) :
    vecL2NormSq Φ (fun _ : Fin 1 => 1) ≤ 16 := by
  let D : Fin 1 × Fin Φ.φ.natDegree → Fin 1 → ℤ :=
    fun u _ => if u.2.val = 0 then -4 else 0
  apply vecL2NormSq_le_of_energy_eq (b := 3) _ D
  · intro i k
    rw [Rq.one_val Φ h, CompPoly.CPolynomial.coeff_one]
    by_cases hk : k.val = 0
    · have heq : (-4 : ZMod 5) = 1 := by decide
      simp [recompose, D, hk, heq]
    · simp [recompose, D, hk]
  · simp only [energy, Fintype.sum_prod_type, Fin.sum_univ_one, recompose, D,
      Fin.val_zero, pow_zero, one_mul]
    rw [Finset.sum_eq_single (⟨0, h⟩ : Fin Φ.φ.natDegree)]
    · norm_num
    · intro k _ hk
      have hn : k.val ≠ 0 := fun he => hk (Fin.ext he)
      simp [hn]
    · simp

end ArkLib.Lattices.CyclotomicModulus.ResponseNorm
