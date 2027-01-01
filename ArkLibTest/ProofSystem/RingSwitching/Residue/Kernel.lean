/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.ProofSystem.RingSwitching.Residue.Kernel
import Mathlib.Data.Fin.VecNotation

/-!
# Residue kernels at zero and at roots of the modulus

Modulo `X^4 + 1`, the shift `X^3 * X` reduces to `-1`. Its weight is `-1` both at zero
and at the root `2` of the modulus over $\mathbb F_{17}$.

Parts of this file were produced with OpenAI Codex.
-/

open ArkLib.Lattices.CyclotomicModulus RingSwitching RingSwitching.Residue CompPoly

namespace RingSwitching.Residue.Test

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

local notation "K" => ZMod 17
local notation "X" => Xpow (powTwoCyclotomic (R := K) 2)

example : kernel (RingHom.id K) 0 (X 3) 1 = -1 := by
  rw [kernel_Xpow (s := ⟨3, by decide⟩)]
  norm_num

example : (2 : K) ^ 4 + 1 = 0 ∧ kernel (RingHom.id K) 2 (X 3) 1 = -1 := by
  constructor
  · decide
  · rw [kernel_Xpow (s := ⟨3, by decide⟩)]
    norm_num

example :
    (∑ c : Fin 2, ∑ j : Fin (2 ^ 2),
      kernel (RingHom.id K) 2 (![X 3, X 1] c) j * (RingHom.id K) ((X 1).val.coeff j)) -
      evalAt (RingHom.id K) 2 (X 0).val.toPoly = 2 := by
  rw [← evalAt_sum_mul_sub (RingHom.id K) 2 ![X 3, X 1] (fun _ => X 1) (X 0),
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rq.sub_val, Rq.add_val,
    CPolynomial.toPoly_sub, CPolynomial.toPoly_add, map_sub, map_add]
  change kernel (RingHom.id K) 2 (X 3) 1 + kernel (RingHom.id K) 2 (X 1) 1 -
    evalAt (RingHom.id K) 2 (X 0).val.toPoly = 2
  rw [kernel_Xpow (s := ⟨3, by decide⟩), kernel_Xpow (s := ⟨1, by decide⟩),
    evalAt_Xpow (α := 2) _ _ (by decide)]
  norm_num

example : kernel (RingHom.id K) 3 (X 3 + X 1) 1 = 8 := by
  rw [kernel_eq_sum_sub_sum, Finset.sum_filter, Finset.sum_filter]
  simp only [Rq.add_val,
    CPolynomial.coeff_add, Xpow_coeff_of_lt 2 (show 3 < 2 ^ 2 by decide),
    Xpow_coeff_of_lt 2 (show 1 < 2 ^ 2 by decide)]
  decide

end RingSwitching.Residue.Test
