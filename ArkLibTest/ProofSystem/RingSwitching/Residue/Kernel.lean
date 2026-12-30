/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/

import ArkLib.Commitments.Functional.Hachi.RingSwitch.Reduction
import ArkLib.ProofSystem.RingSwitching.Residue.Kernel

/-!
# Residue kernels at zero and at roots of the modulus

For arbitrary matrix rows over $\mathbb F_{17}[X]/(X^4 + 1)$, the coefficient sum
agrees with the lifted defect at every point under Hachi's cyclotomic presentation.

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

open ArkLib.Lattices ArkLib.Lattices.Ajtai.InnerOuter

local notation "Φ" => powTwoCyclotomic (R := K) 2
local notation "P" => cyclotomicPresentation Φ

example {n μ : ℕ} (M : PolyMatrix (Rq Φ) n μ) (z : PolyVec (Rq Φ) μ)
    (y : PolyVec (Rq Φ) n) (i : Fin n) (a : K) :
    (∑ c, ∑ j : Fin (2 ^ 2), kernel (RingHom.id K) a (M i c) j * (z c).val.coeff j) -
        evalAt (RingHom.id K) a (y i).val.toPoly =
      evalAt (RingHom.id K) a ((P).rowSum M z i - (y i).val.toPoly -
        (Φ).φ.toPoly * (P).quotient M z (M *ᵥ z) i) := by
  let := isPresentation_cyclotomic Φ (by rw [powTwoCyclotomic_natDegree]; decide)
  have h := evalAt_residual_eq_lift P (RingHom.id K) a M z y i
  rw [matVecMul_apply, dot_eq_sum] at h
  exact (evalAt_sum_mul_sub (RingHom.id K) a (M i) z (y i)).symm.trans h

end RingSwitching.Residue.Test
