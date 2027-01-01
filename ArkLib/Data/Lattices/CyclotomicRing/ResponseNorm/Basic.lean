/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic

/-!
# Integer squared norm of a response

Each digit row represents one signed coefficient, least significant digit first.
`energy` is the paper's integer squared norm `Eint(ẑ)`. Both verification routes use
`vecL2NormSq_le_energy` to bound the squared norm of the centered response by this sum.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
    Polynomial Commitment Scheme*][DBKVBGLZT26], §6.2, equations (81) and (82),
    and the centered bound in (184).

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.CyclotomicModulus.ResponseNorm

variable {U : Type} {δ : ℕ}

/-- Reconstruct one signed coefficient from its base-`b` digits. -/
def recompose (b : ℕ) (D : U → Fin δ → ℤ) (u : U) : ℤ :=
  ∑ a : Fin δ, (b : ℤ) ^ a.val * D u a

variable [Fintype U]

/-- Sum the squares of all reconstructed coefficients before reduction modulo `q`. -/
def energy (b : ℕ) (D : U → Fin δ → ℤ) : ℤ :=
  ∑ u, recompose b D u ^ 2

/-- Express the integer squared norm as a natural number cast using absolute values. -/
theorem energy_eq_natCast (b : ℕ) (D : U → Fin δ → ℤ) :
    energy b D = ((∑ u, (recompose b D u).natAbs ^ 2 : ℕ) : ℤ) := by
  simp only [energy, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]

variable {b q Eresp : ℕ}
variable [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  {Φ : CyclotomicModulus (ZMod q)} {cols : ℕ}

/-- Centering each coefficient can only decrease the squared norm. The digit table must
account for every coefficient of every entry of the vector, including zero coefficients. -/
theorem vecL2NormSq_le_energy (z : PolyVec (Rq Φ) cols)
    (digits : Fin cols × Fin Φ.φ.natDegree → Fin δ → ℤ)
    (hcoeff : ∀ i k, (recompose b digits (i, k) : ZMod q) = (z i).val.coeff k.val) :
    (vecL2NormSq Φ z : ℤ) ≤ energy b digits := by
  rw [energy_eq_natCast, Int.ofNat_le, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Rq.l2NormSq, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun k _ =>
    Nat.pow_le_pow_left (valMinAbs_natAbs_le _ (hcoeff i k)) 2

/-- A decoded energy claim bounds the centered norm once integer reconstruction succeeds. -/
theorem vecL2NormSq_le_of_energy_eq (z : PolyVec (Rq Φ) cols)
    (digits : Fin cols × Fin Φ.φ.natDegree → Fin δ → ℤ)
    (hcoeff : ∀ i k, (recompose b digits (i, k) : ZMod q) = (z i).val.coeff k.val)
    (heq : energy b digits = (Eresp : ℤ)) :
    vecL2NormSq Φ z ≤ Eresp :=
  Int.ofNat_le.mp ((vecL2NormSq_le_energy z digits hcoeff).trans_eq heq)

end ArkLib.Lattices.CyclotomicModulus.ResponseNorm
