/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic

/-!
# Direct check of the squared response norm

Each row of the digit table represents one coefficient, with the least significant digit
first. The caller supplies the digits in coefficient order after checking the witness layout.
The modular sum runs over those coefficients, omitting any zero padding. The schedule bounds
both the integer sum and the decoded claim below the modulus, so their residues determine them.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
    Polynomial Commitment Scheme*][DBKVBGLZT26], §6.2, equations (81)–(85), Lemma 6.3,
    and the centered bound in (184).

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.CyclotomicModulus.ResponseNorm

variable {U : Type} {d : ℕ}

/-- Reconstruct one signed coefficient from its base-`b` digits. -/
def recompose (b : ℕ) (D : U → Fin d → ℤ) (u : U) : ℤ :=
  ∑ a : Fin d, (b : ℤ) ^ a.val * D u a

variable {b q Smax Eresp : ℕ} {D : U → Fin d → ℤ} {B : Fin d → ℕ}

/-- The weighted sum of digit bounds controls the absolute value of each coefficient. -/
theorem natAbs_recompose_le (hD : ∀ u a, (D u a).natAbs ≤ B a) (u : U) :
    (recompose b D u).natAbs ≤ ∑ a : Fin d, b ^ a.val * B a := by
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul_left _ (hD u a)

variable [Fintype U]

/-- Sum the squares of all reconstructed coefficients before reduction modulo the ring modulus. -/
def energy (b : ℕ) (D : U → Fin d → ℤ) : ℤ :=
  ∑ u, recompose b D u ^ 2

/-- Worst-case energy bound for `n` coefficients with absolute digit bounds `B` by plane. -/
def directBound (n b : ℕ) (B : Fin d → ℕ) : ℕ :=
  n * (∑ a : Fin d, b ^ a.val * B a) ^ 2

/-- Express the integer energy as a natural number cast using absolute values. -/
theorem energy_eq_natCast (b : ℕ) (D : U → Fin d → ℤ) :
    energy b D = ((∑ u, (recompose b D u).natAbs ^ 2 : ℕ) : ℤ) := by
  simp only [energy, Nat.cast_sum, Nat.cast_pow, Int.natAbs_sq]

/-- The schedule bounds the sum of squares even when all digits attain their bounds. -/
theorem energy_le_directBound (hD : ∀ u a, (D u a).natAbs ≤ B a) :
    energy b D ≤ (directBound (Fintype.card U) b B : ℤ) := by
  rw [energy_eq_natCast, Int.ofNat_le]
  unfold directBound
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun u _ => Nat.pow_le_pow_left (natAbs_recompose_le hD u) 2

/-- If the schedule excludes wraparound on both sides, the modular sum of squares
determines the integer energy. The modulus need not be prime. -/
theorem energy_eq_of_direct
    (hD : ∀ u a, (D u a).natAbs ≤ B a)
    (hschedule : max (directBound (Fintype.card U) b B) Smax < q)
    (hclaim : Eresp ≤ Smax)
    (hcheck : ∑ u, (recompose b D u : ZMod q) ^ 2 = (Eresp : ZMod q)) :
    energy b D = (Eresp : ℤ) := by
  have hbound := energy_le_directBound (b := b) hD
  have hcast : (energy b D : ZMod q) = Eresp := by
    simpa only [energy, Int.cast_sum, Int.cast_pow] using hcheck
  rw [energy_eq_natCast] at hbound hcast ⊢
  rw [Int.ofNat_le] at hbound
  rw [Int.cast_natCast] at hcast
  obtain ⟨hdir, hmax⟩ := max_lt_iff.mp hschedule
  have heq := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (hbound.trans_lt hdir),
    ZMod.val_natCast_of_lt (hclaim.trans_lt hmax)] at heq
  exact congrArg Nat.cast heq

/-- A direct check on residue digits determines the integer energy of their centered lifts
when the digit bounds and the claim limit rule out wraparound. -/
theorem energy_eq_of_centered_direct (w : U → Fin d → ZMod q)
    (hD : ∀ u a, (w u a).valMinAbs.natAbs ≤ B a)
    (hschedule : max (directBound (Fintype.card U) b B) Smax < q)
    (hclaim : Eresp ≤ Smax)
    (hcheck : ∑ u, (∑ a : Fin d, (b : ZMod q) ^ a.val * w u a) ^ 2 = (Eresp : ZMod q)) :
    energy b (fun u a ↦ (w u a).valMinAbs) = (Eresp : ℤ) := by
  refine energy_eq_of_direct hD hschedule hclaim ?_
  simpa only [recompose, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    ZMod.coe_valMinAbs] using hcheck

variable [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  {Φ : CyclotomicModulus (ZMod q)} {cols : ℕ}

/-- Centering each coefficient can only decrease the squared norm. The digit table must
account for every coefficient of every entry of the vector, including zero coefficients. -/
theorem vecL2NormSq_le_energy (z : PolyVec (Rq Φ) cols)
    (digits : Fin cols × Fin Φ.φ.natDegree → Fin d → ℤ)
    (hcoeff : ∀ i k, (recompose b digits (i, k) : ZMod q) = (z i).val.coeff k.val) :
    (vecL2NormSq Φ z : ℤ) ≤ energy b digits := by
  rw [energy_eq_natCast, Int.ofNat_le, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Rq.l2NormSq, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun k _ =>
    Nat.pow_le_pow_left (valMinAbs_natAbs_le _ (hcoeff i k)) 2

/-- A decoded energy claim bounds the centered norm once integer reconstruction succeeds. -/
theorem vecL2NormSq_le_of_energy_eq (z : PolyVec (Rq Φ) cols)
    (digits : Fin cols × Fin Φ.φ.natDegree → Fin d → ℤ)
    (hcoeff : ∀ i k, (recompose b digits (i, k) : ZMod q) = (z i).val.coeff k.val)
    (heq : energy b digits = (Eresp : ℤ)) :
    vecL2NormSq Φ z ≤ Eresp :=
  Int.ofNat_le.mp ((vecL2NormSq_le_energy z digits hcoeff).trans_eq heq)

end ArkLib.Lattices.CyclotomicModulus.ResponseNorm
