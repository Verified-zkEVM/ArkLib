/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.ResponseNorm.Basic

/-!
# Squared response norms from digit planes

Each segment contributes a symmetric matrix of inner products between digit planes.
The verifier lifts the upper triangle to the integers before weighting the entries by
powers of the base. Only the individual inner products need to fit in the centered
interval. The integer squared norm can exceed the modulus.

Akita uses consecutive segments [DBKVBGLZT26, §6.2, Lemma 6.4 and Proposition 6.5].
The reconstruction here works for any partition of the rows that satisfies the
same segment length bounds.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
    Polynomial Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.CyclotomicModulus.ResponseNorm

variable {U T : Type} {δ q : ℕ}

/-- A segment short enough for the two digit bounds lets the verifier recover the
signed integer inner product from its residue. -/
theorem valMinAbs_eq_sum_mul_of_two_mul_lt
    (s : Finset U) (D : U → Fin δ → ℤ) (B : Fin δ → ℕ)
    (a a' : Fin δ) (p : ZMod q)
    (hdigit : ∀ u a, (D u a).natAbs ≤ B a)
    (hshort : 2 * (s.card * B a * B a') < q)
    (hclaim : p = ∑ u ∈ s, (D u a : ZMod q) * (D u a' : ZMod q)) :
    p.valMinAbs = ∑ u ∈ s, D u a * D u a' := by
  have hbound : (∑ u ∈ s, D u a * D u a').natAbs ≤ s.card * B a * B a' := by
    refine (Int.natAbs_sum_le _ _).trans ?_
    rw [mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hdigit u a) (hdigit u a')
  have : NeZero q := ⟨((Nat.zero_le _).trans_lt hshort).ne'⟩
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨?_, ?_⟩
  · simpa only [Int.cast_sum, Int.cast_mul] using hclaim
  · rw [Set.mem_Ioc]
    omega

variable [Fintype T]

/-- Reconstruct the integer squared norm from upper triangle claims. Summing over ordered
pairs counts each diagonal entry once and each strict upper triangle entry twice. -/
def expandedEnergy (b : ℕ) (p : T → Fin δ → Fin δ → ZMod q) : ℤ :=
  ∑ t, ∑ a : Fin δ, ∑ a' : Fin δ,
    (b : ℤ) ^ (a.val + a'.val) * (p t (min a a') (max a a')).valMinAbs

variable [Fintype U] [DecidableEq T]

/-- Exact lifts on each segment suffice to reconstruct the integer squared norm. -/
theorem expandedEnergy_eq_energy_of_lifts (b : ℕ) (segment : U → T) (D : U → Fin δ → ℤ)
    (p : T → Fin δ → Fin δ → ZMod q)
    (hlift : ∀ t a a', a ≤ a' →
      (p t a a').valMinAbs = ∑ u with segment u = t, D u a * D u a') :
    expandedEnergy b p = energy b D := by
  unfold expandedEnergy energy recompose
  rw [← Finset.sum_fiberwise Finset.univ segment]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hlift t _ _ (min_le_max ..), Finset.mul_sum, sq, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ.filter fun u => segment u = t)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a' _ => ?_
  rw [pow_add]
  rcases le_total a a' with h | h
  · rw [min_eq_left h, max_eq_right h]
    ac_rfl
  · rw [min_eq_right h, max_eq_left h]
    ac_rfl

/-- True residue claims on sufficiently short segments recover the integer
squared norm, with no upper bound on the sum. -/
theorem expandedEnergy_eq_energy (b : ℕ) (segment : U → T) (D : U → Fin δ → ℤ)
    (B : Fin δ → ℕ) (p : T → Fin δ → Fin δ → ZMod q)
    (hdigit : ∀ u a, (D u a).natAbs ≤ B a)
    (hshort : ∀ t a a', a ≤ a' →
      2 * ((Finset.univ.filter fun u => segment u = t).card * B a * B a') < q)
    (hclaim : ∀ t a a', a ≤ a' →
      p t a a' = ∑ u with segment u = t, (D u a : ZMod q) * (D u a' : ZMod q)) :
    expandedEnergy b p = energy b D := by
  apply expandedEnergy_eq_energy_of_lifts b segment D
  intro t a a' h
  exact valMinAbs_eq_sum_mul_of_two_mul_lt _ D B a a' _ hdigit (hshort t a a' h) (hclaim t a a' h)

/-- Upper triangle claims on residue digits recover the integer squared norm of their
centered lifts. Only the segment inner products must fit in the centered interval. -/
theorem expandedEnergy_eq_centered_energy (b : ℕ) (segment : U → T)
    (w : U → Fin δ → ZMod q) (B : Fin δ → ℕ) (p : T → Fin δ → Fin δ → ZMod q)
    (hD : ∀ u a, (w u a).valMinAbs.natAbs ≤ B a)
    (hshort : ∀ t a a', a ≤ a' →
      2 * ((Finset.univ.filter fun u ↦ segment u = t).card * B a * B a') < q)
    (hclaim : ∀ t a a', a ≤ a' →
      p t a a' = ∑ u with segment u = t, w u a * w u a') :
    expandedEnergy b p = energy b (fun u a ↦ (w u a).valMinAbs) := by
  refine expandedEnergy_eq_energy b segment _ B p hD hshort ?_
  simpa only [ZMod.coe_valMinAbs] using hclaim

end ArkLib.Lattices.CyclotomicModulus.ResponseNorm
