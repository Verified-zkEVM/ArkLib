/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.ResponseNorm.Direct
public import ArkLib.Data.Lattices.CyclotomicRing.ResponseNorm.Expanded

/-!
# Verification of decoded response energies

ArkLib formalizes only the final deterministic step of Lemma 10.34. If the field identities
hold, each comparison accepts exactly the claims satisfying (184). The sum-check and batching
soundness and the error bound (185) are not formalized.

Both checks take an unsigned energy claim after canonical decoding. The direct check compares
it with a residue. The expanded check compares it with the signed integer reconstruction,
which can exceed the modulus. Both use the same cap.

Lemma 6.3 requires both the direct energy bound and the cap `Smax` to be below `q`.
Here `checkDirect` tests both `Eresp ≤ Smax` and `Eresp < q`, so the schedule
only needs to keep the direct energy bound below `q`.

The caller proves the digit ranges, the schedule bounds, the field identities, and the
correspondence between the digit table and the response coefficients.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
    Polynomial Commitment Scheme*][DBKVBGLZT26], §6.2, equations (83)–(88),
    and Lemma 10.34, equation (184).

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.CyclotomicModulus.ResponseNorm

variable {q δ b Eresp Smax : ℕ} {T : Type} [Fintype T]

/-- Compare the direct field sum with the decoded claim in the range `[0, Smax]`.
The claim must also fit below the modulus. -/
def checkDirect (s : ZMod q) (Eresp Smax : ℕ) : Bool :=
  decide (Eresp ≤ Smax ∧ Eresp < q ∧ s = (Eresp : ZMod q))

/-- The direct check accepts exactly the bounded claims with the given residue. -/
theorem checkDirect_iff {s : ZMod q} :
    checkDirect s Eresp Smax = true ↔
      Eresp ≤ Smax ∧ Eresp < q ∧ s = (Eresp : ZMod q) :=
  decide_eq_true_iff

/-- Compare the reconstruction from the upper triangle with the decoded claim over `ℤ`.
A negative reconstruction cannot equal the cast of an unsigned claim. -/
def checkExpanded (b : ℕ) (p : T → Fin δ → Fin δ → ZMod q) (Eresp Smax : ℕ) : Bool :=
  decide (Eresp ≤ Smax ∧ expandedEnergy b p = (Eresp : ℤ))

/-- The expanded check accepts exactly the bounded claims equal to the reconstruction. -/
theorem checkExpanded_iff {p : T → Fin δ → Fin δ → ZMod q} :
    checkExpanded b p Eresp Smax = true ↔
      Eresp ≤ Smax ∧ expandedEnergy b p = (Eresp : ℤ) :=
  decide_eq_true_iff

variable [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  {Φ : CyclotomicModulus (ZMod q)} {cols : ℕ} {B : Fin δ → ℕ}

/-- The integer energy equals the claim, meets the cap and bounds the squared norm of `z`.
Each row represents one coefficient of one entry of `z`. -/
def ValidClaim (b : ℕ) (z : PolyVec (Rq Φ) cols)
    (w : Fin cols × Fin Φ.φ.natDegree → Fin δ → ZMod q) (Eresp Smax : ℕ) : Prop :=
  energy b (fun u a ↦ (w u a).valMinAbs) = (Eresp : ℤ) ∧
  Eresp ≤ Smax ∧ vecL2NormSq Φ z ≤ Eresp

variable (z : PolyVec (Rq Φ) cols) (w : Fin cols × Fin Φ.φ.natDegree → Fin δ → ZMod q)

/-- With a correct field sum and a schedule that prevents wraparound, the direct check
accepts exactly the claims satisfying `ValidClaim`. -/
theorem checkDirect_iff_validClaim {s : ZMod q}
    (hD : ∀ u a, (w u a).valMinAbs.natAbs ≤ B a)
    (hcoeff : ∀ i k, (recompose b (fun u a ↦ (w u a).valMinAbs) (i, k) : ZMod q) =
      (z i).val.coeff k.val)
    (hschedule : directBound (Fintype.card (Fin cols × Fin Φ.φ.natDegree)) b B < q)
    (hsum : s = ∑ u, (∑ a : Fin δ, (b : ZMod q) ^ a.val * w u a) ^ 2) :
    checkDirect s Eresp Smax = true ↔ ValidClaim b z w Eresp Smax := by
  rw [checkDirect_iff]
  constructor
  · rintro ⟨hcap, hlt, heq⟩
    have h := energy_eq_of_centered_direct (Smax := Eresp) w hD (max_lt hschedule hlt)
      le_rfl (hsum.symm.trans heq)
    exact ⟨h, hcap, vecL2NormSq_le_of_energy_eq z _ hcoeff h⟩
  · rintro ⟨heq, hcap, _⟩
    have hbound := energy_le_directBound (b := b) hD
    rw [heq, Int.ofNat_le] at hbound
    refine ⟨hcap, hbound.trans_lt hschedule, ?_⟩
    rw [hsum]
    simpa only [energy, recompose, Int.cast_sum, Int.cast_pow, Int.cast_mul,
      Int.cast_natCast, ZMod.coe_valMinAbs] using congrArg (fun x : ℤ ↦ (x : ZMod q)) heq

/-- Correct upper triangle claims on short segments make the expanded check equivalent to
`ValidClaim`. The total energy may exceed the modulus. -/
theorem checkExpanded_iff_validClaim [DecidableEq T]
    (segment : Fin cols × Fin Φ.φ.natDegree → T) {p : T → Fin δ → Fin δ → ZMod q}
    (hD : ∀ u a, (w u a).valMinAbs.natAbs ≤ B a)
    (hcoeff : ∀ i k, (recompose b (fun u a ↦ (w u a).valMinAbs) (i, k) : ZMod q) =
      (z i).val.coeff k.val)
    (hshort : ∀ t a a', a ≤ a' →
      2 * ((Finset.univ.filter fun u ↦ segment u = t).card * B a * B a') < q)
    (hclaim : ∀ t a a', a ≤ a' →
      p t a a' = ∑ u with segment u = t, w u a * w u a') :
    checkExpanded b p Eresp Smax = true ↔ ValidClaim b z w Eresp Smax := by
  rw [checkExpanded_iff, expandedEnergy_eq_centered_energy b segment w B p hD hshort hclaim]
  constructor
  · rintro ⟨hcap, heq⟩
    exact ⟨heq, hcap, vecL2NormSq_le_of_energy_eq z _ hcoeff heq⟩
  · rintro ⟨heq, hcap, _⟩
    exact ⟨hcap, heq⟩

end ArkLib.Lattices.CyclotomicModulus.ResponseNorm
