/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pdezk
-/
module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Sups

/-!
# Fixed-weight signed integer vectors

Akita [DBKVBGLZT26, Appendix H.2] fixes the counts of coefficients of magnitude one and two.
To enumerate these vectors, choose the support, the positions of the twos, and the negative
positions. Each vector determines all three choices (`word_graph`). Thus `mem_vectors` gives
the membership criterion and `card_vectors` counts the integer vectors before filtering.
See the [KB page](https://github.com/Verified-zkEVM/ArkLib/blob/main/docs/kb/papers/DBKVBGLZT26.md).

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
  Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
  Scheme*][DBKVBGLZT26]
-/

@[expose] public section

namespace ArkLib.Lattices.SignedIndex
open Finset

variable {d a b : ℕ} {v : Fin d → ℤ}

/-- Exactly `a` entries of `m` are one, `b` are two, and the rest are zero. -/
def HasShape (m : Fin d → ℕ) (a b : ℕ) : Prop :=
  (∀ i, m i ≤ 2) ∧ #{i | m i = 1} = a ∧ #{i | m i = 2} = b

/-- A triple recording the support, positions of magnitude two, and negative positions. -/
abbrev Index (d : ℕ) := Σ _ : Finset (Fin d), Finset (Fin d) × Finset (Fin d)

/-- Use the smaller of a support and its complement when enumerating a fixed size. -/
def supports (d k : ℕ) : Finset (Finset (Fin d)) :=
  if d < k then ∅ else if k ≤ d - k then univ.powersetCard k else
    (univ.powersetCard (d - k)).compls

/-- The support enumeration gives all `k`-element subsets of `Fin d`. -/
@[simp] theorem supports_eq (d k : ℕ) : supports d k = univ.powersetCard k := by
  ext s
  have size : #s ≤ d := by simpa using card_le_univ s
  simp [supports, mem_ite, mem_powersetCard, card_compl]
  omega

/-- Choose `a + b` nonzero positions, `b` twos within them, and a subset for negative signs. -/
def indices (d a b : ℕ) : Finset (Index d) :=
  (supports d (a + b)).sigma fun support =>
    support.powersetCard b ×ˢ support.powerset

/-- Count choices of a support, positions of magnitude two, and signs. -/
theorem card_indices (d a b : ℕ) :
    #(indices d a b) = d.choose (a + b) * (a + b).choose b * 2 ^ (a + b) := by
  simpa [indices, card_sigma, mul_assoc] using sum_powersetCard (a + b)
    (univ : Finset (Fin d)) (fun k => k.choose b * 2 ^ k)

/-- Construct an integer vector from its support, positions of magnitude two, and signs. -/
def word (p : Index d) (i : Fin d) : ℤ :=
  let ⟨support, twos, negatives⟩ := p
  if i ∈ support then
    let sign : ℤ := if i ∈ negatives then -1 else 1
    sign * (if i ∈ twos then 2 else 1)
  else 0

/-- Recover the support, positions of magnitude two, and negative positions from a vector. -/
def readWord (v : Fin d → ℤ) : Index d :=
  ⟨univ.filter (v · ≠ 0), univ.filter (fun i => (v i).natAbs = 2), univ.filter (v · < 0)⟩

/-- An admissible index generates `v` exactly when `readWord v` recovers it and `v` has the
prescribed magnitudes. -/
theorem word_graph (p : Index d) :
    p ∈ indices d a b ∧ word p = v ↔
      readWord v = p ∧ HasShape (fun i => (v i).natAbs) a b := by
  have recover (hp : p ∈ indices d a b) :
      word p = v ↔ readWord v = p ∧ ∀ i, (v i).natAbs ≤ 2 := by
    obtain ⟨support, twos, negatives⟩ := p
    simp [indices, mem_powersetCard] at hp
    simp only [funext_iff, word, readWord, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, Finset.ext_iff,
      mem_filter_univ, ← forall_and]
    apply forall_congr' fun i => ?_
    split_ifs <;> simp_all [subset_iff] <;> grind
  rw [and_congr_right recover, and_left_comm, and_congr_right_iff]
  rintro rfl
  have support_card (h : ∀ i, (v i).natAbs ≤ 2) :
      #{i | v i ≠ 0} = #{i | (v i).natAbs = 1} + #{i | (v i).natAbs = 2} := by
    have occupied i : (v i).natAbs ∈ ({1, 2} : Finset ℕ) ↔ v i ≠ 0 := by
      grind [h i, Int.natAbs_ne_zero]
    simpa [occupied] using
      (sum_card_fiberwise_eq_card_filter univ {1, 2} (fun i => (v i).natAbs)).symm
  simp [indices, mem_powersetCard, readWord, HasShape, subset_iff]
  grind

/-- Distinct admissible indices produce distinct integer vectors. -/
theorem word_inj : Set.InjOn (@word d) (indices d a b) :=
  Set.LeftInvOn.injOn (f₁' := readWord) fun p hp => ((word_graph p).mp ⟨hp, rfl⟩).1

/-- Enumerate each integer vector of shape `(a, b)` once. -/
def vectors (d a b : ℕ) : Finset (Fin d → ℤ) :=
  (indices d a b).attach.map ⟨fun p => word p.val, word_inj.injective⟩

/-- Membership in the shell is equivalent to having the prescribed shape. -/
theorem mem_vectors : v ∈ vectors d a b ↔ HasShape (fun i => (v i).natAbs) a b := by
  simp only [vectors, mem_map, mem_attach, true_and]
  change (∃ p : indices d a b, word p.val = v) ↔ _
  simp only [Subtype.exists, exists_prop, word_graph, exists_eq_left']

/-- The shell has $\binom{d}{a+b}\binom{a+b}{b}2^{a+b}$ elements. -/
theorem card_vectors (d a b : ℕ) :
    #(vectors d a b) = d.choose (a + b) * (a + b).choose b * 2 ^ (a + b) := by
  simp [vectors, card_indices]

end ArkLib.Lattices.SignedIndex
