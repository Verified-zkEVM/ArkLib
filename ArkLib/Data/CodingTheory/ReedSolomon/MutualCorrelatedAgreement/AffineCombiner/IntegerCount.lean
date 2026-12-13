/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: stated over ArkLib's affine-combiner counts, rows indexed by `Fin t`
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerCore.lean
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerLemma43.lean
-/
module

public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerParams
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Interleaved

/-!
# The affine MCA count at free integer thresholds

This file bounds the exceptional challenges of the affine combiner at agreement loss one for
any admissible integer parameters (`ReedSolomon.IntegerAffineParams`). The agreement threshold
`A` and the persistence threshold `B` are free natural numbers. They are not derived from a
slack parameter `η` as in `ReedSolomon.affineMcaError_le_of_sum_lt`.

Let `n` be the domain size and `q` the number of challenges in each coordinate. At admissible
`(n, d, A, m, D, B)`, at most
`integerAffineCount q n d A m D B = J max(q, C(n, 2)) + D² + 4 d² M² D³ (n / (A - B))²`
challenges have an exceptional candidate, where `J = ⌊n (B - d - 1) / (B² - n (d + 1))⌋` and
`M = min D ⌊(m A - D - 1) / d⌋`. Outside at most `D² + 4 d² M² D³ (n / (A - B))²` challenges,
every exceptional candidate is persistent at `B`. At most `J max(q, C(n, 2))` challenges have a
persistent exceptional candidate.

For interleaved words with `t` rows over a finite field `F`, the bound holds with `q = |F|` for
every `t`. When `t = 0`, the empty witness tuples lose no agreement points, so no challenge is
exceptional. When `t > 0`, the rows pack into one word over a degree-`t` extension of `F`.
The challenges stay in `F`, so the count keeps `q = |F|`.

## Main statements

* `ReedSolomon.exists_finset_card_le_forall_isAffinePersistent_of_integerAffineParams`: outside
  few challenges, every exceptional candidate is persistent.
* `ReedSolomon.exists_affineExceptional_finset_card_map_le_of_surplus`: the count for one word
  at free thresholds and any interpolation budgets, with challenges from a finite type mapped
  injectively into the field.
* `ReedSolomon.exists_affineExceptional_finset_card_map_le_of_integerAffineParams`: the same
  count at admissible integer parameters, in `ℚ`.
* `ReedSolomon.card_interleavedAffineExceptional_le_integerAffineCount`: the count for
  interleaved words.
* `ReedSolomon.interleavedAffineMcaError_le_integerAffineCount`: the interleaved affine MCA
  error is at most `integerAffineCount q n d A m D B / q²`.

## References

These are Theorem 4.10 of [CWYZ26] at free thresholds, with the floored Johnson factor of
(4.13), and its interleaved form from the proof of Theorem 5.2 of [CWYZ26].

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace ReedSolomon

open Polynomial.SymbolicInterpolation
open scoped Finset

variable {ι : Type*} [Fintype ι]

section OneWord

variable {F : Type*} [Field F] [Finite F] [DecidableEq F]

/-- Outside few challenges, every exceptional candidate is persistent.

Let `n` be the domain size and assume `IntegerAffineParams n d A m D B`. At agreement loss one,
a set of at most `integerNonpersistentCount n d A m D B = D² + 4 d² M² D³ (n / (A - B))²`
challenges contains every challenge with an exceptional candidate that is not persistent at
`B`. Here `M = integerRootBudget d A m D`. -/
theorem exists_finset_card_le_forall_isAffinePersistent_of_integerAffineParams
    (domain : ι ↪ F) (f g : ι → F) {d A m D B : ℕ}
    (h : IntegerAffineParams (Fintype.card ι) d A m D B) :
    ∃ Ex : Finset (F × F), (#Ex : ℚ) ≤ integerNonpersistentCount (Fintype.card ι) d A m D B ∧
      ∀ c ∉ Ex, ∀ P, IsAffineExceptional domain f g d A 1 c.1 c.2 P →
        IsAffinePersistent domain f g d B c.1 c.2 P := by
  obtain ⟨Q, hQ, -⟩ := exists_isAffineInterpolant domain f g h.surplus
  have hdB : d ≤ B := (Nat.le_succ d).trans h.add_one_lt_persistenceThreshold.le
  obtain ⟨Ex, hEx, hgood⟩ := exists_finset_card_le_forall_isAffinePersistent_of_interpolant
    domain f g hQ h.one_le_degree hdB h.persistenceThreshold_lt h.threshold_le
  refine ⟨Ex, (Rat.cast_le (K := ℝ)).mp ?_, hgood⟩
  unfold integerNonpersistentCount
  push_cast
  exact hEx

end OneWord

section Map

variable {K E : Type*} [Fintype K] [Field E] [Finite E] [DecidableEq E]

/-- At loss one and free thresholds `B < A`, few challenges from `K` are exceptional.

Let `E` be a finite field and `φ : K ↪ E` an injective map from a finite type, so challenges
come from a finite subset of `E`. A challenge `(α, β) ∈ K²` is exceptional if `(φ α, φ β)` has an
exceptional candidate over `E`. Let `n` be the domain size and `q = |K|`. Assume `1 ≤ d`,
`B < A ≤ n` and `n (d + 1) < B²`. The interpolation multiplicity is `m`, the `(Y, Z)`-degree
budget is `D` and the `Z`-degree budget is `M`; they satisfy the sufficient interpolation
condition
`n ∑_{s < m} (m - s)(D + 1 - s) < ∑_{j ≤ M} (m A - D - d j)(D + 1 - j)`, with subtraction in `ℕ`.
Then a set of at most `J max(q, C(n, 2)) + D² + 4 d² M² D³ (n / (A - B))²` challenges contains
every exceptional challenge, where `J = ⌊n (B - d - 1) / (B² - n (d + 1))⌋` is computed in `ℕ`
and `A - B` is computed in `ℕ`. -/
theorem exists_affineExceptional_finset_card_map_le_of_surplus (domain : ι ↪ E) (f g : ι → E)
    (φ : K ↪ E) {d A B m D M : ℕ} (hd : 1 ≤ d) (hBA : B < A) (hAn : A ≤ Fintype.card ι)
    (hsurplus : Fintype.card ι * #(constraintSupport m (D + 1)) <
      #(monomialSupport d (m * A - D) (M + 1) (D + 1)))
    (hJ : Fintype.card ι * (d + 1) < B * B) :
    ∃ Ex : Finset (K × K), (#Ex : ℝ) ≤
        (integerPersistentCount (Fintype.card K) (Fintype.card ι) d B : ℝ) +
          (D ^ 2 + 4 * d ^ 2 * M ^ 2 * D ^ 3 * ((Fintype.card ι : ℝ) / (A - B : ℕ)) ^ 2) ∧
      ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P := by
  classical
  have hdB : d ≤ B := by
    by_contra! h
    exact hJ.not_ge (Nat.mul_le_mul (hBA.le.trans hAn) (h.le.trans (Nat.le_succ d)))
  obtain ⟨Q, hQ, -⟩ := exists_isAffineInterpolant domain f g hsurplus
  obtain ⟨Ex, hEx, hgood⟩ := exists_finset_card_le_forall_isAffinePersistent_of_interpolant
    domain f g hQ hd hdB hBA hAn
  -- Restrict the nonpersistent challenges to the image of K² in E².
  let ψ := φ.prodMap φ
  let S := Ex.preimage ψ ψ.injective.injOn
  have hS : (#S : ℝ) ≤ #Ex := by
    rw [Nat.cast_le, Finset.card_preimage]
    exact Finset.card_filter_le _ _
  -- Count the persistent challenges in K² to retain the factor |K|.
  let T : Finset (K × K) := {c | ∃ P, IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P ∧
    IsAffinePersistent domain f g d B (φ c.1) (φ c.2) P}
  have hT : #T ≤ integerPersistentCount (Fintype.card K) (Fintype.card ι) d B := by
    simpa only [T, integerPersistentCount, Code.pairwiseJohnsonListBound, sq] using
      card_isAffineExceptional_persistent_map_le domain f g φ (A := A) (B := B) (by rwa [sq])
  refine ⟨T ∪ S, ?_, fun c hc P hP ↦ ?_⟩
  · calc
      (#(T ∪ S) : ℝ) ≤ #T + #S := by exact_mod_cast Finset.card_union_le T S
      _ ≤ _ := add_le_add (Nat.cast_le.mpr hT) (hS.trans hEx)
  · have hcEx : ψ c ∉ Ex :=
      fun hc' ↦ hc (Finset.mem_union_right _ (Finset.mem_preimage.mpr hc'))
    exact hc (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hP, hgood _ hcEx P hP⟩))

/-- At loss one and admissible integer parameters, few challenges from `K` are exceptional.

Let `E` be a finite field and `φ : K ↪ E` an injective map from a finite type. Let `n` be the
domain size and `q = |K|`, and assume `IntegerAffineParams n d A m D B`. Then a set of at most
`integerAffineCount q n d A m D B` challenges `(α, β) ∈ K²` contains every challenge for which
`(φ α, φ β)` has an exceptional candidate over `E`. -/
theorem exists_affineExceptional_finset_card_map_le_of_integerAffineParams (domain : ι ↪ E)
    (f g : ι → E) (φ : K ↪ E) {d A m D B : ℕ}
    (h : IntegerAffineParams (Fintype.card ι) d A m D B) :
    ∃ Ex : Finset (K × K),
      (#Ex : ℚ) ≤ integerAffineCount (Fintype.card K) (Fintype.card ι) d A m D B ∧
        ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P := by
  obtain ⟨Ex, hEx, hgood⟩ := exists_affineExceptional_finset_card_map_le_of_surplus
    domain f g φ h.one_le_degree h.persistenceThreshold_lt h.threshold_le h.surplus
    h.mul_lt_persistenceThreshold_sq
  refine ⟨Ex, (Rat.cast_le (K := ℝ)).mp ?_, hgood⟩
  unfold integerAffineCount integerNonpersistentCount
  push_cast
  exact hEx

end Map

section Interleaved

open scoped FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {t : ℕ}

/-- At shared loss one and admissible integer parameters, few shared challenges are exceptional
for interleaved words.

The number `t` of rows is arbitrary. Let `n` be the domain size and `q = |F|`, and assume
`IntegerAffineParams n d A m D B`. Then a set of at most `integerAffineCount q n d A m D B`
challenges contains every challenge with an exceptional tuple. -/
theorem exists_interleavedAffineExceptional_finset_card_le_of_integerAffineParams
    (domain : ι ↪ F) (f g : Fin t → ι → F) {d A m D B : ℕ}
    (h : IntegerAffineParams (Fintype.card ι) d A m D B) :
    ∃ S : Finset (F × F),
      (#S : ℚ) ≤ integerAffineCount (Fintype.card F) (Fintype.card ι) d A m D B ∧
        ∀ c ∉ S, ∀ P, ¬ IsInterleavedAffineExceptional domain f g d A 1 c.1 c.2 P := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨∅, ?_, fun c _ P hP ↦ hP.2.2 P P (fun r ↦ r.elim0) (fun r ↦ r.elim0)
      ⟨fun r ↦ r.elim0, by simp [interleavedAgreementLoss]⟩⟩
    rw [Finset.card_empty, Nat.cast_zero]
    unfold integerAffineCount integerNonpersistentCount
    positivity
  · have : NeZero t := ⟨ht.ne'⟩
    let E := FiniteField.Extension F (ringChar F) t
    let b := FiniteField.Extension.finBasis F t
    let φ : F ↪ E := ⟨algebraMap F E, (algebraMap F E).injective⟩
    obtain ⟨S, hS, hgood⟩ := exists_affineExceptional_finset_card_map_le_of_integerAffineParams
      (domain.trans φ) (fun i ↦ ∑ r, f r i • b r) (fun i ↦ ∑ r, g r i • b r) φ h
    exact ⟨S, hS, fun c hc P hP ↦ hgood c hc _ (hP.pack b)⟩

open Classical in
/-- At shared loss one and admissible integer parameters, at most
`integerAffineCount q n d A m D B` shared challenges have an exceptional tuple.

The number `t` of rows is arbitrary. Here `n` is the domain size and `q = |F|`, and the
parameters satisfy `IntegerAffineParams n d A m D B`. -/
theorem card_interleavedAffineExceptional_le_integerAffineCount (domain : ι ↪ F)
    (f g : Fin t → ι → F) {d A m D B : ℕ} (h : IntegerAffineParams (Fintype.card ι) d A m D B) :
    (#{c : F × F | ∃ P, IsInterleavedAffineExceptional domain f g d A 1 c.1 c.2 P} : ℚ) ≤
      integerAffineCount (Fintype.card F) (Fintype.card ι) d A m D B := by
  obtain ⟨S, hS, hgood⟩ :=
    exists_interleavedAffineExceptional_finset_card_le_of_integerAffineParams domain f g h
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hS
  intro c hc
  obtain ⟨P, hP⟩ := (Finset.mem_filter.mp hc).2
  by_contra hcS
  exact hgood c hcS P hP

/-- At shared loss one and admissible integer parameters, the interleaved affine MCA error is at
most `integerAffineCount q n d A m D B / q²`.

The number `t` of rows is arbitrary. Here `n` is the domain size and `q = |F|`, and the
parameters satisfy `IntegerAffineParams n d A m D B`. -/
theorem interleavedAffineMcaError_le_integerAffineCount (domain : ι ↪ F) (t : ℕ)
    {d A m D B : ℕ} (h : IntegerAffineParams (Fintype.card ι) d A m D B) :
    interleavedAffineMcaError domain t d A 1 ≤
      ENNReal.ofReal ((integerAffineCount (Fintype.card F) (Fintype.card ι) d A m D B : ℝ) /
        (Fintype.card F : ℝ) ^ 2) := by
  refine interleavedAffineMcaError_le_of_forall_exists domain fun f g ↦ ?_
  obtain ⟨S, hS, hgood⟩ :=
    exists_interleavedAffineExceptional_finset_card_le_of_integerAffineParams domain f g h
  exact ⟨S, by simpa using (Rat.cast_le (K := ℝ)).mpr hS, hgood⟩

end Interleaved

end ReedSolomon
