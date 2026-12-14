/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.EqualDegreeTheorem
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerCount
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.RelativeFold

/-!
# The affine MCA count at a free persistence threshold

The affine MCA count of [CWYZ26, Theorem 4.10] splits the exceptional challenges into persistent
and nonpersistent ones at a persistence threshold `B` with `B < A`. The statements for the
`η`-derived parameters of `ReedSolomon.affineMcaError_le_of_sum_lt` fix
`B = ⌈(√ρ + η / 2) n⌉ - 1`. The integer statements of `ReedSolomon.IntegerAffineParams` free `B`,
but they fix the `Z`-degree budget to `M = min D ⌊(m A - D - 1) / d⌋`.

This file states the count with `B` and the budgets `(m, D, M)` all free. The hypotheses are the
conditions that the proof of the count uses
(`ReedSolomon.FreeThresholdParams`): `1 ≤ d`, `B < A ≤ n`, `n (d + 1) < B²`, and more
interpolation monomials than constraints. The bound is
`ReedSolomon.freeAffineCount q n d A D M B = J max(q, C(n, 2)) + D² + 4 d² M² D³ (n / (A - B))²`
with `J = ⌊n (B - d - 1) / (B² - n (d + 1))⌋`. Both the `η`-derived parameters
(`ReedSolomon.AffineParams.toFreeThresholdParams`) and the integer parameters
(`ReedSolomon.IntegerAffineParams.toFreeThresholdParams`) give free-threshold parameters, and the
count of the integer parameters is the free count at `M = integerRootBudget d A m D`
(`ReedSolomon.integerAffineCount_eq_freeAffineCount`). A larger `B` cannot increase the
persistent term's Johnson factor `J` but enlarges the factor `(n / (A - B))²` of the
nonpersistent terms, so the best `B` depends on the code. The exceptional set does not depend on
`B`, so two admissible choices of `B` give the smaller of the two counts
(`ReedSolomon.exists_affineExceptional_finset_card_map_le_min`).

The relative fold count, the equal-degree error and the linear-claim error of Theorem 5.1 of
[CWYZ26] then follow at any free-threshold parameters. The Johnson hypothesis of those counts,
`n d < (A - 1)²`, follows from `n (d + 1) < B²` and `B < A`.

## Main definitions

* `ReedSolomon.FreeThresholdParams`: the hypotheses of the count at free `(A, B, m, D, M)`.
* `ReedSolomon.freeNonpersistentCount` and `ReedSolomon.freeAffineCount`: the nonpersistent
  terms and the whole count, in `ℚ`.

## Main statements

* `ReedSolomon.exists_affineExceptional_finset_card_map_le_of_freeThresholdParams`: the count for
  one word, with challenges from a finite type mapped injectively into the field.
* `ReedSolomon.affineMcaError_le_of_freeThresholdParams`: the affine MCA error is at most
  `freeAffineCount q n d A D M B / q²`.
* `ReedSolomon.card_interleavedAffineExceptional_le_freeAffineCount` and
  `ReedSolomon.interleavedAffineMcaError_le_freeAffineCount`: the interleaved forms, for every
  number of rows.
* `ReedSolomon.card_badRelativeAffineFoldChallenges_le_freeAffineCount`: the relative fold count of
  `ReedSolomon.card_badRelativeAffineFoldChallenges_le_integerAffineCount` at free parameters.
* `ReedSolomon.equalDegreeMcaError_le_of_freeThresholdParams` and
  `ReedSolomon.linearClaimMcaError_le_of_freeThresholdParams`: the equal-degree and linear-claim
  errors, with the Johnson term `ℓ₀ / q`.

## References

The count is Theorem 4.10 of [CWYZ26] with the floored Johnson factor of (4.13), without tying
`B` to `η`. The interleaved form follows the proof of Theorem 5.2. The equal-degree and
linear-claim bounds adapt Theorem 5.1. For linear claims, ArkLib sharpens the paper's `2ℓ₀ / q`
term to `ℓ₀ / q`.

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace ReedSolomon

open Polynomial Polynomial.SymbolicInterpolation
open scoped Finset

/-! ## Parameters and the count -/

/-- The nonpersistent terms `D² + 4 d² M² D³ (n / (A - B))²` of the count in `ℚ`, where
`A - B` is computed in `ℕ` and `M` is any `Z`-degree budget. -/
def freeNonpersistentCount (n d A D M B : ℕ) : ℚ :=
  (D : ℚ) ^ 2 + 4 * (d : ℚ) ^ 2 * (M : ℚ) ^ 2 * (D : ℚ) ^ 3 * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2

/-- The affine MCA count `J max(q, C(n, 2)) + D² + 4 d² M² D³ (n / (A - B))²` at a free
persistence threshold `B` and a free `Z`-degree budget `M`, where `q` is the number of possible
values of each challenge coordinate and `J = ⌊n (B - d - 1) / (B² - n (d + 1))⌋` is computed in
`ℕ`. -/
def freeAffineCount (q n d A D M B : ℕ) : ℚ :=
  integerPersistentCount q n d B + freeNonpersistentCount n d A D M B

/-- Parameters of the affine MCA count at a free persistence threshold.

Here `n` is the domain size, `d` the degree bound, `A` the agreement threshold, `B` the
persistence threshold, `m` the multiplicity, `D` the `(Y, Z)`-degree budget and `M` the
`Z`-degree budget. Unlike `IntegerAffineParams`, the budget `M` is not tied to `m`, `A`, `D` and
`d`. The condition `surplus` says that the interpolation has more monomials than constraints. -/
structure FreeThresholdParams (n d A B m D M : ℕ) : Prop where
  /-- The degree bound is positive. -/
  one_le_degree : 1 ≤ d
  /-- The persistence threshold is below the agreement threshold. -/
  persistenceThreshold_lt : B < A
  /-- The agreement threshold is at most the domain size. -/
  threshold_le : A ≤ n
  /-- The interpolation has more monomials than constraints of every order below `m`. -/
  surplus : n * #(constraintSupport m (D + 1)) <
    #(monomialSupport d (m * A - D) (M + 1) (D + 1))
  /-- The persistence threshold satisfies the strict Johnson condition `n (d + 1) < B²`. -/
  mul_lt_persistenceThreshold_sq : n * (d + 1) < B * B

/-- `FreeThresholdParams` is the conjunction of its fields. -/
theorem freeThresholdParams_iff (n d A B m D M : ℕ) :
    FreeThresholdParams n d A B m D M ↔
      1 ≤ d ∧ B < A ∧ A ≤ n ∧
        n * #(constraintSupport m (D + 1)) < #(monomialSupport d (m * A - D) (M + 1) (D + 1)) ∧
        n * (d + 1) < B * B := by
  exact ⟨fun ⟨hd, hBA, hAn, hs, hJ⟩ ↦ ⟨hd, hBA, hAn, hs, hJ⟩,
    fun ⟨hd, hBA, hAn, hs, hJ⟩ ↦ ⟨hd, hBA, hAn, hs, hJ⟩⟩

/-- Admissibility is decidable, so a small parameter tuple is checked by `decide`. -/
instance (n d A B m D M : ℕ) : Decidable (FreeThresholdParams n d A B m D M) :=
  decidable_of_iff _ (freeThresholdParams_iff n d A B m D M).symm

/-- Free-threshold parameters give the Johnson condition `n d < (A - 1)²` of the relative fold
count. -/
theorem FreeThresholdParams.mul_degree_lt_sq {n d A B m D M : ℕ}
    (h : FreeThresholdParams n d A B m D M) : n * d < (A - 1) * (A - 1) := by
  have hB := Nat.le_sub_one_of_lt h.persistenceThreshold_lt
  calc
    n * d ≤ n * (d + 1) := Nat.mul_le_mul_left n (Nat.le_succ d)
    _ < B * B := h.mul_lt_persistenceThreshold_sq
    _ ≤ (A - 1) * (A - 1) := Nat.mul_le_mul hB hB

/-- Free-threshold parameters give the Johnson condition `n d < (A - 1)²` in the form of the
equal-degree and linear-claim bounds. -/
theorem FreeThresholdParams.mul_degree_lt_pow_two {n d A B m D M : ℕ}
    (h : FreeThresholdParams n d A B m D M) : n * d < (A - 1) ^ 2 := by
  rw [sq]
  exact h.mul_degree_lt_sq

/-- Free-threshold parameters have a persistence threshold above the degree bound. -/
theorem FreeThresholdParams.degree_le_persistenceThreshold {n d A B m D M : ℕ}
    (h : FreeThresholdParams n d A B m D M) : d ≤ B := by
  by_contra! hBd
  have hBn := h.persistenceThreshold_lt.le.trans h.threshold_le
  exact h.mul_lt_persistenceThreshold_sq.not_ge
    (Nat.mul_le_mul hBn (hBd.le.trans (Nat.le_succ d)))

/-- Admissible integer parameters give free-threshold parameters at `M = integerRootBudget`. -/
theorem IntegerAffineParams.toFreeThresholdParams {n d A m D B : ℕ}
    (h : IntegerAffineParams n d A m D B) :
    FreeThresholdParams n d A B m D (integerRootBudget d A m D) := by
  exact ⟨h.one_le_degree, h.persistenceThreshold_lt, h.threshold_le, h.surplus,
    h.mul_lt_persistenceThreshold_sq⟩

/-- The `η`-derived parameters at multiplier degree one give free-threshold parameters, with
`B = ⌈(√ρ + η / 2) n⌉ - 1`. -/
theorem AffineParams.toFreeThresholdParams {d n : ℕ} {η : ℝ} (h : AffineParams d n 1 η) :
    FreeThresholdParams n d (affineThreshold d n η) (affinePersistenceThreshold d n 1 η)
      (affineMultiplicity η) (affineYZBudget d n η) (affineRootBudget d n 1 η) := by
  refine ⟨h.one_le, h.persistenceThreshold_lt, h.threshold_le, ?_, ?_⟩
  · simpa only [one_mul] using h.surplus
  · simpa only [sq] using h.card_mul_add_lt_sq

/-- The nonpersistent terms of the integer count are the free terms at
`M = integerRootBudget d A m D`. -/
theorem integerNonpersistentCount_eq_freeNonpersistentCount (n d A m D B : ℕ) :
    integerNonpersistentCount n d A m D B =
      freeNonpersistentCount n d A D (integerRootBudget d A m D) B := by
  rfl

/-- The integer count is the free count at `M = integerRootBudget d A m D`. -/
theorem integerAffineCount_eq_freeAffineCount (q n d A m D B : ℕ) :
    integerAffineCount q n d A m D B =
      freeAffineCount q n d A D (integerRootBudget d A m D) B := by
  rfl

/-- The free count in `ℝ`, in the form of
`ReedSolomon.exists_affineExceptional_finset_card_map_le_of_surplus`. -/
theorem freeAffineCount_cast_real (q n d A D M B : ℕ) :
    (freeAffineCount q n d A D M B : ℝ) =
      (integerPersistentCount q n d B : ℝ) +
        ((D : ℝ) ^ 2 + 4 * (d : ℝ) ^ 2 * (M : ℝ) ^ 2 * (D : ℝ) ^ 3 *
          ((n : ℝ) / ((A - B : ℕ) : ℝ)) ^ 2) := by
  unfold freeAffineCount freeNonpersistentCount
  push_cast
  rfl

/-! ## One word -/

section OneWord

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F] [Finite F] [DecidableEq F]

/-- Outside few challenges, every exceptional candidate is persistent at the free threshold `B`.

Let `n` be the domain size and assume `FreeThresholdParams n d A B m D M`. At agreement loss one,
a set of at most `freeNonpersistentCount n d A D M B = D² + 4 d² M² D³ (n / (A - B))²`
challenges contains every challenge with an exceptional candidate that is not persistent at
`B`. -/
theorem exists_finset_card_le_forall_isAffinePersistent_of_freeThresholdParams
    (domain : ι ↪ F) (f g : ι → F) {d A B m D M : ℕ}
    (h : FreeThresholdParams (Fintype.card ι) d A B m D M) :
    ∃ Ex : Finset (F × F), (#Ex : ℚ) ≤ freeNonpersistentCount (Fintype.card ι) d A D M B ∧
      ∀ c ∉ Ex, ∀ P, IsAffineExceptional domain f g d A 1 c.1 c.2 P →
        IsAffinePersistent domain f g d B c.1 c.2 P := by
  obtain ⟨Q, hQ, -⟩ := exists_isAffineInterpolant domain f g h.surplus
  obtain ⟨Ex, hEx, hgood⟩ := exists_finset_card_le_forall_isAffinePersistent_of_interpolant
    domain f g hQ h.one_le_degree h.degree_le_persistenceThreshold h.persistenceThreshold_lt
    h.threshold_le
  refine ⟨Ex, (Rat.cast_le (K := ℝ)).mp ?_, hgood⟩
  unfold freeNonpersistentCount
  push_cast
  exact hEx

end OneWord

section Map

variable {ι : Type*} [Fintype ι] {K E : Type*} [Fintype K] [Field E] [Finite E] [DecidableEq E]

/-- At loss one and free-threshold parameters, few challenges from `K` are exceptional.

Let `E` be a finite field and `φ : K ↪ E` an injective map from a finite type. Let `n` be the
domain size and `q = |K|`, and assume `FreeThresholdParams n d A B m D M`. Then a set of at most
`freeAffineCount q n d A D M B` challenges `(α, β) ∈ K²` contains every challenge for which
`(φ α, φ β)` has an exceptional candidate over `E`. The persistence threshold `B` is any
threshold that satisfies the hypotheses. It is not derived from a slack parameter `η`. -/
theorem exists_affineExceptional_finset_card_map_le_of_freeThresholdParams (domain : ι ↪ E)
    (f g : ι → E) (φ : K ↪ E) {d A B m D M : ℕ}
    (h : FreeThresholdParams (Fintype.card ι) d A B m D M) :
    ∃ Ex : Finset (K × K),
      (#Ex : ℚ) ≤ freeAffineCount (Fintype.card K) (Fintype.card ι) d A D M B ∧
        ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P := by
  obtain ⟨Ex, hEx, hgood⟩ := exists_affineExceptional_finset_card_map_le_of_surplus
    domain f g φ h.one_le_degree h.persistenceThreshold_lt h.threshold_le h.surplus
    h.mul_lt_persistenceThreshold_sq
  refine ⟨Ex, (Rat.cast_le (K := ℝ)).mp ?_, hgood⟩
  rwa [Rat.cast_natCast, freeAffineCount_cast_real]

/-- If two finite sets satisfy the same condition, one meets the smaller size bound. -/
private theorem exists_finset_card_le_min {α : Type*} {P : Finset α → Prop} {a b : ℚ}
    (ha : ∃ S : Finset α, (#S : ℚ) ≤ a ∧ P S) (hb : ∃ S : Finset α, (#S : ℚ) ≤ b ∧ P S) :
    ∃ S : Finset α, (#S : ℚ) ≤ min a b ∧ P S :=
  min_rec' (fun x ↦ ∃ S : Finset α, (#S : ℚ) ≤ x ∧ P S) ha hb

/-- Two admissible persistence thresholds give the smaller of the two counts.

The exceptional challenges at agreement threshold `A` do not depend on the persistence
threshold, so one set `Ex` serves both parameter tuples. Each tuple satisfies
`FreeThresholdParams` at the same domain size and the same `A`. -/
theorem exists_affineExceptional_finset_card_map_le_min (domain : ι ↪ E) (f g : ι → E)
    (φ : K ↪ E) {d A B₁ B₂ m₁ m₂ D₁ D₂ M₁ M₂ : ℕ}
    (h₁ : FreeThresholdParams (Fintype.card ι) d A B₁ m₁ D₁ M₁)
    (h₂ : FreeThresholdParams (Fintype.card ι) d A B₂ m₂ D₂ M₂) :
    ∃ Ex : Finset (K × K),
      (#Ex : ℚ) ≤ min (freeAffineCount (Fintype.card K) (Fintype.card ι) d A D₁ M₁ B₁)
        (freeAffineCount (Fintype.card K) (Fintype.card ι) d A D₂ M₂ B₂) ∧
        ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g d A 1 (φ c.1) (φ c.2) P := by
  apply exists_finset_card_le_min
  · exact exists_affineExceptional_finset_card_map_le_of_freeThresholdParams domain f g φ h₁
  · exact exists_affineExceptional_finset_card_map_le_of_freeThresholdParams domain f g φ h₂

end Map

section Error

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- At loss one and free-threshold parameters, at most `freeAffineCount q n d A D M B` challenges
are exceptional, where `n` is the domain size and `q = |F|`. -/
theorem exists_affineExceptional_finset_card_le_of_freeThresholdParams (domain : ι ↪ F)
    (f g : ι → F) {d A B m D M : ℕ} (h : FreeThresholdParams (Fintype.card ι) d A B m D M) :
    ∃ Ex : Finset (F × F),
      (#Ex : ℚ) ≤ freeAffineCount (Fintype.card F) (Fintype.card ι) d A D M B ∧
        ∀ c ∉ Ex, ∀ P, ¬ IsAffineExceptional domain f g d A 1 c.1 c.2 P := by
  exact exists_affineExceptional_finset_card_map_le_of_freeThresholdParams domain f g (.refl F) h

/-- At loss one and free-threshold parameters, the affine MCA error is at most
`freeAffineCount q n d A D M B / q²`, where `n` is the domain size and `q = |F|`. -/
theorem affineMcaError_le_of_freeThresholdParams (domain : ι ↪ F) {d A B m D M : ℕ}
    (h : FreeThresholdParams (Fintype.card ι) d A B m D M) :
    affineMcaError domain d A 1 ≤
      ENNReal.ofReal ((freeAffineCount (Fintype.card F) (Fintype.card ι) d A D M B : ℝ) /
        (Fintype.card F : ℝ) ^ 2) := by
  refine affineMcaError_le_of_forall_exists domain fun f g ↦ ?_
  obtain ⟨Ex, hEx, hgood⟩ :=
    exists_affineExceptional_finset_card_le_of_freeThresholdParams domain f g h
  exact ⟨Ex, by simpa using (Rat.cast_le (K := ℝ)).mpr hEx, hgood⟩

end Error

/-! ## Interleaved words -/

section Interleaved

open scoped FiniteField

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F] [Fintype F] [DecidableEq F] {t : ℕ}

/-- At shared loss one and free-threshold parameters, few shared challenges are exceptional for
interleaved words.

The number `t` of rows is arbitrary. Let `n` be the domain size and `q = |F|`, and assume
`FreeThresholdParams n d A B m D M`. Then a set of at most `freeAffineCount q n d A D M B`
challenges contains every challenge with an exceptional tuple. -/
theorem exists_interleavedAffineExceptional_finset_card_le_of_freeThresholdParams
    (domain : ι ↪ F) (f g : Fin t → ι → F) {d A B m D M : ℕ}
    (h : FreeThresholdParams (Fintype.card ι) d A B m D M) :
    ∃ S : Finset (F × F),
      (#S : ℚ) ≤ freeAffineCount (Fintype.card F) (Fintype.card ι) d A D M B ∧
        ∀ c ∉ S, ∀ P, ¬ IsInterleavedAffineExceptional domain f g d A 1 c.1 c.2 P := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine ⟨∅, ?_, fun c _ P hP ↦ hP.2.2 P P (fun r ↦ r.elim0) (fun r ↦ r.elim0)
      ⟨fun r ↦ r.elim0, by simp [interleavedAgreementLoss]⟩⟩
    rw [Finset.card_empty, Nat.cast_zero]
    unfold freeAffineCount freeNonpersistentCount
    positivity
  · have : NeZero t := ⟨ht.ne'⟩
    let E := FiniteField.Extension F (ringChar F) t
    let b := FiniteField.Extension.finBasis F t
    let φ : F ↪ E := ⟨algebraMap F E, (algebraMap F E).injective⟩
    obtain ⟨S, hS, hgood⟩ := exists_affineExceptional_finset_card_map_le_of_freeThresholdParams
      (domain.trans φ) (fun i ↦ ∑ r, f r i • b r) (fun i ↦ ∑ r, g r i • b r) φ h
    exact ⟨S, hS, fun c hc P hP ↦ hgood c hc _ (hP.pack b)⟩

open Classical in
/-- At shared loss one and free-threshold parameters, at most `freeAffineCount q n d A D M B`
shared challenges have an exceptional tuple.

The number `t` of rows is arbitrary. Here `n` is the domain size and `q = |F|`. -/
theorem card_interleavedAffineExceptional_le_freeAffineCount (domain : ι ↪ F)
    (f g : Fin t → ι → F) {d A B m D M : ℕ}
    (h : FreeThresholdParams (Fintype.card ι) d A B m D M) :
    (#{c : F × F | ∃ P, IsInterleavedAffineExceptional domain f g d A 1 c.1 c.2 P} : ℚ) ≤
      freeAffineCount (Fintype.card F) (Fintype.card ι) d A D M B := by
  obtain ⟨S, hS, hgood⟩ :=
    exists_interleavedAffineExceptional_finset_card_le_of_freeThresholdParams domain f g h
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hS
  intro c hc
  obtain ⟨P, hP⟩ := (Finset.mem_filter.mp hc).2
  exact by_contra fun hcS ↦ hgood c hcS P hP

/-- At shared loss one and free-threshold parameters, the interleaved affine MCA error is at most
`freeAffineCount q n d A D M B / q²`.

The number `t` of rows is arbitrary. Here `n` is the domain size and `q = |F|`. -/
theorem interleavedAffineMcaError_le_freeAffineCount (domain : ι ↪ F) (t : ℕ)
    {d A B m D M : ℕ} (h : FreeThresholdParams (Fintype.card ι) d A B m D M) :
    interleavedAffineMcaError domain t d A 1 ≤
      ENNReal.ofReal ((freeAffineCount (Fintype.card F) (Fintype.card ι) d A D M B : ℝ) /
        (Fintype.card F : ℝ) ^ 2) := by
  refine iSup_le fun w ↦ ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  simpa using (Rat.cast_le (K := ℝ)).mpr
    (card_interleavedAffineExceptional_le_freeAffineCount domain w.1 w.2 h)

/-- Two admissible persistence thresholds give the smaller of the two interleaved counts. -/
theorem exists_interleavedAffineExceptional_finset_card_le_min (domain : ι ↪ F)
    (f g : Fin t → ι → F)
    {d A B₁ B₂ m₁ m₂ D₁ D₂ M₁ M₂ : ℕ}
    (h₁ : FreeThresholdParams (Fintype.card ι) d A B₁ m₁ D₁ M₁)
    (h₂ : FreeThresholdParams (Fintype.card ι) d A B₂ m₂ D₂ M₂) :
    ∃ S : Finset (F × F),
      (#S : ℚ) ≤ min (freeAffineCount (Fintype.card F) (Fintype.card ι) d A D₁ M₁ B₁)
        (freeAffineCount (Fintype.card F) (Fintype.card ι) d A D₂ M₂ B₂) ∧
        ∀ c ∉ S, ∀ P, ¬ IsInterleavedAffineExceptional domain f g d A 1 c.1 c.2 P := by
  apply exists_finset_card_le_min
  · exact exists_interleavedAffineExceptional_finset_card_le_of_freeThresholdParams domain f g h₁
  · exact exists_interleavedAffineExceptional_finset_card_le_of_freeThresholdParams domain f g h₂

end Interleaved

/-! ## Relative fold rounds -/

section Fold

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F] [Fintype F] [DecidableEq F] {t : ℕ}

/-- **The relative fold count at free-threshold parameters.** Assume
`FreeThresholdParams n d A B m D M`, and every pair of `pairList domain f g (A - 1) d` that
satisfies `Bp` violates the claim `Λ₀ F₀ + Λ₁ G₀ = c`. Then for all claimed values
`u₀, v, c₀, c₁`, at most `freeAffineCount q n d A D M B + 2 J(n, d, A - 1) q` challenges escape,
in `ℚ`, where `q = |F|` and `n` is the domain size. The Johnson hypothesis `n d < (A - 1)²` of
`ReedSolomon.card_badRelativeAffineFoldChallenges_le` follows from the parameters. -/
theorem card_badRelativeAffineFoldChallenges_le_freeAffineCount (domain : ι ↪ F)
    (f g : Fin t → ι → F) {A d B m D M : ℕ}
    (h : FreeThresholdParams (Fintype.card ι) d A B m D M)
    (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    (#(badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) : ℚ) ≤
      freeAffineCount (Fintype.card F) (Fintype.card ι) d A D M B +
        2 * (Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) : ℚ) *
          (Fintype.card F : ℚ) := by
  refine le_trans ?_ (add_le_add
    (card_interleavedAffineExceptional_le_freeAffineCount domain g f h) le_rfl)
  exact_mod_cast card_badRelativeAffineFoldChallenges_le domain f g h.mul_degree_lt_sq
    Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁

end Fold

/-! ## Equal-degree and linear-claim errors -/

section Errors

variable {ι : Type*} [Fintype ι] {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- At free-threshold parameters, the interleaved equal-degree error at shared loss one is at
most `freeAffineCount q n d A D M B / q² + ℓ₀ / q`.

The number `t` of rows is arbitrary, `n` is the domain size and `q = |F|`. Here
`ℓ₀ = ⌊n (A - 1 - d) / ((A - 1)² - n d)⌋` is the rounded-down Johnson bound. -/
theorem interleavedEqualDegreeMcaError_le_of_freeThresholdParams (domain : ι ↪ F) (t : ℕ)
    {d A B m D M : ℕ} (h : FreeThresholdParams (Fintype.card ι) d A B m D M) :
    interleavedEqualDegreeMcaError domain t d A 1 ≤
      ENNReal.ofReal ((freeAffineCount (Fintype.card F) (Fintype.card ι) d A D M B : ℝ) /
        (Fintype.card F : ℝ) ^ 2 +
        ((⌊(Fintype.card ι : ℝ) * ((A : ℝ) - 1 - d) /
          (((A : ℝ) - 1) ^ 2 - Fintype.card ι * d)⌋₊ : ℕ) : ℝ) / Fintype.card F) := by
  refine (interleavedEqualDegreeMcaError_le_interleavedAffineMcaError_add domain t
    h.mul_degree_lt_pow_two).trans ?_
  rw [ENNReal.ofReal_add (by rw [freeAffineCount_cast_real]; positivity) (by positivity)]
  exact add_le_add_left (interleavedAffineMcaError_le_freeAffineCount domain t h) _

/-- At free-threshold parameters, the equal-degree error at loss one is at most
`freeAffineCount q n d A D M B / q² + ℓ₀ / q`, with `ℓ₀` as in
`interleavedEqualDegreeMcaError_le_of_freeThresholdParams`. -/
theorem equalDegreeMcaError_le_of_freeThresholdParams (domain : ι ↪ F) {d A B m D M : ℕ}
    (h : FreeThresholdParams (Fintype.card ι) d A B m D M) :
    equalDegreeMcaError domain d A 1 ≤
      ENNReal.ofReal ((freeAffineCount (Fintype.card F) (Fintype.card ι) d A D M B : ℝ) /
        (Fintype.card F : ℝ) ^ 2 +
        ((⌊(Fintype.card ι : ℝ) * ((A : ℝ) - 1 - d) /
          (((A : ℝ) - 1) ^ 2 - Fintype.card ι * d)⌋₊ : ℕ) : ℝ) / Fintype.card F) := by
  rw [← interleavedEqualDegreeMcaError_one]
  exact interleavedEqualDegreeMcaError_le_of_freeThresholdParams domain 1 h

/-- At free-threshold parameters, the linear-claim error at loss one is at most
`freeAffineCount q n d A D M B / q² + ℓ₀ / q`, with `ℓ₀` as in
`interleavedEqualDegreeMcaError_le_of_freeThresholdParams`. -/
theorem linearClaimMcaError_le_of_freeThresholdParams (domain : ι ↪ F) {d A B m D M : ℕ}
    (h : FreeThresholdParams (Fintype.card ι) d A B m D M) :
    linearClaimMcaError domain d A 1 ≤
      ENNReal.ofReal ((freeAffineCount (Fintype.card F) (Fintype.card ι) d A D M B : ℝ) /
        (Fintype.card F : ℝ) ^ 2 +
        ((⌊(Fintype.card ι : ℝ) * ((A : ℝ) - 1 - d) /
          (((A : ℝ) - 1) ^ 2 - Fintype.card ι * d)⌋₊ : ℕ) : ℝ) / Fintype.card F) := by
  refine (linearClaimMcaError_le_affineMcaError_add domain h.mul_degree_lt_pow_two).trans ?_
  rw [ENNReal.ofReal_add (by rw [freeAffineCount_cast_real]; positivity) (by positivity)]
  exact add_le_add_left (affineMcaError_le_of_freeThresholdParams domain h) _

end Errors

end ReedSolomon
