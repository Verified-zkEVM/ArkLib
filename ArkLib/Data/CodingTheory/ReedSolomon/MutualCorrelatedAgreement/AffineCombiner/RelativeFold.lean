/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, scaraven
Modified for ArkLib: rows indexed by `Fin t`, stated over ArkLib's interleaved agreement sets,
pair lists and integer affine counts
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Whir/AffineCombinerLemma43.lean
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.ListDecodability.TupleList
public import
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.IntegerCount

/-!
# The relative fold round count

An affine fold round combines two halves `f, g` of an interleaved word, with `t` rows each, into
the word `g + (α + β x) f` at a challenge `(α, β)`. Let `Λ₀, Λ₁` be `F`-linear functionals on
`t`-tuples of polynomials. The round's claim on a pair `(F₀, G₀)` is `Λ₀ F₀ + Λ₁ G₀ = c`. After
the fold, the claim on a tuple `P` becomes
`(1 - α) Λ₀ P + α Λ₁ P = u₀ + α (c - u₀) + α² v + β c₀ + α β (c₁ - c₀)`
(`ReedSolomon.ClaimHolds`), where `u₀, v, c₀, c₁` are claimed values.

This file counts the challenges `(α, β)` that escape. A challenge escapes
(`ReedSolomon.foldBadR`) when some tuple `P` of degree at most `d` agrees with the fold on at
least `A` columns, every near pair of its agreement set satisfies a predicate `Bp`, and the new
claim holds. A near pair (`ReedSolomon.NearPair`) is a pair of tuples of degree at most `d` that
agrees with `(f, g)` on the agreement set except at one column.

Fix `n d < (A - 1)²` and suppose every pair on the Johnson list `ReedSolomon.pairList` at
threshold `A - 1` that satisfies `Bp` violates the round's claim. Then at most
`|exceptional challenges of (g, f)| + 2 J(n, d, A - 1) q` challenges escape, where `q = |F|` and
`J` is `Code.pairwiseJohnsonListBound`. Outside the exceptional challenges, a tuple `P` of the
fold is `V + (α + β X) U` for a pair `(V, U)` of that list. The discrepancy between the claim
`P` has and the claim after the fold is a quadratic in `(α, β)` that is nonzero by the violation
hypothesis, so it has at most `2 q` zeros. The predicate `Bp` is arbitrary, so the count
serves any invariant on pairs.

## Main definitions

* `ReedSolomon.ClaimHolds`: the folded claim holds for a tuple.
* `ReedSolomon.NearPair`: a pair of low-degree tuples agreeing with `(f, g)` but at one column.
* `ReedSolomon.foldBadR`: the relative escape set of a fold round.

## Main statements

* `ReedSolomon.card_foldBadR_le`: at most `|exceptional challenges| + 2 J q` escapes.
* `ReedSolomon.card_foldBadR_le_nAff'`: at admissible integer parameters, at most
  `integerAffineCount + 2 J q` escapes.

## References

These follow the proof of Lemma 4.1 of [CWYZ26], relativized to a predicate on pairs, with the
interleaved form of Theorem 5.2.

* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace ReedSolomon

open Polynomial Finset

variable {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι] {t : ℕ}

/-- **The folded claim.** The tuple `P` satisfies
`(1 - α) Λ₀ P + α Λ₁ P = u₀ + α (c - u₀) + α² v + β c₀ + α β (c₁ - c₀)` for the challenge
`(α, β)` and the claimed values `c, u₀, v, c₀, c₁`. -/
def ClaimHolds (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (α β c u₀ v c₀ c₁ : F) (P : Fin t → F[X]) :
    Prop :=
  (1 - α) * Λ₀ P + α * Λ₁ P = u₀ + α * (c - u₀) + α ^ 2 * v + β * c₀ + α * β * (c₁ - c₀)

/-- **A near pair.** The pair `p = (F₀, G₀)` has every row of both halves of degree at most `d`,
and agrees with `(f, g)` on all of the column set `S` except at most one column. -/
def NearPair (domain : ι ↪ F) (f g : Fin t → ι → F) (d : ℕ) (S : Finset ι)
    (p : (Fin t → F[X]) × (Fin t → F[X])) : Prop :=
  (∀ r, (p.1 r).degree ≤ d) ∧ (∀ r, (p.2 r).degree ≤ d) ∧
    #(S.filter fun x ↦ ∃ r, (p.1 r).eval (domain x) ≠ f r x ∨ (p.2 r).eval (domain x) ≠ g r x) ≤ 1

open Classical in
/-- **The relative escapes of a fold round.** The challenges `(α, β)` for which some tuple `P`
of degree at most `d` agrees with `g + (α + β x) f` on at least `A` columns, every near pair of
the agreement set of `P` satisfies `Bp`, and `P` satisfies the folded claim. -/
noncomputable def foldBadR [Fintype F] (domain : ι ↪ F) (f g : Fin t → ι → F) (A d : ℕ)
    (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c u₀ v c₀ c₁ : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop) : Finset (F × F) :=
  univ.filter fun s ↦ ∃ P : Fin t → F[X], (∀ r, (P r).degree ≤ d) ∧
    A ≤ #(interleavedAgreementSet domain g f s.1 s.2 P) ∧
      (∀ p, NearPair domain f g d (interleavedAgreementSet domain g f s.1 s.2 P) p → Bp p) ∧
        ClaimHolds Λ₀ Λ₁ s.1 s.2 c u₀ v c₀ c₁ P

open Classical in
/-- **The relative fold count.** Suppose `n d < (A - 1)²`, and every pair of the list
`pairList domain f g (A - 1) d` that satisfies `Bp` violates the claim `Λ₀ F₀ + Λ₁ G₀ = c`.
Then for all claimed values `u₀, v, c₀, c₁`, at most
`|exceptional challenges of (g, f)| + 2 J(n, d, A - 1) q` challenges escape, where the
exceptional challenges are those with an exceptional tuple at loss one. -/
theorem card_foldBadR_le [Fintype F] (domain : ι ↪ F) (f g : Fin t → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    #(foldBadR domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) ≤
      #{s : F × F | ∃ P, IsInterleavedAffineExceptional domain g f d A 1 s.1 s.2 P} +
        2 * Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) * Fintype.card F := by
  sorry

/-- **The relative fold count at admissible integer parameters.** Suppose `n d < (A - 1)²`,
`IntegerAffineParams n d A m D B` and every pair of `pairList domain f g (A - 1) d` that
satisfies `Bp` violates the claim `Λ₀ F₀ + Λ₁ G₀ = c`. Then at most
`integerAffineCount q n d A m D B + 2 J(n, d, A - 1) q` challenges escape, in `ℚ`, where
`q = |F|` and `n` is the domain size. -/
theorem card_foldBadR_le_nAff' [Fintype F] (domain : ι ↪ F) (f g : Fin t → ι → F)
    {A d m D B : ℕ} (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : IntegerAffineParams (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    (#(foldBadR domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) : ℚ) ≤
      integerAffineCount (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * (Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) : ℚ) *
          (Fintype.card F : ℚ) := by
  sorry

end ReedSolomon
