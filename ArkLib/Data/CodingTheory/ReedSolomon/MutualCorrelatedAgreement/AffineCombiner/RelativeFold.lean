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
(`ReedSolomon.AffineFoldClaimHolds`), where `u₀, v, c₀, c₁` are claimed values.

This file counts the challenges `(α, β)` that escape. A challenge escapes
(`ReedSolomon.badRelativeAffineFoldChallenges`) when some tuple `P` of degree at most `d` agrees
with the fold on at least `A` columns, every near pair of its agreement set satisfies a predicate
`Bp`, and the new claim holds. A near pair (`ReedSolomon.IsInterleavedNearPair`) is a pair of
tuples of degree at most `d` that agrees with `(f, g)` on the agreement set except on at most
one column. The escape set uses
classical membership, because it quantifies over tuples of polynomials and accepts an arbitrary
predicate `Bp` without a decision procedure. It is a mathematical count, not a program.

Fix `n d < (A - 1)²` and suppose every pair on the Johnson list `ReedSolomon.pairList` at
threshold `A - 1` that satisfies `Bp` violates the round's claim. Then at most
`|exceptional challenges of (g, f)| + 2 J(n, d, A - 1) q` challenges escape, where `q = |F|` and
`J` is `Code.pairwiseJohnsonListBound`. Outside the exceptional challenges, a tuple `P` of the
fold is `V + (α + β X) U` for a pair `(U, V)` of that list. The discrepancy between the claim
`P` has and the claim after the fold is a quadratic in `(α, β)` that is nonzero by the violation
hypothesis, so it has at most `2 q` zeros. The predicate `Bp` is arbitrary, so the count
serves any invariant on pairs.

The exceptional set of `ReedSolomon.IsInterleavedAffineExceptional` requires witnesses `U` of
degree `< d`. At `d = 0` this forces `U = 0`, while the natural-number bound `d - 1 = 0` allows
constant `U`. The set `ReedSolomon.IsInterleavedAffineExceptionalDegreeLE` uses the bound
`degree U ≤ (d - 1 : ℕ)` and is contained in the first set. The count
`ReedSolomon.card_badRelativeAffineFoldChallenges_le_of_degree_le` with this smaller set is at
least as strong as `ReedSolomon.card_badRelativeAffineFoldChallenges_le`, and strictly stronger
at `d = 0`. The two coincide for `d ≥ 1`.

## Main definitions

* `ReedSolomon.AffineFoldClaimHolds`: the folded claim holds for a tuple.
* `ReedSolomon.IsInterleavedNearPair`: a pair of low-degree tuples agreeing with `(f, g)` except
  on at most one column.
* `ReedSolomon.badRelativeAffineFoldChallenges`: the relative escape set of a fold round.
* `ReedSolomon.IsInterleavedAffineExceptionalDegreeLE`: exceptional tuples with the witness degree
  bound `d - 1` taken in `ℕ`.

## Main statements

* `ReedSolomon.card_badRelativeAffineFoldChallenges_le`: at most
  `|exceptional challenges| + 2 J q` escapes.
* `ReedSolomon.card_badRelativeAffineFoldChallenges_le_of_degree_le`: the same count with the
  exceptional challenges of `ReedSolomon.IsInterleavedAffineExceptionalDegreeLE`, which is the
  source bound at `d = 0`.
* `ReedSolomon.card_badRelativeAffineFoldChallenges_le_integerAffineCount`: at admissible integer
  parameters, at most `integerAffineCount + 2 J q` escapes.

## References

The relative count adapts leanVM Annex B, `lem:fold-list`, to a predicate on pairs. Its claim
argument adapts [CWYZ26, Theorem 5.1] without the premix challenge. The exceptional count uses
[CWYZ26, Theorem 4.10] and the interleaving argument from Theorem 5.2.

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
def AffineFoldClaimHolds (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (α β c u₀ v c₀ c₁ : F)
    (P : Fin t → F[X]) : Prop :=
  (1 - α) * Λ₀ P + α * Λ₁ P = u₀ + α * (c - u₀) + α ^ 2 * v + β * c₀ + α * β * (c₁ - c₀)

/-- **A near pair.** The pair `p = (F₀, G₀)` has every row of both halves of degree at most `d`,
and agrees with `(f, g)` on all of the column set `S` except at most one column. -/
def IsInterleavedNearPair (domain : ι ↪ F) (f g : Fin t → ι → F) (d : ℕ) (S : Finset ι)
    (p : (Fin t → F[X]) × (Fin t → F[X])) : Prop :=
  (∀ r, (p.1 r).degree ≤ d) ∧ (∀ r, (p.2 r).degree ≤ d) ∧
    #(S.filter fun x ↦ ∃ r, (p.1 r).eval (domain x) ≠ f r x ∨ (p.2 r).eval (domain x) ≠ g r x) ≤ 1

open Classical in
/-- **The relative escapes of a fold round.** The challenges `(α, β)` for which some tuple `P`
of degree at most `d` agrees with `g + (α + β x) f` on at least `A` columns, every near pair of
the agreement set of `P` satisfies `Bp`, and `P` satisfies the folded claim. -/
noncomputable def badRelativeAffineFoldChallenges [Fintype F] (domain : ι ↪ F)
    (f g : Fin t → ι → F) (A d : ℕ) (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c u₀ v c₀ c₁ : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop) : Finset (F × F) :=
  univ.filter fun s ↦ ∃ P : Fin t → F[X], (∀ r, (P r).degree ≤ d) ∧
    A ≤ #(interleavedAgreementSet domain g f s.1 s.2 P) ∧
      (∀ p, IsInterleavedNearPair domain f g d (interleavedAgreementSet domain g f s.1 s.2 P) p →
        Bp p) ∧
        AffineFoldClaimHolds Λ₀ Λ₁ s.1 s.2 c u₀ v c₀ c₁ P

/-- **Exceptional tuples with the witness degree bound taken in `ℕ`.** This is
`ReedSolomon.IsInterleavedAffineExceptional` with the second witness required to satisfy
`degree ≤ d - 1`, where `d - 1` is the natural-number subtraction, in place of `degree < d`.
The two bounds agree for `d ≥ 1`. At `d = 0`, the first allows constant second witnesses and the
second allows only the zero polynomial, so fewer tuples are exceptional here. -/
def IsInterleavedAffineExceptionalDegreeLE (domain : ι ↪ F) (f g : Fin t → ι → F) (d A s : ℕ)
    (α β : F) (P : Fin t → F[X]) : Prop :=
  (∀ r, (P r).degree ≤ d) ∧ A ≤ #(interleavedAgreementSet domain f g α β P) ∧
    ∀ F₀ G₀ : Fin t → F[X], (∀ r, (F₀ r).degree ≤ d) →
      (∀ r, (G₀ r).degree ≤ ((d - 1 : ℕ) : WithBot ℕ)) →
        ¬ IsInterleavedLossWitness domain f g s α β P F₀ G₀

/-- A near pair on at least `A` columns belongs to the list at threshold `A - 1`. -/
private theorem IsInterleavedNearPair.mem_pairList [Finite F] {domain : ι ↪ F} {f g : Fin t → ι → F}
    {A d : ℕ} {S : Finset ι} {p : (Fin t → F[X]) × (Fin t → F[X])}
    (hp : IsInterleavedNearPair domain f g d S p) (hA : A ≤ #S) :
    p ∈ pairList domain f g (A - 1) d := by
  obtain ⟨hF, hG, hloss⟩ := hp
  rw [ReedSolomon.mem_pairList]
  refine ⟨hF, hG, ?_⟩
  let bad := fun i ↦ ∃ r, (p.1 r).eval (domain i) ≠ f r i ∨ (p.2 r).eval (domain i) ≠ g r i
  have hsub : (S.filter fun i ↦ ¬ bad i) ⊆ interleavedCommonAgreementSet domain f g p.1 p.2 := by
    intro i hi
    rw [mem_interleavedCommonAgreementSet]
    simpa only [bad, not_exists, not_or, not_ne_iff] using (mem_filter.mp hi).2
  have hsplit := card_filter_add_card_filter_not (s := S) bad
  change #(S.filter bad) ≤ 1 at hloss
  exact le_trans (by omega) (card_le_card hsub)

/-- The discrepancy has at most `2 |F|` zeros if its constant and linear coefficients
in `α` have nonzero sum. -/
private theorem card_fold_quadratic_le [Fintype F] (a₀ a₁ a₂ b₀ b₁ : F) (ha : a₀ + a₁ ≠ 0) :
    #{s : F × F | a₀ + s.1 * a₁ + s.1 ^ 2 * a₂ + s.2 * (b₀ + s.1 * b₁) = 0} ≤
      2 * Fintype.card F := by
  by_cases hb : b₀ = 0 ∧ b₁ = 0
  · let p : F[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2
    have hp : p ≠ 0 := by
      intro h
      have h₀ : a₀ = 0 := by
        simpa [p, coeff_X, coeff_C, coeff_X_pow] using congrArg (fun q : F[X] ↦ q.coeff 0) h
      have h₁ : a₁ = 0 := by
        simpa [p, coeff_X, coeff_C, coeff_X_pow] using congrArg (fun q : F[X] ↦ q.coeff 1) h
      exact ha (by rw [h₀, h₁, add_zero])
    have hd : p.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_C_mul_X_pow_le _ _))
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    calc
      _ ≤ #(p.roots.toFinset ×ˢ (univ : Finset F)) := by
        refine card_le_card fun s hs ↦ mem_product.mpr ⟨?_, mem_univ _⟩
        rw [Multiset.mem_toFinset, mem_roots hp, IsRoot]
        simp only [p, eval_add, eval_mul, eval_C, eval_X, eval_pow]
        have h := (mem_filter.mp hs).2
        rw [hb.1, hb.2, mul_zero, add_zero, mul_zero, add_zero] at h
        linear_combination h
      _ ≤ 2 * Fintype.card F := by
        rw [card_product, card_univ]
        exact Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans
          ((card_roots' p).trans hd))
  -- Where the coefficient of β vanishes, α is unique. Elsewhere α determines β.
  rw [← card_filter_add_card_filter_not (fun s : F × F ↦ b₀ + s.1 * b₁ = 0), two_mul,
    ← card_univ]
  refine Nat.add_le_add (card_le_card_of_injOn Prod.snd (fun _ _ ↦ mem_univ _) ?_)
    (card_le_card_of_injOn Prod.fst (fun _ _ ↦ mem_univ _) ?_)
  · intro s hs t ht heq
    refine Prod.ext ?_ heq
    have hs₀ := (mem_filter.mp hs).2
    have ht₀ := (mem_filter.mp ht).2
    have hb₁ : b₁ ≠ 0 := fun h ↦ hb ⟨by simpa [h] using hs₀, h⟩
    exact mul_right_cancel₀ hb₁ (add_left_cancel (hs₀.trans ht₀.symm))
  · intro s hs t ht heq
    refine Prod.ext heq ?_
    obtain ⟨hs, hne⟩ := mem_filter.mp hs
    have ht₀ := (mem_filter.mp (mem_filter.mp ht).1).2
    rw [← heq] at ht₀
    exact mul_right_cancel₀ hne (add_left_cancel ((mem_filter.mp hs).2.trans ht₀.symm))

omit [DecidableEq F] in
/-- A linear functional of a folded tuple is affine in the two challenges. -/
private theorem map_affine_fold (Λ : (Fin t → F[X]) →ₗ[F] F) (G H : Fin t → F[X]) (α β : F) :
    Λ (fun r ↦ G r + affineMultiplier α β * H r) =
      Λ G + α * Λ H + β * Λ (fun r ↦ X * H r) := by
  have heq : (fun r ↦ G r + affineMultiplier α β * H r) =
      G + α • H + β • (fun r ↦ X * H r) := by
    funext r
    simp only [affineMultiplier, Pi.add_apply, Pi.smul_apply, smul_eq_C_mul]
    ring
  rw [heq, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

omit [DecidableEq F] in
open Classical in
/-- For a pair violating the original claim, at most `2 |F|` challenges satisfy the fold claim. -/
private theorem card_fold_claim_le [Fintype F] (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F)
    (c u₀ v c₀ c₁ : F) (V U : Fin t → F[X]) (hviol : Λ₀ V + Λ₁ U ≠ c) :
    #{s : F × F | AffineFoldClaimHolds Λ₀ Λ₁ s.1 s.2 c u₀ v c₀ c₁
      (fun r ↦ U r + affineMultiplier s.1 s.2 * V r)} ≤ 2 * Fintype.card F := by
  let XV := fun r ↦ X * V r
  refine le_trans (card_le_card ?_) (card_fold_quadratic_le (Λ₀ U - u₀)
    (Λ₀ V + Λ₁ U - Λ₀ U - (c - u₀)) (Λ₁ V - Λ₀ V - v)
    (Λ₀ XV - c₀) (Λ₁ XV - Λ₀ XV - (c₁ - c₀)) ?_)
  · intro s hs
    have h := (mem_filter.mp hs).2
    simp only [AffineFoldClaimHolds, map_affine_fold] at h
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold XV
    linear_combination h
  · intro h
    apply hviol
    linear_combination h

open Classical in
/-- **The relative fold count with the exceptional set at degree bound `d - 1` in `ℕ`.**
Suppose `n d < (A - 1)²`, and every pair of the list `pairList domain f g (A - 1) d` that
satisfies `Bp` violates the claim `Λ₀ F₀ + Λ₁ G₀ = c`. Then for all claimed values `u₀, v, c₀, c₁`,
at most `|exceptional challenges of (g, f)| + 2 J(n, d, A - 1) q` challenges escape, where the
exceptional challenges are those with a tuple satisfying
`ReedSolomon.IsInterleavedAffineExceptionalDegreeLE` at loss one. This is the source bound and it
covers `d = 0`. -/
theorem card_badRelativeAffineFoldChallenges_le_of_degree_le [Fintype F] (domain : ι ↪ F)
    (f g : Fin t → ι → F) {A d : ℕ} (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    #(badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) ≤
      #{s : F × F | ∃ P, IsInterleavedAffineExceptionalDegreeLE domain g f d A 1 s.1 s.2 P} +
        2 * Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) * Fintype.card F := by
  classical
  let pairs := (pairList domain f g (A - 1) d).filter Bp
  let claims (p : (Fin t → F[X]) × (Fin t → F[X])) := univ.filter fun s : F × F ↦
    AffineFoldClaimHolds Λ₀ Λ₁ s.1 s.2 c u₀ v c₀ c₁
      (fun r ↦ p.2 r + affineMultiplier s.1 s.2 * p.1 r)
  let exc : Finset (F × F) :=
    {s | ∃ P, IsInterleavedAffineExceptionalDegreeLE domain g f d A 1 s.1 s.2 P}
  have hsub : badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ⊆
      exc ∪ pairs.biUnion claims := by
    intro s hs
    obtain ⟨P, hP, hA, hpull, hclaim⟩ := (mem_filter.mp hs).2
    by_cases hE : IsInterleavedAffineExceptionalDegreeLE domain g f d A 1 s.1 s.2 P
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, P, hE⟩)
    obtain ⟨U, V, hU, hV, hfold, hloss⟩ : ∃ U V : Fin t → F[X],
        (∀ r, (U r).degree ≤ d) ∧ (∀ r, (V r).degree ≤ ((d - 1 : ℕ) : WithBot ℕ)) ∧
        IsInterleavedLossWitness domain g f 1 s.1 s.2 P U V := by
      by_contra hno
      exact hE ⟨hP, hA, fun U V hU hV hw ↦ hno ⟨U, V, hU, hV, hw⟩⟩
    have hnear : IsInterleavedNearPair domain f g d (interleavedAgreementSet domain g f s.1 s.2 P)
        (V, U) := by
      have hle : ((d - 1 : ℕ) : WithBot ℕ) ≤ d := WithBot.coe_le_coe.mpr (Nat.sub_le d 1)
      refine ⟨fun r ↦ (hV r).trans hle, hU, ?_⟩
      unfold interleavedAgreementLoss at hloss
      refine le_of_eq_of_le (congrArg Finset.card (filter_congr fun i _ ↦ ?_)) hloss
      exact exists_congr fun r ↦ or_comm
    have hp : (V, U) ∈ pairs := mem_filter.mpr ⟨hnear.mem_pairList hA, hpull _ hnear⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨(V, U), hp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    rw [funext hfold] at hclaim
    exact hclaim
  have hclaims : ∀ p ∈ pairs, #(claims p) ≤ 2 * Fintype.card F := by
    intro p hp
    obtain ⟨hp, hBp⟩ := mem_filter.mp hp
    exact card_fold_claim_le Λ₀ Λ₁ c u₀ v c₀ c₁ p.1 p.2 (hviol p hp hBp)
  have hpairs : #pairs ≤ Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) :=
    (card_filter_le _ _).trans (card_pairList_le_pairwiseJohnson domain f g _ _ hgap)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl ?_))
  rw [mul_assoc, mul_left_comm]
  exact (card_biUnion_le_card_mul _ _ _ hclaims).trans (Nat.mul_le_mul_right _ hpairs)

open Classical in
/-- **The relative fold count.** Suppose `n d < (A - 1)²`, and every pair of the list
`pairList domain f g (A - 1) d` that satisfies `Bp` violates the claim `Λ₀ F₀ + Λ₁ G₀ = c`.
Then for all claimed values `u₀, v, c₀, c₁`, at most
`|exceptional challenges of (g, f)| + 2 J(n, d, A - 1) q` challenges escape, where the
exceptional challenges are those with an exceptional tuple at loss one. -/
theorem card_badRelativeAffineFoldChallenges_le [Fintype F] (domain : ι ↪ F)
    (f g : Fin t → ι → F) {A d : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    #(badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) ≤
      #{s : F × F | ∃ P, IsInterleavedAffineExceptional domain g f d A 1 s.1 s.2 P} +
        2 * Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) * Fintype.card F := by
  refine (card_badRelativeAffineFoldChallenges_le_of_degree_le domain f g hgap Λ₀ Λ₁ c Bp hviol
    u₀ v c₀ c₁).trans
    (Nat.add_le_add (card_le_card ?_) le_rfl)
  intro s hs
  obtain ⟨P, hP, hA, hno⟩ := (mem_filter.mp hs).2
  refine mem_filter.mpr ⟨mem_univ _, P, hP, hA, fun U V hU hV ↦ hno U V hU ?_⟩
  intro r
  cases d with
  | zero => exact (hV r).le
  | succ d => exact degree_lt_succ_iff.mp (hV r)

/-- **The relative fold count at admissible integer parameters.** Suppose `n d < (A - 1)²`,
`IntegerAffineParams n d A m D B` and every pair of `pairList domain f g (A - 1) d` that
satisfies `Bp` violates the claim `Λ₀ F₀ + Λ₁ G₀ = c`. Then at most
`integerAffineCount q n d A m D B + 2 J(n, d, A - 1) q` challenges escape, in `ℚ`, where
`q = |F|` and `n` is the domain size. -/
theorem card_badRelativeAffineFoldChallenges_le_integerAffineCount [Fintype F]
    (domain : ι ↪ F) (f g : Fin t → ι → F)
    {A d m D B : ℕ} (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : IntegerAffineParams (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁ : (Fin t → F[X]) →ₗ[F] F) (c : F)
    (Bp : (Fin t → F[X]) × (Fin t → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList domain f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c)
    (u₀ v c₀ c₁ : F) :
    (#(badRelativeAffineFoldChallenges domain f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp) : ℚ) ≤
      integerAffineCount (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * (Code.pairwiseJohnsonListBound (Fintype.card ι) d (A - 1) : ℚ) *
          (Fintype.card F : ℚ) := by
  have h := card_badRelativeAffineFoldChallenges_le domain f g hgap Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁
  refine le_trans ?_ (add_le_add
    (card_interleavedAffineExceptional_le_integerAffineCount domain g f hadm) le_rfl)
  exact_mod_cast h

end ReedSolomon
