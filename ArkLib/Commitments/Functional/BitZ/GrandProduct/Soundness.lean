/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aleksei Voskresenskii
-/
module

public import ArkLib.Commitments.Functional.BitZ.GrandProduct.HonestTranscript
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Order

/-!
# BitZ grand product: universal soundness bounds over every finite field

This file proves the exact per-round and composed soundness bounds for [BGKLSW26, Lemma 6.3]
over an arbitrary finite field `K` (`q = Fintype.card K ≥ 2`), with zero legacy imports:

1. **Batching collision bound (Schwartz–Zippel for MLEs):** for any nonzero Boolean vector
   `δ : (Fin r₂ → Fin 2) → K`, the fraction of points `α : Fin r₂ → K` with
   `eval α (MLE δ) = 0` is at most `1 - (1 - 1 / q) ^ r₂ ≤ r₂ / q`.
2. **Sharp sumcheck step bound:** for any polynomial `h : Polynomial K` with `h.natDegree ≤ 3` and
   `h.eval 0 + h.eval 1 ≠ 0`, `h` has at most `min 3 (q - 1)` roots in `K`, so the fraction of bad
   challenges is at most `(min 3 (q - 1) : ℚ) / q < 1`.
3. **Unification / layer-merge bound:** for any pair `(a₀, a₁) ≠ (b₀, b₁)` in `K`, at most one
   challenge `β ∈ K` satisfies `(1 - β) * a₀ + β * a₁ = (1 - β) * b₀ + β * b₁`, giving bad-challenge
   probability at most `1 / q`.
4. **Sequential composition (`soundnessError_seq`):** multiplying the per-round good probabilities
   across `1` batching round (`r₂` challenges), `r₁` unification rounds, and `sumcheckRounds r₁ r₂`
   sumcheck rounds yields
   `ε_seq = 1 - (1 - 1 / q) ^ (r₁ + r₂) * (1 - min 3 (q - 1) / q) ^ (sumcheckRounds r₁ r₂)`,
   which is strictly less than `1` over **every** finite field (including `GF(2)` and `GF(3)`!)
   and dominated by the additive union bound.

## References

* [Bloemen, R., Garreta, A., Kostrzewa, M., Londhe, S., Soukhanov, L., and Wu, J.,
    *BitZ: proofs and commitments in arbitrary rings through binary fields*][BGKLSW26]
-/

@[expose] public section

open Finset MvPolynomial

namespace BitZ.GrandProduct

section PerRound

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- **Univariate sumcheck root bound (sharp for all `|K| ≥ 2`).**
Any polynomial `h ∈ K[X]` of degree `≤ 3` with `h(0) + h(1) ≠ 0` has at most `min 3 (|K| - 1)`
roots in `K`. -/
theorem card_roots_le_min_three_pred (h : Polynomial K) (hdeg : h.natDegree ≤ 3)
    (hne : h.eval 0 + h.eval 1 ≠ 0) :
    (Finset.univ.filter fun x : K => h.eval x = 0).card ≤ min 3 (Fintype.card K - 1) := by
  have hnz : h ≠ 0 := by
    intro h0; subst h0; simp at hne
  refine le_min ?_ ?_
  · have hsub : (Finset.univ.filter fun x : K => h.eval x = 0) ⊆ h.roots.toFinset := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hnz]
      exact hx
    calc (Finset.univ.filter fun x : K => h.eval x = 0).card
        ≤ h.roots.toFinset.card := card_le_card hsub
      _ ≤ h.roots.card := Multiset.toFinset_card_le _
      _ ≤ h.natDegree := Polynomial.card_roots' h
      _ ≤ 3 := hdeg
  · have hnotboth : ∃ b : K, h.eval b ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (by simp [hall 0, hall 1])
    obtain ⟨b, hb⟩ := hnotboth
    have hss : (Finset.univ.filter fun x : K => h.eval x = 0) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨subset_univ _, fun heq => ?_⟩
      have hmem : b ∈ Finset.univ.filter (fun x : K => h.eval x = 0) := by
        rw [heq]; exact mem_univ b
      simp only [mem_filter, mem_univ, true_and] at hmem
      exact hb hmem
    have hlt : (Finset.univ.filter fun x : K => h.eval x = 0).card < Fintype.card K :=
      Finset.card_lt_card hss
    omega

/-- **Unification collision bound.** If `(a₀, a₁) ≠ (b₀, b₁)`, then at most `1` challenge `β ∈ K`
makes the linear combinations `(1 - β) * a₀ + β * a₁` and `(1 - β) * b₀ + β * b₁` agree. -/
theorem card_unify_collisions_le_one {a₀ a₁ b₀ b₁ : K} (hne : a₀ ≠ b₀ ∨ a₁ ≠ b₁) :
    (Finset.univ.filter fun β : K => (1 - β) * a₀ + β * a₁ = (1 - β) * b₀ + β * b₁).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun β₁ h₁ β₂ h₂ => ?_
  simp only [mem_filter, mem_univ, true_and] at h₁ h₂
  have hd : (a₁ - a₀) - (b₁ - b₀) ≠ 0 ∨ a₀ - b₀ ≠ 0 := by
    by_contra h
    push Not at h
    rcases hne with h0 | h1
    · exact h0 (sub_eq_zero.mp h.2)
    · have : a₁ - b₁ = 0 := by linear_combination h.1 + h.2
      exact h1 (sub_eq_zero.mp this)
  have heq1 : β₁ * ((a₁ - a₀) - (b₁ - b₀)) = b₀ - a₀ := by linear_combination h₁
  have heq2 : β₂ * ((a₁ - a₀) - (b₁ - b₀)) = b₀ - a₀ := by linear_combination h₂
  by_cases hc : (a₁ - a₀) - (b₁ - b₀) = 0
  · exfalso
    rw [hc, mul_zero] at heq1
    have h0 : a₀ = b₀ := (sub_eq_zero.mp heq1.symm).symm
    rcases hd with hbad | hbad
    · exact hbad hc
    · exact hbad (sub_eq_zero.mpr h0)
  · exact mul_right_cancel₀ hc (heq1.trans heq2.symm)

/-- **MLE nonzero counting bound (exact Schwartz–Zippel for multilinear tables).**
For any nonzero Boolean table `δ : (Fin m → Fin 2) → K`, at least `(q - 1)^m` points
`α : Fin m → K` satisfy `eval α (MLE δ) ≠ 0`. -/
theorem card_mle_ne_zero_ge : ∀ {m : ℕ} (δ : (Fin m → Fin 2) → K),
    (∃ x, δ x ≠ 0) →
    (Fintype.card K - 1) ^ m ≤
      (Finset.univ.filter fun α : Fin m → K => MvPolynomial.eval α (MLE δ) ≠ 0).card
  | 0, δ, ⟨x, hx⟩ => by
    have hx0 : x = Fin.elim0 := Subsingleton.elim _ _
    subst hx0
    simp only [pow_zero]
    have hpos : Fin.elim0 ∈ Finset.univ.filter
        (fun α : Fin 0 → K => MvPolynomial.eval α (MLE δ) ≠ 0) := by
      simp only [mem_filter, mem_univ, true_and, MLE_eval]
      rw [Fintype.sum_eq_single Fin.elim0]
      · simpa [eqTilde_eq_prod] using hx
      · intro y hy; exfalso; exact hy (Subsingleton.elim _ _)
    exact Finset.one_le_card.mpr ⟨Fin.elim0, hpos⟩
  | m + 1, δ, ⟨x, hx⟩ => by
    let δ₀ : (Fin m → Fin 2) → K := fun z => δ (Fin.cons 0 z)
    let δ₁ : (Fin m → Fin 2) → K := fun z => δ (Fin.cons 1 z)
    have hne_or : (∃ z, δ₀ z ≠ 0) ∨ (∃ z, δ₁ z ≠ 0) := by
      by_cases h0 : x 0 = 0
      · left
        refine ⟨Fin.tail x, ?_⟩
        have hx' : Fin.cons (0 : Fin 2) (Fin.tail x) = x := by
          ext j; cases j using Fin.cases with
          | zero => exact congrArg Fin.val h0.symm
          | succ k => rfl
        simpa [δ₀, hx'] using hx
      · right
        have h1 : x 0 = 1 := by
          generalize hb : x 0 = b at h0 ⊢; fin_cases b <;> simp_all
        refine ⟨Fin.tail x, ?_⟩
        have hx' : Fin.cons (1 : Fin 2) (Fin.tail x) = x := by
          ext j; cases j using Fin.cases with
          | zero => exact congrArg Fin.val h1.symm
          | succ k => rfl
        simpa [δ₁, hx'] using hx
    have hex_base : ∃ z : Fin m → Fin 2, δ₀ z ≠ 0 ∨ δ₁ z ≠ 0 := by
      rcases hne_or with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact ⟨z, Or.inl hz⟩
      · exact ⟨z, Or.inr hz⟩
    -- Either `δ₀` or `δ₁` is nonzero; apply IH on the linear combination `δ₀ * (1-r) + δ₁ * r`
    -- Wait: cleaner — split on `δ₀` vs `δ₁ - δ₀`!
    let Δ : (Fin m → Fin 2) → K := fun z => δ₁ z - δ₀ z
    have hfold_eq : ∀ (r : K) (t : Fin m → K),
        MvPolynomial.eval (Fin.cons r t) (MLE δ) =
          MvPolynomial.eval t (MLE δ₀) + r * MvPolynomial.eval t (MLE Δ) := by
      intro r t
      rw [← mle_foldAt]
      simp only [MLE_eval, foldAt, δ₀, δ₁, Δ, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun z _ => by ring
    let e : (K × (Fin m → K)) ≃ (Fin (m + 1) → K) := Fin.consEquiv (fun _ => K)
    have hcard_eq : (Finset.univ.filter fun α : Fin (m + 1) → K =>
          MvPolynomial.eval α (MLE δ) ≠ 0).card =
        (Finset.univ.filter fun p : K × (Fin m → K) =>
          MvPolynomial.eval p.2 (MLE δ₀) + p.1 * MvPolynomial.eval p.2 (MLE Δ) ≠ 0).card := by
      refine Finset.card_bij (fun α _ => e.symm α) ?_ ?_ ?_
      · intro α hα
        simp only [mem_filter, mem_univ, true_and] at hα ⊢
        rw [← hfold_eq]
        simpa [e] using hα
      · intro a _ b _ hab; exact e.symm.injective hab
      · intro p hp
        refine ⟨e p, ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and] at hp ⊢
        simpa [e, hfold_eq] using hp
    -- Fix the tail `t` first; for each good `t` there are ≥ q - 1 good leading coordinates `r`.
    rw [show (Finset.univ.filter fun α : Fin (m + 1) → K => MvPolynomial.eval α (MLE δ) ≠ 0).card =
        _ from hcard_eq]
    rw [pow_succ']
    by_cases hΔ : ∃ z, Δ z ≠ 0
    · have ih := card_mle_ne_zero_ge Δ hΔ
      let goodT := Finset.univ.filter fun t : Fin m → K => MvPolynomial.eval t (MLE Δ) ≠ 0
      calc (Fintype.card K - 1) * (Fintype.card K - 1) ^ m
          ≤ (Fintype.card K - 1) * goodT.card := Nat.mul_le_mul_left _ ih
        _ = ∑ _t ∈ goodT, (Fintype.card K - 1) := by simp [mul_comm]
        _ ≤ ∑ t ∈ goodT,
              (Finset.univ.filter fun r : K =>
                MvPolynomial.eval t (MLE δ₀) + r * MvPolynomial.eval t (MLE Δ) ≠ 0).card := by
            refine sum_le_sum fun t ht => ?_
            simp only [goodT, mem_filter, mem_univ, true_and] at ht
            let bad := -MvPolynomial.eval t (MLE δ₀) * (MvPolynomial.eval t (MLE Δ))⁻¹
            have hsub : Finset.univ.erase bad ⊆
                Finset.univ.filter fun r : K =>
                  MvPolynomial.eval t (MLE δ₀) + r * MvPolynomial.eval t (MLE Δ) ≠ 0 := by
              intro r hr
              simp only [mem_erase, mem_univ, and_true] at hr
              simp only [mem_filter, mem_univ, true_and]
              intro heq
              apply hr
              have : r * MvPolynomial.eval t (MLE Δ) = -MvPolynomial.eval t (MLE δ₀) := by
                linear_combination heq
              exact (eq_mul_inv_iff_mul_eq₀ ht).mpr this
            have hcard : (Finset.univ.erase bad).card = Fintype.card K - 1 := by
              simp [Finset.card_erase_of_mem]
            exact hcard ▸ card_le_card hsub
        _ ≤ (Finset.univ.filter fun p : K × (Fin m → K) =>
              MvPolynomial.eval p.2 (MLE δ₀) + p.1 * MvPolynomial.eval p.2 (MLE Δ) ≠ 0).card := by
            have hsub : goodT.biUnion (fun t =>
                (Finset.univ.filter fun r : K =>
                  MvPolynomial.eval t (MLE δ₀) + r * MvPolynomial.eval t (MLE Δ) ≠ 0).map
                  ⟨fun r => (r, t), fun _ _ h => (Prod.mk.inj h).1⟩) ⊆
              Finset.univ.filter fun p : K × (Fin m → K) =>
                MvPolynomial.eval p.2 (MLE δ₀) + p.1 * MvPolynomial.eval p.2 (MLE Δ) ≠ 0 := by
              intro p hp
              simp only [mem_biUnion, mem_map, mem_filter, mem_univ, true_and] at hp ⊢
              obtain ⟨t, _, r, hr, rfl⟩ := hp
              exact hr
            calc ∑ t ∈ goodT, _
                = (goodT.biUnion fun t =>
                    (Finset.univ.filter fun r : K =>
                      MvPolynomial.eval t (MLE δ₀) + r * MvPolynomial.eval t (MLE Δ) ≠ 0).map
                      ⟨fun r => (r, t), fun _ _ h => (Prod.mk.inj h).1⟩).card := by
                  rw [card_biUnion]
                  · refine sum_congr rfl fun t _ => (card_map _).symm
                  · intro t₁ _ t₂ _ hne
                    dsimp only [Function.onFun]
                    rw [Finset.disjoint_left]
                    intro p hp₁ hp₂
                    simp only [mem_map] at hp₁ hp₂
                    obtain ⟨_, _, rfl⟩ := hp₁
                    obtain ⟨_, _, heq⟩ := hp₂
                    exact hne (congrArg Prod.snd heq).symm
              _ ≤ _ := card_le_card hsub
    · push Not at hΔ
      have hδ₀ : ∃ z, δ₀ z ≠ 0 := by
        obtain ⟨z, hz⟩ := hex_base
        refine ⟨z, ?_⟩
        rcases hz with hz | hz
        · exact hz
        · have : δ₁ z = δ₀ z := sub_eq_zero.mp (hΔ z)
          rwa [← this]
      have hΔ0 : ∀ t, MvPolynomial.eval t (MLE Δ) = 0 := fun t => by
        rw [MLE_eval]; simp [hΔ]
      have ih := card_mle_ne_zero_ge δ₀ hδ₀
      let goodT := Finset.univ.filter fun t : Fin m → K => MvPolynomial.eval t (MLE δ₀) ≠ 0
      calc (Fintype.card K - 1) * (Fintype.card K - 1) ^ m
          ≤ Fintype.card K * goodT.card :=
            Nat.mul_le_mul (Nat.sub_le _ _) ih
        _ = ((Finset.univ : Finset K) ×ˢ goodT).card := by simp [card_product]
        _ ≤ (Finset.univ.filter fun p : K × (Fin m → K) =>
              MvPolynomial.eval p.2 (MLE δ₀) + p.1 * MvPolynomial.eval p.2 (MLE Δ) ≠ 0).card := by
            refine card_le_card fun p hp => ?_
            simp only [mem_product, goodT, mem_filter, mem_univ, true_and] at hp ⊢
            simpa [hΔ0 p.2] using hp

/-- **Exact batching collision bound.** For any nonzero Boolean table `δ : (Fin r₂ → Fin 2) → K`,
the fraction of zero evaluations in `K^{r₂}` is at most `1 - ((q - 1) / q)^{r₂}`. -/
theorem batching_zero_fraction_le {r₂ : ℕ} (δ : (Fin r₂ → Fin 2) → K) (hδ : ∃ x, δ x ≠ 0) :
    ((Finset.univ.filter fun α : Fin r₂ → K => MvPolynomial.eval α (MLE δ) = 0).card : ℚ) /
      (Fintype.card K : ℚ) ^ r₂ ≤
      1 - ((Fintype.card K - 1 : ℚ) / Fintype.card K) ^ r₂ := by
  have hqpos : (0 : ℚ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hpowpos : (0 : ℚ) < (Fintype.card K : ℚ) ^ r₂ := pow_pos hqpos r₂
  have hge := card_mle_ne_zero_ge δ hδ
  have hpart : (Finset.univ.filter fun α : Fin r₂ → K => MvPolynomial.eval α (MLE δ) = 0).card +
      (Finset.univ.filter fun α : Fin r₂ → K => MvPolynomial.eval α (MLE δ) ≠ 0).card =
      Fintype.card K ^ r₂ := by
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have hle_nat : (Finset.univ.filter fun α : Fin r₂ → K => MvPolynomial.eval α (MLE δ) = 0).card ≤
      Fintype.card K ^ r₂ - (Fintype.card K - 1) ^ r₂ := by omega
  have hq1 : (1 : ℕ) ≤ Fintype.card K := Fintype.card_pos
  have hcast : ((Fintype.card K ^ r₂ - (Fintype.card K - 1) ^ r₂ : ℕ) : ℚ) =
      (Fintype.card K : ℚ) ^ r₂ - (Fintype.card K - 1 : ℚ) ^ r₂ := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le _ _) r₂)]
    push_cast [hq1]
    rfl
  calc ((Finset.univ.filter fun α : Fin r₂ → K => MvPolynomial.eval α (MLE δ) = 0).card : ℚ) /
        (Fintype.card K : ℚ) ^ r₂
      ≤ ((Fintype.card K ^ r₂ - (Fintype.card K - 1) ^ r₂ : ℕ) : ℚ) /
          (Fintype.card K : ℚ) ^ r₂ := by
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) hpowpos.le
    _ = ((Fintype.card K : ℚ) ^ r₂ - (Fintype.card K - 1 : ℚ) ^ r₂) /
          (Fintype.card K : ℚ) ^ r₂ := by rw [hcast]
    _ = 1 - ((Fintype.card K - 1 : ℚ) / Fintype.card K) ^ r₂ := by
        rw [sub_div, div_self hpowpos.ne', div_pow]

end PerRound

section ComposedError

/-- Universal per-round sumcheck soundness error `min 3 (q - 1) / q`. -/
def sumcheckStepError (q : ℕ) : ℚ := ((min 3 (q - 1) : ℕ) : ℚ) / (q : ℚ)

/-- Exact sequential soundness error of Construction 6.2 over a field of size `q`. -/
def soundnessErrorSeq (q r₁ r₂ : ℕ) : ℚ :=
  1 - ((q - 1 : ℚ) / q) ^ (r₁ + r₂) * (1 - sumcheckStepError q) ^ (sumcheckRounds r₁ r₂)

/-- Simple additive union bound dominating `soundnessErrorSeq q r₁ r₂`. -/
def soundnessErrorAdd (q r₁ r₂ : ℕ) : ℚ :=
  ((r₁ + r₂ + min 3 (q - 1) * sumcheckRounds r₁ r₂ : ℕ) : ℚ) / (q : ℚ)

private theorem q_bounds {q : ℕ} (hq : 2 ≤ q) :
    (0 : ℚ) < q ∧ 0 < (q - 1 : ℚ) / q ∧ (q - 1 : ℚ) / q ≤ 1 ∧
    0 < 1 - sumcheckStepError q ∧ 1 - sumcheckStepError q ≤ 1 := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (0 : ℚ) < q - 1 := by
    have : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
    linarith
  have h1pos : 0 < (q - 1 : ℚ) / q := div_pos hq1 hqpos
  have h1le : (q - 1 : ℚ) / q ≤ 1 := (div_le_iff₀ hqpos).mpr (by linarith)
  have hmin_lt : ((min 3 (q - 1) : ℕ) : ℚ) < q := by
    have : min 3 (q - 1) < q := lt_of_le_of_lt (min_le_right _ _) (by omega)
    exact_mod_cast this
  have hs_lt : sumcheckStepError q < 1 := (div_lt_iff₀ hqpos).mpr (by simpa using hmin_lt)
  have hs_nonneg : 0 ≤ sumcheckStepError q := div_nonneg (Nat.cast_nonneg _) hqpos.le
  exact ⟨hqpos, h1pos, h1le, by linarith, by linarith⟩

/-- **Universal nontriviality (`< 1`).** For every field size `q ≥ 2` (including `GF(2)` and
`GF(3)`) and all `(r₁, r₂)`, the sequential soundness error lies in `[0, 1)`. -/
theorem soundnessErrorSeq_lt_one {q : ℕ} (hq : 2 ≤ q) (r₁ r₂ : ℕ) :
    soundnessErrorSeq q r₁ r₂ < 1 := by
  obtain ⟨_, h1, _, h2, _⟩ := q_bounds hq
  unfold soundnessErrorSeq
  have hprod : 0 < ((q - 1 : ℚ) / q) ^ (r₁ + r₂) *
      (1 - sumcheckStepError q) ^ (sumcheckRounds r₁ r₂) :=
    mul_pos (pow_pos h1 _) (pow_pos h2 _)
  linarith

/-- `soundnessErrorSeq q r₁ r₂` is nonnegative for every `q ≥ 2`. -/
theorem soundnessErrorSeq_nonneg {q : ℕ} (hq : 2 ≤ q) (r₁ r₂ : ℕ) :
    0 ≤ soundnessErrorSeq q r₁ r₂ := by
  obtain ⟨_, h1, h1le, h2, h2le⟩ := q_bounds hq
  unfold soundnessErrorSeq
  have hprod : ((q - 1 : ℚ) / q) ^ (r₁ + r₂) *
      (1 - sumcheckStepError q) ^ (sumcheckRounds r₁ r₂) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ h1.le h1le) (pow_le_one₀ h2.le h2le)
            (pow_nonneg h2.le _) zero_le_one
      _ = 1 := one_mul 1
  linarith

/-- Bernoulli-style helper: `1 - a * b ≤ (1 - a) + (1 - b)` for `a, b ≤ 1`. -/
private theorem one_sub_mul_le_add {a b : ℚ} (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    1 - a * b ≤ (1 - a) + (1 - b) := by
  nlinarith

/-- Bernoulli helper: `1 - p^n ≤ n * (1 - p)` for `0 ≤ p ≤ 1`. -/
private theorem one_sub_pow_le_mul {p : ℚ} (hp : 0 ≤ p) (hp1 : p ≤ 1) : ∀ n : ℕ,
    1 - p ^ n ≤ (n : ℚ) * (1 - p)
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_pow_le_mul hp hp1 n
    have hstep := one_sub_mul_le_add hp1 (pow_le_one₀ (n := n) hp hp1)
    rw [pow_succ']
    push_cast
    linarith

/-- **Additive union bound dominates sequential soundness.**
`soundnessErrorSeq q r₁ r₂ ≤ (r₁ + r₂ + min 3 (q - 1) * sumcheckRounds r₁ r₂) / q`. -/
theorem soundnessErrorSeq_le_add {q : ℕ} (hq : 2 ≤ q) (r₁ r₂ : ℕ) :
    soundnessErrorSeq q r₁ r₂ ≤ soundnessErrorAdd q r₁ r₂ := by
  obtain ⟨hqpos, h1, h1le, h2, h2le⟩ := q_bounds hq
  unfold soundnessErrorSeq soundnessErrorAdd
  have hstep := one_sub_mul_le_add (pow_le_one₀ (n := r₁ + r₂) h1.le h1le)
    (pow_le_one₀ (n := sumcheckRounds r₁ r₂) h2.le h2le)
  have hb1 := one_sub_pow_le_mul h1.le h1le (r₁ + r₂)
  have hb2 := one_sub_pow_le_mul h2.le h2le (sumcheckRounds r₁ r₂)
  have hsub1 : 1 - (q - 1 : ℚ) / q = 1 / q := by field_simp; ring
  have hsub2 : 1 - (1 - sumcheckStepError q) = ((min 3 (q - 1) : ℕ) : ℚ) / q := by
    unfold sumcheckStepError; ring
  rw [hsub1] at hb1
  rw [hsub2] at hb2
  have hfinal : ((r₁ + r₂ : ℕ) : ℚ) * (1 / q) +
      (sumcheckRounds r₁ r₂ : ℚ) * (((min 3 (q - 1) : ℕ) : ℚ) / q) =
      ((r₁ + r₂ + min 3 (q - 1) * sumcheckRounds r₁ r₂ : ℕ) : ℚ) / q := by
    push_cast; field_simp
  linarith

end ComposedError

end BitZ.GrandProduct
