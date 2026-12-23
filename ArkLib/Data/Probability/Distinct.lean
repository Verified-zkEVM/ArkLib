/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module

public import ArkLib.Data.Probability.Instances

/-!
# Sampling with and without replacement

For a fixed set of passing positions, a uniform subset passes exactly when it lies
inside that set. If the requested size is feasible, the probability is at most
the probability that independent samples all pass.

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open OracleComp Finset
open scoped ENNReal

namespace Probability

variable {I : Type}

/-- Probability that a uniform set of a prescribed size lies in a fixed set. -/
theorem prob_uniform_subset [Fintype I] (good : Finset I) (k : ℕ)
    [SampleableType {s : Finset I // s.card = k}] :
    Pr{let s ← $ᵗ {s : Finset I // s.card = k}}[s.val ⊆ good] =
      (good.card.choose k : ℝ≥0∞) / (Fintype.card I).choose k := by
  classical
  rw [SampleableType.prEvent_uniformSample, Fintype.card_finset_len,
    ← card_powersetCard k good]
  congr 2
  apply card_bij (fun s _ => s.val)
  · intro s hs
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hs).2, s.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro s hs
    obtain ⟨h, hk⟩ := mem_powersetCard.mp hs
    exact ⟨⟨s, hk⟩, by simp [h], rfl⟩

private theorem choose_mul_pow_le {a n : ℕ} (h : a ≤ n) (t : ℕ) :
    a.choose t * n ^ t ≤ n.choose t * a ^ t := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos t)
  rw [← mul_assoc, ← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (a - t) * n ≤ (n - t) * a := by
      by_cases ht : t ≤ a
      · rw [Nat.sub_mul, Nat.sub_mul, mul_comm n a]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left t h) _
      · simp [Nat.sub_eq_zero_of_le (by omega : a ≤ t)]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ',
      mul_mul_mul_comm, mul_mul_mul_comm (n - t)]
    exact Nat.mul_le_mul hstep ih

/-- Distinct uniform queries accept at most as often as independent queries. -/
theorem prob_uniform_subset_le_pi [SampleableType I] (good : Finset I) (t : ℕ)
    [SampleableType {s : Finset I // s.card = t}] :
    Pr{let s ← $ᵗ {s : Finset I // s.card = t}}[s.val ⊆ good] ≤
      Pr{let xs ← $ᵗ (Fin t → I)}[∀ i, xs i ∈ good] := by
  let _ := Fintype.ofFinite I
  rw [prob_uniform_pi_mem_finset_eq]
  have ht : t ≤ Fintype.card I := by
    obtain ⟨s, hs⟩ := Classical.choice (inferInstance : Nonempty {s : Finset I // s.card = t})
    exact hs ▸ card_le_univ s
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hp : 0 < ((Fintype.card I).choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hi : (good.card.choose t : ℝ) / (Fintype.card I).choose t ≤
      ((good.card : ℝ) / Fintype.card I) ^ t := by
    rw [div_pow, div_le_div_iff₀ hp (pow_pos hn _), mul_comm _ (↑((Fintype.card I).choose t) : ℝ)]
    exact_mod_cast choose_mul_pow_le (card_le_univ good) t
  rw [prob_uniform_subset]
  simpa [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_div_of_pos hp,
    ENNReal.ofReal_pow (by positivity : 0 ≤ (good.card : ℝ) / Fintype.card I)] using
    ENNReal.ofReal_le_ofReal hi

end Probability
