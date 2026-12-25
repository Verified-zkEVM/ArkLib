/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adwaiya Srivastav
-/
module

public import ArkLib.ProofSystem.Whir.ProductEncoding
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Query hiding of an evaluable code

A hiding encoding appends randomness to the message. Here the randomness lives on a seed lane:
a set `seed` of message coordinates that the prover fills with uniform values. An evaluable code
`C` is `t`-query hiding relative to `seed` when, on any `t` positions, the codewords of
seed-supported messages realize every view.

Over a finite field and with a uniform seed, this property gives the condition on viewing
distributions of a strong `t`-query zero-knowledge encoding with error `0`
[CFW26, Definition 3.21]. By `exists_translation`, a translation of the seed carries the view of
one message on `t` positions to the view of any other message. So both views have the same
distribution. No probabilistic statement is proved in this file. Definition 3.21 also asks for an
encoder that is injective with the code as its image, for an efficient inverse and for an
efficient simulator. This file states none of the three.

The monomial Reed–Solomon encoding is `t`-query hiding for the window of `t` seed coefficients
`s ≤ j < s + t`. The case `s = 0` is the hiding condition of the Reed–Solomon encoding of
[CFW26, Lemma 3.29]. The case `s > 0` needs a domain that avoids `0`.

The [paper page](../../../docs/kb/papers/CFW26.md) records the correspondence with [CFW26] and the
gaps.

## Main definitions

* `Whir.EvaluableCode.QueryHiding C seed t`: on any `t` positions, a seed-supported message
  realizes every view.
* `Whir.windowSeed c s t`: the coefficients `s ≤ j < s + t`.

## Main statements

* `Whir.EvaluableCode.QueryHiding.exists_shift`: any message can be moved onto the view of any
  other message by adding a seed-supported vector.
* `Whir.EvaluableCode.QueryHiding.exists_translation`: one translation of the seed matches the
  views of two messages for every seed value.
* `Whir.ProductEncoding.monomial_queryHiding`: the monomial encoding is query hiding for a
  window of `t` coefficients.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained Interleaved
    Codes*][CFW26]

Parts of this file were produced with Claude Code (Anthropic).
-/

@[expose] public section

namespace Whir

open scoped BigOperators

variable {F : Type*} [CommRing F] {c : ℕ} {ι : Type*}

namespace EvaluableCode

/-- `C` is `t`-query hiding relative to `seed`: on any `S` of at most `t` positions, every view
`v` is the view of a message supported on `seed`. -/
def QueryHiding (C : EvaluableCode F c ι) (seed : Finset (Fin (2 ^ c))) (t : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ t → ∀ v : ι → F,
    ∃ r : Fin (2 ^ c) → F, (∀ j, j ∉ seed → r j = 0) ∧ ∀ x ∈ S, C.enc r x = v x

/-- Query hiding for `t` implies query hiding for any smaller `t'`. -/
theorem QueryHiding.mono {C : EvaluableCode F c ι} {seed : Finset (Fin (2 ^ c))} {t t' : ℕ}
    (h : C.QueryHiding seed t) (ht : t' ≤ t) : C.QueryHiding seed t' :=
  fun S hS v => h S (hS.trans ht) v

/-- Query hiding is monotone in the seed. -/
theorem QueryHiding.mono_seed {C : EvaluableCode F c ι} {seed seed' : Finset (Fin (2 ^ c))}
    {t : ℕ} (h : C.QueryHiding seed t) (hs : seed ⊆ seed') : C.QueryHiding seed' t := by
  intro S hS v
  obtain ⟨r, hr, hv⟩ := h S hS v
  exact ⟨r, fun j hj => hr j fun hj' => hj (hs hj'), hv⟩

/-- Any message can be moved onto the view of any other message by adding a seed-supported
vector. -/
theorem QueryHiding.exists_shift {C : EvaluableCode F c ι} {seed : Finset (Fin (2 ^ c))}
    {t : ℕ} (h : C.QueryHiding seed t) {S : Finset ι} (hS : S.card ≤ t)
    (m m' : Fin (2 ^ c) → F) :
    ∃ r : Fin (2 ^ c) → F, (∀ j, j ∉ seed → r j = 0) ∧
      ∀ x ∈ S, C.enc (m + r) x = C.enc m' x := by
  obtain ⟨r, hr, hv⟩ := h S hS fun x => C.enc m' x - C.enc m x
  refine ⟨r, hr, fun x hx => ?_⟩
  rw [map_add, Pi.add_apply, hv x hx]
  ring

/-- One translation of the seed matches the views of `m` and `m'` on `S` for every seed
value. -/
theorem QueryHiding.exists_translation {C : EvaluableCode F c ι} {seed : Finset (Fin (2 ^ c))}
    {t : ℕ} (h : C.QueryHiding seed t) {S : Finset ι} (hS : S.card ≤ t)
    (m m' : Fin (2 ^ c) → F) :
    ∃ r₀ : Fin (2 ^ c) → F, (∀ j, j ∉ seed → r₀ j = 0) ∧
      ∀ r : Fin (2 ^ c) → F, ∀ x ∈ S, C.enc (m + r) x = C.enc (m' + (r + r₀)) x := by
  obtain ⟨r₀, hr₀, hv⟩ := h.exists_shift hS m' m
  refine ⟨r₀, hr₀, fun r x hx => ?_⟩
  have h1 := hv x hx
  rw [map_add, Pi.add_apply] at h1
  simp only [map_add, Pi.add_apply]
  linear_combination -h1

end EvaluableCode

/-- The coefficients `s ≤ j < s + t`. -/
def windowSeed (c s t : ℕ) : Finset (Fin (2 ^ c)) :=
  Finset.univ.filter fun j => s ≤ j.val ∧ j.val < s + t

namespace ProductEncoding

/-- If the window `s ≤ j < s + t` fits in the `2 ^ c` coefficients, and `s = 0` or the domain avoids
`0`, the monomial encoding is `t`-query hiding for that window. -/
theorem monomial_queryHiding {F : Type*} [Field F] {ι : Type*} (dom : ι ↪ F) (c s t : ℕ)
    (hst : s + t ≤ 2 ^ c) (h0 : s = 0 ∨ ∀ x, dom x ≠ 0) :
    (monomial dom c).toEvaluableCode.QueryHiding (windowSeed c s t) t := by
  classical
  intro S hS v
  have hpow : ∀ x, dom x ^ s ≠ 0 := by
    intro x
    rcases h0 with h | h
    · simp [h]
    · exact pow_ne_zero _ (h x)
  have hinj : Set.InjOn dom (S : Set ι) := dom.injective.injOn
  set R : Polynomial F :=
    Lagrange.interpolate S dom (fun x => v x / dom x ^ s) with hR
  have hnat : R.natDegree < t ∨ t = 0 := by
    rcases Nat.eq_zero_or_pos t with ht | ht
    · exact Or.inr ht
    · left
      by_cases hR0 : R = 0
      · simp [hR0, ht]
      · rw [Polynomial.natDegree_lt_iff_degree_lt hR0]
        exact (Lagrange.degree_interpolate_lt _ hinj).trans_le (by exact_mod_cast hS)
  rcases hnat with hnat | ht
  · refine ⟨fun j => if s ≤ j.val ∧ j.val < s + t then R.coeff (j.val - s) else 0, ?_, ?_⟩
    · intro j hj
      have : ¬ (s ≤ j.val ∧ j.val < s + t) := fun hh => hj (by simp [windowSeed, hh])
      simp [this]
    · intro x hx
      rw [monomial_enc_apply]
      have hsum : ∑ w : Fin (2 ^ c),
          (if s ≤ w.val ∧ w.val < s + t then R.coeff (w.val - s) else 0) * dom x ^ (w : ℕ) =
          ∑ n ∈ Finset.range (2 ^ c),
            (if s ≤ n ∧ n < s + t then R.coeff (n - s) * dom x ^ n else 0) := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun n => if s ≤ n ∧ n < s + t then R.coeff (n - s) * dom x ^ n else 0)]
        refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> simp
      rw [hsum]
      rw [← Finset.sum_subset (Finset.range_mono hst) ?_]
      · rw [Finset.sum_range_add]
        have h1 : ∑ n ∈ Finset.range s,
            (if s ≤ n ∧ n < s + t then R.coeff (n - s) * dom x ^ n else 0) = 0 :=
          Finset.sum_eq_zero fun n hn => by
            have := Finset.mem_range.1 hn
            simp [show ¬ s ≤ n by omega]
        rw [h1, zero_add]
        have h2 : ∑ n ∈ Finset.range t,
            (if s ≤ s + n ∧ s + n < s + t then R.coeff (s + n - s) * dom x ^ (s + n) else 0) =
            dom x ^ s * ∑ n ∈ Finset.range t, R.coeff n * dom x ^ n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => ?_
          have := Finset.mem_range.1 hn
          simp [this, pow_add]
          ring
        rw [h2, ← Polynomial.eval_eq_sum_range' hnat, hR,
          Lagrange.eval_interpolate_at_node _ hinj hx]
        field_simp [hpow x]
      · intro n _ hn
        have := Finset.mem_range.not.1 hn
        simp [show ¬ n < s + t by omega]
  · subst ht
    have : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    exact ⟨0, fun _ _ => rfl, by simp [this]⟩

end ProductEncoding

end Whir
