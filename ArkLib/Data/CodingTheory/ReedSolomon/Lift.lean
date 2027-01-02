/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Data.CodingTheory.Basic.Distance
public import ArkLib.Data.CodingTheory.ReedSolomon

/-!
# Domain-agnostic virtual lifting for Reed–Solomon codes

Virtual lifting embeds a smaller Reed–Solomon codeword defined on `ι_small` into a wider domain
`ι_wide` via a constant-fiber `k`-to-1 projection `π : ι_wide → ι_small` without re-encoding or
re-committing the smaller word. The construction is independent of field characteristic and works
identically across:

* **Smooth multiplicative domains** (multiplicative BaseFold, smooth WHIR, STIR):
  `π(x) = x ^ (2 ^ Δ)`, fiber size `k = 2 ^ Δ`, fiber-preserving automorphisms `x ↦ ω · x`.
* **Additive subspace domains** (Binary BaseFold over any `F₂`-basis, binary WHIR, Gao–Mateer /
  Binius64): `π(x) = W_{U_Δ}(x)`, fiber size `k = 2 ^ Δ`, fiber-preserving automorphisms
  `x ↦ x + a` (`a ∈ U_Δ`).

## Main statements

* `ReedSolomon.hammingDist_comp_of_fiber_card`: composing with a constant-`k`-fiber projection `π`
  scales Hamming distance by exactly `k`: `hammingDist (u ∘ π) (v ∘ π) = k * hammingDist u v`.
* `ReedSolomon.mem_code_comp_of_polyMap`: pulling back a codeword of `code small deg` along a
  degree-`≤ k` polynomial map `q` lands in `code wide (k * deg)` at the same rate.
* `ReedSolomon.exists_eq_comp_of_symmetry_close`: any wide codeword within unique-decoding radius
  of a lifted word `u ∘ π` is constant on every fiber of `π`, provided fiber-transitive
  automorphisms preserve `code wide deg`.
* `ReedSolomon.uniqueDecoding_transfer_of_fiber_card`: unique-decoding closeness on the wide domain
  transfers directly to unique-decoding closeness on the smaller domain at the same rate.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace ReedSolomon

open Polynomial Finset

/-! ### Hamming distance under constant-fiber projections -/

/-- Composing two words with a projection `π : ι_wide → ι_small` whose fibers all have cardinality
`k` scales their Hamming distance by exactly `k`. -/
theorem hammingDist_comp_of_fiber_card {ι_wide ι_small F : Type*}
    [Fintype ι_wide] [Fintype ι_small] [DecidableEq ι_small] [DecidableEq F]
    (π : ι_wide → ι_small) (k : ℕ)
    (hfiber : ∀ y : ι_small, (Finset.univ.filter fun x : ι_wide => π x = y).card = k)
    (u v : ι_small → F) :
    hammingDist (u ∘ π) (v ∘ π) = k * hammingDist u v := by
  classical
  change (Finset.univ.filter fun x : ι_wide => u (π x) ≠ v (π x)).card =
    k * (Finset.univ.filter fun y : ι_small => u y ≠ v y).card
  have hpart := Finset.card_eq_sum_card_fiberwise (f := π)
    (s := Finset.univ.filter fun x : ι_wide => u (π x) ≠ v (π x))
    (t := Finset.univ.filter fun y : ι_small => u y ≠ v y)
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
  rw [hpart]
  have hsum : ∀ y ∈ Finset.univ.filter (fun y : ι_small => u y ≠ v y),
      ({x ∈ Finset.univ.filter (fun x : ι_wide => u (π x) ≠ v (π x)) | π x = y}).card = k := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [← hfiber y]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hxy
    rwa [hxy]
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Reindexing both arguments of `hammingDist` by an equivalence preserves distance. -/
theorem hammingDist_comp_equiv {ι F : Type*} [Fintype ι] [DecidableEq F]
    (e : ι ≃ ι) (u v : ι → F) :
    hammingDist (u ∘ e) (v ∘ e) = hammingDist u v := by
  classical
  change (Finset.univ.filter fun x : ι => u (e x) ≠ v (e x)).card =
    (Finset.univ.filter fun y : ι => u y ≠ v y).card
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro _ _ _ _ h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa [e.apply_symm_apply] using hy

/-! ### Code membership and unique-decoding projection -/

/-- Pulling back a Reed–Solomon codeword on `small` along a polynomial map `q` of degree at most
`k > 0` yields a codeword in `code wide (k * deg)` at the same rate. -/
theorem mem_code_comp_of_polyMap {ι_wide ι_small F : Type*} [Field F]
    (wide : ι_wide ↪ F) (small : ι_small ↪ F) (π : ι_wide → ι_small)
    (q : F[X]) {k deg : ℕ} (hk : 0 < k) (hq : q.natDegree ≤ k)
    (hmap : ∀ x : ι_wide, small (π x) = q.eval (wide x))
    {u : ι_small → F} (hu : u ∈ code small deg) :
    u ∘ π ∈ code wide (k * deg) := by
  obtain ⟨p, hp_deg, hp_eval⟩ := mem_code_iff_eval.mp hu
  refine mem_code_iff_eval.mpr ⟨p.comp q, ?_, fun x => ?_⟩
  · by_cases hp0 : p = 0
    · simp only [hp0, Polynomial.zero_comp, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · by_cases hpq0 : p.comp q = 0
      · simp only [hpq0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hp0] at hp_deg
        rw [Polynomial.degree_eq_natDegree hpq0]
        norm_cast at hp_deg ⊢
        calc
          (p.comp q).natDegree ≤ p.natDegree * q.natDegree := Polynomial.natDegree_comp_le
          _ ≤ (deg - 1) * k := Nat.mul_le_mul (by omega) hq
          _ < k * deg := by
            have hdeg : 0 < deg := by omega
            have h1 : (deg - 1) * k + k = deg * k := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hdeg]
            rw [Nat.mul_comm k deg]
            omega
  · rw [Polynomial.eval_comp, ← hmap x, Function.comp_apply]
    exact hp_eval (π x)

/-- **Symmetry-to-constancy unique-decoding projection**: if a wide codeword `v ∈ code wide deg`
lies within unique-decoding radius of a lifted word `u ∘ π`, and every pair of points in the same
fiber of `π` is connected by a fiber-preserving automorphism of `ι_wide` that preserves membership
in `code wide deg`, then `v` is itself constant on every fiber of `π` (`v = vLocal ∘ π`). -/
theorem exists_eq_comp_of_symmetry_close {ι_wide ι_small F : Type*}
    [Field F] [Fintype ι_wide] [DecidableEq F]
    (wide : ι_wide ↪ F) (deg : ℕ) (π : ι_wide → ι_small)
    (hsurj : Function.Surjective π)
    (u : ι_small → F) (v : ι_wide → F)
    (hv : v ∈ code wide deg)
    (hsym : ∀ x₁ x₂ : ι_wide, π x₁ = π x₂ →
      ∃ σ : ι_wide ≃ ι_wide, σ x₁ = x₂ ∧ (∀ x, π (σ x) = π x) ∧ v ∘ σ ∈ code wide deg)
    (hclose : 2 * hammingDist (u ∘ π) v < Code.dist (code wide deg : Set (ι_wide → F))) :
    ∃ vLocal : ι_small → F, v = vLocal ∘ π := by
  have hconst : ∀ x₁ x₂ : ι_wide, π x₁ = π x₂ → v x₁ = v x₂ := by
    intro x₁ x₂ hπ
    obtain ⟨σ, hσ12, hσπ, hvσ⟩ := hsym x₁ x₂ hπ
    have hcomp : (u ∘ π) ∘ σ = u ∘ π := funext fun x => congrArg u (hσπ x)
    have hdist_eq : hammingDist (u ∘ π) (v ∘ σ) = hammingDist (u ∘ π) v := by
      conv_lhs => rw [← hcomp]
      exact hammingDist_comp_equiv σ (u ∘ π) v
    have hlt : hammingDist v (v ∘ σ) < Code.dist (code wide deg : Set (ι_wide → F)) := by
      have htri := hammingDist_triangle v (u ∘ π) (v ∘ σ)
      rw [hammingDist_comm v (u ∘ π), hdist_eq] at htri
      omega
    have heq : v = v ∘ σ := Code.eq_of_lt_dist hv hvσ hlt
    have hval := congrFun heq x₁
    simpa only [Function.comp_apply, hσ12] using hval
  refine ⟨fun y => v (hsurj y).choose, funext fun x => ?_⟩
  exact hconst x (hsurj (π x)).choose ((hsurj (π x)).choose_spec).symm

/-- **Rate-preserving unique-decoding radius transfer**: when `wideCard = k * smallCard` (`k > 0`)
and `hammingDist_wide = k * hammingDist_small`, strict unique-decoding closeness on the wide RS
code (`2 * (k * d_small) < wideCard - k * deg + 1`) implies strict unique-decoding closeness on the
smaller RS code (`2 * d_small < smallCard - deg + 1`). -/
theorem uniqueDecoding_transfer_of_fiber_card {k wideCard smallCard deg dSmall : ℕ}
    (hk : 0 < k) (hcard : wideCard = k * smallCard)
    (hnear : 2 * (k * dSmall) < wideCard - k * deg + 1) :
    2 * dSmall < smallCard - deg + 1 := by
  by_contra hge
  push Not at hge
  have h1 : k * (smallCard - deg) + k ≤ k * (2 * dSmall) := by
    have : (smallCard - deg) + 1 ≤ 2 * dSmall := hge
    calc
      k * (smallCard - deg) + k = k * ((smallCard - deg) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ k * (2 * dSmall) := Nat.mul_le_mul_left k this
  rw [Nat.mul_sub, ← hcard] at h1
  have h2 : 2 * (k * dSmall) = k * (2 * dSmall) := by ring
  omega

end ReedSolomon
