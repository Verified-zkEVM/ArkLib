/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.OracleReduction.ProtocolSpec.SeqCompose
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # WHIR: auxiliary lemmas -/

@[expose]
public section Public

namespace Whir.Spec.Utils

open MvPolynomial in
lemma composePolynomials_degree
    {F : Type} [Field F]
  {num_vars deg : ℕ}
  (f : F⦃≤ 1⦄[X Fin num_vars])
  (w : F⦃≤ deg⦄[X Fin (num_vars + 1)]) :
  MvPolynomial.eval₂
    MvPolynomial.C
    (Fin.cases f.val MvPolynomial.X)
    w
  ∈ F⦃≤ 2 * deg⦄[X Fin num_vars] := by
  rw [mem_restrictDegree_iff_degreeOf_le]
  intro v
  rw [eval₂_eq']
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  have hd : ∀ i, d i ≤ deg := (mem_restrictDegree _ _ _).mp w.2 d hd
  have hf : degreeOf v f.val ≤ 1 := (mem_restrictDegree_iff_degreeOf_le _ _).mp f.2 v
  refine (degreeOf_prod_le v _ _).trans ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  have h₀ : degreeOf v (f.val ^ d 0) ≤ deg :=
    (degreeOf_pow_le _ _ _).trans (by nlinarith [hd 0])
  have hₛ :
      ∑ i : Fin num_vars, degreeOf v (X i ^ d i.succ : MvPolynomial (Fin num_vars) F) ≤ deg :=
    calc _ ≤ ∑ i : Fin num_vars, d i.succ * (if v = i then 1 else 0) :=
          Finset.sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X])
      _ = d v.succ := by simp
      _ ≤ deg := hd _
  omega

/-- `simulateQ` of a `Vector.mapM` whose every step simulates to a pure value is pure. -/
theorem simulateQ_vector_mapM_of_pure {ι : Type} {spec : OracleSpec ι} {r : Type → Type}
    [Monad r] [LawfulMonad r] (impl : QueryImpl spec r) {α β : Type} {n : ℕ}
    (f : α → OracleComp spec β) (g : α → β) (hf : ∀ a, simulateQ impl (f a) = pure (g a))
    (xs : Vector α n) :
    simulateQ impl (xs.mapM f) = pure (xs.map g) := by
  apply Vector.map_toArray_inj.mp
  rw [← simulateQ_map, Vector.toArray_mapM, Array.mapM_eq_mapM_toList, simulateQ_map,
    simulateQ_list_mapM]
  simp only [hf, List.mapM_pure, map_pure, Vector.toArray_map]
  exact congrArg pure (Array.ext' (by simp))

section WeightPolynomialDegree

open MvPolynomial

/-- A product of polynomials of degree at most `n` in `v`, at most one of which involves `v`,
has degree at most `n` in `v`. -/
private theorem degreeOf_prod_le_of_unique {σ ι F : Type} [CommRing F] {n : ℕ}
    (v : σ) (s : Finset ι) (f : ι → MvPolynomial σ F)
    (hf : ∀ i ∈ s, degreeOf v (f i) ≤ n)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, degreeOf v (f i) ≠ 0 → degreeOf v (f j) ≠ 0 → i = j) :
    degreeOf v (∏ i ∈ s, f i) ≤ n := by
  refine (degreeOf_prod_le v s f).trans ?_
  by_cases h : ∃ i ∈ s, degreeOf v (f i) ≠ 0
  · obtain ⟨i, hi, hne⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => by
      by_contra hj'
      exact hji (huniq j hj i hi hj' hne)]
    exact hf i hi
  · push Not at h
    simp [Finset.sum_eq_zero h]

theorem degreeOf_eval₂_C_le {σ τ F : Type} [CommRing F] {n : ℕ}
    (p : MvPolynomial σ F) (φ : σ → MvPolynomial τ F) (v : τ)
    (hφ : ∀ i, degreeOf v (φ i) ≤ 1)
    (hn : ∀ i, degreeOf v (φ i) ≠ 0 → degreeOf i p ≤ n)
    (huniq : ∀ i j, degreeOf v (φ i) ≠ 0 → degreeOf v (φ j) ≠ 0 → i = j) :
    degreeOf v (eval₂ C φ p) ≤ n := by
  rw [eval₂_eq]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  have hpow : ∀ i, degreeOf v (φ i ^ d i) ≤ d i * degreeOf v (φ i) :=
    fun i => degreeOf_pow_le v (φ i) (d i)
  refine degreeOf_prod_le_of_unique v _ _ (fun i _ => ?_) (fun i _ j _ hi hj => ?_)
  · by_cases h : degreeOf v (φ i) = 0
    · exact (hpow i).trans (by simp [h])
    · exact (hpow i).trans (by nlinarith [monomial_le_degreeOf i hd, hn i h, hφ i])
  · refine huniq i j (fun h => hi ?_) (fun h => hj ?_)
    · exact Nat.le_zero.mp (by simpa [h] using hpow i)
    · exact Nat.le_zero.mp (by simpa [h] using hpow j)

/-- Substituting polynomials of degree at most one in each variable, no two of which share a
variable, into a polynomial of degree at most `n` in each variable gives a polynomial of degree
at most `n` in each variable. -/
theorem eval₂_C_mem_restrictDegree {σ τ F : Type} [CommRing F] {n : ℕ}
    (p : MvPolynomial σ F) (hp : p ∈ restrictDegree σ F n)
    (φ : σ → MvPolynomial τ F)
    (hφ : ∀ i v, degreeOf v (φ i) ≤ 1)
    (huniq : ∀ v i j, degreeOf v (φ i) ≠ 0 → degreeOf v (φ j) ≠ 0 → i = j) :
    eval₂ C φ p ∈ restrictDegree τ F n := by
  rw [mem_restrictDegree_iff_degreeOf_le]
  exact fun v => degreeOf_eval₂_C_le p φ v (fun i => hφ i v)
    (fun i _ => (mem_restrictDegree_iff_degreeOf_le _ _).mp hp i) (huniq v)

private theorem degreeOf_eqFactor_le {n : ℕ} {F : Type} [Field F]
    (b : F) (a v : Fin n) :
    degreeOf v (C b * X a + (1 - C b) * (1 - X a) : MvPolynomial (Fin n) F) ≤
      if v = a then 1 else 0 := by
  have : (C b * X a + (1 - C b) * (1 - X a) : MvPolynomial (Fin n) F) =
      C (2 * b - 1) * X a + C (1 - b) := by
    simp only [map_sub, map_mul, map_one, map_ofNat]
    ring
  rw [this]
  refine (degreeOf_add_le v _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_C_mul_le _ v _).trans ?_
  rw [degreeOf_X]

/-- The weight polynomial produced by the WHIR prover,
`ŵ(Z, α, X) + Z · ∑ᵢ γ^(i+1) · eq(zᵢ, X)`, has the same individual degree bound as `ŵ`. -/
theorem whirWeightPolynomial_mem_restrictDegree {F : Type} [Field F]
    {n k q deg : ℕ} [NeZero deg]
    (ω : MvPolynomial (Fin (n + 1)) F) (hω : ω ∈ restrictDegree (Fin (n + 1)) F deg)
    (α : Fin k → F) (zs : Fin (q + 1) → Fin (n - k) → F) (γ : F) :
    eval₂ C
        (Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
          then C (α ⟨x.val, h⟩)
          else X (Fin.mk (x.val - k + 1) (by omega))) :
          Fin (n + 1) → MvPolynomial (Fin (n - k + 1)) F) ω +
      X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ))
      ∈ restrictDegree (Fin (n - k + 1)) F deg := by
  refine Submodule.add_mem _ ?_ ?_
  · refine eval₂_C_mem_restrictDegree ω hω _ ?_ ?_
    · intro i v
      refine Fin.cases ?_ (fun x => ?_) i
      · simp only [Fin.cases_zero, degreeOf_X]; split <;> omega
      · simp only [Fin.cases_succ]
        split
        · simp [degreeOf_C]
        · rw [degreeOf_X]; split <;> omega
    · -- A variable `v` occurs in the `i`-th substituted polynomial only if `v = i - k`, and
      -- then `i = 0` or `k < i`; this pins down `i`.
      have key : ∀ (i : Fin (n + 1)) (v : Fin (n - k + 1)),
          degreeOf v ((Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
            then C (α ⟨x.val, h⟩)
            else X (Fin.mk (x.val - k + 1) (by omega))) :
            Fin (n + 1) → MvPolynomial (Fin (n - k + 1)) F) i) ≠ 0 →
          v.val = i.val - k ∧ (i.val = 0 ∨ k < i.val) := by
        intro i v
        refine Fin.cases ?_ (fun x => ?_) i
        · simp only [Fin.cases_zero, degreeOf_X]
          split_ifs with h <;> simp [h]
        · simp only [Fin.cases_succ]
          split_ifs with h
          · simp [degreeOf_C]
          · rw [degreeOf_X]
            split_ifs with h''
            · intro; subst h''; simp; omega
            · simp
      intro v i j hi hj
      obtain ⟨hi1, hi2⟩ := key i v hi
      obtain ⟨hj1, hj2⟩ := key j v hj
      ext; omega
  · rw [mem_restrictDegree_iff_degreeOf_le]
    intro v
    -- Each `eq` term has degree at most one in every variable, and does not involve `Z = X 0`.
    have heq : ∀ i, degreeOf v (∏ j : Fin (n - k),
        (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ) :
          MvPolynomial (Fin (n - k + 1)) F)) ≤ if v = 0 then 0 else 1 := by
      intro i
      split_ifs with hv
      · refine (degreeOf_prod_le v _ _).trans (le_of_eq (Finset.sum_eq_zero fun j _ => ?_))
        have := degreeOf_eqFactor_le (zs i j) j.succ v
        have hne : v ≠ j.succ := by rw [hv]; exact (Fin.succ_ne_zero j).symm
        simp only [hne, ↓reduceIte] at this
        omega
      · refine degreeOf_prod_le_of_unique v _ _ (fun j _ => ?_) (fun j _ j' _ h h' => ?_)
        · exact (degreeOf_eqFactor_le _ _ v).trans (by split <;> omega)
        · have a := degreeOf_eqFactor_le (zs i j) j.succ v
          have b := degreeOf_eqFactor_le (zs i j') j'.succ v
          split_ifs at a b with ha hb <;> try omega
          exact Fin.succ_injective _ (ha.symm.trans hb)
    have hsum : degreeOf v (∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ) :
          MvPolynomial (Fin (n - k + 1)) F)) ≤ if v = 0 then 0 else 1 := by
      refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ => ?_)
      rw [← C_pow]
      exact (degreeOf_C_mul_le _ v _).trans (heq i)
    refine (degreeOf_mul_le v _ _).trans ?_
    rw [degreeOf_X]
    have := NeZero.one_le (n := deg)
    split_ifs at hsum ⊢ <;> omega

end WeightPolynomialDegree

open MvPolynomial in
theorem eval₂_vappend_C_X_mem_restrictDegree_one {F : Type} [Field F] {n k m : ℕ}
    (h : n = k + m) (c : Fin k → MvPolynomial (Fin m) F) (hc : ∀ i, ∃ a, c i = C a)
    (p : MvPolynomial (Fin n) F) (hp : p ∈ restrictDegree (Fin n) F 1) :
    eval₂ C (fun i => Fin.vappend c (fun j : Fin m => MvPolynomial.X j) (Fin.cast h i)) p
      ∈ restrictDegree (Fin m) F 1 := by
  have key : ∀ (v : Fin m) (j : Fin (k + m)),
      degreeOf v (Fin.vappend c (fun j : Fin m => MvPolynomial.X j) j) ≠ 0 →
        j = Fin.natAdd k v := by
    intro v j hj
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨a, ha⟩ := hc j
      simp [ha] at hj
    | right j =>
      simp only [Fin.vappend_right, degreeOf_X] at hj
      split_ifs at hj with hvj
      · rw [hvj]
      · exact absurd rfl hj
  refine eval₂_C_mem_restrictDegree p hp _ (fun i v => ?_) (fun v i j hi hj => ?_)
  · generalize Fin.cast h i = j
    induction j using Fin.addCases with
    | left j =>
      obtain ⟨a, ha⟩ := hc j
      simp [ha]
    | right j =>
      simp only [Fin.vappend_right, degreeOf_X]
      split <;> omega
  · exact Fin.cast_injective h ((key v _ hi).trans (key v _ hj).symm)

end Whir.Spec.Utils

end Public
