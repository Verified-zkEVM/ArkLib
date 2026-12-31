/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.MvPolynomial.Multilinear
public import ArkLib.OracleReduction.ProtocolSpec.SeqCompose
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # WHIR: auxiliary lemmas

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section Public

namespace Whir.Spec.Utils

open MvPolynomial in
lemma composePolynomials_degree
    {F : Type} [Field F]
  {numVars degZ degX : ℕ}
  (f : F⦃≤ 1⦄[X Fin numVars])
  (w : {w : MvPolynomial (Fin (numVars + 1)) F //
    degreeOf 0 w ≤ degZ ∧ ∀ i : Fin numVars, degreeOf i.succ w ≤ degX}) :
  MvPolynomial.eval₂
    MvPolynomial.C
    (Fin.cases f.val MvPolynomial.X)
    w.val
  ∈ F⦃≤ degZ + degX⦄[X Fin numVars] := by
  rw [mem_restrictDegree_iff_degreeOf_le]
  intro v
  rw [eval₂_eq']
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  have hd₀ : d 0 ≤ degZ := (monomial_le_degreeOf 0 hd).trans w.property.left
  have hdₛ : ∀ i : Fin numVars, d i.succ ≤ degX :=
    fun i => (monomial_le_degreeOf i.succ hd).trans (w.property.right i)
  have hf : degreeOf v f.val ≤ 1 := (mem_restrictDegree_iff_degreeOf_le _ _).mp f.property v
  refine (degreeOf_prod_le v _ _).trans ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ]
  have h₀ : degreeOf v (f.val ^ d 0) ≤ degZ :=
    (degreeOf_pow_le _ _ _).trans (by nlinarith [hd₀])
  have hₛ :
      ∑ i : Fin numVars, degreeOf v (X i ^ d i.succ : MvPolynomial (Fin numVars) F) ≤ degX :=
    calc _ ≤ ∑ i : Fin numVars, d i.succ * (if v = i then 1 else 0) :=
          Finset.sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X])
      _ = d v.succ := by simp
      _ ≤ degX := hdₛ _
  omega

section OptionT

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {κ : Type} {specOut : OracleSpec.{0, 0} κ}

end OptionT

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

/-- `ŵ(Z, α, X)`: the weight polynomial with its first `k` variables after `Z` bound to `α`. -/
noncomputable def foldWeight {F : Type} [Field F] {n k : ℕ}
    (ω : MvPolynomial (Fin (n + 1)) F) (α : Fin k → F) :
    MvPolynomial (Fin (n - k + 1)) F :=
  eval₂ C
    (Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
      then C (α ⟨x.val, h⟩)
      else X (Fin.mk (x.val - k + 1) (by omega))))
    ω

/-- `ŵ(Z, α, X)` with no `α` is `ŵ`. -/
theorem foldWeight_elim0 {F : Type} [Field F] {m : ℕ} (w : MvPolynomial (Fin (m + 1)) F) :
    foldWeight w (Fin.elim0 : Fin 0 → F) = w := by
  unfold foldWeight
  have h : (Fin.cases (X 0) (fun (x : Fin m) => if h : x.val < 0
      then C ((Fin.elim0 : Fin 0 → F) ⟨x.val, h⟩)
      else X (Fin.mk (x.val - 0 + 1) (by omega))) :
      Fin (m + 1) → MvPolynomial (Fin (m - 0 + 1)) F) = X := by
    funext i
    refine Fin.cases rfl (fun x ↦ ?_) i
    simp only [Fin.cases_succ, Nat.not_lt_zero, dite_false]
    rfl
  rw [h]
  exact eval₂_eta w

/-- `ŵ(Z, α, X)` has the same individual degree bounds as `ŵ`. -/
theorem foldWeight_degreeOf_le {F : Type} [Field F]
    {n k degZ degX : ℕ}
    {ω : MvPolynomial (Fin (n + 1)) F}
    (hω : degreeOf 0 ω ≤ degZ ∧ ∀ i : Fin n, degreeOf i.succ ω ≤ degX)
    (α : Fin k → F) :
    degreeOf 0 (foldWeight ω α) ≤ degZ ∧
      ∀ i : Fin (n - k), degreeOf i.succ (foldWeight ω α) ≤ degX := by
  have hφ : ∀ (i : Fin (n + 1)) (v : Fin (n - k + 1)),
      degreeOf v ((Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
          then C (α ⟨x.val, h⟩)
          else X (Fin.mk (x.val - k + 1) (by omega))) :
          Fin (n + 1) → MvPolynomial (Fin (n - k + 1)) F) i) ≤ 1 := by
    intro i v
    refine Fin.cases ?_ (fun x => ?_) i
    · simp only [Fin.cases_zero, degreeOf_X]; split <;> omega
    · simp only [Fin.cases_succ]
      split
      · simp [degreeOf_C]
      · rw [degreeOf_X]; split <;> omega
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
  have hA : ∀ v, degreeOf v (foldWeight ω α) ≤ if v = 0 then degZ else degX := by
    intro v
    refine degreeOf_eval₂_C_le ω _ v (fun i => hφ i v) (fun i hi => ?_) (fun i j hi hj => ?_)
    · obtain ⟨h1, h2⟩ := key i v hi
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨x, rfl⟩
      · have hv : v = 0 := Fin.ext (by simpa using h1)
        simp [hv, hω.1]
      · have hv : v ≠ 0 := by
          intro hv
          subst hv
          simp at h1 h2
          omega
        simp [hv, hω.2 x]
    · obtain ⟨hi1, hi2⟩ := key i v hi
      obtain ⟨hj1, hj2⟩ := key j v hj
      ext; omega
  exact ⟨by simpa using hA 0, fun i => by simpa [Fin.succ_ne_zero] using hA i.succ⟩

/-- The weight polynomial produced by the WHIR prover, `ŵ + Z · ∑ᵢ γ^(i+1) · eq(zᵢ, X)`, has the
same individual degree bounds as `ŵ`. -/
theorem whirWeightPolynomial_mem_restrictDegree {F : Type} [Field F]
    {n q degZ degX : ℕ} [NeZero degZ] [NeZero degX]
    {ω : MvPolynomial (Fin (n + 1)) F}
    (hω : degreeOf 0 ω ≤ degZ ∧ ∀ i : Fin n, degreeOf i.succ ω ≤ degX)
    (zs : Fin (q + 1) → Fin n → F) (γ : F) :
    letI p : MvPolynomial (Fin (n + 1)) F :=
      ω + X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) * rename Fin.succ (eqPolynomial (zs i))
    degreeOf 0 p ≤ degZ ∧ ∀ i : Fin n, degreeOf i.succ p ≤ degX := by
  have hA : ∀ v, degreeOf v ω ≤ if v = 0 then degZ else degX := fun v ↦ by
    refine Fin.cases ?_ (fun i ↦ ?_) v
    · simpa using hω.1
    · simpa [Fin.succ_ne_zero] using hω.2 i
  have hB : ∀ v, degreeOf v (X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        rename Fin.succ (eqPolynomial (zs i)) : MvPolynomial (Fin (n + 1)) F) ≤ 1 := by
    classical
    intro v
    have heq : ∀ i, degreeOf v (rename Fin.succ (eqPolynomial (zs i)) :
        MvPolynomial (Fin (n + 1)) F) ≤ if v = 0 then 0 else 1 := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) v
      · rw [ite_eq_left rfl, Nat.le_zero, degreeOf_def]
        refine Multiset.count_eq_zero_of_notMem fun h => ?_
        obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp (degrees_rename _ _ h)
        exact Fin.succ_ne_zero j hj
      · rw [ite_eq_right (Fin.succ_ne_zero j), degreeOf_rename_of_injective (Fin.succ_injective _)]
        exact (mem_restrictDegree_iff_degreeOf_le _ _).mp
          (eqPolynomial_mem_restrictDegree (zs i)) j
    have hsum : degreeOf v (∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        rename Fin.succ (eqPolynomial (zs i)) : MvPolynomial (Fin (n + 1)) F) ≤
        if v = 0 then 0 else 1 := by
      refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun i _ => ?_)
      rw [← C_pow]
      exact (degreeOf_C_mul_le _ v _).trans (heq i)
    refine (degreeOf_mul_le v _ _).trans ?_
    rw [degreeOf_X]
    split_ifs at hsum ⊢ <;> omega
  have h : ∀ v, degreeOf v (ω +
      X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) * rename Fin.succ (eqPolynomial (zs i))) ≤
      if v = 0 then degZ else degX := fun v =>
    (degreeOf_add_le v _ _).trans (max_le (hA v) ((hB v).trans (by split <;> exact NeZero.one_le)))
  exact ⟨by simpa using h 0, fun i => by simpa [Fin.succ_ne_zero] using h i.succ⟩

end WeightPolynomialDegree

end Whir.Spec.Utils

end Public
