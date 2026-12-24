/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nam Ngo
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.LineDecoding

/-!
# Curve decoding

Curve decoding is line decoding for polynomial curves `∑ j ≤ ℓ, γ ^ j • f j` of degree `ℓ`:
nearby codewords along a sampled curve must align with one curve of codewords
`∑ j ≤ ℓ, γ ^ j • c j`. ArkLib follows [GG25] Definition 3.1. For `ℓ = 1` the definition is
`CodingTheory.IsLineDecodable` (`CodingTheory.isCurveDecodable_one_iff`).

## Main definitions

- `CodingTheory.IsCurveDecodable` — `(ℓ, δ, a, b)`-curve-decodability of an `F`-additive code.

## Main statements

- `CodingTheory.IsCurveDecodable.mcaError_le` — `(ℓ, δ, a, ℓ n + 1)`-curve-decodability gives
  `ε_mca(C, δ) ≤ a / |F|` for the degree-`ℓ` powers generator ([GG25] Theorem 3.5).
- `CodingTheory.IsCurveDecodable.mcaError_le_of_mul_floor_add_one` — the same bound from
  `(ℓ, δ, a, b)`-curve-decodability for every `b ≥ ℓ (⌊δ n⌋ + 1) + 1`, under the extra
  hypothesis `n < |F|`.
- `CodingTheory.card_le_mul_add_one_of_curve_mismatch` — root-set counting for a curve: at most
  `ℓ (e + 1)` challenges whose `(n - e)`-point agreement sets each contain a mismatch coordinate.
- `CodingTheory.isCurveDecodable_one_iff` — degree-one curve decodability is line decodability.

[LXYYZ26] Theorem 4.9 proves the MCA bound from `⌊ℓ δ n + ℓ⌋ + 1` aligned challenges, by the
interpolation bound of [GG25] Lemma 3.3, with no condition on `|F|`. This file proves it from
`ℓ (⌊δ n⌋ + 1) + 1 ≤ ⌊ℓ δ n + ℓ⌋ + 1` aligned challenges under the extra hypothesis `n < |F|`,
so it does not formalize Theorem 4.9 in its stated generality. Without that hypothesis it proves
the `ℓ n + 1` case of [GG25] Theorem 3.5. For `ℓ = 1` the smaller threshold is `⌊δ n⌋ + 2`, the
statement of `CodingTheory.IsLineDecodable.mcaError_le_of_floor_add_two`.

## References

* [Goyal, R. and Guruswami, V., *Optimal Proximity Gaps for Subspace-Design Codes and (Random)
    Reed-Solomon Codes*][GG25]: Definition 3.1, Lemma 3.3, Theorem 3.5.
* [Li, Z., Xing, C., Yao, Y., Yuan, C., and Zhu, R., *How to Fold Linear Error-Correcting Codes
    with Optimal Proximity Gaps*][LXYYZ26]: Theorem 4.9.

Parts of this file were produced with Claude (Anthropic) and ChatGPT (OpenAI).
-/

@[expose] public section

namespace CodingTheory

open scoped NNReal ProbabilityTheory
open CoreDefinitions ProximityGap

section

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [SampleableType F] [DecidableEq F]
variable {A : Type} [Fintype A] [DecidableEq A] [AddCommGroup A] [Module F A]

open Classical in
/-- A code is `(ℓ, δ, a, b)`-curve-decodable when every family of nearby codewords along a
degree-`ℓ` curve that occurs with probability at least `a / |F|` agrees with one curve of
codewords on the same nearby challenges with probability at least `b / |F|`.

In formula:

  `∀ f : Fin (ℓ + 1) → ι → A, ∀ U : F → ι → A, (∀ γ, U γ ∈ C) →`
  `  Pr_γ [δᵣ(∑ j, γ ^ j • f j, U γ) ≤ δ] ≥ a / |F| →`
  `  ∃ c : Fin (ℓ + 1) → ι → A, (∀ j, c j ∈ C) ∧`
  `    Pr_γ [δᵣ(∑ j, γ ^ j • f j, U γ) ≤ δ ∧ U γ = ∑ j, γ ^ j • c j] ≥ b / |F|`

For `ℓ = 1` this is `IsLineDecodable` (`isCurveDecodable_one_iff`). -/
def IsCurveDecodable (ℓ : ℕ) (C : Set (ι → A)) (δ : ℝ≥0) (a b : ℕ) : Prop :=
  ∀ f : Fin (ℓ + 1) → ι → A, ∀ U : F → ι → A, (∀ γ : F, U γ ∈ C) →
    (a : ENNReal) / (Fintype.card F : ENNReal)
        ≤ Pr{let γ ← $ᵗ F}[δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, U γ) ≤ δ] →
    ∃ c : Fin (ℓ + 1) → ι → A, (∀ j, c j ∈ C) ∧
      (b : ENNReal) / (Fintype.card F : ENNReal)
          ≤ Pr{let γ ← $ᵗ F}[
              δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, U γ) ≤ δ ∧
                U γ = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j]

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] [DecidableEq F]
  [Fintype A] [DecidableEq A] in
private theorem curve_sum_fin_two (f : Fin 2 → ι → A) (γ : F) :
    ∑ j : Fin 2, γ ^ (j : ℕ) • f j = f 0 + γ • f 1 := by
  simp [Fin.sum_univ_two]

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- Degree-one curve decodability is line decodability. -/
theorem isCurveDecodable_one_iff (C : Set (ι → A)) (δ : ℝ≥0) (a b : ℕ) :
    IsCurveDecodable (F := F) 1 C δ a b ↔ IsLineDecodable (F := F) C δ a b := by
  constructor
  · intro h f₁ f₂ U hU hpr
    obtain ⟨c, hc, hout⟩ := h ![f₁, f₂] U hU (by simpa [curve_sum_fin_two] using hpr)
    refine ⟨c 0, hc 0, c 1, hc 1, ?_⟩
    simpa [curve_sum_fin_two] using hout
  · intro h f U hU hpr
    obtain ⟨c₀, hc₀, c₁, hc₁, hout⟩ :=
      h (f 0) (f 1) U hU (by simpa [curve_sum_fin_two] using hpr)
    refine ⟨![c₀, c₁], Fin.forall_fin_two.mpr ⟨by simpa using hc₀, by simpa using hc₁⟩, ?_⟩
    simpa [curve_sum_fin_two] using hout

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] [DecidableEq F]
  [Fintype A] [DecidableEq A] in
private theorem curve_apply (ℓ : ℕ) (f : Fin (ℓ + 1) → ι → A) (γ : F) (i : ι) :
    (∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j) i = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j i := by
  simp only [Finset.sum_apply, Pi.smul_apply]

omit [Fintype F] [SampleableType F] [DecidableEq F] [Fintype A] [DecidableEq A] in
/-- A nonzero polynomial with coefficients in an `F`-module has at most its degree many roots:
if some `x j` is nonzero, then at most `m` challenges `γ` satisfy `∑ j ≤ m, γ ^ j • x j = 0`. -/
theorem card_le_of_curve_roots (E : Finset F) (m : ℕ) (x : Fin (m + 1) → A)
    (hx : ∃ j, x j ≠ 0) (hroot : ∀ γ ∈ E, ∑ j : Fin (m + 1), γ ^ (j : ℕ) • x j = 0) :
    E.card ≤ m := by
  classical
  obtain ⟨j₀, hj₀⟩ := hx
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F A, φ (x j₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj₀ ((Module.forall_dual_apply_eq_zero_iff F (x j₀)).mp h)
  let p : Polynomial F :=
    ∑ j : Fin (m + 1), Polynomial.C (φ (x j)) * Polynomial.X ^ (j : ℕ)
  have hcoeff : p.coeff j₀ = φ (x j₀) := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      have hne : (j₀ : ℕ) ≠ j := fun h => hj (Fin.ext h).symm
      simp [hne]
    · simp
  have hp : p ≠ 0 := by
    intro h0
    apply hφ
    rw [← hcoeff, h0, Polynomial.coeff_zero]
  have hdeg : p.natDegree ≤ m := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)
  have heval : ∀ γ ∈ E, p.eval γ = 0 := by
    intro γ hγ
    have h := congrArg φ (hroot γ hγ)
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
  have hsub : E.val ⊆ p.roots := by
    intro γ hγ
    exact (Polynomial.mem_roots hp).mpr (heval γ (Finset.mem_def.mpr hγ))
  exact (Polynomial.card_le_degree_of_subset_roots hsub).trans hdeg

/-! ### Root-set counting for a curve -/

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] [DecidableEq F]
  [Fintype A] [DecidableEq A] in
/-- **Root-set counting for a curve.** Fix words `u j` and codewords `c j` for `j ≤ ℓ`. For
`γ ∈ E` let `G γ` be a set of at least `|ι| - e` coordinates on which the curve
`∑ j, γ ^ j • u j` equals `∑ j, γ ^ j • c j`, and suppose each `G γ` contains a coordinate where
`u j ≠ c j` for some `j`. Then `|E| ≤ ℓ (e + 1)`.

A mismatch coordinate is a root of a nonzero polynomial of degree at most `ℓ`, so it lies in at
most `ℓ` of the sets `G γ`; each `G γ` misses at most `e` coordinates. Double counting the
mismatch coordinates gives the bound. For `ℓ = 1` this is
`card_le_add_one_of_pencil_mismatch`. -/
theorem card_le_mul_add_one_of_curve_mismatch (ℓ : ℕ)
    (E : Finset F) (u c : Fin (ℓ + 1) → ι → A) (e : ℕ) (G : F → Finset ι)
    (hG : ∀ γ ∈ E, Fintype.card ι - e ≤ (G γ).card)
    (hroot : ∀ γ ∈ E, ∀ i ∈ G γ,
      ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j i)
    (hmis : ∀ γ ∈ E, ∃ i ∈ G γ, ∃ j, u j i ≠ c j i) :
    E.card ≤ ℓ * (e + 1) := by
  classical
  let M : Finset ι := Finset.univ.filter fun i => ∃ j, u j i ≠ c j i
  have hfew : ∀ i ∈ M, (E.filter fun γ => i ∈ G γ).card ≤ ℓ := by
    intro i hiM
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hiM).2
    apply card_le_of_curve_roots _ ℓ (fun j => u j i - c j i) ⟨j, sub_ne_zero.mpr hj⟩
    intro γ hγ
    obtain ⟨hγE, hiG⟩ := Finset.mem_filter.mp hγ
    have h := hroot γ hγE i hiG
    simp only [smul_sub, Finset.sum_sub_distrib, h, sub_self]
  have hsum : (∑ γ ∈ E, (M ∩ G γ).card) ≤ M.card * ℓ := by
    have h1 : ∀ γ ∈ E, (M ∩ G γ).card = ∑ i ∈ M, if i ∈ G γ then 1 else 0 := by
      intro γ _
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    calc (∑ i ∈ M, ∑ γ ∈ E, if i ∈ G γ then 1 else 0)
        = ∑ i ∈ M, (E.filter fun γ => i ∈ G γ).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _i ∈ M, ℓ := Finset.sum_le_sum hfew
      _ = M.card * ℓ := by rw [Finset.sum_const, smul_eq_mul]
  have hper : ∀ γ ∈ E, M.card ≤ (M ∩ G γ).card + e := by
    intro γ hγ
    have hsplit := Finset.card_sdiff_add_card_inter M (G γ)
    have hout : (M \ G γ).card ≤ (G γ)ᶜ.card :=
      Finset.card_le_card fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    rw [Finset.card_compl] at hout
    have hGγ := hG γ hγ
    omega
  have hone : ∀ γ ∈ E, 1 ≤ (M ∩ G γ).card := by
    intro γ hγ
    obtain ⟨i, hiG, hmi⟩ := hmis γ hγ
    exact Finset.card_pos.mpr
      ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmi⟩, hiG⟩⟩
  have hE : E.card ≤ M.card * ℓ := by
    have h := Finset.card_nsmul_le_sum E (fun γ ↦ (M ∩ G γ).card) 1 hone
    simp only [smul_eq_mul, mul_one] at h
    exact h.trans hsum
  have hmul : E.card * M.card ≤ M.card * ℓ + E.card * e := by
    have h := Finset.sum_le_sum hper
    rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      smul_eq_mul] at h
    omega
  by_contra hlt
  push Not at hlt
  have hℓle : ℓ ≤ ℓ * (e + 1) := Nat.le_mul_of_pos_right ℓ (Nat.succ_pos e)
  obtain ⟨t, ht⟩ : ∃ t, E.card = ℓ + t := ⟨E.card - ℓ, by omega⟩
  rw [ht] at hmul hE hlt
  have h2 : t * M.card ≤ (ℓ + t) * e := by
    have hA : ℓ * M.card + t * M.card ≤ ℓ * M.card + (ℓ + t) * e := by
      calc ℓ * M.card + t * M.card = (ℓ + t) * M.card := by ring
        _ ≤ M.card * ℓ + (ℓ + t) * e := hmul
        _ = ℓ * M.card + (ℓ + t) * e := by ring
    exact Nat.le_of_add_le_add_left hA
  have h5 : (ℓ + t) * t ≤ (ℓ + t) * (e * ℓ) := by
    calc (ℓ + t) * t = t * (ℓ + t) := by ring
      _ ≤ t * (M.card * ℓ) := Nat.mul_le_mul_left t hE
      _ = (t * M.card) * ℓ := by ring
      _ ≤ ((ℓ + t) * e) * ℓ := Nat.mul_le_mul_right ℓ h2
      _ = (ℓ + t) * (e * ℓ) := by ring
  have hpos : 0 < ℓ + t := by omega
  have h6 : t ≤ e * ℓ := Nat.le_of_mul_le_mul_left h5 hpos
  have hexp : ℓ * (e + 1) = ℓ + e * ℓ := by ring
  rw [hexp] at hlt
  omega

/-! ### Bad challenges of the powers generator -/

open scoped NNReal in
private structure CurveMCABadWitness (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ : ℕ)
    (γ : F) (u : Fin (ℓ + 1) → ι → A) where
  cols : Finset ι
  card_bound : Fintype.card ι - Nat.floor (δ * Fintype.card ι) ≤ cols.card
  codeword : C
  fold_agree : ∀ i ∈ cols, ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = codeword.val i
  row_not_projected : ∃ j : Fin (ℓ + 1),
    LinearCode.projectedWord (u j) cols ∉ LinearCode.projectedCodeSubmod C cols

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [SampleableType F] [Fintype A]
  [DecidableEq A] in
open scoped NNReal in
private theorem is_mca_curve_bad_witness_nonempty
    (C : ModuleCode ι F A) (δ : ℝ≥0) (hδ : δ ≤ 1) (ℓ : ℕ)
    (γ : F) (u : Fin (ℓ + 1) → ι → A)
    (hmca : IsMCA (univariatePowersGenerator F ℓ) C γ u (δ : ℝ)) :
    Nonempty (CurveMCABadWitness C δ ℓ γ u) := by
  classical
  obtain ⟨T, hT, hcomb, hfail⟩ := hmca
  rw [LinearCode.mem_projectedCodeSubmod_iff] at hcomb
  obtain ⟨c, hc, hproj⟩ := hcomb
  have hTnat : Fintype.card ι - Nat.floor (δ * Fintype.card ι) ≤ T.card := by
    apply (Code.relDist_floor_bound_iff_complement_bound _ _ _).mpr
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub hδ]
    push_cast
    nlinarith
  refine ⟨{
    cols := T
    card_bound := hTnat
    codeword := ⟨c, hc⟩
    fold_agree := ?_
    row_not_projected := hfail }⟩
  intro i hi
  have hiProj := congrFun hproj ⟨i, hi⟩
  simpa [univariatePowersGenerator, LinearCode.projectedWord] using hiProj

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [DecidableEq F] [Fintype A]
  [DecidableEq A] in
open scoped NNReal in
omit [SampleableType F] in
private theorem curve_bad_witness_exists_collision_mismatch
    (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ : ℕ) (γ : F) (u : Fin (ℓ + 1) → ι → A)
    (w : CurveMCABadWitness C δ ℓ γ u) (c : Fin (ℓ + 1) → C)
    (halign : w.codeword = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j) :
    ∃ i ∈ w.cols,
      ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).val i ∧
      ∃ j, u j i ≠ (c j).val i := by
  classical
  have hmismatch : ∃ i ∈ w.cols, ∃ j, u j i ≠ (c j).val i := by
    by_contra hnone
    push Not at hnone
    obtain ⟨j, hj⟩ := w.row_not_projected
    apply hj
    rw [LinearCode.mem_projectedCodeSubmod_iff]
    refine ⟨(c j).val, (c j).property, ?_⟩
    funext i
    simp only [LinearCode.projectedWord, Set.domRestrict_apply]
    exact hnone i i.property j
  obtain ⟨i, hi, hm⟩ := hmismatch
  refine ⟨i, hi, ?_, hm⟩
  calc
    ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = w.codeword.val i := w.fold_agree i hi
    _ = (∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j : C).val i := congrArg (fun c : C => c.val i) halign
    _ = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).val i := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]

/-! ### A curated family of codewords -/

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
open scoped NNReal in
omit [SampleableType F] in
private theorem exists_curated_curve_codeword_family
    (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ : ℕ) (u : Fin (ℓ + 1) → ι → A)
    (B : Finset F)
    (w : ∀ γ : {γ : F // γ ∈ B}, CurveMCABadWitness C δ ℓ γ.val u)
    (J : Finset ι) (d : C)
    (hd : ∀ i ∈ J, d.val i ≠ 0)
    (hJcard : J.card < Fintype.card F) :
    ∃ U : F → C,
      (∀ γ (hγ : γ ∈ B), U γ = (w ⟨γ, hγ⟩).codeword) ∧
      (∀ γ (_hγ : γ ∈ B), δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j, (U γ).val) ≤ δ) ∧
      (∀ γ, γ ∉ B → δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j, (U γ).val) ≤ δ →
        ∀ i ∈ J, ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i ≠ (U γ).val i) := by
  classical
  let y : F → ι → A := fun γ => ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j
  let AllClose : F → Prop := fun γ => ∀ c : C, δᵣ(y γ, c.val) ≤ δ
  let U : F → C := fun γ =>
    if hγ : γ ∈ B then (w ⟨γ, hγ⟩).codeword
    else if hAll : AllClose γ then
      (Classical.choose
        (exists_scalar_avoiding_active_coordinates J d.val (y γ) hd hJcard)) • d
    else Classical.choose (not_forall.mp hAll)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro γ hγ
    simp only [U, hγ, ↓reduceDIte]
  · intro γ hγ
    have hU : U γ = (w ⟨γ, hγ⟩).codeword := by
      simp only [U, hγ, ↓reduceDIte]
    rw [hU, Code.relCloseToWord_iff_exists_agreementCols]
    refine ⟨(w ⟨γ, hγ⟩).cols, (w ⟨γ, hγ⟩).card_bound, ?_⟩
    intro i
    constructor
    · intro hi
      rw [curve_apply]
      exact (w ⟨γ, hγ⟩).fold_agree i hi
    · intro hne hi
      rw [curve_apply] at hne
      exact hne ((w ⟨γ, hγ⟩).fold_agree i hi)
  · intro γ hγnot hclose i hi
    by_cases hAll : AllClose γ
    · have hU : U γ =
          (Classical.choose
            (exists_scalar_avoiding_active_coordinates J d.val (y γ) hd hJcard)) • d := by
        simp only [U, hγnot, ↓reduceDIte, hAll]
      rw [hU]
      have hav := Classical.choose_spec
        (exists_scalar_avoiding_active_coordinates J d.val (y γ) hd hJcard)
      have hy : y γ i = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i := curve_apply ℓ u γ i
      rw [← hy]
      simpa only [Submodule.coe_smul, Pi.smul_apply] using hav i hi
    · have hU : U γ = Classical.choose (not_forall.mp hAll) := by
        simp only [U, hγnot, ↓reduceDIte, hAll]
      have hnclose := Classical.choose_spec (not_forall.mp hAll)
      exact (hnclose (hU ▸ hclose)).elim

omit [Fintype F] [DecidableEq F] [Fintype A] in
open scoped NNReal in
omit [SampleableType F] in
private theorem decoded_curve_challenge_exists_collision_mismatch
    (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ : ℕ) (u : Fin (ℓ + 1) → ι → A)
    (B : Finset F)
    (w : ∀ γ : {γ : F // γ ∈ B}, CurveMCABadWitness C δ ℓ γ.val u)
    (J : Finset ι)
    (hvanish : ∀ i, i ∉ J → ∀ c : C, c.val i = 0)
    (hZcard : (Finset.univ.filter fun i : ι =>
      i ∉ J ∧ ∀ j, u j i = 0).card <
        Fintype.card ι - Nat.floor (δ * Fintype.card ι))
    (U : F → C)
    (hUbad : ∀ γ (hγ : γ ∈ B), U γ = (w ⟨γ, hγ⟩).codeword)
    (hUavoid : ∀ γ, γ ∉ B → δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j, (U γ).val) ≤ δ →
      ∀ i ∈ J, ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i ≠ (U γ).val i)
    (c : Fin (ℓ + 1) → C) (γ : F)
    (hclose : δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j, (U γ).val) ≤ δ)
    (halign : U γ = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j) :
    ∃ i,
      ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).val i ∧
      ∃ j, u j i ≠ (c j).val i := by
  classical
  by_cases hγ : γ ∈ B
  · have hwAlign : (w ⟨γ, hγ⟩).codeword = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j :=
      (hUbad γ hγ).symm.trans halign
    obtain ⟨i, _hi, hcollision, hmismatch⟩ :=
      curve_bad_witness_exists_collision_mismatch C δ ℓ γ u (w ⟨γ, hγ⟩) c hwAlign
    exact ⟨i, hcollision, hmismatch⟩
  · have hclose' := hclose
    rw [Code.relCloseToWord_iff_exists_agreementCols] at hclose'
    obtain ⟨S, hScard, hSagree⟩ := hclose'
    let Z := Finset.univ.filter fun i : ι => i ∉ J ∧ ∀ j, u j i = 0
    have hZS : Z.card < S.card := lt_of_lt_of_le hZcard hScard
    obtain ⟨i, hiS, hiZ⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := Z) (t := S) hZS
    have hagree : ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = (U γ).val i := by
      rw [← curve_apply]
      exact (hSagree i).1 hiS
    have hcollision : ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i =
        ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).val i := by
      rw [hagree, halign]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
    refine ⟨i, hcollision, ?_⟩
    by_contra hmismatch
    push Not at hmismatch
    have hiJ : i ∉ J := fun hi => hUavoid γ hγ hclose i hi hagree
    apply hiZ
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hiJ, fun j => (hmismatch j).trans (hvanish i hiJ (c j))⟩

/-! ### Curve decodability in cardinality form -/

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
open scoped NNReal ProbabilityTheory in
private theorem curve_decodable_cardinality_form
    (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ a b : ℕ)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (f : Fin (ℓ + 1) → ι → A) (U : F → C)
    (B : Finset F)
    (hBclose : ∀ γ ∈ B, δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, (U γ).val) ≤ δ)
    (haB : a ≤ B.card) :
    ∃ c : Fin (ℓ + 1) → C, ∃ E : Finset F,
      b ≤ E.card ∧
      ∀ γ ∈ E,
        δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, (U γ).val) ≤ δ ∧
          (U γ).val = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).val := by
  classical
  have hprem : (a : ENNReal) / (Fintype.card F : ENNReal) ≤
      Pr{let γ ← $ᵗ F}[δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, (U γ).val) ≤ δ] := by
    rw [SampleableType.prEvent_uniformSample]
    apply ENNReal.div_le_div_right
    exact_mod_cast (haB.trans (Finset.card_le_card (fun γ hγ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBclose γ hγ⟩)))
  obtain ⟨c, hc, hout⟩ :=
    hcd f (fun γ => (U γ).val) (fun γ => (U γ).property) hprem
  let E := Finset.univ.filter fun γ : F =>
    δᵣ(∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • f j, (U γ).val) ≤ δ ∧
      (U γ).val = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j
  have hout' : (b : ENNReal) / (Fintype.card F : ENNReal) ≤
      (E.card : ENNReal) / (Fintype.card F : ENNReal) := by
    rw [SampleableType.prEvent_uniformSample] at hout
    exact hout
  have hq0 : (Fintype.card F : ENNReal) ≠ 0 := by simp
  have hqtop : (Fintype.card F : ENNReal) ≠ ⊤ := by simp
  have hEcard : b ≤ E.card := by
    by_contra hnot
    have hltNat : E.card < b := Nat.lt_of_not_ge hnot
    have hltCast : (E.card : ENNReal) < (b : ENNReal) := by exact_mod_cast hltNat
    have hlt := ENNReal.div_lt_div_right hq0 hqtop hltCast
    exact (not_lt_of_ge hout') hlt
  refine ⟨fun j => ⟨c j, hc j⟩, E, hEcard, ?_⟩
  intro γ hγ
  exact (Finset.mem_filter.mp hγ).2

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
open scoped NNReal ProbabilityTheory in
private theorem curve_decodable_output_card_le_field_card
    (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ a b : ℕ)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (haq : a ≤ Fintype.card F) :
    b ≤ Fintype.card F := by
  classical
  let z : C := 0
  obtain ⟨c, E, hE, _⟩ := curve_decodable_cardinality_form C δ ℓ a b hcd
    (fun _ => (0 : ι → A)) (fun _ => z) Finset.univ
    (by
      intro γ _hγ
      simp only [smul_zero, Finset.sum_const_zero]
      rw [Code.relCloseToWord_iff_exists_agreementCols]
      refine ⟨Finset.univ, Nat.sub_le _ _, ?_⟩
      intro i
      constructor
      · intro _hi
        rfl
      · intro hne
        exact (hne rfl).elim)
    (by simpa using haq)
  exact hE.trans (by simpa using Finset.card_le_univ E)

/-! ### Nonzero codes -/

open scoped NNReal ProbabilityTheory in
omit [DecidableEq F] [Fintype A] in
open Classical in
/-- Outside the active coordinates, the words vanish on fewer than `n - ⌊δ n⌋` coordinates.
Otherwise every challenge is close to the curve `γ ↦ γ ^ (ℓ + 1) • d₀`, which meets a degree-`ℓ`
curve of codewords in at most `ℓ + 1` challenges. -/
private theorem curve_active_outside_common_zero_card_lt
    (C : ModuleCode ι F A) [Nontrivial C] (δ : ℝ≥0) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ)
    (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (u : Fin (ℓ + 1) → ι → A) (B : Finset F) (haB : a < B.card) :
    let J := @Finset.filter ι (fun i ↦ ∃ c : C, c.val i ≠ 0) (Classical.decPred _) Finset.univ
    let Z := Finset.univ.filter fun i : ι => i ∉ J ∧ ∀ j, u j i = 0
    Z.card < Fintype.card ι - Nat.floor (δ * Fintype.card ι) := by
  let J := @Finset.filter ι (fun i ↦ ∃ c : C, c.val i ≠ 0) (Classical.decPred _) Finset.univ
  let Z := Finset.univ.filter fun i : ι => i ∉ J ∧ ∀ j, u j i = 0
  change Z.card < Fintype.card ι - Nat.floor (δ * Fintype.card ι)
  obtain ⟨d₀, hd₀⟩ := exists_ne (0 : C)
  have hd₀coe : d₀.val ≠ (0 : ι → A) := fun hz ↦ hd₀ (Subtype.ext hz)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hd₀coe
  have hi₀J : i₀ ∈ J := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, d₀, ?_⟩
    simpa only [Pi.zero_apply] using hi₀
  by_cases he0 : Nat.floor (δ * Fintype.card ι) = 0
  · -- With no admissible error, `Z` misses an active coordinate of a nonzero codeword.
    rw [he0, Nat.sub_zero]
    have hiZ : i₀ ∉ Z := fun h ↦ (Finset.mem_filter.mp h).2.1 hi₀J
    have hss : Z ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h ↦ hiZ (h ▸ Finset.mem_univ i₀)⟩
    simpa only [Finset.card_univ] using Finset.card_lt_card hss
  have hb : ℓ + 2 ≤ b := by
    have h2 : ℓ * 2 ≤ ℓ * (Nat.floor (δ * Fintype.card ι) + 1) :=
      Nat.mul_le_mul_left ℓ (by omega)
    omega
  have haq : a ≤ Fintype.card F := haB.le.trans (Finset.card_le_univ B)
  by_contra hZlt
  have hkZ : Fintype.card ι - Nat.floor (δ * Fintype.card ι) ≤ Z.card :=
    Nat.le_of_not_gt hZlt
  have hd₀Z : ∀ i ∈ Z, d₀.val i = 0 := by
    intro i hiZ
    by_contra hne
    exact (Finset.mem_filter.mp hiZ).2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₀, hne⟩)
  obtain ⟨c, E, hEcard, hE⟩ :=
    curve_decodable_cardinality_form C δ ℓ a b hcd u
      (fun γ : F => γ ^ (ℓ + 1) • d₀) Finset.univ
      (by
        intro γ _hγ
        rw [Code.relCloseToWord_iff_exists_agreementCols]
        refine ⟨Z, hkZ, ?_⟩
        intro i
        have hval : i ∈ Z →
            (∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j) i = (γ ^ (ℓ + 1) • d₀ : C).val i := by
          intro hiZ
          have hu := (Finset.mem_filter.mp hiZ).2.2
          rw [curve_apply]
          simp only [hu, smul_zero, Finset.sum_const_zero, Submodule.coe_smul, Pi.smul_apply,
            hd₀Z i hiZ]
        exact ⟨hval, fun hne hiZ => hne (hval hiZ)⟩)
      (by simpa only [Finset.card_univ] using haq)
  have hcount : E.card ≤ ℓ + 1 := by
    apply card_le_of_curve_roots E (ℓ + 1)
      (Fin.snoc (fun j : Fin (ℓ + 1) => -(c j).val i₀) (d₀.val i₀))
      ⟨Fin.last _, by simpa only [Fin.snoc_last, Pi.zero_apply] using hi₀⟩
    intro γ hγ
    have hal := congrFun (hE γ hγ).2 i₀
    simp only [Submodule.coe_smul, Pi.smul_apply, Finset.sum_apply] at hal
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, smul_neg,
      Finset.sum_neg_distrib, hal, neg_add_cancel]
  omega

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
open scoped NNReal ProbabilityTheory in
/-- At most `a` bad challenges for a nonzero code. -/
private theorem curve_nontrivial_bad_set_card_le_a
    (C : ModuleCode ι F A) [Nontrivial C] (δ : ℝ≥0) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ)
    (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hnq : Fintype.card ι < Fintype.card F ∨ ℓ * Fintype.card ι + 1 ≤ b)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (u : Fin (ℓ + 1) → ι → A) (B : Finset F)
    (w : ∀ γ : {γ : F // γ ∈ B}, CurveMCABadWitness C δ ℓ γ.val u) :
    B.card ≤ a := by
  classical
  by_contra hle
  have haB : a < B.card := Nat.lt_of_not_ge hle
  let J := @Finset.filter ι (fun i ↦ ∃ c : C, c.val i ≠ 0) (Classical.decPred _) Finset.univ
  have hJle : J.card ≤ Fintype.card ι := by
    simpa only [J] using Finset.card_le_univ J
  have haq : a ≤ Fintype.card F := haB.le.trans (Finset.card_le_univ B)
  have hnq' : Fintype.card ι < Fintype.card F := by
    rcases hnq with h | h
    · exact h
    · have hbq := curve_decodable_output_card_le_field_card C δ ℓ a b hcd haq
      have hn : Fintype.card ι ≤ ℓ * Fintype.card ι := Nat.le_mul_of_pos_left _ hℓ
      omega
  have hJcard : J.card < Fintype.card F := by omega
  have hactive : ∀ i ∈ J, ∃ c : C, c.val i ≠ 0 := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hvanish : ∀ i, i ∉ J → ∀ c : C, c.val i = 0 := by
    intro i hi c
    by_contra hci
    apply hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, hci⟩⟩
  obtain ⟨d, hd⟩ := exists_codeword_nonzero_on_active C J hactive hJcard
  have hZcard : (Finset.univ.filter fun i : ι =>
      i ∉ J ∧ ∀ j, u j i = 0).card <
        Fintype.card ι - Nat.floor (δ * Fintype.card ι) := by
    simpa only [J] using
      (curve_active_outside_common_zero_card_lt C δ ℓ hℓ a b hbe hcd u B haB)
  obtain ⟨U, hUbad, hUclose, hUavoid⟩ :=
    exists_curated_curve_codeword_family C δ ℓ u B w J d hd hJcard
  obtain ⟨c, E, hEcard, hE⟩ :=
    curve_decodable_cardinality_form C δ ℓ a b hcd u U B hUclose haB.le
  let G : F → Finset ι := fun γ ↦ Finset.univ.filter fun i : ι ↦
    ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • u j i = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (c j).val i
  have hG : ∀ γ ∈ E, Fintype.card ι - Nat.floor (δ * Fintype.card ι) ≤ (G γ).card := by
    intro γ hγ
    have hdata := hE γ hγ
    have hclose := hdata.1
    rw [Code.relCloseToWord_iff_exists_agreementCols] at hclose
    obtain ⟨S, hScard, hSagree⟩ := hclose
    refine hScard.trans (Finset.card_le_card fun i hiS ↦ ?_)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hi := (hSagree i).1 hiS
    rw [hdata.2, curve_apply, curve_apply] at hi
    exact hi
  have hmis : ∀ γ ∈ E, ∃ i ∈ G γ, ∃ j, u j i ≠ (c j).val i := by
    intro γ hγ
    have hdata := hE γ hγ
    have halign : U γ = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • c j := by
      apply Subtype.ext
      rw [hdata.2]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    obtain ⟨i, hroot, hm⟩ :=
      decoded_curve_challenge_exists_collision_mismatch C δ ℓ u B w J hvanish hZcard
        U hUbad hUavoid c γ hdata.1 halign
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot⟩, hm⟩
  have hcount := card_le_mul_add_one_of_curve_mismatch ℓ E u (fun j => (c j).val)
    (Nat.floor (δ * Fintype.card ι)) G hG
    (fun γ _ i hi ↦ (Finset.mem_filter.mp hi).2) hmis
  omega

/-! ### The zero code -/

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] [DecidableEq F]
  [Fintype A] in
/-- A degree-`ℓ` curve whose zero sets have at least `n - e` coordinates exactly at the `s`
prescribed challenges `emb t`, when `s ≤ ℓ (e + 1)` and `e < n`.

It vanishes on `n - e - 1` fixed coordinates. Each of the other `e + 1` coordinates is
`∏ (γ - emb t) • x` over a block of at most `ℓ` indices `t`, so every prescribed challenge is a root
at exactly one further coordinate and every other challenge at none. -/
private theorem exists_curve_zero_set_eq (ℓ : ℕ) (hℓ : 0 < ℓ) (e : ℕ)
    (he : e < Fintype.card ι) (s : ℕ) (hs : s ≤ ℓ * (e + 1)) (emb : Fin s ↪ F)
    (x : A) (hx : x ≠ 0) :
    ∃ v : Fin (ℓ + 1) → ι → A, ∀ β : F,
      Fintype.card ι - e ≤
          (Finset.univ.filter fun i : ι => ∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j i = 0).card ↔
        β ∈ Finset.univ.map emb := by
  classical
  obtain ⟨P, -, hPcard⟩ := Finset.exists_subset_card_eq
    (show Fintype.card ι - e - 1 ≤ (Finset.univ : Finset ι).card by
      simp only [Finset.card_univ]; omega)
  let Q : Finset ι := Pᶜ
  have hQcard : Q.card = e + 1 := by
    simp only [Q, Finset.card_compl, hPcard]
    omega
  let τ : {i // i ∈ Q} ≃ Fin Q.card := Q.equivFin
  -- the block of indices assigned to the `m`-th coordinate of `Q`
  let R : ℕ → Finset (Fin s) := fun m => Finset.univ.filter fun t => (t : ℕ) / ℓ = m
  let p : ℕ → Polynomial F := fun m => ∏ t ∈ R m, (Polynomial.X - Polynomial.C (emb t))
  have hRcard : ∀ m, (R m).card ≤ ℓ := by
    intro m
    have hmaps : Set.MapsTo (fun t : Fin s => (t : ℕ)) (R m) (Finset.Ico (m * ℓ) (m * ℓ + ℓ)) := by
      intro t ht
      rw [Finset.mem_coe] at ht
      have htm : (t : ℕ) / ℓ = m := (Finset.mem_filter.mp ht).2
      simp only [Finset.coe_Ico, Set.mem_Ico]
      constructor
      · rw [← htm]
        exact Nat.div_mul_le_self _ _
      · rw [← htm]
        exact Nat.lt_div_mul_add hℓ
    have h := Finset.card_le_card_of_injOn (fun t : Fin s => (t : ℕ)) hmaps
      (fun a _ b _ hab => Fin.ext hab)
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using h
  have hpdeg : ∀ m, (p m).natDegree < ℓ + 1 := by
    intro m
    have h := Polynomial.natDegree_prod_le (s := R m)
      (f := fun t => Polynomial.X - Polynomial.C (emb t))
    beta_reduce at h
    have h1 : ∀ t ∈ R m, (Polynomial.X - Polynomial.C (emb t)).natDegree ≤ 1 :=
      fun t _ => Polynomial.natDegree_X_sub_C_le _
    have h2 := Finset.sum_le_sum h1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
    have h3 := hRcard m
    simp only [p]
    omega
  have hpeval : ∀ m β, (p m).eval β = 0 ↔ ∃ t ∈ R m, β = emb t := by
    intro m β
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
  let v : Fin (ℓ + 1) → ι → A := fun j i =>
    if h : i ∈ Q then ((p (τ ⟨i, h⟩ : ℕ)).coeff j) • x else 0
  have hvQ : ∀ (β : F) (i : ι) (h : i ∈ Q),
      ∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j i = ((p (τ ⟨i, h⟩ : ℕ)).eval β) • x := by
    intro β i h
    simp only [v, h, ↓reduceDIte, smul_smul]
    rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range' (hpdeg _),
      ← Fin.sum_univ_eq_sum_range (fun j => (p (τ ⟨i, h⟩ : ℕ)).coeff j * β ^ j)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hvP : ∀ (β : F) (i : ι), i ∉ Q → ∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j i = 0 := by
    intro β i h
    simp only [v, h, ↓reduceDIte, smul_zero, Finset.sum_const_zero]
  refine ⟨v, fun β => ?_⟩
  let Zero := Finset.univ.filter fun i : ι => ∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j i = 0
  change Fintype.card ι - e ≤ Zero.card ↔ β ∈ Finset.univ.map emb
  have hPZero : P ⊆ Zero := by
    intro i hiP
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP β i ?_⟩
    simp only [Q, Finset.mem_compl, not_not]
    exact hiP
  have hQzero : ∀ (i : ι) (h : i ∈ Q), i ∈ Zero →
      ∃ t ∈ R (τ ⟨i, h⟩ : ℕ), β = emb t := by
    intro i h hiZero
    have hz := (Finset.mem_filter.mp hiZero).2
    rw [hvQ β i h] at hz
    exact (hpeval _ β).mp ((smul_eq_zero.mp hz).resolve_right hx)
  constructor
  · intro hk
    by_contra hβ
    have hsub : Zero ⊆ P := by
      intro i hiZero
      by_contra hiP
      have hiQ : i ∈ Q := Finset.mem_compl.mpr hiP
      obtain ⟨t, _, hβt⟩ := hQzero i hiQ hiZero
      exact hβ (hβt ▸ Finset.mem_map_of_mem emb (Finset.mem_univ t))
    have hcard := Finset.card_le_card hsub
    omega
  · intro hβ
    obtain ⟨t, -, hβt⟩ := Finset.mem_map.mp hβ
    have htlt : (t : ℕ) / ℓ < Q.card := by
      rw [hQcard, Nat.div_lt_iff_lt_mul hℓ]
      calc (t : ℕ) < ℓ * (e + 1) := lt_of_lt_of_le t.isLt hs
        _ = (e + 1) * ℓ := Nat.mul_comm _ _
    let q : {i // i ∈ Q} := τ.symm ⟨(t : ℕ) / ℓ, htlt⟩
    have hqZero : q.val ∈ Zero := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hvQ β q.val q.property]
      have hτ : τ ⟨q.val, q.property⟩ = ⟨(t : ℕ) / ℓ, htlt⟩ := by
        simp only [q, Subtype.coe_eta, Equiv.apply_symm_apply]
      rw [hτ]
      have hroot : (p ((t : ℕ) / ℓ)).eval β = 0 :=
        (hpeval _ _).mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hβt.symm⟩
      simp only [hroot, zero_smul]
    have hqP : q.val ∉ P := Finset.mem_compl.mp q.property
    have hins : insert q.val P ⊆ Zero := by
      intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | hiP
      · exact hqZero
      · exact hPZero hiP
    have hcard := Finset.card_le_card hins
    rw [Finset.card_insert_of_notMem hqP, hPcard] at hcard
    omega

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
open scoped NNReal ProbabilityTheory in
/-- At most `a` bad challenges for the zero code: they number at most `ℓ (⌊δ n⌋ + 1)`, and a
synthetic curve close to `0` at exactly `a` challenges rules out `a < ℓ (⌊δ n⌋ + 1)`. -/
private theorem curve_subsingleton_bad_set_card_le_a
    (C : ModuleCode ι F A) [Subsingleton C] (δ : ℝ≥0) (hδlt : δ < 1) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (a b : ℕ) (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (u : Fin (ℓ + 1) → ι → A) (B : Finset F)
    (w : ∀ γ : {γ : F // γ ∈ B}, CurveMCABadWitness C δ ℓ γ.val u) :
    B.card ≤ a := by
  classical
  set e := Nat.floor (δ * Fintype.card ι) with he
  let G : F → Finset ι := fun γ ↦ if hγ : γ ∈ B then (w ⟨γ, hγ⟩).cols else ∅
  have hzeroAlign : ∀ γ (hγ : γ ∈ B),
      (w ⟨γ, hγ⟩).codeword = ∑ j : Fin (ℓ + 1), γ ^ (j : ℕ) • (fun _ : Fin (ℓ + 1) => (0 : C)) j :=
    fun _ _ => Subsingleton.elim _ _
  have hBcard : B.card ≤ ℓ * (e + 1) := by
    refine card_le_mul_add_one_of_curve_mismatch ℓ B u (fun _ => (0 : ι → A)) e G ?_ ?_ ?_
    · intro γ hγ
      simp only [G, hγ, ↓reduceDIte]
      exact (w ⟨γ, hγ⟩).card_bound
    · intro γ hγ i hi
      simp only [G, hγ, ↓reduceDIte] at hi
      have hfold := (w ⟨γ, hγ⟩).fold_agree i hi
      have hzero : (w ⟨γ, hγ⟩).codeword = 0 := Subsingleton.elim _ _
      rw [hzero] at hfold
      simpa using hfold
    · intro γ hγ
      obtain ⟨i, hi, _hroot, hm⟩ :=
        curve_bad_witness_exists_collision_mismatch C δ ℓ γ u (w ⟨γ, hγ⟩) (fun _ => 0)
          (hzeroAlign γ hγ)
      refine ⟨i, ?_, by simpa using hm⟩
      simpa only [G, hγ, ↓reduceDIte] using hi
  by_contra hle
  have haB : a < B.card := Nat.lt_of_not_ge hle
  obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le a) haB)
  obtain ⟨x, hx⟩ : ∃ x : A, x ≠ 0 := by
    obtain ⟨i, _hi, _hroot, j, hj⟩ :=
      curve_bad_witness_exists_collision_mismatch C δ ℓ γ₀ u (w ⟨γ₀, hγ₀⟩) (fun _ => 0)
        (hzeroAlign γ₀ hγ₀)
    exact ⟨u j i, by simpa using hj⟩
  have hn : e < Fintype.card ι := by
    have h := card_sub_floor_pos_of_lt_one (Fintype.card_pos (α := ι)) δ hδlt
    rw [← he] at h
    omega
  have haF : a ≤ Fintype.card F := haB.le.trans (Finset.card_le_univ B)
  let emb : Fin a ↪ F :=
    (Fin.castLEEmb haF).trans (Fintype.equivFin F).symm.toEmbedding
  obtain ⟨v, hv⟩ := exists_curve_zero_set_eq ℓ hℓ e hn a (by omega) emb x hx
  let S : Finset F := Finset.univ.map emb
  have hclose : ∀ β, δᵣ(∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j, (0 : ι → A)) ≤ δ ↔ β ∈ S := by
    intro β
    rw [Code.relCloseToWord_iff_exists_agreementCols]
    constructor
    · rintro ⟨T, hT, hTagree⟩
      apply (hv β).mp
      refine hT.trans (Finset.card_le_card fun i hiT => ?_)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h := (hTagree i).1 hiT
      rw [curve_apply] at h
      exact h
    · intro hβ
      refine ⟨Finset.univ.filter fun i : ι => ∑ j : Fin (ℓ + 1), β ^ (j : ℕ) • v j i = 0,
        (hv β).mpr hβ, ?_⟩
      intro i
      constructor
      · intro hi
        rw [curve_apply]
        exact (Finset.mem_filter.mp hi).2
      · intro hne hi
        rw [curve_apply] at hne
        exact hne (Finset.mem_filter.mp hi).2
  let z : C := 0
  obtain ⟨c, E, hEcard, hE⟩ :=
    curve_decodable_cardinality_form C δ ℓ a b hcd v (fun _ => z) S
      (fun γ hγ => by simpa only [z, Submodule.coe_zero] using (hclose γ).mpr hγ)
      (by simp [S])
  have hES : E ⊆ S := by
    intro γ hγ
    apply (hclose γ).mp
    simpa only [z, Submodule.coe_zero] using (hE γ hγ).1
  have hcardES : E.card ≤ S.card := Finset.card_le_card hES
  have hS : S.card = a := by simp [S]
  omega

/-! ### MCA from curve decodability -/

open scoped NNReal ProbabilityTheory in
omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
open Classical in
private theorem curve_fixed_stack_bad_set_card_le_a
    (C : ModuleCode ι F A) (δ : ℝ≥0) (hδlt : δ < 1) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ)
    (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hnq : Fintype.card ι < Fintype.card F ∨ ℓ * Fintype.card ι + 1 ≤ b)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b)
    (u : Fin (ℓ + 1) → ι → A) :
    (Finset.univ.filter fun γ : F =>
      IsMCA (univariatePowersGenerator F ℓ) C γ u (δ : ℝ)).card ≤ a := by
  let B := Finset.univ.filter fun γ : F =>
    IsMCA (univariatePowersGenerator F ℓ) C γ u (δ : ℝ)
  let w : ∀ γ : {γ : F // γ ∈ B}, CurveMCABadWitness C δ ℓ γ.val u :=
    fun γ => Classical.choice
      (is_mca_curve_bad_witness_nonempty C δ hδlt.le ℓ γ.val u
        (Finset.mem_filter.mp γ.property).2)
  change B.card ≤ a
  cases subsingleton_or_nontrivial C with
  | inl hsub =>
      let : Subsingleton C := hsub
      exact curve_subsingleton_bad_set_card_le_a C δ hδlt ℓ hℓ a b hbe hcd u B w
  | inr hnon =>
      let : Nontrivial C := hnon
      exact curve_nontrivial_bad_set_card_le_a C δ ℓ hℓ a b hbe hnq hcd u B w

open scoped NNReal ProbabilityTheory in
omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
open Classical in
private theorem curve_mcaError_le_of_card
    (C : ModuleCode ι F A) (δ : ℝ≥0) (hδlt : δ < 1) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ)
    (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hnq : Fintype.card ι < Fintype.card F ∨ ℓ * Fintype.card ι + 1 ≤ b)
    (hcd : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b) :
    mcaError (univariatePowersGenerator F ℓ) C (δ : ℝ)
        ≤ (a : ENNReal) / (Fintype.card F : ENNReal) := by
  unfold mcaError
  refine iSup_le fun u => ?_
  rw [SampleableType.prEvent_uniformSample]
  apply ENNReal.div_le_div_right
  exact_mod_cast (curve_fixed_stack_bad_set_card_le_a C δ hδlt ℓ hℓ a b hbe hnq hcd u)

open scoped NNReal ProbabilityTheory in
omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- If `C` is `(ℓ, δ, a, ℓ n + 1)`-curve-decodable, then its MCA error
for the degree-`ℓ` powers generator is at most `a / |F|`:

  `IsCurveDecodable ℓ C δ a (ℓ n + 1) → mcaError(univariatePowersGenerator F ℓ, C, δ) ≤ a / |F|`

where `n = |ι|`, `1 ≤ ℓ` and `δ < 1`. -/
theorem IsCurveDecodable.mcaError_le
    (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a : ℕ)
    (hδ_lt : δ < 1)
    (h : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a
      (ℓ * Fintype.card ι + 1)) :
    mcaError (univariatePowersGenerator F ℓ) C (δ : ℝ)
        ≤ (a : ENNReal) / (Fintype.card F : ENNReal) := by
  have hpos := card_sub_floor_pos_of_lt_one (Fintype.card_pos (α := ι)) δ hδ_lt
  have hle : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) ≤ ℓ * Fintype.card ι :=
    Nat.mul_le_mul_left ℓ (by omega)
  exact curve_mcaError_le_of_card C δ hδ_lt ℓ hℓ a _ (by omega) (Or.inr le_rfl) h

open scoped NNReal ProbabilityTheory in
omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- **MCA from curve decodability with `ℓ (⌊δ n⌋ + 1) + 1` aligned challenges.** If `C` is
`(ℓ, δ, a, b)`-curve-decodable with `b ≥ ℓ (⌊δ n⌋ + 1) + 1` and `n < |F|`, then

  `mcaError(univariatePowersGenerator F ℓ, C, δ) ≤ a / |F|`,

where `n = |ι|`, `1 ≤ ℓ` and `δ < 1`. The threshold `ℓ (⌊δ n⌋ + 1) + 1` is at most
`⌊ℓ δ n + ℓ⌋ + 1`; the module docstring compares this with the published statement.
For `ℓ = 1` this is `IsLineDecodable.mcaError_le_of_floor_add_two`. -/
theorem IsCurveDecodable.mcaError_le_of_mul_floor_add_one
    (C : ModuleCode ι F A) (δ : ℝ≥0) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a b : ℕ)
    (hδ_lt : δ < 1)
    (hbe : ℓ * (Nat.floor (δ * Fintype.card ι) + 1) + 1 ≤ b)
    (hnq : Fintype.card ι < Fintype.card F)
    (h : IsCurveDecodable (F := F) ℓ ((C : Set (ι → A))) δ a b) :
    mcaError (univariatePowersGenerator F ℓ) C (δ : ℝ)
        ≤ (a : ENNReal) / (Fintype.card F : ENNReal) :=
  curve_mcaError_le_of_card C δ hδ_lt ℓ hℓ a b hbe (Or.inl hnq) h

end

end CodingTheory
