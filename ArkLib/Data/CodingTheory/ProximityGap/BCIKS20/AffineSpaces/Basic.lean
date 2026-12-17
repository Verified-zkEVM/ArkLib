/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Katerina Hristova, František Silváši, Julian Sutherland,
         Ilia Vlasov, Chung Thai Nguyen
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.AffineLines.Main
public import Mathlib.LinearAlgebra.Dimension.Free
public import ArkLib.Data.CodingTheory.GuruswamiSudan
public import ArkLib.Data.CodingTheory.ProximityGap.Basic
public import ArkLib.Data.CodingTheory.DivergenceOfSets
public import ArkLib.Data.CodingTheory.ReedSolomon
public import ArkLib.Data.Polynomial.Trivariate
public import ArkLib.Data.CodingTheory.Basic.DecodingRadius
import VCVio.ProgramLogic.Unary.HoareTriple

/-!
# Foundations for affine-space proximity bounds

This module contains the BCIKS20 Section 6 averaging argument, the finite representation of
affine spaces, scaling invariance, and the theorem that upgrades random-line proximity to
proximity of every element in the affine space. Bucketing and the core result remain in
`BCIKS20.AffineSpaces`.
-/

@[expose] public section

namespace ProximityGap

open NNReal Finset Function ProbabilityTheory ReedSolomon Code MeasureTheory
open scoped BigOperators LinearCode ProbabilityTheory
open Probability

section BCIKS20ProximityGapSection6

open scoped ReedSolomon

variable {l : ℕ} [NeZero l]
variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {F : Type} [Field F] [Fintype F] [SampleableType F] [DecidableEq F]

/-- Generalisation of `Code.jointAgreement.relDistFromCode_le` from the words of a stack to their
linear span, over a submodule code. If a stack `W : Fin k → ι → F` jointly agrees with a submodule
`C ⊆ ι → F`, then every element of the linear span of the stack is `δ`-close to `C`. The case
`x = W i` (choose coefficients `c` to be the i-th basis vector) is
`Code.jointAgreement.relDistFromCode_le`, which holds for any code `C`.

The proof bounds the linear combination against the matching linear combination of the agreement
witnesses: on each agreement column `j ∈ S`, `v i j = W i j` for every `i`, so `∑ cᵢ • vᵢ` and
`∑ cᵢ • Wᵢ` agree on `S`; `v'` is a codeword by submodule closure; lift via
`relCloseToCode_iff_relCloseToCodeword_of_minDist`. -/
theorem jointAgreement_implies_linSpan_proximity {ι : Type} [Fintype ι] [Nonempty ι]
    {F : Type} [Field F] [DecidableEq F] {k : ℕ}
    (C : Submodule F (ι → F)) {δ : ℝ≥0} {W : Fin k → ι → F}
    (h : jointAgreement (C := (C : Set (ι → F))) (δ := δ) (W := W)) :
    ∀ x ∈ Submodule.span F (Set.range W), δᵣ(x, (C : Set (ι → F))) ≤ δ := by
  rcases h with ⟨S, hS_card, v, hv⟩
  intro x hx
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  rcases hx with ⟨c, rfl⟩
  set v' : ι → F := ∑ i : Fin k, c i • v i with hv'_def
  have hv'_mem : v' ∈ C := by
    refine Submodule.sum_mem C (fun i _ => ?_)
    exact Submodule.smul_mem C (c i) (hv i).1
  have hagree : ∀ j ∈ S, (∑ i, c i • v i) j = (∑ i, c i • W i) j := by
    intro j hj
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h_j_in_filter : j ∈ Finset.filter (fun j => v i j = W i j) Finset.univ :=
      (hv i).2 hj
    have : v i j = W i j := by simpa [Finset.mem_filter] using h_j_in_filter
    rw [this]
  have hdist : δᵣ(∑ i, c i • W i, v') ≤ δ := by
    rw [Code.relCloseToWord_iff_exists_agreementCols
      (u := ∑ i, c i • W i) (v := v') (δ := δ)]
    refine ⟨S, ?_, ?_⟩
    · have hS' : (1 - δ) * (Fintype.card ι : ℝ≥0) ≤ (S.card : ℝ≥0) := by
        simpa [ge_iff_le, mul_comm, mul_left_comm, mul_assoc] using hS_card
      exact (Code.relDist_floor_bound_iff_complement_bound (n := Fintype.card ι)
        (upperBound := S.card) (δ := δ)).2 hS'
    · intro j
      constructor
      · intro hj
        exact (hagree j hj).symm
      · intro hj_ne hj
        exact hj_ne (hagree j hj).symm
  exact
    (Code.relCloseToCode_iff_relCloseToCodeword_of_minDist
      (u := ∑ i, c i • W i) (C := (C : Set (ι → F))) (δ := δ)).2
      ⟨v', hv'_mem, hdist⟩

theorem prob_uniform_shift_invariant {ι : Type} [Fintype ι]
    {F : Type} [Field F] [DecidableEq F]
    {U : Finset (ι → F)} [Nonempty U]
    (dir : ι → F)
    (hshift : ∀ a ∈ (U : Finset (ι → F)), ∀ z : F, a + z • dir ∈ (U : Finset (ι → F)))
    {V : Set (ι → F)} {δ : ℝ≥0} :
    ∀ z : F,
      Pr{let a ←$ᵗ U}[δᵣ(a.val + z • dir, V) ≤ δ] =
        Pr{let a ←$ᵗ U}[δᵣ(a.val, V) ≤ δ] := by
  intro z
  classical
  let shiftEquiv : (U : Type) ≃ (U : Type) :=
    { toFun := fun a => ⟨a.val + z • dir, hshift a.val a.property z⟩
      invFun := fun a => ⟨a.val + (-z) • dir, hshift a.val a.property (-z)⟩
      left_inv := by
        intro a
        apply Subtype.ext
        ext i
        simp [add_left_comm, add_comm]
      right_inv := by
        intro a
        apply Subtype.ext
        ext i
        simp [add_comm] }
  simpa [shiftEquiv] using
    (SampleableType.prEvent_uniformSample_equiv
      (α := (U : Type)) (β := (U : Type)) (e := shiftEquiv)
      (p := fun a : (U : Type) => δᵣ(a.val, V) ≤ δ))

open OracleComp.ProgramLogic in
theorem exists_basepoint_with_large_line_prob_aux {ι : Type} [Fintype ι]
    {F : Type} [Field F] [SampleableType F] [DecidableEq F]
    {U : Finset (ι → F)} [Nonempty U]
    (dir : ι → F)
    (hshift : ∀ a ∈ (U : Finset (ι → F)), ∀ z : F, a + z • dir ∈ (U : Finset (ι → F)))
    {V : Set (ι → F)} {δ ε : ℝ≥0} :
    Pr{let u ←$ᵗ U}[δᵣ(u.val, V) ≤ δ] > ε →
      ∃ a : U, Pr{let z ←$ᵗ F}[δᵣ(a.val + z • dir, V) ≤ δ] > ε  := by
  intro hprob
  classical
  by_contra! hno
  have hshiftProb := prob_uniform_shift_invariant (dir := dir) (hshift := hshift) (V := V) (δ := δ)
  have exchanged := OracleComp.prEvent_bind_map_swap ($ᵗ U) ($ᵗ F) fun a z =>
    δᵣ(a.val + z • dir, V) ≤ δ
  simp only [prEvent_eq_wp, wp_bind, wp_map, Function.comp_def] at exchanged hshiftProb hprob hno
  simp_rw [hshiftProb, wp_const] at exchanged
  exact hprob.not_ge (exchanged ▸ wp_le_const_of_support _ fun a _ => hno a)

theorem exists_basepoint_with_large_line_prob {ι : Type} [Fintype ι]
    {F : Type} [Field F] [SampleableType F] [DecidableEq F]
    {U'_sub : Submodule F (ι → F)} {u0 dir : ι → F} (hdir : dir ∈ U'_sub)
    {V : Set (ι → F)} {δ ε : ℝ≥0} :
    letI U' : Finset (ι → F) := (U'_sub : Set (ι → F)).toFinset
    letI U : Finset (ι → F) := U'.image (fun x => u0 + x)
    haveI : Nonempty U := by
      classical
      apply Finset.Nonempty.to_subtype
      refine ⟨u0, ?_⟩
      refine Finset.mem_image.2 ?_
      refine ⟨0, ?_, by simp⟩
      change (0 : ι → F) ∈ ((U'_sub : Set (ι → F)).toFinset)
      rw [Set.mem_toFinset]
      exact U'_sub.zero_mem
    Pr{let u ←$ᵗ U}[δᵣ(u.val, V) ≤ δ] > ε →
      ∃ a : U, Pr{let z ←$ᵗ F}[δᵣ(a.val + z • dir, V) ≤ δ] > ε := by
  classical
  let U' : Finset (ι → F) := (U'_sub : Set (ι → F)).toFinset
  let U : Finset (ι → F) := U'.image (fun x => u0 + x)
  have : Nonempty U := by
    classical
    apply Finset.Nonempty.to_subtype
    refine ⟨u0, ?_⟩
    refine Finset.mem_image.2 ?_
    refine ⟨0, ?_, by simp⟩
    change (0 : ι → F) ∈ ((U'_sub : Set (ι → F)).toFinset)
    rw [Set.mem_toFinset]
    exact U'_sub.zero_mem
  intro hprob
  have hshift : ∀ a ∈ (U : Finset (ι → F)), ∀ z : F, a + z • dir ∈ (U : Finset (ι → F)) := by
    intro a ha z
    rcases Finset.mem_image.1 ha with ⟨x, hxU', rfl⟩
    refine Finset.mem_image.2 ?_
    refine ⟨x + z • dir, ?_, ?_⟩
    · have hxsub : x ∈ U'_sub := by
        simpa [U', Set.mem_toFinset] using hxU'
      have hxzsub : x + z • dir ∈ U'_sub := by
        exact U'_sub.add_mem hxsub (U'_sub.smul_mem z hdir)
      simpa [U', Set.mem_toFinset] using hxzsub
    · simp [add_assoc]
  have :=
    exists_basepoint_with_large_line_prob_aux (U := U) (dir := dir) hshift
      (V := V) (δ := δ) (ε := ε)
  simpa [U, U'] using (this (by simpa [U, U'] using hprob))

omit [NeZero l] in
theorem average_proximity_implies_proximity_of_linear_subspace
    {u : Fin (l + 2) → ι → F} {k : ℕ} {domain : ι ↪ F} {δ : ℝ≥0}
    (hδ : δ ∈ Set.Ioo 0 (1 - ReedSolomon.sqrtRate (k + 1) domain)) :
    letI U'_submodule : Submodule F (ι → F) :=
      Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F))
    letI U' : Finset (ι → F) := (U'_submodule : Set (ι → F)).toFinset
    letI U : Finset (ι → F) := U'.image (fun x => u 0 + x)
    haveI : Nonempty U := by
      classical
      apply Finset.Nonempty.to_subtype
      refine ⟨u 0, ?_⟩
      refine Finset.mem_image.2 ?_
      refine ⟨0, ?_, by simp⟩
      change (0 : ι → F) ∈ ((U'_submodule : Set (ι → F)).toFinset)
      rw [Set.mem_toFinset]
      exact U'_submodule.zero_mem
    letI ε : ℝ≥0 := ProximityGap.errorBound δ (k + 1) domain
    letI V := ReedSolomon.code domain (k + 1)
    Pr{let u ←$ᵗ U}[δᵣ(u.val, V) ≤ δ] > ε → ∀ u' ∈ U', δᵣ(u', V) ≤ δ := by
  classical
  intro hprob u' hu'
  have hu'_sub :
      u' ∈ (Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F)) :
        Submodule F (ι → F)) := by
    simpa [Set.mem_toFinset] using hu'
  rcases
      (exists_basepoint_with_large_line_prob
        (ι := ι) (F := F)
        (U'_sub :=
          (Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F)) :
            Submodule F (ι → F)))
        (u0 := u 0) (dir := u') (hdir := hu'_sub)
        (V := ReedSolomon.code domain (k + 1))
        (δ := δ) (ε := ProximityGap.errorBound δ (k + 1) domain)
        hprob)
    with ⟨a, hline⟩
  have hCA :
      δ_ε_correlatedAgreementAffineLines (A := F) (F := F) (ι := ι)
        (C := ReedSolomon.code domain (k + 1)) (δ := δ)
        (ε := ProximityGap.errorBound δ (k + 1) domain) :=
    RS_correlatedAgreement_affineLines (ι := ι) (F := F) (deg := k + 1) (domain := domain)
      (δ := δ) (by omega) hδ.2
  have hJA :
      jointAgreement (C := ReedSolomon.code domain (k + 1)) (δ := δ)
        (W := Code.finMapTwoWords a.val u') := by
    apply hCA
    change Pr{let z ← $ᵗ F}[
      δᵣ(a.val + z • u', ReedSolomon.code domain (k + 1)) ≤ δ] > _
    exact hline
  exact hJA.relDistFromCode_le 1

end BCIKS20ProximityGapSection6

section AffineFinsetBridge

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [SampleableType F] [DecidableEq F]

/- The two bridge declarations below are shared with the bucketing module. -/
namespace AffineSpacesInternal

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] in
/-- The AffineSubspace and Finset.image representations of an affine subspace
have the same membership. -/
theorem affine_mem_iff_finset_mem [Finite F] {k : ℕ}
    (u0 : ι → F) (dirs : Fin k → ι → F) (x : ι → F) :
    x ∈ (Affine.affineSubspaceAtOrigin (F := F) u0 dirs : Set (ι → F)) ↔
    x ∈ (Submodule.span F (Finset.univ.image dirs : Set (ι → F)) : Set (ι → F)).toFinset.image
      (fun d => u0 + d) := by
  classical
  simp only [Affine.affineSubspaceAtOrigin,
    Finset.mem_image, Set.mem_toFinset]
  constructor
  · intro h; exact ⟨x - u0, h, by abel⟩
  · rintro ⟨a, ha, rfl⟩; simpa using ha

noncomputable abbrev affineFinset {k : ℕ}
    (u0 : ι → F) (dirs : Fin k → ι → F) : Finset (ι → F) :=
  (Submodule.span F (Finset.univ.image dirs : Set (ι → F)) : Set (ι → F)).toFinset.image
    (fun d => u0 + d)

end AffineSpacesInternal

open AffineSpacesInternal

private noncomputable def affineFinsetEquiv {k : ℕ}
    (u0 : ι → F) (dirs : Fin k → ι → F) :
    (Affine.affineSubspaceAtOrigin (F := F) u0 dirs) ≃ (affineFinset u0 dirs) :=
  Equiv.subtypeEquiv (Equiv.refl _) (affine_mem_iff_finset_mem u0 dirs)

omit [Nonempty ι] [DecidableEq ι] [SampleableType F] in
theorem affine_finset_card_eq {k : ℕ}
    (u0 : ι → F) (dirs : Fin k → ι → F) :
    (affineFinset u0 dirs).card =
    Fintype.card F ^
      Module.finrank F ↥(Submodule.span F (Finset.univ.image dirs : Set (ι → F))) := by
  let S := (Submodule.span F (Finset.univ.image dirs : Set (ι → F)) : Set (ι → F)).toFinset
  have h1 : (affineFinset u0 dirs).card = S.card :=
    Finset.card_image_of_injective S (add_right_injective u0)
  rw [h1, Set.toFinset_card]
  exact Module.card_eq_pow_finrank

omit [Nonempty ι] in
/-- The coefficient-parameterised probability equals the subtype probability.
The map `r ↦ u₀ + ∑ rᵢ • dᵢ` has constant-cardinality fibers (cosets of the
kernel of the linear part), so pushforward of uniform gives uniform. -/
theorem prob_coeff_eq_prob_affine {k : ℕ}
    (u0 : ι → F) (dirs : Fin k → ι → F)
    (P : (ι → F) → Prop) :
    Pr{let r ← $ᵗ (Fin k → F)}[P (u0 + ∑ i : Fin k, r i • dirs i)] =
    Pr{let y ← $ᵗ (Affine.affineSubspaceAtOrigin (F := F) u0 dirs)}[P ↑y] := by
  classical
  -- Reduce both sides to cardinality fractions via SampleableType.prEvent_uniformSample.
  rw [SampleableType.prEvent_uniformSample (fun r : Fin k → F => P (u0 + ∑ i, r i • dirs i))]
  rw [SampleableType.prEvent_uniformSample
    (fun y : ↥(Affine.affineSubspaceAtOrigin (F := F) u0 dirs) => P ↑y)]
  -- Define the map g : (Fin k → F) → affineSubspaceAtOrigin
  set A := Affine.affineSubspaceAtOrigin (F := F) u0 dirs with hA_def
  have hg_mem : ∀ r : Fin k → F, u0 + ∑ i, r i • dirs i ∈ A := fun r =>
    (Affine.mem_affineSubspaceFrom_iff (F := F) u0 dirs _).mpr ⟨r, rfl⟩
  let g : (Fin k → F) → A := fun r => ⟨u0 + ∑ i, r i • dirs i, hg_mem r⟩
  -- Key: g r₁ = g r₂ ↔ linear parts equal
  have hg_eq : ∀ r₁ r₂ : Fin k → F,
      g r₁ = g r₂ ↔ ∑ i, r₁ i • dirs i = ∑ i, r₂ i • dirs i := by
    intro r₁ r₂
    constructor
    · intro h; exact add_left_cancel (congrArg Subtype.val h)
    · intro h; exact Subtype.ext (congrArg (u0 + ·) h)
  -- Auxiliary: linear part of (r - r₀)
  have hlin_sub : ∀ (r r₀ : Fin k → F),
      ∑ i, (r - r₀) i • dirs i = ∑ i, r i • dirs i - ∑ i, r₀ i • dirs i := by
    intro r r₀; simp [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  -- g is surjective
  have hg_surj : Function.Surjective g := by
    intro ⟨y, hy⟩
    obtain ⟨β, rfl⟩ := (Affine.mem_affineSubspaceFrom_iff (F := F) u0 dirs y).mp hy
    exact ⟨β, rfl⟩
  -- Fiber cardinality is constant: use translation r ↦ r - r₀ to biject fibers.
  set K := ((Finset.univ : Finset (Fin k → F)).filter (g · = g 0)).card with hK_def
  have hg_fib : ∀ b ∈ Finset.univ.image g,
      ((Finset.univ : Finset (Fin k → F)).filter (g · = b)).card = K := by
    intro b hb
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hb
    subst hr₀
    -- Bijection: fiber(g r₀) ≃ fiber(g 0) via r ↦ r - r₀
    apply Finset.card_equiv (Equiv.subRight r₀)
    intro r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
    constructor
    · intro h
      rw [hg_eq] at h ⊢; rw [hlin_sub]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      rw [h]; abel
    · intro h
      rw [hg_eq] at h ⊢; rw [hlin_sub] at h
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h
      have := sub_eq_zero.mp h; rw [this]
  -- K > 0 since fibers are nonempty
  have hK_pos : 0 < K := by
    rw [hK_def]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  -- Step 1: |Fin k → F| = K * |A|
  have hcard_eq : Fintype.card (Fin k → F) = K * Fintype.card A := by
    rw [show Fintype.card (Fin k → F) = (Finset.univ : Finset (Fin k → F)).card from rfl]
    rw [Finset.card_eq_sum_card_image g Finset.univ, Finset.sum_const_nat hg_fib,
        Finset.image_univ_of_surjective hg_surj, Finset.card_univ, mul_comm]
  -- Step 2: LHS filter = K * RHS filter
  have hfilt_eq :
      (Finset.filter (fun r : Fin k → F => P (u0 + ∑ i, r i • dirs i)) Finset.univ).card =
      K * (Finset.filter (fun y : A => P ↑y) Finset.univ).card := by
    -- Rewrite LHS as filter by g
    have hfilt_rw :
        (Finset.filter (fun r : Fin k → F => P (u0 + ∑ i, r i • dirs i)) Finset.univ) =
        (Finset.filter (fun r => P (g r).val) Finset.univ) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
    rw [hfilt_rw, Finset.card_eq_sum_card_image g _]
    -- For each b in image of the filter, inner filter card = K
    have hfib_K : ∀ b ∈ (Finset.filter (fun r => P (g r).val) Finset.univ).image g,
        ((Finset.filter (fun r => P (g r).val) Finset.univ).filter (g · = b)).card = K := by
      intro b hb
      obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.mem_image.mp hb
      have hPb : P (g r₀).val := (Finset.mem_filter.mp hr₀_mem).2
      subst hr₀_eq
      have : (Finset.filter (fun r => P (g r).val) Finset.univ).filter (g · = g r₀) =
          Finset.univ.filter (g · = g r₀) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact And.right
        · intro hr; exact ⟨by rwa [show (g r).val = (g r₀).val from congrArg Subtype.val hr], hr⟩
      rw [this]
      exact hg_fib (g r₀) (Finset.mem_image_of_mem g (Finset.mem_univ r₀))
    rw [Finset.sum_const_nat hfib_K]
    -- Show: image of {r | P(g r)} under g = {y ∈ A | P ↑y}
    have himg : (Finset.filter (fun r => P (g r).val) Finset.univ).image g =
        Finset.filter (fun y : A => P ↑y) Finset.univ := by
      ext ⟨y, hy⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hPr, hr_eq⟩
        rwa [show (g r).val = y from congrArg Subtype.val hr_eq] at hPr
      · intro hPy
        obtain ⟨r, hr⟩ := hg_surj ⟨y, hy⟩
        exact ⟨r, by rwa [show (g r).val = y from congrArg Subtype.val hr], hr⟩
    rw [himg]; ring
  -- Step 3: The probabilities are card fractions that simplify.
  simp only [hfilt_eq, hcard_eq]
  push_cast
  exact ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hK_pos.ne') (ENNReal.natCast_ne_top K)

omit [Nonempty ι] [SampleableType F] in
theorem affine_prob_eq_finset_prob {k : ℕ}
    (u0 : ι → F) (dirs : Fin k → ι → F)
    (P : (ι → F) → Prop)
    [Nonempty (affineFinset u0 dirs)] :
    Pr{let y ← $ᵗ (Affine.affineSubspaceAtOrigin (F := F) u0 dirs)}[P ↑y] =
    Pr{let y ← $ᵗ (affineFinset u0 dirs)}[P ↑y] := by
  classical
  rw [SampleableType.prEvent_uniformSample
    (fun y : ↥(Affine.affineSubspaceAtOrigin (F := F) u0 dirs) => P ↑y)]
  rw [SampleableType.prEvent_uniformSample
    (fun y : ↥(affineFinset u0 dirs) => P ↑y)]
  have hcard : Fintype.card ↥(Affine.affineSubspaceAtOrigin (F := F) u0 dirs) =
      Fintype.card ↥(affineFinset u0 dirs) :=
    Fintype.card_congr (affineFinsetEquiv u0 dirs)
  have hfilt : (Finset.filter
      (fun y : ↥(Affine.affineSubspaceAtOrigin (F := F) u0 dirs) => P ↑y)
      Finset.univ).card =
    (Finset.filter (fun y : ↥(affineFinset u0 dirs) => P ↑y) Finset.univ).card := by
    apply Finset.card_equiv (affineFinsetEquiv u0 dirs)
    intro ⟨x, hx⟩
    simp [affineFinsetEquiv, Equiv.subtypeEquiv]
  simp only [hfilt, hcard]

omit [Nonempty ι] [DecidableEq ι] [SampleableType F] in
theorem proper_affine_sub_card_le {k : ℕ}
    (dirs : Fin k → ι → F) (S : Finset (ι → F))
    (hS_aff : ∃ (m : ℕ) (u0' : ι → F) (dirs' : Fin m → ι → F),
      S = affineFinset u0' dirs' ∧
      (Submodule.span F (Finset.univ.image dirs' : Set (ι → F)) :
        Submodule F (ι → F)) <
      Submodule.span F (Finset.univ.image dirs : Set (ι → F))) :
    S.card ≤ Fintype.card F ^ (Module.finrank F
      ↥(Submodule.span F (Finset.univ.image dirs : Set (ι → F))) - 1) := by
  obtain ⟨m, u0', dirs', rfl, hlt⟩ := hS_aff
  rw [affine_finset_card_eq]
  apply Nat.pow_le_pow_right (Fintype.card_pos)
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

end AffineFinsetBridge

open AffineSpacesInternal

section ScalingInvariance

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [SampleableType F] [DecidableEq F]

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] in
/-- Hamming distance is invariant under scaling by a unit:
`hammingDist (z • u) (z • v) = hammingDist u v` for `z ≠ 0`. -/
theorem hammingDist_smul_eq {z : F} (hz : z ≠ 0) (u v : ι → F) :
    hammingDist (z • u) (z • v) = hammingDist u v := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Pi.smul_apply, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  exact not_congr (IsUnit.smul_left_cancel (IsUnit.mk0 z hz))

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] in
/-- Relative Hamming distance is invariant under scaling by a unit. -/
theorem relHammingDist_smul_eq {z : F} (hz : z ≠ 0) (u v : ι → F) :
    Code.relHammingDist (z • u) (z • v) = Code.relHammingDist u v := by
  unfold Code.relHammingDist
  rw [hammingDist_smul_eq hz]

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] in
/-- Relative distance to a submodule is invariant under scaling by a unit:
`δᵣ(z • u, V) = δᵣ(u, V)` for `z ≠ 0` and `V` a submodule.
Key step in BCIKS20 §6.3 (Step 1c). -/
theorem relDistFromCode_smul_eq (V : Submodule F (ι → F))
    {z : F} (hz : z ≠ 0) (u : ι → F) :
    δᵣ(z • u, (V : Set (ι → F))) = δᵣ(u, (V : Set (ι → F))) := by
  unfold Code.relDistFromCode
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hle⟩
    refine ⟨z⁻¹ • v, V.smul_mem z⁻¹ hv, ?_⟩
    rwa [← relHammingDist_smul_eq hz, smul_inv_smul₀ hz]
  · rintro ⟨w, hw, hle⟩
    exact ⟨z • w, V.smul_mem z hw, by rw [relHammingDist_smul_eq hz]; exact hle⟩

end ScalingInvariance

section AllClose

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [SampleableType F] [DecidableEq F]

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] in
/-- When `u₀ ∉ U'`, `span(range u) = span {u₀} ⊔ U'`. -/
private lemma spanU_eq_sup {k : ℕ} (u : Fin (k + 1) → ι → F)
    (U' : Submodule F (ι → F))
    (hU' : U' = Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F)))
    (hU'_le : U' ≤ Submodule.span F (Set.range u)) :
    Submodule.span F (Set.range u) = Submodule.span F {u 0} ⊔ U' := by
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact Submodule.mem_sup_right (hU' ▸ Submodule.subset_span
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  · exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span ⟨0, rfl⟩))) hU'_le

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] in
/-- Every element of `span(range u)` decomposes as `c • u₀ + d` with `d ∈ U'`. -/
private lemma mem_spanU_decomp {k : ℕ} (u : Fin (k + 1) → ι → F)
    (U' : Submodule F (ι → F))
    (hU' : U' = Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F)))
    (hU'_le : U' ≤ Submodule.span F (Set.range u))
    {x : ι → F} (hx : x ∈ Submodule.span F (Set.range u)) :
    ∃ c : F, ∃ d ∈ U', x = c • u 0 + d := by
  rw [spanU_eq_sup u U' hU' hU'_le, Submodule.mem_sup] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
  exact ⟨c, b, hb, rfl⟩

omit [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F]
    [DecidableEq F] in
/-- If `u₀ ∉ U'` and `a • u₀ + d₁ = b • u₀ + d₂` with `d₁ d₂ ∈ U'`, then `a = b`. -/
private lemma coset_scalar_eq {u₀ : ι → F} {U' : Submodule F (ι → F)}
    (hu0 : u₀ ∉ U') {a b : F} {d₁ d₂ : ι → F} (hd₁ : d₁ ∈ U') (hd₂ : d₂ ∈ U')
    (h : a • u₀ + d₁ = b • u₀ + d₂) : a = b := by
  by_contra hab
  apply hu0
  have h1 : (a - b) • u₀ = d₂ - d₁ := by
    rw [sub_smul]
    calc a • u₀ - b • u₀
        = (a • u₀ + d₁) - d₁ - b • u₀ := by abel
      _ = (b • u₀ + d₂) - d₁ - b • u₀ := by rw [h]
      _ = d₂ - d₁ := by abel
  rw [show u₀ = (a - b)⁻¹ • ((a - b) • u₀) from by
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul], h1]
  exact U'.smul_mem _ (U'.sub_mem hd₂ hd₁)

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] in
/-- The span of all words but the first is contained in the span of all the words. -/
private lemma span_image_tail_le_span_range {k : ℕ} (u : Fin (k + 1) → ι → F) :
    Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F)) ≤
      Submodule.span F (Set.range u) := by
  apply Submodule.span_le.mpr
  intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx
  obtain ⟨i, _, rfl⟩ := hx
  exact Submodule.subset_span ⟨i.succ, rfl⟩

omit [Nonempty ι] [DecidableEq ι] [SampleableType F] in
/-- If `u 0` is outside the span `U'` of the other words, then the span of all the words has `|F|`
times as many elements as the coset `u 0 + U'`. -/
private lemma card_span_range_eq_mul_card_affineFinset {k : ℕ} (u : Fin (k + 1) → ι → F)
    (hu0 : u 0 ∉ Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F))) :
    #((Submodule.span F (Set.range u) : Set (ι → F)).toFinset) =
      Fintype.card F * #(affineFinset (u 0) (Fin.tail u)) := by
  classical
  have hle := span_image_tail_le_span_range u
  set U'_sub := Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F))
  set spanU := Submodule.span F (Set.range u)
  have h_aff_card : #(affineFinset (u 0) (Fin.tail u)) =
      #((U'_sub : Set (ι → F)).toFinset) := by
    dsimp only [affineFinset]
    exact Finset.card_image_of_injective _ (add_right_injective (u 0))
  rw [h_aff_card, show Fintype.card F = #(Finset.univ : Finset F) from
    Finset.card_univ.symm, ← Finset.card_product]
  set prod := (Finset.univ : Finset F) ×ˢ (U'_sub : Set (ι → F)).toFinset
  suffices h : prod.image (fun p : F × (ι → F) => p.1 • u 0 + p.2) =
      (spanU : Set (ι → F)).toFinset by
    rw [← h]; apply Finset.card_image_of_injOn
    intro ⟨c₁, d₁⟩ h₁ ⟨c₂, d₂⟩ h₂ heq
    dsimp at heq
    have hd₁ : d₁ ∈ U'_sub := by
      rw [Finset.mem_coe, Finset.mem_product] at h₁
      exact Set.mem_toFinset.mp h₁.2
    have hd₂ : d₂ ∈ U'_sub := by
      rw [Finset.mem_coe, Finset.mem_product] at h₂
      exact Set.mem_toFinset.mp h₂.2
    have hc := coset_scalar_eq hu0 hd₁ hd₂ heq
    have hd : d₁ = d₂ := by rw [hc] at heq; exact add_left_cancel heq
    exact Prod.ext hc hd
  ext x; simp only [Finset.mem_image, prod, Finset.mem_product, Finset.mem_univ,
    true_and, Set.mem_toFinset]
  constructor
  · rintro ⟨⟨c, d⟩, hd, rfl⟩
    dsimp
    exact spanU.add_mem (spanU.smul_mem c (Submodule.subset_span ⟨0, rfl⟩))
      (hle hd)
  · intro hx
    obtain ⟨c, d, hd, rfl⟩ := mem_spanU_decomp u U'_sub rfl hle hx
    exact ⟨⟨c, d⟩, hd, rfl⟩

omit [Nonempty ι] [DecidableEq ι] [SampleableType F] in
/-- If `u 0` is outside the span `U'` of the other words and all of `U'` is `δ`-close to `V`, then
the span of all the words has at least `|F|` times as many `δ`-close elements as `u 0 + U'`. -/
private lemma mul_card_close_affineFinset_le {k : ℕ} (u : Fin (k + 1) → ι → F)
    (V : Submodule F (ι → F)) {δ : ℝ≥0}
    (hu0 : u 0 ∉ Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F)))
    (hdirs : ∀ d ∈ Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F)),
      δᵣ(d, (V : Set (ι → F))) ≤ δ) :
    Fintype.card F *
        #{x ∈ affineFinset (u 0) (Fin.tail u) | δᵣ(x, (V : Set (ι → F))) ≤ δ} ≤
      #{x ∈ (Submodule.span F (Set.range u) : Set (ι → F)).toFinset |
        δᵣ(x, (V : Set (ι → F))) ≤ δ} := by
  classical
  have hle := span_image_tail_le_span_range u
  set U'_sub := Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F))
  set spanU := Submodule.span F (Set.range u)
  have haff_decomp : ∀ x ∈ affineFinset (u 0) (Fin.tail u), ∃ d ∈ U'_sub, x = u 0 + d := by
    intro x hx
    simp only [affineFinset, Finset.mem_image, Set.mem_toFinset] at hx
    obtain ⟨d, hd, rfl⟩ := hx; exact ⟨d, hd, rfl⟩
  rw [show Fintype.card F = #(Finset.univ : Finset F) from Finset.card_univ.symm,
    ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun p : F × (ι → F) => if p.1 = 0 then p.2 - u 0 else p.1 • p.2) ?_ ?_
  · rintro ⟨c, x⟩ hp
    obtain ⟨hx_mem, hx_close⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hp).2
    obtain ⟨d, hd, rfl⟩ := haff_decomp x hx_mem
    by_cases hc : c = 0
    · simpa [hc] using And.intro (hle hd) (hdirs d hd)
    · have hmem : c • (u 0 + d) ∈ spanU :=
        spanU.smul_mem c (spanU.add_mem (Submodule.subset_span ⟨0, rfl⟩) (hle hd))
      simpa only [hc, ite_false, Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset,
        SetLike.mem_coe, relDistFromCode_smul_eq V hc] using And.intro hmem hx_close
  · rintro ⟨c₁, x₁⟩ hp₁ ⟨c₂, x₂⟩ hp₂ heq
    obtain ⟨d₁, hd₁, rfl⟩ :=
      haff_decomp x₁ (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).1
    obtain ⟨d₂, hd₂, rfl⟩ :=
      haff_decomp x₂ (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).1
    by_cases hc₁ : c₁ = 0 <;> by_cases hc₂ : c₂ = 0
    · simp only [hc₁, hc₂, ite_true, add_sub_cancel_left] at heq
      rw [hc₁, hc₂, heq]
    · exfalso; apply hu0
      simp only [hc₁, hc₂, ite_true, ite_false, add_sub_cancel_left, smul_add] at heq
      have hc₂u₀ : c₂ • u 0 = d₁ - c₂ • d₂ := eq_sub_of_add_eq heq.symm
      rw [show u 0 = c₂⁻¹ • (c₂ • u 0) from by
        rw [smul_smul, inv_mul_cancel₀ hc₂, one_smul], hc₂u₀]
      exact U'_sub.smul_mem c₂⁻¹ (U'_sub.sub_mem hd₁ (U'_sub.smul_mem _ hd₂))
    · exfalso; apply hu0
      simp only [hc₁, hc₂, ite_true, ite_false, add_sub_cancel_left, smul_add] at heq
      have hc₁u₀ : c₁ • u 0 = d₂ - c₁ • d₁ := eq_sub_of_add_eq heq
      rw [show u 0 = c₁⁻¹ • (c₁ • u 0) from by
        rw [smul_smul, inv_mul_cancel₀ hc₁, one_smul], hc₁u₀]
      exact U'_sub.smul_mem c₁⁻¹ (U'_sub.sub_mem hd₂ (U'_sub.smul_mem _ hd₁))
    · simp only [hc₁, hc₂, ite_false, smul_add] at heq
      have hc_eq := coset_scalar_eq hu0
        (U'_sub.smul_mem c₁ hd₁) (U'_sub.smul_mem c₂ hd₂) heq
      have hd_eq : d₁ = d₂ := by
        rw [← hc_eq] at heq
        exact smul_right_injective _ hc₁ (add_left_cancel heq)
      rw [hc_eq, hd_eq]

omit [Nonempty ι] [DecidableEq ι] [SampleableType F] in
/-- If `u 0` is outside the span `U'` of the other words and all of `U'` is `δ`-close to `V`, then a
uniform element of the full span is at least as likely to be `δ`-close as one of `u 0 + U'`. -/
private lemma prob_affineFinset_le_prob_span {k : ℕ} (u : Fin (k + 1) → ι → F)
    (V : Submodule F (ι → F)) {δ : ℝ≥0}
    (hu0 : u 0 ∉ Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F)))
    (hdirs : ∀ d ∈ Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F)),
      δᵣ(d, (V : Set (ι → F))) ≤ δ)
    [Nonempty (affineFinset (u 0) (Fin.tail u))]
    [Nonempty ((Submodule.span F (Set.range u) : Set (ι → F)).toFinset.image
      (fun y => (0 : ι → F) + y))] :
    Pr{let y ← $ᵗ (affineFinset (u 0) (Fin.tail u))}[δᵣ(↑y, (V : Set (ι → F))) ≤ δ] ≤
      Pr{let y ← $ᵗ ((Submodule.span F (Set.range u) : Set (ι → F)).toFinset.image
        (fun y => (0 : ι → F) + y))}[δᵣ(↑y, (V : Set (ι → F))) ≤ δ] := by
  classical
  have hfilter (S : Finset (ι → F)) :
      #{y : S | δᵣ(y.val, (V : Set (ι → F))) ≤ δ} = #{y ∈ S | δᵣ(y, (V : Set (ι → F))) ≤ δ} := by
    rw [Finset.univ_eq_attach, Finset.filter_attach (fun y => δᵣ(y, (V : Set (ι → F))) ≤ δ),
      Finset.card_map, Finset.card_attach]
  simp only [SampleableType.prEvent_uniformSample]
  simp only [← ENNReal.coe_natCast]
  rw [← ENNReal.coe_div', ← ENNReal.coe_div', ENNReal.coe_le_coe,
    div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)]
  norm_cast
  simp only [Fintype.card_coe, hfilter, zero_add, Finset.image_id']
  rw [card_span_range_eq_mul_card_affineFinset u hu0, ← mul_assoc]
  apply mul_le_mul_left
  rw [mul_comm]
  exact mul_card_close_affineFinset_le u V hu0 hdirs

omit [DecidableEq ι] in
/-- If a uniform element of `u0 + W` is `δ`-close to the Reed-Solomon code with probability greater
than `errorBound δ deg domain`, then every element of `W` is `δ`-close to the code. -/
private lemma relDistFromCode_le_of_mem_of_prob_coset_gt {W : Submodule F (ι → F)} {u0 : ι → F}
    {deg : ℕ} {domain : ι ↪ F} {δ : ℝ≥0}
    (hdeg : 0 < deg)
    (hδ : δ < 1 - ReedSolomon.sqrtRate deg domain)
    [Nonempty ((W : Set (ι → F)).toFinset.image (fun d => u0 + d))]
    (hPr : Pr{let y ← $ᵗ ((W : Set (ι → F)).toFinset.image (fun d => u0 + d))}[δᵣ(↑y,
        (ReedSolomon.code domain deg : Set (ι → F))) ≤ δ] >
      ProximityGap.errorBound δ deg domain)
    {dir : ι → F} (hdir : dir ∈ W) :
    δᵣ(dir, (ReedSolomon.code domain deg : Set (ι → F))) ≤ δ := by
  classical
  rcases exists_basepoint_with_large_line_prob
    (U'_sub := W) (u0 := u0) (dir := dir) (hdir := hdir)
    (V := (ReedSolomon.code domain deg : Set (ι → F))) (δ := δ)
    (ε := ProximityGap.errorBound δ deg domain) hPr with ⟨a, hline⟩
  have hJA : Code.jointAgreement (C := (ReedSolomon.code domain deg : Set (ι → F))) (δ := δ)
      (W := Code.finMapTwoWords a.val dir) := by
    apply RS_correlatedAgreement_affineLines hdeg hδ
    change Pr{let z ← $ᵗ F}[
      δᵣ(a.val + z • dir, (ReedSolomon.code domain deg : Set (ι → F))) ≤ δ] > _
    exact hline
  exact hJA.relDistFromCode_le 1

/-- Every element of an affine subspace U is δ-close to a RS code V,
given Pr{x∈U}[δᵣ(x,V) ≤ δ] > ε (BCIKS20 §6.3, Step 1).

Proof strategy:
1. Apply Lemma 6.3 to U → all directions in U' are δ-close to V.
2. Scaling invariance: δᵣ(z·x, V) = δᵣ(x, V) for z ≠ 0, V a submodule.
3. Probability transfer: Pr[close on span(U)] > ε.
   Key: all |U'| direction elements are close (step 1) + scaling gives
   Pr_Ū ≥ 1/|F| + (1-1/|F|)·Pr_U > ε since ε < 1.
4. Apply Lemma 6.3 to span(U) → all elements of span(U) are close.
   Since U ⊆ span(U), all elements of U are close. -/
theorem all_affine_elements_close {k : ℕ}
    (u : Fin (k + 1) → ι → F) {deg : ℕ} {domain : ι ↪ F} {δ : ℝ≥0}
    (hdeg : 0 < deg)
    (hδ : δ < 1 - ReedSolomon.sqrtRate deg domain)
    (hPr : Pr{let y ← $ᵗ (Affine.affineSubspaceAtOrigin (F := F) (u 0) (Fin.tail u))}[δᵣ(↑y,
        (ReedSolomon.code domain deg : Set (ι → F))) ≤ δ] >
      ProximityGap.errorBound δ deg domain) :
    ∀ x ∈ (Affine.affineSubspaceAtOrigin (F := F) (u 0) (Fin.tail u) : Set (ι → F)),
      δᵣ(x, (ReedSolomon.code domain deg : Set (ι → F))) ≤ δ := by
  classical
  set V := ReedSolomon.code domain deg
  set U'_sub := Submodule.span F (Finset.univ.image (Fin.tail u) : Set (ι → F))
  -- Convert probability to finset form
  have hU_ne : Nonempty (affineFinset (u 0) (Fin.tail u)) := by
    apply Finset.Nonempty.to_subtype
    exact ⟨u 0, Finset.mem_image.2 ⟨0, by simp [Set.mem_toFinset],
      by simp⟩⟩
  have hPr_fin : Pr{let y ← $ᵗ (affineFinset (u 0) (Fin.tail u))}[
      δᵣ(↑y, (V : Set (ι → F))) ≤ δ] > ProximityGap.errorBound δ deg domain := by
    rw [← affine_prob_eq_finset_prob (u 0) (Fin.tail u)
      (fun w => δᵣ(w, (V : Set (ι → F))) ≤ δ)]
    exact hPr
  -- Step 1: All directions in U' are δ-close to V (Lemma 6.3 on U)
  have h_dirs_close : ∀ dir, dir ∈ U'_sub →
    δᵣ(dir, (V : Set (ι → F))) ≤ δ := by
    intro dir hdir
    exact relDistFromCode_le_of_mem_of_prob_coset_gt hdeg hδ hPr_fin hdir
  -- Steps 2-4: span(U) argument
  set spanU := Submodule.span F (Set.range u)
  have hU'_le_spanU : U'_sub ≤ spanU := span_image_tail_le_span_range u
  have h_spanU_close : ∀ x ∈ spanU, δᵣ(x, (V : Set (ι → F))) ≤ δ := by
    set spanU_fin := (spanU : Set (ι → F)).toFinset
    set spanU_aff := spanU_fin.image (fun y => (0 : ι → F) + y)
    have hne : Nonempty spanU_aff := by
      apply Finset.Nonempty.to_subtype
      exact ⟨0, Finset.mem_image.2 ⟨0, Set.mem_toFinset.mpr spanU.zero_mem, by simp⟩⟩
    have hPr_span : Pr{let y ← $ᵗ spanU_aff}[
        δᵣ(↑y, (V : Set (ι → F))) ≤ δ] >
        ProximityGap.errorBound δ deg domain := by
      by_cases hε_lt : ProximityGap.errorBound δ deg domain < 1
      · by_cases hu0_in : u 0 ∈ U'_sub
        · -- u₀ ∈ U': spanU = U', all close, Pr = 1 > ε
          have hspan_eq : spanU = U'_sub := by
            apply le_antisymm
            · apply Submodule.span_le.mpr; rintro x ⟨i, rfl⟩
              refine Fin.cases hu0_in (fun j => Submodule.subset_span ?_) i
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            · exact hU'_le_spanU
          have hall : ∀ y : spanU_aff, δᵣ(↑y, (V : Set (ι → F))) ≤ δ := by
            intro ⟨y, hy⟩
            simp only [spanU_aff, Finset.mem_image] at hy
            obtain ⟨x, hx, rfl⟩ := hy; simp only [zero_add]
            exact h_dirs_close x (by rw [← hspan_eq]; exact Set.mem_toFinset.mp hx)
          calc Pr{let y ← $ᵗ spanU_aff}[δᵣ(↑y, (V : Set (ι → F))) ≤ δ]
              = 1 := by
                exact (SampleableType.prEvent_uniformSample_eq_one_iff _).2 hall
            _ > _ := by exact_mod_cast hε_lt
        · -- u₀ ∉ U': Pr_spanU > ε via coset counting.
          exact lt_of_lt_of_le hPr_fin
            (prob_affineFinset_le_prob_span u V hu0_in h_dirs_close)
      · push Not at hε_lt
        exact absurd hPr_fin (not_lt.mpr (le_trans
          (prEvent_le_one _) (by exact_mod_cast hε_lt)))
    intro x hx
    exact relDistFromCode_le_of_mem_of_prob_coset_gt hdeg hδ hPr_span hx
  intro x hx
  apply h_spanU_close
  change x ∈ Affine.affineSubspaceAtOrigin (F := F) (u 0) (Fin.tail u) at hx
  rw [Affine.mem_affineSubspaceFrom_iff] at hx
  obtain ⟨β, rfl⟩ := hx
  exact Submodule.add_mem _
    (Submodule.subset_span ⟨0, rfl⟩)
    (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩))

end AllClose


end ProximityGap
