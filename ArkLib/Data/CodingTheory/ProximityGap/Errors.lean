/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.Basic
public import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.AffineCoefficients.Basic
public import ArkLib.Data.CodingTheory.ProximityGenerator.Basic
public import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving
public import ArkLib.Data.CodingTheory.ProximityGenerator.TensorGenerator
public import ArkLib.Data.Probability.Instances

/-!
# Numeric proximity-gap and correlated-agreement errors

This file defines numeric proximity-gap and correlated-agreement errors and compares them with
`CoreDefinitions.mcaError` for arbitrary proximity generators.

## Main definitions

* `epsPg` — the proximity-gap error.
* `caError` — generator-indexed correlated agreement with separate fold and interleaved radii.
* `epsCa` — the affine-line abbreviation for `caError`.
* `epsCa'` — the equal-radius specialization of `epsCa`.
* `epsMca` — affine-line notation for the canonical `mcaError`.

The file also relates these values to the correlated-agreement predicates in `Basic.lean`, proves
their elementary order and endpoint properties, and states the unique-decoding and interleaving
comparison theorems used by the grand-challenge API.

## References

* [Arnon, G., Boneh, D., Fenzi, G., *Open Problems in List Decoding and Correlated
  Agreement*][ABF26]
* [Arnon, G., Chiesa, A., Fenzi, G., Yogev, E., *WHIR: Reed--Solomon Proximity Testing
  with Super-Fast Verification*][ACFY25]
* [Jo, S., *Interleaving Stability for Mutual Correlated Agreement and Curve
  Decodability*][Jo26]
-/

@[expose] public section

-- Keep the public `WordStack`/`InterleavedWord` Matrix aliases transparent while elaborating the
-- legacy proximity API under Lean 4.33's stricter backwards-definitional-equality behavior.
set_option backward.isDefEq.respectTransparency false

namespace ProximityGap

open NNReal Code CoreDefinitions unitInterval LinearCode
open scoped ProbabilityTheory BigOperators
open Probability

section McaNotation

variable {ι : Type} [Fintype ι]
variable {F : Type} [Field F] [SampleableType F]
variable {A : Type} [AddCommMonoid A] [Module F A]

/-- The affine-line mutual-correlated-agreement error at a nonnegative radius. -/
noncomputable abbrev epsMca (C : ModuleCode ι F A) (δ : ℝ≥0) : ENNReal :=
  mcaError (AffineLineGenerator F) C (δ : ℝ)

end McaNotation

section McaStructuralInterleaving

variable {ι : Type} [Fintype ι]
variable {F : Type} [Field F] [SampleableType F]
variable {A : Type} [AddCommMonoid A] [Module F A]

/-- Affine-line MCA of a code is at most that of any nonempty row-wise interleaving. -/
theorem mcaError_le_moduleInterleavedCode
    (C : ModuleCode ι F A) (t : ℕ) (δ : ℝ≥0)
    (ht : 0 < t) :
    mcaError (AffineLineGenerator F) C (δ : ℝ) ≤
      mcaError (AffineLineGenerator F) (C^⋈(Fin t)) (δ : ℝ) := by
  let : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  exact mcaError_le_mcaError_moduleInterleavedCode (AffineLineGenerator F) C (δ : ℝ)

end McaStructuralInterleaving

section GeneratorCa

variable {ι ℓ S F A : Type} [Fintype ι] [Fintype ℓ]
variable [Field F] [AddCommGroup A] [Module F A] [DecidableEq A] [SampleableType S]

open Classical in
/-- The largest fold-close probability among stacks that are not jointly close.
The generator specifies the distribution of linear combinations of the rows. -/
noncomputable def caError (G : Generator S ℓ F) (C : Set (ι → A))
    (δ_fld δ_int : ℝ≥0) : ENNReal :=
  ⨆ u : WordStack A ℓ ι,
    if jointProximity C (u := u) δ_int then (0 : ENNReal)
    else Pr{let x ← $ᵗ S}[δᵣ(∑ j, G x j • u j, C) ≤ δ_fld]

/-- A stack outside joint proximity contributes its fold-close probability to `caError`. -/
theorem prob_le_caError (G : Generator S ℓ F) (C : Set (ι → A))
    (u : WordStack A ℓ ι) (δ_fld δ_int : ℝ≥0)
    (h : ¬ jointProximity C (u := u) δ_int) :
    Pr{let x ← $ᵗ S}[δᵣ(∑ j, G x j • u j, C) ≤ δ_fld] ≤
      caError G C δ_fld δ_int := by
  classical
  unfold caError
  exact le_iSup_of_le u (ite_eq_right h).symm.le

/-- `caError` is monotone in its fold radius. -/
theorem caError_mono_left
    (G : Generator S ℓ F) (C : Set (ι → A))
    {δ_fld δ_fld' : ℝ≥0} (δ_int : ℝ≥0) (h : δ_fld ≤ δ_fld') :
    caError G C δ_fld δ_int ≤ caError G C δ_fld' δ_int := by
  classical
  unfold caError
  apply iSup_mono
  intro u
  by_cases hjp : jointProximity (C := C) (u := u) δ_int
  · rw [ite_eq_left hjp, ite_eq_left hjp]
  · rw [ite_eq_right hjp, ite_eq_right hjp]
    apply prEvent_mono
    intro _ hclose
    exact le_trans hclose (by exact_mod_cast h)

/-- `caError` is antitone in its interleaved radius. -/
theorem caError_antitone_right
    (G : Generator S ℓ F) (C : Set (ι → A))
    (δ_fld : ℝ≥0) {δ_int δ_int' : ℝ≥0} (h : δ_int ≤ δ_int') :
    caError G C δ_fld δ_int' ≤ caError G C δ_fld δ_int := by
  classical
  unfold caError
  apply iSup_mono
  intro u
  have hjp_mono : jointProximity (C := C) (u := u) δ_int →
      jointProximity (C := C) (u := u) δ_int' :=
    fun hjp => le_trans hjp (by exact_mod_cast h)
  by_cases hjp' : jointProximity (C := C) (u := u) δ_int'
  · rw [ite_eq_left hjp']
    exact zero_le
  · have hjp : ¬ jointProximity (C := C) (u := u) δ_int := fun h0 => hjp' (hjp_mono h0)
    rw [ite_eq_right hjp', ite_eq_right hjp]

omit [SampleableType S] in
/-- A close combination of a stack outside joint proximity witnesses MCA. -/
lemma isMCA_of_close_of_not_jointProximity
    (G : Generator S ℓ F) (MC : ModuleCode ι F A)
    (u : WordStack A ℓ ι) (δ : ℝ≥0) (x : S)
    (hjp : ¬ jointProximity (C := (MC : Set (ι → A))) (u := u) δ)
    (hline : δᵣ(∑ j, G x j • u j, (MC : Set (ι → A))) ≤ δ) :
    IsMCA G MC x u (δ : ℝ) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hmem : (⋈|u) ∈ interleavedCodeSet (MC : Set (ι → A)) := by
      intro j
      have hz : Matrix.transpose (⋈|u) j = (0 : ι → A) := Subsingleton.elim _ _
      rw [hz]
      exact MC.zero_mem
    have hd : δᵣ(⋈|u, interleavedCodeSet (MC : Set (ι → A))) ≤ (0 : ENNReal) := by
      convert relDistFromCode_le_relDist_to_mem (⋈|u) (⋈|u) hmem using 1
      norm_num [relHammingDist, Fintype.card_eq_zero, ENNReal.coe_NNRat_coe_NNReal]
    exact (hjp (hd.trans zero_le)).elim
  let := hι
  rw [relCloseToCode_iff_relCloseToCodeword_of_minDist] at hline
  obtain ⟨w, hw, hwclose⟩ := hline
  rw [relCloseToWord_iff_exists_agreementCols] at hwclose
  obtain ⟨T, hTcard, hagree⟩ := hwclose
  have hTcardNN : (T.card : ℝ≥0) ≥ (1 - δ) * Fintype.card ι :=
    (relDist_floor_bound_iff_complement_bound _ _ _).mp hTcard
  have hTcardR : (T.card : ℝ) ≥ (Fintype.card ι : ℝ) * (1 - (δ : ℝ)) := by
    by_cases hδ : δ ≤ 1
    · have hco := NNReal.coe_le_coe.mpr hTcardNN
      rw [NNReal.coe_mul, NNReal.coe_sub hδ] at hco
      push_cast at hco
      nlinarith
    · have hδ' : (1 : ℝ) < δ := by exact_mod_cast lt_of_not_ge hδ
      have hrhs : (Fintype.card ι : ℝ) * (1 - (δ : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      exact hrhs.trans (Nat.cast_nonneg _)
  refine ⟨T, hTcardR, ?_, ?_⟩
  · rw [LinearCode.mem_projectedCodeSubmod_iff]
    refine ⟨w, hw, ?_⟩
    funext i
    simp only [LinearCode.projectedWord, Set.domRestrict_apply]
    simpa only [Finset.sum_apply, Pi.smul_apply] using (hagree i).1 i.property
  · by_contra hall
    push Not at hall
    apply hjp
    rw [← jointAgreement_iff_jointProximity]
    refine ⟨T, hTcardNN, ?_⟩
    choose v hv hvproj using fun j =>
      (LinearCode.mem_projectedCodeSubmod_iff MC T (LinearCode.projectedWord (u j) T)).mp (hall j)
    refine ⟨v, fun j => ⟨hv j, ?_⟩⟩
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    exact congr_fun (hvproj j).symm ⟨i, hi⟩

/-- At equal radii, generator-indexed correlated agreement is at most MCA. -/
theorem caError_le_mcaError
    (G : Generator S ℓ F) (MC : ModuleCode ι F A) (δ : ℝ≥0) :
    caError G (MC : Set (ι → A)) δ δ ≤ mcaError G MC (δ : ℝ) := by
  classical
  unfold caError mcaError
  apply iSup_mono
  intro u
  by_cases hjp : jointProximity (C := (MC : Set (ι → A))) (u := u) δ
  · rw [ite_eq_left hjp]
    exact zero_le
  · rw [ite_eq_right hjp]
    apply prEvent_mono
    intro x hclose
    exact isMCA_of_close_of_not_jointProximity G MC u δ x hjp hclose

end GeneratorCa

section

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {F : Type} [Field F] [SampleableType F] [DecidableEq F]
variable {A : Type} [Fintype A] [DecidableEq A] [AddCommGroup A] [Module F A]

open Classical in
/-- The largest fraction of an affine line that is close to `C` without the whole line being
close. -/
noncomputable def epsPg (C : Set (ι → A)) (δ : ℝ≥0) : ENNReal :=
  ⨆ u : WordStack A (Fin 2) ι,
    if (∀ γ : F, δᵣ(u 0 + γ • u 1, C) ≤ δ) then (0 : ENNReal)
    else Pr{let γ ← $ᵗ F}[δᵣ(u 0 + γ • u 1, C) ≤ δ]

/-- The affine-line instance of generator-indexed correlated agreement. -/
noncomputable abbrev epsCa (C : Set (ι → A)) (δ_fld δ_int : ℝ≥0) : ENNReal :=
  caError (AffineLineGenerator F) C δ_fld δ_int

/-- The equal-radius specialization `epsCa C δ δ`. -/
noncomputable abbrev epsCa' (C : Set (ι → A)) (δ : ℝ≥0) : ENNReal :=
  epsCa (F := F) C δ δ

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
open Classical in
/-- The affine-line error in its original sampling form. -/
theorem epsCa_eq (C : Set (ι → A)) (δ_fld δ_int : ℝ≥0) :
    epsCa (F := F) C δ_fld δ_int =
      ⨆ u : WordStack A (Fin 2) ι,
        if jointProximity C (u := u) δ_int then (0 : ENNReal)
        else Pr{let γ ← $ᵗ F}[δᵣ(u 0 + γ • u 1, C) ≤ δ_fld] := by
  simp only [epsCa, caError, AffineLineGenerator, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]

omit [Nonempty ι] [DecidableEq F] in
open Classical in
/-- Uniform coefficient sampling equals uniform sampling of the affine image. -/
theorem caError_affineSpace_eq (C : Set (ι → A)) (k : ℕ) (δ_fld δ_int : ℝ≥0) :
    caError (AffineSpaceGenerator F k) C δ_fld δ_int =
      ⨆ u : WordStack A (Fin (k + 1)) ι,
        if jointProximity C (u := u) δ_int then (0 : ENNReal)
        else Pr{let y ← $ᵗ ↥(Affine.affineSubspaceAtOrigin (F := F) (u 0) (Fin.tail u))}[
          δᵣ(y.val, C) ≤ δ_fld] := by
  unfold caError
  congr 1
  funext u
  congr 1
  simpa [AffineSpaceGenerator, Fin.sum_univ_succ] using
    uniform_affine_combination (F := F) k u (fun w => δᵣ(w, C) ≤ δ_fld)

/-! ## Monotonicity -/

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- `epsCa` is monotone in its fold radius. -/
theorem epsCa_mono_left
    (C : Set (ι → A)) {δ_fld δ_fld' : ℝ≥0} (δ_int : ℝ≥0) (h : δ_fld ≤ δ_fld') :
    epsCa (F := F) C δ_fld δ_int ≤ epsCa (F := F) C δ_fld' δ_int :=
  caError_mono_left (AffineLineGenerator F) C δ_int h

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- `epsCa` is antitone in its interleaved radius. -/
theorem epsCa_antitone_right
    (C : Set (ι → A)) (δ_fld : ℝ≥0) {δ_int δ_int' : ℝ≥0} (h : δ_int ≤ δ_int') :
    epsCa (F := F) C δ_fld δ_int' ≤ epsCa (F := F) C δ_fld δ_int :=
  caError_antitone_right (AffineLineGenerator F) C δ_fld h

/-! ## Endpoint behavior -/

omit [DecidableEq ι] in
/-- Every word is within relative distance `δ` of a nonempty code once `1 ≤ δ`. -/
lemma relDistFromCode_le_of_one_le {α : Type} [DecidableEq α] {C : Set (ι → α)}
    (hC : C.Nonempty) (w : ι → α) {δ : ℝ≥0} (hδ : 1 ≤ δ) : δᵣ(w, C) ≤ (δ : ENNReal) := by
  have hne : Nonempty C := hC.to_subtype
  rw [relDistFromCode_le_iff_distFromCode_le]
  refine le_trans (distFromCode_le_card_index_of_Nonempty w) ?_
  have hfloor : Fintype.card ι ≤ Nat.floor (δ * (Fintype.card ι : ℝ≥0)) := by
    refine Nat.le_floor ?_
    calc ((Fintype.card ι : ℕ) : ℝ≥0) = 1 * (Fintype.card ι : ℝ≥0) := by ring
      _ ≤ δ * (Fintype.card ι : ℝ≥0) := by gcongr
  exact_mod_cast hfloor

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- `epsPg C δ = 0` for `δ ≥ 1`. -/
theorem epsPg_eq_zero_of_one_le {C : Set (ι → A)} {δ : ℝ≥0} (hδ : 1 ≤ δ) :
    epsPg (F := F) C δ = 0 := by
  classical
  by_cases hC : C.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hC]
    simp [epsPg, relDistFromCode_of_empty]
  refine le_antisymm ?_ zero_le
  unfold epsPg
  refine iSup_le fun u => ?_
  have hguard : ∀ γ : F, δᵣ(u 0 + γ • u 1, C) ≤ (δ : ENNReal) :=
    fun γ => relDistFromCode_le_of_one_le hC _ hδ
  rw [ite_eq_left hguard]

omit [DecidableEq ι] [Fintype A] [AddCommGroup A] in
/-- Every two-word stack is jointly close once the radius is at least one. -/
lemma jointProximity_of_one_le {C : Set (ι → A)} (hC : C.Nonempty)
    (u : WordStack A (Fin 2) ι) {δ : ℝ≥0} (hδ : 1 ≤ δ) :
    jointProximity C (u := u) δ := by
  classical
  obtain ⟨v, hv⟩ := hC
  have hne : (interleavedCodeSet (κ := Fin 2) (C := C)).Nonempty := by
    refine ⟨fun i (_ : Fin 2) => v i, fun k => ?_⟩
    have hrow : Matrix.transpose (fun i (_ : Fin 2) => v i) k = v := by
      funext i
      rw [Matrix.transpose_apply]
    rwa [hrow]
  exact relDistFromCode_le_of_one_le hne _ hδ

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- `epsCa` is zero when its interleaved radius is at least one. -/
theorem epsCa_eq_zero_of_one_le_right {C : Set (ι → A)} (hC : C.Nonempty)
    (δ_fld : ℝ≥0) {δ_int : ℝ≥0} (hδ : 1 ≤ δ_int) :
    epsCa (F := F) C δ_fld δ_int = 0 := by
  classical
  refine le_antisymm ?_ zero_le
  simp only [epsCa_eq]
  exact iSup_le fun u => by rw [ite_eq_left (jointProximity_of_one_le hC u hδ)]

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- `epsCa'` is zero at every radius at least one. -/
theorem epsCa'_eq_zero_of_one_le {C : Set (ι → A)} (hC : C.Nonempty)
    {δ : ℝ≥0} (hδ : 1 ≤ δ) : epsCa' (F := F) C δ = 0 :=
  epsCa_eq_zero_of_one_le_right hC δ hδ

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- A globally monotone `epsPg` is zero throughout the closed unit interval. -/
theorem epsPg_eq_zero_of_mono {C : Set (ι → A)}
    (hmono : ∀ δ δ' : ℝ≥0, δ ≤ δ' → epsPg (F := F) C δ ≤ epsPg (F := F) C δ')
    {δ : ℝ≥0} (hδ : δ ≤ 1) : epsPg (F := F) C δ = 0 :=
  le_antisymm (le_of_le_of_eq (hmono δ 1 hδ) (epsPg_eq_zero_of_one_le le_rfl)) zero_le

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- A globally monotone `epsCa'` is zero throughout the closed unit interval. -/
theorem epsCa'_eq_zero_of_mono {C : Set (ι → A)}
    (hmono : ∀ δ δ' : ℝ≥0, δ ≤ δ' → epsCa' (F := F) C δ ≤ epsCa' (F := F) C δ')
    {δ : ℝ≥0} (hδ : δ ≤ 1) : epsCa' (F := F) C δ = 0 := by
  classical
  by_cases hC : C.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hC]
    simp [epsCa', epsCa_eq, relDistFromCode_of_empty]
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine le_antisymm ?_ zero_le
    simp only [epsCa', epsCa_eq]
    refine iSup_le fun u => ?_
    have hmem : (⋈|u) ∈ interleavedCodeSet C := by
      intro j
      obtain ⟨c, hc⟩ := hC
      rwa [Subsingleton.elim (Matrix.transpose (⋈|u) j) c]
    have hd : δᵣ(⋈|u, interleavedCodeSet C) ≤ (0 : ENNReal) := by
      convert relDistFromCode_le_relDist_to_mem (⋈|u) (⋈|u) hmem using 1
      norm_num [relHammingDist, Fintype.card_eq_zero, ENNReal.coe_NNRat_coe_NNReal]
    rw [ite_eq_left (show jointProximity C u δ from hd.trans zero_le)]
  let := hι
  exact le_antisymm
    (le_of_le_of_eq (hmono δ 1 hδ) (epsCa'_eq_zero_of_one_le hC le_rfl)) zero_le

omit [DecidableEq ι] [Field F] [SampleableType F] in
private lemma dist_le_zero_iff_mem {C : Set (ι → F)} (u : ι → F) :
    δᵣ(u, C) ≤ (0 : ℝ≥0) ↔ u ∈ C := by
  rw [relDistFromCode_le_iff_distFromCode_le]
  simp [distFromCode_eq_zero_iff_mem]

omit [Fintype ι] [DecidableEq ι] [SampleableType F] [DecidableEq F] in
private lemma const_mem_zero_iff (γ : F) :
    ((fun _ : ι => γ) ∈ ({0} : Set (ι → F))) ↔ γ = 0 := by
  simp [Set.mem_singleton_iff, funext_iff]

omit [DecidableEq ι] in
/-- The proximity-gap error of the zero singleton code is positive at radius zero. -/
theorem epsPg_singleton_zero_pos :
    (0 : ENNReal) < epsPg (F := F) (A := F) (ι := ι) ({0} : Set (ι → F)) 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set u : WordStack F (Fin 2) ι := ![(0 : ι → F), (1 : ι → F)] with hu
  have hfold : ∀ γ : F, u 0 + γ • u 1 = (fun _ : ι => γ) := by
    intro γ
    funext i
    simp [hu]
  have hevent : ∀ γ : F,
      (δᵣ(u 0 + γ • u 1, ({0} : Set (ι → F))) ≤ (0 : ℝ≥0)) ↔ γ = 0 := by
    intro γ
    rw [hfold γ, dist_le_zero_iff_mem, const_mem_zero_iff]
  have hguard : ¬ (∀ γ : F,
      δᵣ(u 0 + γ • u 1, ({0} : Set (ι → F))) ≤ (0 : ℝ≥0)) :=
    fun h => one_ne_zero ((hevent 1).mp (h 1))
  have hterm : Pr{let γ ← $ᵗ F}[
      δᵣ(u 0 + γ • u 1, ({0} : Set (ι → F))) ≤ (0 : ℝ≥0)] =
      Pr{let γ ← $ᵗ F}[γ = 0] := prEvent_congr _ _ _ (fun γ => hevent γ)
  have hpos : (0 : ENNReal) < Pr{let γ ← $ᵗ F}[(γ : F) = 0] := by
    rw [SampleableType.prEvent_uniformSample]
    simp [Finset.filter_eq']
  calc
    (0 : ENNReal) < Pr{let γ ← $ᵗ F}[(γ : F) = 0] := hpos
    _ = Pr{let γ ← $ᵗ F}[
        δᵣ(u 0 + γ • u 1, ({0} : Set (ι → F))) ≤ (0 : ℝ≥0)] := hterm.symm
    _ ≤ epsPg (F := F) ({0} : Set (ι → F)) 0 := by
      unfold epsPg
      refine le_trans (le_of_eq ?_) (le_iSup _ u)
      rw [ite_eq_right hguard]

/-! ## Comparison and predicate bridges -/

omit [Nonempty ι] [DecidableEq ι] [SampleableType F] [DecidableEq F] [Fintype A] in
/-- If a pair is jointly close to a module code, every affine combination is close to the code. -/
theorem line_close_of_jointProximity
    (MC : ModuleCode ι F A) (u : WordStack A (Fin 2) ι) (δ : ℝ≥0)
    (h : jointProximity (C := (MC : Set (ι → A))) (u := u) δ) :
    ∀ γ : F, δᵣ(u 0 + γ • u 1, (MC : Set (ι → A))) ≤ δ := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro γ
    have hd : δᵣ(u 0 + γ • u 1, (MC : Set (ι → A))) ≤ (0 : ENNReal) := by
      convert relDistFromCode_le_relDist_to_mem (u 0 + γ • u 1) 0 MC.zero_mem using 1
      norm_num [relHammingDist, Fintype.card_eq_zero, ENNReal.coe_NNRat_coe_NNReal]
    exact hd.trans zero_le
  let := hι
  rw [← jointAgreement_iff_jointProximity] at h
  obtain ⟨S, hS_card, v, hv⟩ := h
  have hagree : ∀ j ∈ S, v 0 j = u 0 j ∧ v 1 j = u 1 j := by
    intro j hj
    refine ⟨?_, ?_⟩
    · exact (Finset.mem_filter.mp ((hv 0).2 hj)).2
    · exact (Finset.mem_filter.mp ((hv 1).2 hj)).2
  intro γ
  have hvγ : v 0 + γ • v 1 ∈ MC := MC.add_mem (hv 0).1 (MC.smul_mem γ (hv 1).1)
  rw [relCloseToCode_iff_relCloseToCodeword_of_minDist]
  refine ⟨v 0 + γ • v 1, hvγ, ?_⟩
  rw [relCloseToWord_iff_exists_agreementCols]
  refine ⟨S, (relDist_floor_bound_iff_complement_bound _ _ _).mpr hS_card, ?_⟩
  intro j
  refine ⟨fun hj => ?_, fun hne hj => ?_⟩
  · obtain ⟨h0, h1⟩ := hagree j hj
    simp [Pi.add_apply, Pi.smul_apply, h0, h1]
  · obtain ⟨h0, h1⟩ := hagree j hj
    exact hne (by simp [Pi.add_apply, Pi.smul_apply, h0, h1])

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- The proximity-gap error is at most the equal-radius correlated-agreement error. -/
theorem epsPg_le_epsCa (MC : ModuleCode ι F A) (δ : ℝ≥0) :
    epsPg (F := F) (MC : Set (ι → A)) δ ≤ epsCa (F := F) (MC : Set (ι → A)) δ δ := by
  unfold epsPg
  simp only [epsCa_eq]
  apply iSup_mono
  intro u
  by_cases hjp : jointProximity (C := (MC : Set (ι → A))) (u := u) δ
  · have hall : ∀ γ : F, δᵣ(u 0 + γ • u 1, (MC : Set (ι → A))) ≤ δ :=
      line_close_of_jointProximity MC u δ hjp
    rw [ite_eq_left hall, ite_eq_left hjp]
  · by_cases hall : ∀ γ : F, δᵣ(u 0 + γ • u 1, (MC : Set (ι → A))) ≤ δ
    · rw [ite_eq_left hall, ite_eq_right hjp]
      exact zero_le
    · rw [ite_eq_right hall, ite_eq_right hjp]

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] [SampleableType F] in
/-- A line-close event outside joint proximity satisfies affine-line `IsMCA`. -/
lemma isMCA_affineLine_of_line_close_of_not_jointProximity
    (MC : ModuleCode ι F A) (u : WordStack A (Fin 2) ι) (δ : ℝ≥0) (γ : F)
    (hjp : ¬ jointProximity (C := (MC : Set (ι → A))) (u := u) δ)
    (hline : δᵣ(u 0 + γ • u 1, (MC : Set (ι → A))) ≤ δ) :
    IsMCA (AffineLineGenerator F) MC γ u (δ : ℝ) := by
  apply isMCA_of_close_of_not_jointProximity (AffineLineGenerator F) MC u δ γ hjp
  simpa only [AffineLineGenerator, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_smul] using hline

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- The equal-radius correlated-agreement error is at most affine-line MCA. -/
theorem epsCa_le_mcaError_affineLine (MC : ModuleCode ι F A) (δ : ℝ≥0) :
    epsCa (F := F) (MC : Set (ι → A)) δ δ ≤
      mcaError (AffineLineGenerator F) MC (δ : ℝ) :=
  caError_le_mcaError (AffineLineGenerator F) MC δ

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- The proximity-gap, correlated-agreement, and affine-line MCA errors are ordered. -/
theorem epsPg_le_epsCa_le_epsMca (MC : ModuleCode ι F A) (δ : ℝ≥0) :
    epsPg (F := F) (MC : Set (ι → A)) δ ≤ epsCa (F := F) (MC : Set (ι → A)) δ δ ∧
    epsCa (F := F) (MC : Set (ι → A)) δ δ ≤ epsMca MC δ :=
  ⟨epsPg_le_epsCa MC δ, epsCa_le_mcaError_affineLine MC δ⟩

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- `epsCa` is constant when both radii have the same integer error bounds. -/
theorem epsCa_eq_of_floors_eq (C : Set (ι → A))
    (δ_fld δ_fld' δ_int δ_int' : ℝ≥0)
    (hfld : Nat.floor (δ_fld * Fintype.card ι) =
      Nat.floor (δ_fld' * Fintype.card ι))
    (hint : Nat.floor (δ_int * Fintype.card ι) =
      Nat.floor (δ_int' * Fintype.card ι)) :
    epsCa (F := F) C δ_fld δ_int = epsCa (F := F) C δ_fld' δ_int' := by
  simp only [epsCa_eq]
  apply iSup_congr
  intro u
  have hiff : jointProximity (C := C) (u := u) δ_int ↔
      jointProximity (C := C) (u := u) δ_int' := by
    unfold jointProximity
    rw [relDistFromCode_le_iff_distFromCode_le, relDistFromCode_le_iff_distFromCode_le, hint]
  have hclose : ∀ γ : F,
      δᵣ(u 0 + γ • u 1, C) ≤ (δ_fld : ENNReal) ↔
        δᵣ(u 0 + γ • u 1, C) ≤ (δ_fld' : ENNReal) := by
    intro γ
    rw [relDistFromCode_le_iff_distFromCode_le, relDistFromCode_le_iff_distFromCode_le, hfld]
  by_cases hjp : jointProximity (C := C) (u := u) δ_int
  · rw [ite_eq_left hjp, ite_eq_left (hiff.mp hjp)]
  · rw [ite_eq_right hjp, ite_eq_right (mt hiff.mpr hjp)]
    exact prEvent_congr _ _ _ hclose

omit [Nonempty ι] [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- `epsCa` is constant when its interleaved radii have the same integer agreement bound. -/
theorem epsCa_eq_of_floor_eq (C : Set (ι → A)) (δ_fld δ_int δ_int' : ℝ≥0)
    (h : Nat.floor (δ_int * Fintype.card ι) = Nat.floor (δ_int' * Fintype.card ι)) :
    epsCa (F := F) C δ_fld δ_int = epsCa (F := F) C δ_fld δ_int' := by
  classical
  by_cases hC : C.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hC]
    simp [epsCa_eq, relDistFromCode_of_empty]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [epsCa_eq]
    apply iSup_congr
    intro u
    have hmem : (⋈|u) ∈ interleavedCodeSet C := by
      intro j
      obtain ⟨c, hc⟩ := hC
      rwa [Subsingleton.elim (Matrix.transpose (⋈|u) j) c]
    have hd : δᵣ(⋈|u, interleavedCodeSet C) ≤ (0 : ENNReal) := by
      convert relDistFromCode_le_relDist_to_mem (⋈|u) (⋈|u) hmem using 1
      norm_num [relHammingDist, Fintype.card_eq_zero, ENNReal.coe_NNRat_coe_NNReal]
    rw [ite_eq_left (show jointProximity C u δ_int from hd.trans zero_le),
      ite_eq_left (show jointProximity C u δ_int' from hd.trans zero_le)]
  let := hι
  exact epsCa_eq_of_floors_eq C δ_fld δ_fld δ_int δ_int' rfl h

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- Bridge between affine-line correlated agreement and the numeric CA error. -/
theorem δ_ε_correlatedAgreementAffineLines_iff_epsCa_le
    (C : Set (ι → A)) (δ ε : ℝ≥0) :
    δ_ε_correlatedAgreementAffineLines (F := F) C δ ε ↔
      epsCa (F := F) C δ δ ≤ (ε : ENNReal) := by
  classical
  rw [epsCa_eq]
  constructor
  · intro hpred
    refine iSup_le fun u => ?_
    by_cases hjp : jointProximity (C := C) (u := u) δ
    · rw [ite_eq_left hjp]
      exact zero_le
    · rw [ite_eq_right hjp]
      have hnja : ¬ jointAgreement (C := C) (W := u) δ := by
        rw [jointAgreement_iff_jointProximity]
        exact hjp
      by_contra hgt
      push Not at hgt
      exact hnja (hpred u hgt)
  · intro heps u hpr
    have hterm := iSup_le_iff.mp heps u
    by_cases hjp : jointProximity (C := C) (u := u) δ
    · rw [jointAgreement_iff_jointProximity]
      exact hjp
    · rw [ite_eq_right hjp] at hterm
      exact absurd hpr (not_lt.mpr hterm)

omit [DecidableEq ι] [DecidableEq F] [Fintype A] in
/-- Bridge for the polynomial-curve correlated-agreement predicate. -/
theorem δ_ε_correlatedAgreementCurves_iff_caError_le {k : ℕ}
    (C : Set (ι → A)) (δ ε : ℝ≥0) :
    δ_ε_correlatedAgreementCurves (F := F) (k := k) C δ ε ↔
      caError (univariatePowersGenerator F k) C δ δ ≤ ((k * ε : ℝ≥0) : ENNReal) := by
  classical
  constructor
  · intro hpred
    refine iSup_le fun u => ?_
    by_cases hjp : jointProximity (C := C) (u := u) δ
    · rw [ite_eq_left hjp]
      exact zero_le
    · rw [ite_eq_right hjp]
      have hnja : ¬ jointAgreement (C := C) (W := u) δ := by
        rw [jointAgreement_iff_jointProximity]
        exact hjp
      by_contra hgt
      push Not at hgt
      exact hnja (hpred u hgt)
  · intro heps u hpr
    unfold caError at heps
    have hterm := iSup_le_iff.mp heps u
    by_cases hjp : jointProximity (C := C) (u := u) δ
    · rw [jointAgreement_iff_jointProximity]
      exact hjp
    · rw [ite_eq_right hjp] at hterm
      exact absurd hpr (not_lt.mpr hterm)

omit [DecidableEq F] in
/-- Bridge for the affine-space correlated-agreement predicate. -/
theorem δ_ε_correlatedAgreementAffineSpaces_iff_caError_le {k : ℕ}
    (C : Set (ι → A)) (δ ε : ℝ≥0) :
    δ_ε_correlatedAgreementAffineSpaces (F := F) (k := k) C δ ε ↔
      caError (AffineSpaceGenerator F k) C δ δ ≤ (ε : ENNReal) := by
  classical
  rw [caError_affineSpace_eq]
  constructor
  · intro hpred
    refine iSup_le fun u => ?_
    by_cases hjp : jointProximity (C := C) (u := u) δ
    · rw [ite_eq_left hjp]
      exact zero_le
    · rw [ite_eq_right hjp]
      have hnja : ¬ jointAgreement (C := C) (W := u) δ := by
        rw [jointAgreement_iff_jointProximity]
        exact hjp
      by_contra hgt
      push Not at hgt
      exact hnja (hpred u hgt)
  · intro heps u hpr
    have hterm := iSup_le_iff.mp heps u
    by_cases hjp : jointProximity (C := C) (u := u) δ
    · rw [jointAgreement_iff_jointProximity]
      exact hjp
    · rw [ite_eq_right hjp] at hterm
      exact absurd hpr (not_lt.mpr hterm)

/-! ## Unique decoding and interleaving -/

end

section UniqueDecoding

variable {ι : Type} [Fintype ι] [Nonempty ι]
variable {F : Type} [Field F] [SampleableType F] [DecidableEq F]

private noncomputable def pairErrors (u c : Fin 2 → ι → F) : Finset ι := by
  classical
  exact disagreementCols (u 0) (c 0) ∪ disagreementCols (u 1) (c 1)

omit [SampleableType F] in
private lemma jointProximity_iff_exists_pairErrors_le
    (C : LinearCode ι F) (u : Fin 2 → ι → F) (δ : ℝ≥0) :
    jointProximity (C := (C : Set (ι → F))) (u := u) δ ↔
      ∃ c : Fin 2 → ι → F, (∀ j, c j ∈ C) ∧
        (pairErrors u c).card ≤ Nat.floor (δ * Fintype.card ι) := by
  classical
  rw [← jointAgreement_iff_jointProximity]
  constructor
  · rintro ⟨T, hT, c, hc⟩
    refine ⟨c, fun j => (hc j).1, ?_⟩
    have hsub : pairErrors u c ⊆ Tᶜ := by
      intro i hi
      simp only [pairErrors, Finset.mem_union, mem_disagreementCols] at hi
      simp only [Finset.mem_compl]
      intro hiT
      rcases hi with hi | hi
      · exact hi ((Finset.mem_filter.mp ((hc 0).2 hiT)).2.symm)
      · exact hi ((Finset.mem_filter.mp ((hc 1).2 hiT)).2.symm)
    have hTnat : Fintype.card ι - Nat.floor (δ * Fintype.card ι) ≤ T.card :=
      (relDist_floor_bound_iff_complement_bound _ _ _).mpr hT
    calc
      (pairErrors u c).card ≤ Tᶜ.card := Finset.card_le_card hsub
      _ = Fintype.card ι - T.card := Finset.card_compl T
      _ ≤ Nat.floor (δ * Fintype.card ι) := by omega
  · rintro ⟨c, hc, hE⟩
    let E := pairErrors u c
    refine ⟨Eᶜ, (relDist_floor_bound_iff_complement_bound _ _ _).mp ?_, c, ?_⟩
    · rw [Finset.card_compl]
      exact Nat.sub_le_sub_left hE _
    · intro j
      refine ⟨hc j, ?_⟩
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      have hiE : i ∉ E := by simpa [E] using hi
      simp only [E, pairErrors, Finset.mem_union, mem_disagreementCols, not_or] at hiE
      fin_cases j
      · exact of_not_not hiE.1 |>.symm
      · exact of_not_not hiE.2 |>.symm

omit [SampleableType F] in
private lemma line_close_of_isMCA_affineLine
    (C : LinearCode ι F) (u : Fin 2 → ι → F) (δ : ℝ≥0) (γ : F)
    (h : IsMCA (AffineLineGenerator F) C γ u (δ : ℝ)) :
    δᵣ(u 0 + γ • u 1, (C : Set (ι → F))) ≤ (δ : ENNReal) := by
  classical
  obtain ⟨T, hT, hcomb, _⟩ := h
  rw [LinearCode.mem_projectedCodeSubmod_iff] at hcomb
  obtain ⟨w, hw, hproj⟩ := hcomb
  rw [relCloseToCode_iff_relCloseToCodeword_of_minDist]
  refine ⟨w, hw, ?_⟩
  rw [relCloseToWord_iff_exists_agreementCols]
  refine ⟨T, ?_, ?_⟩
  · apply (relDist_floor_bound_iff_complement_bound _ _ _).mpr
    by_cases hδ_le : δ ≤ 1
    · rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub hδ_le]
      push_cast
      nlinarith
    · rw [tsub_eq_zero_of_le (le_of_not_ge hδ_le)]
      simp
  · intro i
    constructor
    · intro hi
      have := congr_fun hproj ⟨i, hi⟩
      simpa [projectedWord, AffineLineGenerator] using this
    · intro hne hi
      have := congr_fun hproj ⟨i, hi⟩
      exact hne (by simpa [projectedWord, AffineLineGenerator] using this)

omit [SampleableType F] [Nonempty ι] in
/-- Let `c` be two codewords that differ from the rows of `u` in at most `⌊δ n⌋` positions, where
`2 ⌊δ n⌋` is below the minimum distance. If mutual correlated agreement fails for `u` at `γ`
(`IsMCA`), then the combinations of `u` and of `c` at `γ` agree in a position where the pairs `u`
and `c` differ. -/
private lemma exists_mem_pairErrors_of_isMCA_affineLine
    (C : LinearCode ι F) {u c : Fin 2 → ι → F} {δ : ℝ≥0} (hc : ∀ j, c j ∈ C)
    (hE : (pairErrors u c).card ≤ Nat.floor (δ * Fintype.card ι))
    (hud : 2 * Nat.floor (δ * Fintype.card ι) < Code.dist (C : Set (ι → F))) {γ : F}
    (h : IsMCA (AffineLineGenerator F) C γ u (δ : ℝ)) :
    ∃ i ∈ pairErrors u c, (u 0 i - c 0 i) + γ * (u 1 i - c 1 i) = 0 := by
  classical
  set e := Nat.floor (δ * Fintype.card ι)
  obtain ⟨T, hT, hcomb, hfail⟩ := h
  rw [LinearCode.mem_projectedCodeSubmod_iff] at hcomb
  obtain ⟨w, hw, hproj⟩ := hcomb
  have hcγ : c 0 + γ • c 1 ∈ C := C.add_mem (hc 0) (C.smul_mem γ (hc 1))
  have hTnat : Fintype.card ι - T.card ≤ e := by
    apply Nat.le_floor
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast, Nat.cast_sub (Finset.card_le_univ T)]
    push_cast
    linarith
  have huw : Δ₀(u 0 + γ • u 1, w) ≤ e := by
    rw [hammingDist_eq_disagreementCols_card]
    calc
      (disagreementCols (u 0 + γ • u 1) w).card ≤ Tᶜ.card := by
        apply Finset.card_le_card
        intro i hi
        rw [Finset.mem_compl]
        intro hiT
        have heq := congr_fun hproj ⟨i, hiT⟩
        exact (mem_disagreementCols.mp hi) (by
          simpa [projectedWord, AffineLineGenerator] using heq)
      _ = Fintype.card ι - T.card := Finset.card_compl T
      _ ≤ e := hTnat
  have huc : Δ₀(u 0 + γ • u 1, c 0 + γ • c 1) ≤ e := by
    rw [hammingDist_eq_disagreementCols_card]
    apply le_trans (Finset.card_le_card (t := pairErrors u c) ?_) hE
    intro i hi
    simp only [mem_disagreementCols, Pi.add_apply, Pi.smul_apply] at hi
    by_contra hiE
    simp only [pairErrors, Finset.mem_union, mem_disagreementCols, not_or] at hiE
    exact hi (by simp [of_not_not hiE.1, of_not_not hiE.2])
  have hw_eq : w = c 0 + γ • c 1 := by
    apply Code.eq_of_lt_dist hw hcγ
    calc
      Δ₀(w, c 0 + γ • c 1) ≤
          Δ₀(w, u 0 + γ • u 1) + Δ₀(u 0 + γ • u 1, c 0 + γ • c 1) :=
        hammingDist_triangle _ _ _
      _ ≤ e + e := by simpa [hammingDist_comm] using Nat.add_le_add huw huc
      _ < Code.dist (C : Set (ι → F)) := by omega
  have hnsub : ¬ T ⊆ (pairErrors u c)ᶜ := by
    intro hsub
    obtain ⟨j, hj⟩ := hfail
    apply hj
    rw [LinearCode.mem_projectedCodeSubmod_iff]
    refine ⟨c j, hc j, ?_⟩
    funext i
    have hiE : (i : ι) ∉ pairErrors u c := Finset.mem_compl.mp (hsub i.property)
    simp only [pairErrors, Finset.mem_union, mem_disagreementCols, not_or] at hiE
    fin_cases j
    · simp [projectedWord, of_not_not hiE.1]
    · simp [projectedWord, of_not_not hiE.2]
  rw [Finset.not_subset] at hnsub
  obtain ⟨i, hiT, hiE⟩ := hnsub
  refine ⟨i, Finset.notMem_compl.mp hiE, ?_⟩
  have heq := congr_fun hproj ⟨i, hiT⟩
  have hline : u 0 i + γ * u 1 i = w i := by
    simpa [projectedWord, AffineLineGenerator] using heq
  rw [hw_eq] at hline
  have hline' : u 0 i + γ * u 1 i = c 0 i + γ * c 1 i := by
    simpa [Pi.add_apply, Pi.smul_apply] using hline
  linear_combination hline'

omit [SampleableType F] [Nonempty ι] in
/-- Let `c` be two codewords that differ from the rows of `u` in at most `⌊δ n⌋` positions, where
`2 ⌊δ n⌋` is below the minimum distance. Then mutual correlated agreement fails for `u` (`IsMCA`) at
no more scalars than there are positions where `u` and `c` differ. -/
private lemma card_le_card_pairErrors_of_isMCA_affineLine
    (C : LinearCode ι F) {u c : Fin 2 → ι → F} {δ : ℝ≥0} (hc : ∀ j, c j ∈ C)
    (hE : (pairErrors u c).card ≤ Nat.floor (δ * Fintype.card ι))
    (hud : 2 * Nat.floor (δ * Fintype.card ι) < Code.dist (C : Set (ι → F))) {B : Finset F}
    (hB : ∀ γ ∈ B, IsMCA (AffineLineGenerator F) C γ u (δ : ℝ)) :
    B.card ≤ (pairErrors u c).card := by
  choose f hfE hfcancel using fun γ : B =>
    exists_mem_pairErrors_of_isMCA_affineLine C hc hE hud (hB γ γ.property)
  have hfinj : Function.Injective f := by
    intro γ γ' hff
    have hγ := hfcancel γ
    have hγ' := hfcancel γ'
    rw [hff] at hγ
    have hpair := hfE γ'
    simp only [pairErrors, Finset.mem_union, mem_disagreementCols] at hpair
    have hnonzero : u 1 (f γ') - c 1 (f γ') ≠ 0 := by
      intro hz
      rw [hz, mul_zero, add_zero] at hγ'
      have h0 : u 0 (f γ') = c 0 (f γ') := sub_eq_zero.mp hγ'
      rcases hpair with h0' | h1'
      · exact h0' h0
      · exact h1' (sub_eq_zero.mp hz)
    apply Subtype.ext
    apply (mul_left_cancel₀ hnonzero)
    linear_combination hγ - hγ'
  let fE : B → pairErrors u c := fun γ => ⟨f γ, hfE γ⟩
  have hfEinj : Function.Injective fE := fun γ γ' h => hfinj (congrArg Subtype.val h)
  calc
    B.card = Fintype.card B := (Fintype.card_coe B).symm
    _ ≤ Fintype.card (pairErrors u c) := Fintype.card_le_of_injective fE hfEinj
    _ = (pairErrors u c).card := Fintype.card_coe _

omit [SampleableType F] [Nonempty ι] in
/-- Let `B` be a nonempty set of at most `e` scalars, where `e` is less than the block length. Then
there are two words `v`, and a shift `β` of the scalars, with these properties: `v` and `c` differ
in exactly `e + 1` positions, each row of `v` differs from that of `c` in at most `e` positions, and
so do the combinations of `v` and of `c` at the scalar `γ - β`, for each `γ` in `B`. -/
private lemma exists_card_pairErrors_eq_succ_and_hammingDist_le
    (c : Fin 2 → ι → F) {B : Finset F} (hB : B.Nonempty) {e : ℕ} (hBcard : B.card ≤ e)
    (he : e < Fintype.card ι) :
    ∃ (v : Fin 2 → ι → F) (β : F), (pairErrors v c).card = e + 1 ∧ (∀ j, Δ₀(v j, c j) ≤ e) ∧
      ∀ γ ∈ B, Δ₀(v 0 + (γ - β) • v 1, c 0 + (γ - β) • c 1) ≤ e := by
  classical
  obtain ⟨β, hβ⟩ := hB
  let βB : B := ⟨β, hβ⟩
  obtain ⟨K, _hKuniv, hKcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (Nat.succ_le_of_lt he)
  have hEmbCard : Fintype.card B ≤ Fintype.card K := by
    rw [Fintype.card_coe, Fintype.card_coe, hKcard]
    exact hBcard.trans (Nat.le_succ e)
  let emb : B ↪ K := (Function.Embedding.nonempty_of_card_le hEmbCard).some
  let assigned (i : ι) : Prop := ∃ γ : B, (emb γ).val = i
  let slope (i : ι) : F := if h : assigned i then (Classical.choose h).val - β else 0
  have hembK (γ : B) : (emb γ).val ∈ K := (emb γ).property
  have hslope (γ : B) : slope (emb γ).val = γ.val - β := by
    simp only [slope]
    split
    next h =>
      have heq : Classical.choose h = γ := by
        apply emb.injective
        apply Subtype.ext
        exact Classical.choose_spec h
      rw [heq]
    next h => exact (h ⟨γ, rfl⟩).elim
  let v : Fin 2 → ι → F := fun j i =>
    if hi : i ∈ K then
      if j = 0 then c 0 i + if assigned i then -slope i else 1
      else c 1 i + if assigned i then 1 else 0
    else c j i
  have hpairV : pairErrors v c = K := by
    ext i
    by_cases hiK : i ∈ K
    · by_cases hiA : assigned i <;> simp [pairErrors, v, hiK, hiA, one_ne_zero]
    · simp [pairErrors, v, hiK]
  have hrow1 : Δ₀(v 1, c 1) ≤ e := by
    rw [hammingDist_eq_disagreementCols_card]
    let R := Finset.univ.image fun γ : B => (emb γ).val
    apply le_trans (Finset.card_le_card (t := R) ?_) ?_
    · intro i hi
      simp only [mem_disagreementCols] at hi
      have hiK : i ∈ K := by
        by_contra hiK
        simp [v, hiK] at hi
      have hiA : assigned i := by
        by_contra hiA
        simp [v, hiK, hiA] at hi
      obtain ⟨γ, hγ⟩ := hiA
      exact Finset.mem_image.mpr ⟨γ, Finset.mem_univ _, hγ⟩
    · calc
        R.card ≤ B.card := by
          dsimp only [R]
          simpa using (Finset.card_image_le :
            ((Finset.univ : Finset B).image fun γ : B => (emb γ).val).card ≤
              (Finset.univ : Finset B).card)
        _ ≤ e := hBcard
  have hrow0 : Δ₀(v 0, c 0) ≤ e := by
    rw [hammingDist_eq_disagreementCols_card]
    apply le_trans (Finset.card_le_card (t := K.erase (emb βB).val) ?_) ?_
    · intro i hi
      simp only [mem_disagreementCols] at hi
      have hiK : i ∈ K := by
        by_contra hiK
        simp [v, hiK] at hi
      rw [Finset.mem_erase]
      refine ⟨?_, hiK⟩
      intro hiβ
      subst i
      have hiA : assigned (emb βB).val := ⟨βB, rfl⟩
      have hs : slope (emb βB).val = 0 := by simpa [βB] using hslope βB
      simp [v, hembK βB, hiA, hs] at hi
    · rw [Finset.card_erase_of_mem (hembK βB), hKcard]
      omega
  refine ⟨v, β, hpairV ▸ hKcard, Fin.forall_fin_two.mpr ⟨hrow0, hrow1⟩, fun γ' hγ' => ?_⟩
  let γ : B := ⟨γ', hγ'⟩
  let x := γ.val - β
  let iγ := (emb γ).val
  have hiγK : iγ ∈ K := hembK γ
  have hiγA : assigned iγ := ⟨γ, rfl⟩
  change Δ₀(v 0 + x • v 1, c 0 + x • c 1) ≤ e
  rw [hammingDist_eq_disagreementCols_card]
  apply le_trans (Finset.card_le_card (t := K.erase iγ) ?_) ?_
  · intro i hi
    simp only [mem_disagreementCols] at hi
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · intro hii
      subst i
      apply hi
      have hv0 : v 0 iγ = c 0 iγ - x := by
        simp [v, hiγK, hiγA, iγ, x, hslope γ]
        ring
      have hv1 : v 1 iγ = c 1 iγ + 1 := by
        simp [v, hiγK, hiγA]
      simp only [Pi.add_apply, Pi.smul_apply, hv0, hv1]
      ring
    · by_contra hiK
      simp [v, hiK] at hi
  · rw [Finset.card_erase_of_mem hiγK, hKcard]
    omega

omit [SampleableType F] in
/-- Let `c` be two codewords, where `2 ⌊δ n⌋` is below the minimum distance. If each row of `v`
differs from that of `c` in at most `⌊δ n⌋` positions, but the pairs `v` and `c` differ in more than
`⌊δ n⌋` positions, then `v` is not jointly `δ`-close to the code. -/
private lemma not_jointProximity_of_lt_card_pairErrors
    (C : LinearCode ι F) {v c : Fin 2 → ι → F} {δ : ℝ≥0} (hc : ∀ j, c j ∈ C)
    (hud : 2 * Nat.floor (δ * Fintype.card ι) < Code.dist (C : Set (ι → F)))
    (hrow : ∀ j, Δ₀(v j, c j) ≤ Nat.floor (δ * Fintype.card ι))
    (hcard : Nat.floor (δ * Fintype.card ι) < (pairErrors v c).card) :
    ¬ jointProximity (C := (C : Set (ι → F))) (u := v) δ := by
  classical
  set e := Nat.floor (δ * Fintype.card ι)
  intro hvJoint
  obtain ⟨d, hd, hdE⟩ :=
    (jointProximity_iff_exists_pairErrors_le C v δ).mp hvJoint
  have hvd (j : Fin 2) : Δ₀(v j, d j) ≤ e := by
    rw [hammingDist_eq_disagreementCols_card]
    apply le_trans (Finset.card_le_card (t := pairErrors v d) ?_) hdE
    intro i hi
    simp only [mem_disagreementCols] at hi
    fin_cases j
    · exact Finset.mem_union_left _ (mem_disagreementCols.mpr hi)
    · exact Finset.mem_union_right _ (mem_disagreementCols.mpr hi)
  have hdc : d = c := by
    funext j
    apply Code.eq_of_lt_dist (hd j) (hc j)
    calc
      Δ₀(d j, c j) ≤ Δ₀(d j, v j) + Δ₀(v j, c j) :=
        hammingDist_triangle _ _ _
      _ ≤ e + e := by
        simpa [hammingDist_comm] using Nat.add_le_add (hvd j) (hrow j)
      _ < Code.dist (C : Set (ι → F)) := by omega
  subst d
  omega

omit [Nonempty ι] in
open Classical in
/-- Below half the relative minimum distance, affine-line MCA is at most correlated agreement. -/
theorem mcaError_le_epsCa_of_two_mul_lt_dist
    (C : LinearCode ι F) (δ : ℝ≥0)
    (h_udr : 2 * (δ : ℝ) * Fintype.card ι < Code.dist (C : Set (ι → F))) :
    mcaError (AffineLineGenerator F) C (δ : ℝ) ≤
      epsCa (F := F) (A := F) (C : Set (ι → F)) δ δ := by
  let _ : Fintype F := Fintype.ofFinite F
  have hn : 0 < Fintype.card ι := by
    have hd := Code.dist_le_card (C : Set (ι → F))
    have hdR : (Code.dist (C : Set (ι → F)) : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast hd
    have hnR : (0 : ℝ) < Fintype.card ι := by
      nlinarith [δ.coe_nonneg]
    exact_mod_cast hnR
  let : Nonempty ι := Fintype.card_pos_iff.mp hn
  let e := Nat.floor (δ * Fintype.card ι)
  have hud : 2 * e < Code.dist (C : Set (ι → F)) := by
    have heR : (e : ℝ) ≤ (δ : ℝ) * Fintype.card ι := by
      exact_mod_cast Nat.floor_le (mul_nonneg δ.coe_nonneg (Nat.cast_nonneg _))
    have htwoR : ((2 * e : ℕ) : ℝ) < (Code.dist (C : Set (ι → F)) : ℝ) := by
      calc
        ((2 * e : ℕ) : ℝ) = 2 * (e : ℝ) := by norm_num
        _ ≤ 2 * ((δ : ℝ) * Fintype.card ι) := by gcongr
        _ = 2 * (δ : ℝ) * Fintype.card ι := by ring
        _ < (Code.dist (C : Set (ι → F)) : ℝ) := h_udr
    exact_mod_cast htwoR
  have hdle : Code.dist (C : Set (ι → F)) ≤ Fintype.card ι :=
    Code.dist_le_card (C : Set (ι → F))
  have he_lt_n : e < Fintype.card ι := by omega
  unfold mcaError
  refine iSup_le fun u => ?_
  have fold_probability_le_epsCa_of_not_jointProximity
      (v : WordStack F (Fin 2) ι)
      (hv : ¬ jointProximity (C := (C : Set (ι → F))) (u := v) δ) :
      Pr{let x ← $ᵗ F}[δᵣ(v 0 + x • v 1, (C : Set (ι → F))) ≤ δ] ≤
        epsCa (F := F) (C : Set (ι → F)) δ δ := by
    simp only [epsCa_eq]
    exact le_iSup_of_le v (ite_eq_right hv).symm.le
  by_cases hjp : jointProximity (C := (C : Set (ι → F))) (u := u) δ
  · obtain ⟨c, hc, hE⟩ :=
      (jointProximity_iff_exists_pairErrors_le C u δ).mp hjp
    change (pairErrors u c).card ≤ e at hE
    let B := Finset.univ.filter fun γ : F =>
      IsMCA (AffineLineGenerator F) C γ u (δ : ℝ)
    have hBcard : B.card ≤ e :=
      (card_le_card_pairErrors_of_isMCA_affineLine C hc hE hud
        fun γ hγ => (Finset.mem_filter.mp hγ).2).trans hE
    by_cases hBne : B.Nonempty
    · obtain ⟨v, β, hvc, hrow, hline⟩ :=
        exists_card_pairErrors_eq_succ_and_hammingDist_le c hBne hBcard he_lt_n
      have hvNotJoint : ¬ jointProximity (C := (C : Set (ι → F))) (u := v) δ :=
        not_jointProximity_of_lt_card_pairErrors C hc hud hrow (by omega)
      have hcloseV (γ : F) (hγ : γ ∈ B) :
          δᵣ(v 0 + (γ - β) • v 1, (C : Set (ι → F))) ≤ (δ : ENNReal) := by
        rw [relCloseToCode_iff_relCloseToCodeword_of_minDist]
        refine ⟨c 0 + (γ - β) • c 1, C.add_mem (hc 0) (C.smul_mem _ (hc 1)), ?_⟩
        rw [pairRelDist_le_iff_pairDist_le]
        exact hline γ hγ
      calc
        Pr{let γ ← $ᵗ F}[IsMCA (AffineLineGenerator F) C γ u (δ : ℝ)] ≤
            Pr{let x ← $ᵗ F}[δᵣ(v 0 + x • v 1, (C : Set (ι → F))) ≤ δ] := by
          rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample]
          apply ENNReal.div_le_div_right
          exact_mod_cast (calc
            (Finset.univ.filter fun γ : F =>
                IsMCA (AffineLineGenerator F) C γ u (δ : ℝ)).card = B.card := by rfl
            _ = (B.image fun γ => γ - β).card := by
              symm
              apply Finset.card_image_of_injective
              intro x y hxy
              exact sub_left_injective hxy
            _ ≤ (Finset.univ.filter fun x : F =>
                δᵣ(v 0 + x • v 1, (C : Set (ι → F))) ≤ δ).card := by
              apply Finset.card_le_card
              intro x hx
              obtain ⟨γ, hγB, rfl⟩ := Finset.mem_image.mp hx
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hcloseV γ hγB⟩)
        _ ≤ epsCa (F := F) (C : Set (ι → F)) δ δ :=
          fold_probability_le_epsCa_of_not_jointProximity v hvNotJoint
    · have hBempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
      rw [SampleableType.prEvent_uniformSample]
      have hfilter : (Finset.univ.filter fun γ : F =>
          IsMCA (AffineLineGenerator F) C γ u (δ : ℝ)) = B := rfl
      rw [hfilter, hBempty]
      simp
  · calc
      Pr{let γ ← $ᵗ F}[IsMCA (AffineLineGenerator F) C γ u (δ : ℝ)] ≤
          Pr{let γ ← $ᵗ F}[δᵣ(u 0 + γ • u 1, (C : Set (ι → F))) ≤ δ] := by
        apply prEvent_mono
        intro γ h
        exact line_close_of_isMCA_affineLine C u δ γ h
      _ ≤ epsCa (F := F) (C : Set (ι → F)) δ δ :=
        fold_probability_le_epsCa_of_not_jointProximity u hjp

omit [Nonempty ι] in
open Classical in
/-- Below half the relative minimum distance, affine-line MCA equals correlated agreement. -/
theorem mcaError_eq_epsCa_of_two_mul_lt_dist
    (C : LinearCode ι F) (δ : ℝ≥0)
    (h_udr : 2 * (δ : ℝ) * Fintype.card ι < Code.dist (C : Set (ι → F))) :
    mcaError (AffineLineGenerator F) C (δ : ℝ) =
      epsCa (F := F) (A := F) (C : Set (ι → F)) δ δ :=
  le_antisymm (mcaError_le_epsCa_of_two_mul_lt_dist C δ h_udr)
    (epsCa_le_mcaError_affineLine C δ)

end UniqueDecoding

section Interleaving

variable {ι : Type} [Fintype ι]
variable {F : Type} [Field F] [SampleableType F]
variable {A : Type} [AddCommMonoid A] [Module F A]

/-- A nonempty row-wise interleaving does not increase affine-line MCA. -/
theorem mcaError_interleaved_le
    (C : ModuleCode ι F A) (t : ℕ) (δ : ℝ≥0)
    (ht : 0 < t) :
    mcaError (AffineLineGenerator F) (C^⋈(Fin t)) (δ : ℝ) ≤
      mcaError (AffineLineGenerator F) C (δ : ℝ) := by
  let : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  exact mcaError_moduleInterleavedCode_le_of_card_le (AffineLineGenerator F) C (δ : ℝ)
    le_rfl

/-- Affine-line MCA is invariant under nonempty row-wise interleaving. -/
theorem mcaError_interleaved_eq
    (C : ModuleCode ι F A) (t : ℕ) (δ : ℝ≥0)
    (ht : 0 < t) :
    mcaError (AffineLineGenerator F) (C ^⋈ (Fin t)) (δ : ℝ) =
      mcaError (AffineLineGenerator F) C (δ : ℝ) :=
  le_antisymm (mcaError_interleaved_le C t δ ht)
    (mcaError_le_moduleInterleavedCode C t δ ht)

end Interleaving

end ProximityGap
