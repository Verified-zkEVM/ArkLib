/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon
public import ArkLib.Data.CodingTheory.ListDecodability
public import ArkLib.Data.CodingTheory.ProximityGap.Errors
import ArkLib.Data.Finset.PairwiseIntersection

/-!
# BCHKS25 CA-to-list-size bound

This file proves the BCHKS25 implication from a small Reed--Solomon correlated-agreement error
to the field-cardinality list-size bound.

## Main result

- `rs_Lambda_le_card_of_epsCa_lt` proves the source-licensed `Lambda ≤ |F|` conclusion.

## References

- [BCHKS25] Theorem 1.9.

Parts of this file were produced with Aleph (Logical Intelligence).
-/

@[expose] public section

namespace CodingTheory

open scoped NNReal
open Code CoreDefinitions ProximityGap

section CAImpliesList

variable {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [SampleableType F] [DecidableEq F]

/-- The words `c / (x - α)` and `-1 / (x - α)` on the evaluation domain. Their combination with
scalar `z` is `(c - z) / (x - α)`. -/
private def quotientStack (domain : ι ↪ F) (c : ι → F) (α : F) : WordStack F (Fin 2) ι :=
  ![fun x => c x / (domain x - α), fun x => -1 / (domain x - α)]

omit [Nonempty ι] [DecidableEq ι] [Field F] [Fintype F] [SampleableType F] in
/-- At most one position of the evaluation domain is mapped to `α`. -/
private theorem card_filter_domain_eq_le_one (domain : ι ↪ F) (α : F) :
    (Finset.univ.filter fun x => domain x = α).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  apply domain.injective
  exact ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] in
/-- If the list size of `C` at radius `δ` exceeds `m`, then some word has more than `m` codewords
of `C` within relative distance `δ`. -/
private theorem exists_card_lt_of_lt_Lambda {C : Submodule F (ι → F)} {δ : ℝ} {m : ℕ}
    (h : (m : ℕ∞) < Lambda (C : Set (ι → F)) δ) :
    ∃ (c : ι → F) (L : Finset C), m < L.card ∧ ∀ H ∈ L, (δᵣ(c, H.val) : ℝ) ≤ δ := by
  by_contra! hno
  refine h.not_ge (Lambda_le_of_forall_finset_card_le fun c T hT => ?_)
  have hmem (x : T) := Code.mem_closeCodewordsRel_iff.mp (hT x.val x.property)
  let e : T ↪ C := ⟨fun x => ⟨x.val, (hmem x).1⟩, fun _ _ hxy =>
    Subtype.ext (congrArg (fun H : C => H.val) hxy)⟩
  by_contra hcard
  obtain ⟨H, hH, hlt⟩ := hno c (Finset.univ.map e) (by simpa using hcard)
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hH
  exact hlt.not_ge (hmem x).2

omit [Nonempty ι] [SampleableType F] in
/-- The polynomials of more than `|F|` words of `RS(k)` take at least `|F| / (k + 1)` distinct
values at some point of `F`. -/
private theorem exists_card_le_mul_card_image_eval_toPolynomial {domain : ι ↪ F} {k : ℕ}
    {L : Finset (ReedSolomon.code domain k)} (hL : Fintype.card F < L.card) :
    ∃ α : F, Fintype.card F ≤
      (k + 1) * (L.image fun H => (ReedSolomon.toPolynomial H).eval α).card := by
  let w : ReedSolomon.code domain k → F → F := fun H a =>
    (ReedSolomon.toPolynomial H).eval a
  have hwmem : ∀ H, w H ∈ ReedSolomon.code (Function.Embedding.refl F) k := by
    intro H
    simpa only [w, ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk,
      Function.Embedding.refl_apply] using
      (ReedSolomon.evalOnPoints_mem_code_of_degree_lt
        (α := Function.Embedding.refl F) (ReedSolomon.toPolynomial_lt_deg H))
  have hwinj : Function.Injective w := by
    intro H H' heq
    apply Subtype.ext
    funext x
    have hx := congrFun heq (domain x)
    simpa only [w, ReedSolomon.toPolynomial_eval_at_domain] using hx
  obtain ⟨α, -, hα⟩ := Finset.exists_card_mul_card_le_card_image_mul L
    (Finset.univ_nonempty (α := F)) w (k := k) fun H _ H' _ hne =>
      (ReedSolomon.agree_lt_of_mem_code (hwmem H) (hwmem H') (hwinj.ne hne)).le
  refine ⟨α, Nat.le_of_mul_le_mul_left (hα.trans ?_) (Nat.zero_lt_of_lt hL)⟩
  rw [Finset.card_univ]
  calc
    (L.image fun H => w H α).card * (Fintype.card F + k * L.card)
        ≤ (L.image fun H => w H α).card * (L.card + k * L.card) := by gcongr
    _ = L.card * ((k + 1) * (L.image fun H => w H α).card) := by ring

omit [Nonempty ι] [Fintype F] [SampleableType F] in
/-- Let `z` be the value at `α` of the polynomial `P` of a word `H` of `RS(k)`. Then
`(c - z) / (x - α)` is at most one position farther from the word of the polynomial
`(P - z) / (X - α)` than `c` is from `H`. -/
private theorem exists_mem_code_hammingDist_quotientStack_le {domain : ι ↪ F} {k : ℕ}
    (hk : 0 < k) (c : ι → F) (α : F) (H : ReedSolomon.code domain k) :
    ∃ v ∈ ReedSolomon.code domain k,
      Δ₀(quotientStack domain c α 0 +
        (ReedSolomon.toPolynomial H).eval α • quotientStack domain c α 1, v) ≤
          Δ₀(c, H.val) + 1 := by
  let P : Polynomial F := ReedSolomon.toPolynomial H
  let z : F := P.eval α
  let Q : Polynomial F := (P - Polynomial.C z) / (Polynomial.X - Polynomial.C α)
  have hroot : (P - Polynomial.C z).IsRoot α := by simp [z]
  have hfac : (Polynomial.X - Polynomial.C α) * Q = P - Polynomial.C z := hroot.mul_div_eq
  have hQdeg : Q.degree < k := by
    calc
      Q.degree ≤ (P - Polynomial.C z).degree := Polynomial.degree_div_le _ _
      _ ≤ max P.degree (Polynomial.C z).degree := Polynomial.degree_sub_le _ _
      _ < k := by
        rw [max_lt_iff]
        exact ⟨ReedSolomon.toPolynomial_lt_deg H,
          lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hk)⟩
  refine ⟨ReedSolomon.evalOnPoints domain Q,
    ReedSolomon.evalOnPoints_mem_code_of_degree_lt hQdeg, ?_⟩
  have hpoint (x : ι) (hxα : domain x ≠ α) (hxc : H.val x = c x) :
      (quotientStack domain c α 0 + z • quotientStack domain c α 1) x =
        ReedSolomon.evalOnPoints domain Q x := by
    have hev := congrArg (fun R : Polynomial F => R.eval (domain x)) hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, P] at hev
    rw [ReedSolomon.toPolynomial_eval_at_domain, hxc] at hev
    have hd : domain x - α ≠ 0 := sub_ne_zero.mpr hxα
    have hquot : Polynomial.eval (domain x) Q = (c x - z) / (domain x - α) := by
      symm
      apply (div_eq_iff hd).2
      simpa only [mul_comm] using hev.symm
    change c x / (domain x - α) + z * (-1 / (domain x - α)) = Polynomial.eval (domain x) Q
    rw [hquot]
    field_simp [hd]
    ring
  let E : Finset ι := Finset.univ.filter fun x => domain x = α
  have hDsub : Code.disagreementCols (quotientStack domain c α 0 + z • quotientStack domain c α 1)
      (ReedSolomon.evalOnPoints domain Q) ⊆ Code.disagreementCols c H.val ∪ E := by
    intro x hx
    by_contra hnot
    rw [Finset.mem_union, not_or, Code.mem_disagreementCols, not_not] at hnot
    have hxα : domain x ≠ α := fun heq =>
      hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ x, heq⟩)
    exact Code.mem_disagreementCols.mp hx (hpoint x hxα hnot.1.symm)
  rw [Code.hammingDist_eq_disagreementCols_card, Code.hammingDist_eq_disagreementCols_card]
  exact (Finset.card_le_card hDsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (card_filter_domain_eq_le_one domain α) _))

omit [Fintype F] [SampleableType F] in
/-- If a word `H` of `RS(k)` is `δ`-close to `c` and its polynomial has value `z` at `α`, then
`(c - z) / (x - α)` is `(δ + 2 / n)`-close to `RS(k)`. -/
private theorem relDistFromCode_quotientStack_le {domain : ι ↪ F} {k : ℕ} (hk : 0 < k) {δ : ℝ}
    (hδ : 0 ≤ δ) {c : ι → F} (α : F) {H : ReedSolomon.code domain k}
    (hrel : (δᵣ(c, H.val) : ℝ) ≤ δ) :
    δᵣ(quotientStack domain c α 0 +
        (ReedSolomon.toPolynomial H).eval α • quotientStack domain c α 1,
      (ReedSolomon.code domain k : Set (ι → F))) ≤
        (((δ + 2 / Fintype.card ι).toNNReal : NNReal) : ENNReal) := by
  obtain ⟨v, hv, hdist⟩ := exists_mem_code_hammingDist_quotientStack_le hk c α H
  rw [Code.relCloseToCode_iff_relCloseToCodeword_of_minDist]
  refine ⟨v, hv, ?_⟩
  have hnR : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hdistR : (Δ₀(quotientStack domain c α 0 +
      (ReedSolomon.toPolynomial H).eval α • quotientStack domain c α 1, v) : ℝ) ≤
        (Δ₀(c, H.val) : ℝ) + 1 := by
    exact_mod_cast hdist
  have hreal : (δᵣ(quotientStack domain c α 0 +
      (ReedSolomon.toPolynomial H).eval α • quotientStack domain c α 1, v) : ℝ) ≤
        ((δ + 2 / Fintype.card ι).toNNReal : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity), Code.relHammingDist_coe]
    rw [Code.relHammingDist_coe] at hrel
    have hdiv := div_le_div_of_nonneg_right hdistR hnR.le
    rw [add_div] at hdiv
    have hone : (1 : ℝ) / Fintype.card ι ≤ 2 / Fintype.card ι :=
      div_le_div_of_nonneg_right (by norm_num) hnR.le
    linarith only [hdiv, hrel, hone]
  exact_mod_cast hreal

omit [Nonempty ι] [DecidableEq ι] [Fintype F] [SampleableType F] in
/-- The word `-1 / (x - α)` agrees with a word `P` of `RS(k)` in at most `k + 1` positions: they are
roots of the nonzero polynomial `(X - α) P + 1`, except possibly the position of `α` itself. -/
private theorem agree_quotientStack_one_le {domain : ι ↪ F} {k : ℕ} (hk : 0 < k)
    (c : ι → F) (α : F) {v : ι → F} (hv : v ∈ ReedSolomon.code domain k) :
    Code.agree (quotientStack domain c α 1) v ≤ k + 1 := by
  classical
  let V : ReedSolomon.code domain k := ⟨v, hv⟩
  let P : Polynomial F := ReedSolomon.toPolynomial V
  let R : Polynomial F := (Polynomial.X - Polynomial.C α) * P + 1
  have hPnat : P.natDegree < k := by
    by_cases hP0 : P = 0
    · simp only [hP0, Polynomial.natDegree_zero]
      exact hk
    · exact (Polynomial.natDegree_lt_iff_degree_lt hP0).2
        (ReedSolomon.toPolynomial_lt_deg V)
  have hRdeg : R.natDegree ≤ k := by
    calc
      R.natDegree ≤ max ((Polynomial.X - Polynomial.C α) * P).natDegree
          (1 : Polynomial F).natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ k := by
        have hm := Polynomial.natDegree_mul_le
          (p := Polynomial.X - Polynomial.C α) (q := P)
        rw [Polynomial.natDegree_X_sub_C] at hm
        simp only [Polynomial.natDegree_one]
        omega
  have hRne : R ≠ 0 := by
    intro h0
    have he := congrArg (fun T : Polynomial F => T.eval α) h0
    simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, sub_self, zero_mul,
      zero_add, Polynomial.eval_zero] at he
    exact one_ne_zero he
  let A : Finset ι := Finset.univ.filter fun x => quotientStack domain c α 1 x = v x
  let A0 : Finset ι := A.filter fun x => domain x ≠ α
  let E : Finset ι := Finset.univ.filter fun x => domain x = α
  have hAsub : A ⊆ A0 ∪ E := by
    intro x hx
    by_cases hxe : domain x = α
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxe⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxe⟩)
  let rootsFin : Finset F := A0.map domain
  have hrootscard : rootsFin.card = A0.card := Finset.card_map _
  have hroots : rootsFin.val ⊆ R.roots := by
    intro y hy
    have hy' : y ∈ rootsFin := hy
    obtain ⟨x, hxA0, hxy⟩ := Finset.mem_map.mp hy'
    rw [Polynomial.mem_roots hRne]
    change R.eval y = 0
    subst y
    have hxA := (Finset.mem_filter.mp hxA0).1
    have hxne := (Finset.mem_filter.mp hxA0).2
    have hxgv : -1 / (domain x - α) = v x := (Finset.mem_filter.mp hxA).2
    simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
    have hPeval : P.eval (domain x) = v x :=
      ReedSolomon.toPolynomial_eval_at_domain
    rw [hPeval, ← hxgv]
    have hd : domain x - α ≠ 0 := sub_ne_zero.mpr hxne
    field_simp [hd]
    ring
  have hA0card : A0.card ≤ k := by
    rw [← hrootscard]
    exact (Polynomial.card_le_degree_of_subset_roots hroots).trans hRdeg
  calc
    A.card ≤ (A0 ∪ E).card := Finset.card_le_card hAsub
    _ ≤ A0.card + E.card := Finset.card_union_le _ _
    _ ≤ k + 1 := Nat.add_le_add hA0card (card_filter_domain_eq_le_one domain α)

omit [DecidableEq ι] [Fintype F] [SampleableType F] in
/-- If `δ < 1 - k / n - 1 / n`, the words `c / (x - α)` and `-1 / (x - α)` are not jointly `δ`-close
to `RS(k)`: the second one is not close alone. -/
private theorem not_jointProximity_quotientStack {domain : ι ↪ F} {k : ℕ} (hk : 0 < k)
    {δ : ℝ≥0} (hδ : (δ : ℝ) < 1 - (k : ℝ) / Fintype.card ι - 1 / Fintype.card ι)
    (c : ι → F) (α : F) :
    ¬ jointProximity (ReedSolomon.code domain k : Set (ι → F))
      (u := quotientStack domain c α) δ := by
  intro hj
  rw [← jointAgreement_iff_jointProximity] at hj
  obtain ⟨T, hTcard, V, hV⟩ := hj
  have hsub : T ⊆ Finset.univ.filter fun x => quotientStack domain c α 1 x = V 1 x := by
    intro x hx
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ x, (Finset.mem_filter.mp ((hV 1).2 hx)).2.symm⟩
  have hupper : T.card ≤ k + 1 :=
    (Finset.card_le_card hsub).trans (agree_quotientStack_one_le hk c α (hV 1).1)
  have hnR : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos (α := ι)
  have hδle : δ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / Fintype.card ι := by positivity
    have h10 : (0 : ℝ) ≤ 1 / Fintype.card ι := by positivity
    linarith only [hδ, hk0, h10]
  have hlower : (1 - (δ : ℝ)) * Fintype.card ι ≤ T.card := by
    have hco := NNReal.coe_le_coe.mpr hTcard
    rw [NNReal.coe_mul, NNReal.coe_sub hδle] at hco
    push_cast at hco
    exact hco
  have hmargin := mul_lt_mul_of_pos_right hδ hnR
  rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hnR.ne',
    div_mul_cancel₀ _ hnR.ne'] at hmargin
  have hupperR : (T.card : ℝ) ≤ k + 1 := by exact_mod_cast hupper
  linarith only [hlower, hmargin, hupperR]

omit [DecidableEq ι] in
/-- A Reed--Solomon CA error below `1 / (2 * n)` at field radius `δ + 2 / n` bounds
the list size at radius `δ` by the field cardinality. -/
theorem rs_Lambda_le_card_of_epsCa_lt
    (domain : ι ↪ F) (k : ℕ) (δ : ℝ) (δ_int : ℝ≥0)
    (_hδ_int : (δ_int : ℝ) <
      1 - (k : ℝ) / Fintype.card ι - 1 / Fintype.card ι)
    (_hε_ca :
        epsCa (F := F) (A := F)
            ((ReedSolomon.code domain k : Set (ι → F)))
            ((δ + 2 / Fintype.card ι).toNNReal)
            δ_int <
          ENNReal.ofReal (1 / (2 * Fintype.card ι))) :
    Lambda ((ReedSolomon.code domain k : Set (ι → F))) δ ≤ (Fintype.card F : ℕ∞) := by
  classical
  by_contra hΛ
  obtain ⟨c, L, hLcard, hLclose⟩ := exists_card_lt_of_lt_Lambda (lt_of_not_ge hΛ)
  have hδ : 0 ≤ δ := by
    obtain ⟨H, hH⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hLcard)
    exact le_trans (by positivity) (hLclose H hH)
  let n := Fintype.card ι
  have hn : 0 < n := by simp [n]
  have hklt : k < n := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    by_contra h
    have hdiv : (1 : ℝ) ≤ (k : ℝ) / n := by
      rw [le_div_iff₀ hnR]
      norm_num only [one_mul]
      exact_mod_cast (show n ≤ k by omega)
    have hδint0 : (0 : ℝ) ≤ δ_int := δ_int.coe_nonneg
    have hninv : (0 : ℝ) ≤ 1 / n := by positivity
    change (δ_int : ℝ) < 1 - (k : ℝ) / n - 1 / n at _hδ_int
    linarith only [hδint0, _hδ_int, hdiv, hninv]
  have hkpos : 0 < k := by
    obtain ⟨H, hH, H', hH', hne⟩ := Finset.one_lt_card.mp
      ((Fintype.one_lt_card (α := F)).trans hLcard)
    exact Nat.zero_lt_of_lt
      (ReedSolomon.agree_lt_of_mem_code H.property H'.property (Subtype.coe_injective.ne hne))
  obtain ⟨α, hspreadα⟩ := exists_card_le_mul_card_image_eval_toPolynomial hLcard
  let Z : Finset F := L.image fun H => (ReedSolomon.toPolynomial H).eval α
  let u : WordStack F (Fin 2) ι := quotientStack domain c α
  have hfoldclose : ∀ z ∈ Z,
      δᵣ(u 0 + z • u 1, (ReedSolomon.code domain k : Set (ι → F))) ≤
        (((δ + 2 / Fintype.card ι).toNNReal : NNReal) : ENNReal) := by
    intro z hz
    obtain ⟨H, hHL, rfl⟩ := Finset.mem_image.mp hz
    exact relDistFromCode_quotientStack_le hkpos hδ α (hLclose H hHL)
  have hnotjoint : ¬ jointProximity
      (ReedSolomon.code domain k : Set (ι → F)) (u := u) δ_int :=
    not_jointProximity_quotientStack hkpos _hδ_int c α
  let Pevent : F → Prop := fun z =>
    δᵣ(u 0 + z • u 1, (ReedSolomon.code domain k : Set (ι → F))) ≤
      (((δ + 2 / Fintype.card ι).toNNReal : NNReal) : ENNReal)
  have hZsub : Z ⊆ Finset.univ.filter Pevent := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hfoldclose z hz⟩
  have hcard : Z.card ≤ (Finset.univ.filter Pevent).card :=
    Finset.card_le_card hZsub
  have hspread' : Fintype.card F ≤
      2 * Fintype.card ι * (Finset.univ.filter Pevent).card := by
    have hspreadZ : Fintype.card F ≤ 2 * Fintype.card ι * Z.card :=
      hspreadα.trans (Nat.mul_le_mul_right _ (by omega))
    exact hspreadZ.trans (Nat.mul_le_mul_left _ hcard)
  have hratioR :
      1 / (2 * Fintype.card ι : ℝ) ≤
        ((Finset.univ.filter Pevent).card : ℝ) / Fintype.card F := by
    have hqR : (0 : ℝ) < Fintype.card F := by
      exact_mod_cast Fintype.card_pos (α := F)
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Fintype.card ι) hqR]
    norm_num only [one_mul]
    rw [mul_comm]
    exact_mod_cast hspread'
  have hlowerprob :
      ENNReal.ofReal (1 / (2 * Fintype.card ι : ℝ)) ≤ Pr{let z ← $ᵗ F}[Pevent z] := by
    rw [SampleableType.prEvent_uniformSample_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal hratioR
  have hratio_le :
      Pr{let z ← $ᵗ F}[Pevent z] ≤
        epsCa (F := F) (A := F)
          (ReedSolomon.code domain k : Set (ι → F))
          ((δ + 2 / Fintype.card ι).toNNReal) δ_int := by
    dsimp only [Pevent]
    simp only [epsCa_eq]
    exact le_iSup_of_le u (by rw [ite_eq_right hnotjoint])
  exact (not_lt_of_ge (hlowerprob.trans hratio_le)) _hε_ca

end CAImpliesList

end CodingTheory
