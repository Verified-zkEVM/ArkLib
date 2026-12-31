/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.Folding.ListDecodability
public import ArkLib.Data.CodingTheory.ProximityGap.Folding.Multilinear
public import ArkLib.ProofSystem.Whir.Spec.Soundness

/-! # WHIR: one sumcheck round (Claim 5.3 of [ACFY24])

## Correspondence with [ACFY24]

* `sumcheckRound_mass`: Claim 5.3.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open MvPolynomial LinearMvExtension
open scoped NNReal

section RoundPolynomial

variable {F : Type} [Field F] {d : ℕ}

/-- The point `(X, b)` of the round variable followed by a point `b` of the hypercube. -/
noncomputable def roundAssignment (b : Fin d → Fin 2) : Fin (d + 1) → Polynomial F :=
  Fin.cons Polynomial.X fun i ↦ Polynomial.C ((b i : ℕ) : F)

/-- The honest round polynomial `∑_b ŵ(û(X, b), X, b)`. -/
noncomputable def roundPolynomial (u : MvPolynomial (Fin (d + 1)) F)
    (w : MvPolynomial (Fin (d + 1 + 1)) F) : Polynomial F :=
  ∑ b : Fin d → Fin 2,
    w.eval₂ Polynomial.C
      (Fin.cons (u.eval₂ Polynomial.C (roundAssignment b)) (roundAssignment b))

/-- `û(a, X)`: `û` with its first variable set to `a`. -/
noncomputable def fixFirst (u : MvPolynomial (Fin (d + 1)) F) (a : F) : MvPolynomial (Fin d) F :=
  aeval (Fin.cons (C a) MvPolynomial.X) u

/-- Evaluating a polynomial substitution at `c` evaluates the substituted polynomials at `c`. -/
theorem eval_eval₂_polynomialC {σ : Type} (p : MvPolynomial σ F) (g : σ → Polynomial F) (c : F) :
    (p.eval₂ Polynomial.C g).eval c = p.eval fun i ↦ (g i).eval c := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Evaluating a substitution at `x` evaluates the substituted polynomials at `x`. -/
theorem eval_eval₂_C {σ τ : Type} (p : MvPolynomial σ F) (g : σ → MvPolynomial τ F)
    (x : τ → F) :
    eval x (p.eval₂ C g) = p.eval fun i ↦ eval x (g i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Substituting into a substitution substitutes the substituted polynomials. -/
theorem eval₂_C_eval₂_C {σ τ υ : Type} (p : MvPolynomial σ F) (g : σ → MvPolynomial τ F)
    (g' : τ → MvPolynomial υ F) :
    (p.eval₂ C g).eval₂ C g' = p.eval₂ C fun i ↦ (g i).eval₂ C g' := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Binding `α` and then `a` in `ŵ` binds `(α, a)`. -/
theorem foldWeight_foldWeight {n j : ℕ} (w : MvPolynomial (Fin (n + 1)) F) (α : Fin j → F)
    (a : F) :
    Utils.foldWeight (Utils.foldWeight w α) ![a] = Utils.foldWeight w (Fin.snoc α a) := by
  unfold Utils.foldWeight
  rw [eval₂_C_eval₂_C]
  refine congrArg (fun g ↦ eval₂ C g w) (funext fun i ↦ ?_)
  refine Fin.cases ?_ (fun x ↦ ?_) i
  · simp
  · simp only [Fin.cases_succ]
    by_cases h_x : x.val < j
    · rw [dite_eq_left_of_eq_true (eq_true h_x), dite_eq_left_of_eq_true (eq_true (by omega))]
      simp [Fin.snoc, h_x]
    · rw [dite_eq_right_of_eq_false (eq_false h_x)]
      by_cases h_xj : x.val = j
      · rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        simp [Fin.snoc, h_xj]
      · rw [dite_eq_right_of_eq_false (eq_false (by omega)), eval₂_X]
        have h_ne : (⟨x.val - j + 1, by omega⟩ : Fin (n - j + 1)) =
            Fin.succ ⟨x.val - j, by omega⟩ := rfl
        rw [h_ne, Fin.cases_succ, dite_eq_right_of_eq_false (eq_false (by simp; omega))]
        congr 2

/-- `h(c) = ∑_b ŵ(û(c, b), c, b)` for the honest round polynomial `h`. -/
theorem eval_roundPolynomial (u : MvPolynomial (Fin (d + 1)) F)
    (w : MvPolynomial (Fin (d + 1 + 1)) F) (c : F) :
    (roundPolynomial u w).eval c =
      ∑ b : Fin d → Fin 2,
        w.eval (Fin.cons (u.eval (Fin.cons c fun i ↦ ((b i : ℕ) : F)))
          (Fin.cons c fun i ↦ ((b i : ℕ) : F))) := by
  rw [roundPolynomial, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h_b : (fun i ↦ (roundAssignment b i).eval c) =
      (Fin.cons c fun i ↦ ((b i : ℕ) : F) : Fin (d + 1) → F) :=
    funext fun i ↦ Fin.cases (by simp [roundAssignment]) (fun i ↦ by simp [roundAssignment]) i
  rw [eval_eval₂_polynomialC]
  refine congrArg (fun x ↦ eval x w) (funext fun i ↦ ?_)
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [Fin.cons_zero]
    rw [eval_eval₂_polynomialC, h_b]
  · simp only [Fin.cons_succ]
    exact congrFun h_b i

/-- `h(0) + h(1) = ∑_b ŵ(û(b), b)` for the honest round polynomial `h`. -/
theorem eval_zero_add_eval_one_roundPolynomial (u : MvPolynomial (Fin (d + 1)) F)
    (w : MvPolynomial (Fin (d + 1 + 1)) F) :
    (roundPolynomial u w).eval 0 + (roundPolynomial u w).eval 1 =
      ∑ b : Fin (d + 1) → Fin 2, w.eval (ReedSolomon.toWeightAssignment u b) := by
  have h_point (x : Fin 2) (b : Fin d → Fin 2) :
      ReedSolomon.toWeightAssignment u (Fin.cons x b) =
        Fin.cons (u.eval (Fin.cons ((x : ℕ) : F) fun i ↦ ((b i : ℕ) : F)))
          (Fin.cons ((x : ℕ) : F) fun i ↦ ((b i : ℕ) : F)) := by
    have h_b : (fun i ↦ (((Fin.cons x b : Fin (d + 1) → Fin 2) i : ℕ) : F)) =
        (Fin.cons ((x : ℕ) : F) fun i ↦ ((b i : ℕ) : F) : Fin (d + 1) → F) :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    unfold ReedSolomon.toWeightAssignment
    rw [h_b]
    rfl
  rw [← (Fin.consEquiv fun _ ↦ Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    eval_roundPolynomial, eval_roundPolynomial]
  simp only [Fin.consEquiv_apply, h_point]
  simp

/-- `ŵ(Z, a, X)` evaluated at `(û(a, b), b)` is `ŵ(û(a, b), a, b)`. -/
theorem sum_eval_foldWeight_fixFirst (u : MvPolynomial (Fin (d + 1)) F)
    (w : MvPolynomial (Fin (d + 1 + 1)) F) (a : F) :
    ∑ b : Fin d → Fin 2,
        eval (ReedSolomon.toWeightAssignment (fixFirst u a) b) (Utils.foldWeight w ![a]) =
      (roundPolynomial u w).eval a := by
  rw [eval_roundPolynomial]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h_u : eval (fun i ↦ ((b i : ℕ) : F)) (fixFirst u a) =
      u.eval (Fin.cons a fun i ↦ ((b i : ℕ) : F)) := by
    rw [fixFirst, aeval_def, algebraMap_eq, eval_eval₂_C]
    refine congrArg (fun x ↦ eval x u) (funext fun i ↦ ?_)
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
  rw [Utils.foldWeight, eval_eval₂_C]
  refine congrArg (fun x ↦ eval x w) (funext fun i ↦ ?_)
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [Fin.cases_zero, eval_X, Fin.cons_zero]
    exact h_u
  · rw [Fin.cases_succ]
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp
    · simp
      rfl

/-- `natDeg(p(g)) ≤ ∑ᵢ deg_{Xᵢ}(p) · natDeg(gᵢ)`. -/
theorem natDegree_eval₂_polynomialC_le {σ : Type} [Fintype σ] (p : MvPolynomial σ F)
    (g : σ → Polynomial F) :
    (p.eval₂ Polynomial.C g).natDegree ≤ ∑ i, degreeOf i p * (g i).natDegree := by
  classical
  rw [eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m h_m ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_right _ (monomial_le_degreeOf i h_m))

/-- The honest round polynomial of a multilinear `û` has degree at most `deg_Z(ŵ) + deg_X(ŵ)`. -/
theorem natDegree_roundPolynomial_le {degZ degX : ℕ} (u : MvPolynomial (Fin (d + 1)) F)
    (h_u : u ∈ restrictDegree (Fin (d + 1)) F 1) (w : MvPolynomial (Fin (d + 1 + 1)) F)
    (h_w : degreeOf 0 w ≤ degZ ∧ ∀ i : Fin (d + 1), degreeOf i.succ w ≤ degX) :
    (roundPolynomial u w).natDegree ≤ degZ + degX := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ ↦ ?_
  have h_U : (u.eval₂ Polynomial.C (roundAssignment b)).natDegree ≤ 1 := by
    refine (natDegree_eval₂_polynomialC_le u _).trans ?_
    rw [Fin.sum_univ_succ]
    simpa [roundAssignment] using (mem_restrictDegree_iff_degreeOf_le _ _).mp h_u 0
  have h_0 : (roundAssignment (F := F) b 0).natDegree = 1 := by simp [roundAssignment]
  have h_s (i : Fin d) : (roundAssignment (F := F) b i.succ).natDegree = 0 := by
    simp [roundAssignment]
  refine (natDegree_eval₂_polynomialC_le w _).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, h_0, h_s, mul_zero, Finset.sum_const_zero, add_zero,
    mul_one]
  have h_0 := Nat.mul_le_mul h_w.1 h_U
  have h_1 := h_w.2 0
  omega

/-- `û(a, X)` is multilinear if `û` is. -/
theorem fixFirst_mem_restrictDegree (u : MvPolynomial (Fin (d + 1)) F)
    (h_u : u ∈ restrictDegree (Fin (d + 1)) F 1) (a : F) :
    fixFirst u a ∈ restrictDegree (Fin d) F 1 := by
  classical
  rw [mem_restrictDegree_iff_degreeOf_le]
  intro v
  rw [fixFirst, aeval_def, algebraMap_eq]
  have h_deg : ∀ i, degreeOf v
      ((Fin.cons (C a) MvPolynomial.X : Fin (d + 1) → MvPolynomial (Fin d) F) i) ≠ 0 →
      i = v.succ := by
    intro i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp [degreeOf_C]
    · simp only [Fin.cons_succ, degreeOf_X]
      split_ifs with h <;> simp [h]
  refine Utils.degreeOf_eval₂_C_le u _ v (fun i ↦ ?_)
    (fun i _ ↦ (mem_restrictDegree_iff_degreeOf_le _ _).mp h_u i)
    (fun i j h_i h_j ↦ (h_deg i h_i).trans (h_deg j h_j).symm)
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [degreeOf_C]
  · simp only [Fin.cons_succ]
    exact degreeOf_X_le v i

end RoundPolynomial

section Claim

open ProximityGap BlockRelDistance ENNReal Finset

variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [SampleableType F] {n degZ degX : ℕ}

/-- Sumcheck round. If `g` is `δ`-far from `CRS[F, L, d, ŵ, σ]`, the prover's message `h` passes the
sumcheck test and `Fold(g, a)` is `δ`-close to `CRS[F, L², d - 1, ŵ(Z, a, ·), h(a)]` with
probability at most `ε^fold` over `a`. -/
theorem sumcheckRound_mass
    (ω : Domain.SmoothCosetFftDomain n F)
    (d : ℕ)
    (δ ℓ err : ℝ≥0)
    (h_d : 1 ≤ d)
    (h_dn : d ≤ n)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (ω : Fin (2 ^ n) ↪ F) (2 ^ d) : Set (Fin (2 ^ n) → F)) δ ℓ)
    (h_mca : CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (ω.subdomain 1 : Fin (2 ^ (n - 1)) ↪ F) (2 ^ (d - 1))) δ ≤ err)
    (h_rate : δ < 1 - (LinearCode.rate
      (ReedSolomon.code (ω.subdomain 1 : Fin (2 ^ (n - 1)) ↪ F) (2 ^ (d - 1))) : ℝ≥0))
    (w : MvPolynomial (Fin (d + 1)) F)
    (h_w : degreeOf 0 w ≤ degZ ∧ ∀ i : Fin d, degreeOf i.succ w ≤ degX)
    (σ : F)
    (g : Fin (2 ^ n) → F)
    (h_far : ¬ δᵣ(g, ReedSolomon.constrainedCode ω d w σ) ≤ δ)
    (h : Polynomial.degreeLE F (degZ + degX : ℕ)) :
    uniformMass (α := F)
      {a | h.val.eval 0 + h.val.eval 1 = σ ∧
        δᵣ(foldWord ω g 1 a,
          ReedSolomon.constrainedCode (ω.subdomain 1) (d - 1) (Utils.foldWeight w ![a])
            (h.val.eval a)) ≤ δ} ≤
      (sumcheckError F degZ degX ℓ err : ℝ≥0) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have : FoldingContext 1 (d + 1) n := FoldingContext.mk' le_rfl (by omega) h_dn
  let C : Set (Fin (2 ^ n) → F) := ReedSolomon.code (ω : Fin (2 ^ n) ↪ F) (2 ^ (d + 1))
  let C' := ReedSolomon.code (ω.subdomain 1 : Fin (2 ^ (n - 1)) ↪ F) (2 ^ d)
  let ε_mca : unitInterval → ℝ≥0 := fun x ↦ if (x : ℝ) = δ then err else 1
  have h_mca' : CoreDefinitions.IsMCAGenerator (CoreDefinitions.univariatePowersGenerator F 1)
      ε_mca C' := by
    intro x
    by_cases h_x : (x : ℝ) = δ
    · simp only [ε_mca, h_x, ite_true]
      exact h_mca
    · simp only [ε_mca, h_x, ite_false, ENNReal.coe_one]
      exact CoreDefinitions.mcaError_le_one _ _ _
  have h_pr :=
    folding_reflects_balls (ω := ω) (f := g) (k := 1) (d := d + 1) (n := n) h_mca' h_rate
  simp only [ε_mca, ite_true, ENNReal.ofReal_coe_nnreal,
    SampleableType.prEvent_uniformSample] at h_pr
  let dec : (Fin (2 ^ n) → F) → MvPolynomial (Fin (d + 1)) F := fun c ↦
    if h_c : c ∈ C then linearMvExtension (ReedSolomon.toPolynomialLT ⟨c, h_c⟩) else 0
  have h_dec_mem (c : Fin (2 ^ n) → F) : dec c ∈ restrictDegree (Fin (d + 1)) F 1 := by
    simp only [dec]
    split_ifs
    · exact (mem_restrictDegree_iff_degreeOf_le _ _).mpr fun _ ↦ degreeOf_linearMvExtension_le
    · exact zero_mem _
  let T : Finset (Fin (2 ^ n) → F) := univ.filter fun c ↦ c ∈ Code.closeCodewordsRel C g δ
  have h_T : (T.card : ℝ) ≤ ℓ := h_list.finset_card_le g T fun c h ↦ (mem_filter.mp h).2
  let bad : (Fin (2 ^ n) → F) → F → Prop := fun u a ↦
    roundPolynomial (dec u) w ≠ h.val ∧ (roundPolynomial (dec u) w).eval a = h.val.eval a
  have h_deg (u : Fin (2 ^ n) → F) :
      (roundPolynomial (dec u) w).degree < (degZ + degX + 1 : ℕ) :=
    (Polynomial.degree_le_of_natDegree_le
      (natDegree_roundPolynomial_le _ (h_dec_mem u) w h_w)).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
  have h_bad : ∀ u ∈ T, (univ.filter (bad u)).card ≤ degZ + degX + 1 := by
    intro u _
    by_cases h_ne : roundPolynomial (dec u) w = h.val
    · rw [filter_eq_empty_iff.mpr fun a _ h_a ↦ h_a.1 h_ne, card_empty]
      exact Nat.zero_le _
    · refine (card_le_card fun a h_a ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h_a).2.2⟩).trans
        (card_filter_eval_eq_lt (h_deg u)
          ((Polynomial.mem_degreeLE.mp h.property).trans_lt
            (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))) h_ne).le
  have h_count := card_filter_exists_le T bad h_bad
  have h_sub : {a | h.val.eval 0 + h.val.eval 1 = σ ∧
        δᵣ(foldWord ω g 1 a,
          ReedSolomon.constrainedCode (ω.subdomain 1) d (Utils.foldWeight w ![a])
            (h.val.eval a)) ≤ δ} ⊆
      {a | Λ𞁒(C', 0, ω.subdomain 1, foldWord ω g 1 a, δ) ≠
          (fun u ↦ foldWord ω u 1 a) '' Λ𞁒(C, 1, ω, g, δ)} ∪
        {a | ∃ u ∈ T, bad u a} := by
    rintro a ⟨h_sum, h_close⟩
    by_cases h_eq : Λ𞁒(C', 0, ω.subdomain 1, foldWord ω g 1 a, δ) =
        (fun u ↦ foldWord ω u 1 a) '' Λ𞁒(C, 1, ω, g, δ)
    swap
    · exact Or.inl h_eq
    refine Or.inr ?_
    obtain ⟨v, ⟨h_v_code, h_v_w⟩, h_dv⟩ :=
      (Code.relCloseToCode_iff_relCloseToCodeword_of_minDist _ δ).mp h_close
    have h_v_mem : v ∈ Λ𞁒(C', 0, ω.subdomain 1, foldWord ω g 1 a, δ) := by
      rw [blockRelDistanceBall_zero]
      exact ⟨h_v_code, by exact_mod_cast h_dv⟩
    rw [h_eq] at h_v_mem
    obtain ⟨u, h_u, rfl⟩ := h_v_mem
    have h_uT := listBlock_subset_listHamming δ C h_u
    obtain ⟨h_u_code, h_du⟩ := Code.mem_closeCodewordsRel_iff.mp h_uT
    have h_dec : dec u = linearMvExtension (ReedSolomon.toPolynomialLT ⟨u, h_u_code⟩) :=
      dite_eq_left h_u_code
    have h_u_eq : u = ReedSolomon.evalOnPoints (ω : Fin (2 ^ n) ↪ F) (powAlgHom (dec u)) := by
      rw [h_dec, powAlgHom_linearMvExtension]
      exact (funext fun i ↦ ReedSolomon.toPolynomial_eval_at_domain (c := ⟨u, h_u_code⟩)).symm
    have h_fold : foldWord ω u 1 a = ReedSolomon.evalOnPoints
        (ω.subdomain 1 : Fin (2 ^ (n - 1)) ↪ F) (powAlgHom (fixFirst (dec u) a)) := by
      rw [foldWord_eq_evalOnPoints_powAlgHom (g := ⟨dec u, h_dec_mem u⟩) (α := a) h_u_eq]
      congr 2
      unfold fixFirst
      refine congrArg (fun φ ↦ aeval φ (dec u)) (funext fun i ↦ ?_)
      refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp
      · simp only [Fin.succ_ne_zero, dite_false, Fin.cons_succ]
        rfl
    have h_fix_mem := fixFirst_mem_restrictDegree _ (h_dec_mem u) a
    have h_v_dec : linearMvExtension (ReedSolomon.toPolynomialLT ⟨foldWord ω u 1 a, h_v_code⟩) =
        fixFirst (dec u) a := by
      refine powAlgHom_injOn ((mem_restrictDegree_iff_degreeOf_le _ _).mpr
        fun _ ↦ degreeOf_linearMvExtension_le) h_fix_mem ?_
      rw [powAlgHom_linearMvExtension]
      refine evalOnPoints_injOn (ω.subdomain 1) (m := d) (by omega)
        (Polynomial.mem_degreeLT.mp (ReedSolomon.toPolynomialLT ⟨_, h_v_code⟩).property)
        (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
          ((natDegree_powAlgHom_le h_fix_mem).trans_lt (Nat.sub_lt (by positivity) one_pos)))) ?_
      rw [← h_fold]
      exact funext fun i ↦ ReedSolomon.toPolynomial_eval_at_domain (c := ⟨_, h_v_code⟩)
    have h_eval : (roundPolynomial (dec u) w).eval a = h.val.eval a := by
      rw [← sum_eval_foldWeight_fixFirst, ← h_v_dec]
      exact h_v_w
    refine Set.mem_ofPred.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, h_uT⟩, fun h_R ↦ h_far ?_, h_eval⟩
    have h_wc : ReedSolomon.weightConstraint (dec u) w σ := by
      unfold ReedSolomon.weightConstraint
      rw [← eval_zero_add_eval_one_roundPolynomial, h_R]
      exact h_sum
    rw [h_dec] at h_wc
    exact (Code.relDistFromCode_le_relDist_to_mem g u
      (show u ∈ ReedSolomon.constrainedCode ω (d + 1) w σ from ⟨h_u_code, h_wc⟩)).trans
      (by exact_mod_cast h_du)
  refine (uniformMass_mono h_sub).trans ((uniformMass_union_le _ _).trans ?_)
  rw [sumcheckError, ENNReal.coe_add]
  refine (add_le_add ?_ ?_).trans_eq (add_comm _ _)
  · rw [uniformMass_eq]
    convert h_pr using 4
    ext
    simp only [mem_filter, mem_univ, true_and]
    rfl
  · have h_card : ((univ.filter (· ∈ {a | ∃ u ∈ T, bad u a})).card : ℝ≥0) ≤
        (degZ + degX + 1 : ℕ) * ℓ := by
      have h_1 : ((univ.filter (· ∈ {a | ∃ u ∈ T, bad u a})).card : ℝ≥0) ≤
          T.card * (degZ + degX + 1 : ℕ) := by
        exact_mod_cast h_count
      have h_T' : (T.card : ℝ≥0) ≤ ℓ := by exact_mod_cast h_T
      rw [mul_comm]
      exact h_1.trans (mul_le_mul_of_nonneg_right h_T' (by positivity))
    rw [uniformMass_eq, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
      ← ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right h_card (by positivity))

end Claim

end Spec

end Whir

end
