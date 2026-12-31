/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ListDecodability
public import ArkLib.Data.CodingTheory.ProximityGenerator.Basic
public import ArkLib.Data.Finset.QueryCount
public import ArkLib.Data.Polynomial.CoefficientAgreement
public import ArkLib.ProofSystem.Whir.Spec.Shared.Transition
public import VCVioFoxglove.OracleComp.Bridge

/-! # WHIR: the bad events and errors of Theorem 5.2 of [ACFY24]

## Correspondence with [ACFY24]

* `finalCheck_mass`: Theorem 5.2, item 5 of its proof.
* `oodCollision_mass`: Lemma 4.25.
* `shift_mass`: Claim 5.4.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open LinearMvExtension
open scoped NNReal

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}

/-- There are distinct polynomials of degree less than `2 ^ m` whose evaluations on `L` are
`δ`-close to `f` and that agree at `z`: distinct `u, u' ∈ Λ(RS[F, L, m], f, δ)` with
`û(pow(z, m)) = û'(pow(z, m))`. -/
def OodCollision
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (m : ℕ)
    (f : Fin (2 ^ log_order) → F)
    (δ : ℝ≥0)
    (z : F) :
    Prop :=
  ∃ p ∈ Polynomial.degreeLT F (2 ^ m), ∃ p' ∈ Polynomial.degreeLT F (2 ^ m),
    p ≠ p' ∧
    (δᵣ(f, ReedSolomon.evalOnPoints (domain : Fin (2 ^ log_order) ↪ F) p) : ℝ≥0) ≤ δ ∧
    (δᵣ(f, ReedSolomon.evalOnPoints (domain : Fin (2 ^ log_order) ↪ F) p') : ℝ≥0) ≤ δ ∧
    p.eval z = p'.eval z

/-- `ε^fold`. -/
noncomputable def sumcheckError (F : Type) [Fintype F] (degZ degX : ℕ) (ℓ err : ℝ≥0) : ℝ≥0 :=
  (degZ + degX + 1 : ℕ) * ℓ / Fintype.card F + err

/-- `ε^out`. -/
noncomputable def outOfDomainError (F : Type) [Fintype F] (m : ℕ) (ℓ : ℝ≥0) : ℝ≥0 :=
  2 ^ m * ℓ ^ 2 / (2 * Fintype.card F)

/-- `ε^shift`. -/
noncomputable def shiftError (F : Type) [Fintype F] (t : ℕ) (δ ℓ : ℝ≥0) : ℝ≥0 :=
  (1 - δ) ^ t + ℓ * (t + 1) / Fintype.card F

/-- `ε^fin`. -/
def finalError (t : ℕ) (δ : ℝ≥0) : ℝ≥0 :=
  (1 - δ) ^ t

section Adequacy

open Classical in
/-- The fraction of the points of a finite type that lie in `S`: the mass of `S` under the uniform
law. -/
noncomputable def uniformMass {α : Type} [Fintype α] (S : Set α) : ENNReal :=
  ((Finset.univ.filter (· ∈ S)).card : ENNReal) / Fintype.card α

/-- `uniformMass` at an ambient decidability instance. -/
theorem uniformMass_eq {α : Type} [Fintype α] (S : Set α) [DecidablePred (· ∈ S)] :
    uniformMass S = ((Finset.univ.filter (· ∈ S)).card : ENNReal) / Fintype.card α := by
  unfold uniformMass
  congr 3
  exact Finset.filter_congr_decidable _ _ _

theorem uniformMass_mono {α : Type} [Fintype α] {S T : Set α} (h : S ⊆ T) :
    uniformMass S ≤ uniformMass T := by
  unfold uniformMass
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card fun x h_x ↦ ?_)) _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h_x ⊢
  exact h h_x

open Classical in
theorem uniformMass_union_le {α : Type} [Fintype α] (S T : Set α) :
    uniformMass (S ∪ T) ≤ uniformMass S + uniformMass T := by
  unfold uniformMass
  rw [ENNReal.div_add_div_same, ← Nat.cast_add]
  refine ENNReal.div_le_div_right (Nat.cast_le.mpr (le_trans
    (Finset.card_le_card (t := Finset.univ.filter (· ∈ S) ∪ Finset.univ.filter (· ∈ T))
      fun x h_x ↦ ?_)
    (Finset.card_union_le _ _))) _
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Set.mem_union]
    at h_x ⊢
  exact h_x

open OracleComp in
/-- One uniform draw satisfies `p` with probability at most the uniform mass of `p`, by Foxglove's
sampling rule and adequacy (`Foxglove.prEvent_uniformSample_le_of_card`). -/
theorem prEvent_uniformSample_le_of_mass
    {β : Type} [SampleableType β] [Fintype β] [Inhabited β]
    (p : β → Prop)
    (ε : ENNReal)
    (h : uniformMass {x | p x} ≤ ε) :
    Pr{let x ← $ᵗ β}[p x] ≤ ε := by
  classical
  rw [uniformMass_eq] at h
  exact Foxglove.prEvent_uniformSample_le_of_card p ε h

end Adequacy

section FinalQueries

open MvPolynomial ENNReal

variable {num_vars degZ degX : ℕ}

omit [DecidableEq F] in
/-- The encoding of `f̂` on a domain with `|L| ≥ 2 ^ m` lies in the constrained code of a weight
constraint that `f̂` satisfies. -/
theorem encode_mem_constrainedCode
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (h_domain : num_vars ≤ log_order)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars])
    (w : MvPolynomial (Fin (num_vars + 1)) F)
    (σ : F)
    (h_w : ReedSolomon.weightConstraint f_hat.val w σ) :
    encode domain f_hat ∈ ReedSolomon.constrainedCode domain num_vars w σ := by
  have h_deg : (powAlgHom f_hat.val).degree < (2 ^ num_vars : ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      ((natDegree_powAlgHom_le f_hat.2).trans_lt (Nat.sub_lt (by positivity) (by decide))))
  have h_code : encode domain f_hat ∈
      ReedSolomon.code (domain : Fin (2 ^ log_order) ↪ F) (2 ^ num_vars) :=
    ReedSolomon.evalOnPoints_mem_code_of_degree_lt h_deg
  have h_decode :
      linearMvExtension (ReedSolomon.toPolynomialLT ⟨encode domain f_hat, h_code⟩) = f_hat.val := by
    refine powAlgHom_injOn
      ((mem_restrictDegree_iff_degreeOf_le _ _).mpr fun _ ↦ degreeOf_linearMvExtension_le)
      f_hat.2 ?_
    rw [powAlgHom_linearMvExtension]
    exact ReedSolomon.toPolynomial_evalWord_of_degree_lt h_deg
      (by rw [Fintype.card_fin]; exact Nat.pow_le_pow_right (by decide) h_domain)
  refine ⟨h_code, ?_⟩
  change ReedSolomon.weightConstraint (linearMvExtension _) w σ
  rw [h_decode]
  exact h_w

/-- `t` uniform positions all land in `good` with probability `(|good| / |ι|) ^ t`. -/
theorem uniformMass_forall_mem
    {ι : Type} [Fintype ι]
    (good : Finset ι)
    (t : ℕ) :
    uniformMass {rs : Fin t → ι | ∀ ℓ, rs ℓ ∈ good} =
      ((good.card : ℝ≥0∞) / Fintype.card ι) ^ t := by
  classical
  rw [uniformMass_eq]
  change ((Finset.univ.filter fun rs : Fin t → ι ↦ ∀ ℓ, rs ℓ ∈ good).card : ℝ≥0∞) / _ = _
  rw [Finset.card_filter_forall_mem_fin, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_pow, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- Final queries: if `f` is `δ`-far from the constrained code, `t` uniform queries all agree with
the encoding of `f̂` with probability at most `(1 - δ) ^ t`. -/
theorem finalCheck_mass
    {t : ℕ}
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (δ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (weight : WeightPolynomial F num_vars degZ degX)
    (target : F)
    (f : Fin (2 ^ log_order) → F)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars])
    (h_state : ¬ δᵣ(f, ReedSolomon.constrainedCode domain num_vars weight.val target) ≤ δ) :
    uniformMass (α := Fin t → Fin (2 ^ log_order))
      {rs | finalCheck domain weight target f_hat rs (fun ℓ ↦ f (rs ℓ))} ≤
      (finalError t δ : ℝ≥0) := by
  by_cases h_w : ReedSolomon.weightConstraint f_hat.val weight.val target
  swap
  · rw [show {rs : Fin t → Fin (2 ^ log_order) |
        finalCheck domain weight target f_hat rs (fun ℓ ↦ f (rs ℓ))} = ∅ from
      Set.eq_empty_of_forall_notMem fun rs h ↦ h_w h.2]
    simp [uniformMass]
  let good : Finset (Fin (2 ^ log_order)) :=
    Finset.univ.filter fun i ↦ f i = encode domain f_hat i
  have h_sub : {rs : Fin t → Fin (2 ^ log_order) |
      finalCheck domain weight target f_hat rs (fun ℓ ↦ f (rs ℓ))} ⊆
      {rs | ∀ ℓ, rs ℓ ∈ good} :=
    fun rs h ℓ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h.1 ℓ).symm⟩
  have h_far : (δ : ℝ≥0∞) < δᵣ(f, encode domain f_hat) :=
    lt_of_not_ge fun h ↦ h_state
      ((Code.relDistFromCode_le_relDist_to_mem f (encode domain f_hat)
        (encode_mem_constrainedCode domain h_domain f_hat weight.val target h_w)).trans h)
  refine (uniformMass_mono h_sub).trans ?_
  rw [uniformMass_forall_mem, finalError, ENNReal.coe_pow]
  refine pow_le_pow_left' ?_ t
  have h_card : good.card + hammingDist f (encode domain f_hat) =
      Fintype.card (Fin (2 ^ log_order)) := by
    rw [hammingDist, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (fun i ↦ f i = encode domain f_hat i)
  have h_dist : ((δᵣ(f, encode domain f_hat) : ℚ≥0) : ℝ≥0∞) =
      (hammingDist f (encode domain f_hat) : ℝ≥0∞) / Fintype.card (Fin (2 ^ log_order)) := by
    rw [Code.relHammingDist, NNRat.cast, NNRatCast.nnratCast, ENNReal.instNNRatCast]
    simp only [NNRat.cast_div, NNRat.cast_natCast, ne_eq, Nat.cast_eq_zero, Fintype.card_ne_zero,
      not_false_eq_true, ENNReal.coe_div, ENNReal.coe_natCast]
  have h_sum : (good.card : ℝ≥0∞) / Fintype.card (Fin (2 ^ log_order)) +
      (hammingDist f (encode domain f_hat) : ℝ≥0∞) / Fintype.card (Fin (2 ^ log_order)) = 1 := by
    rw [ENNReal.div_add_div_same, ← Nat.cast_add, h_card]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.eq_sub_of_add_eq
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    h_sum]
  exact tsub_le_tsub_left (h_dist ▸ h_far).le 1

end FinalQueries

section OutOfDomain

open ENNReal Finset

variable [Fintype F]

/-- Two distinct polynomials of degree less than `d` agree at fewer than `d` points. -/
theorem card_filter_eval_eq_lt {d : ℕ} {p q : Polynomial F} (h_p : p.degree < d)
    (h_q : q.degree < d) (h_ne : p ≠ q) :
    (univ.filter fun z : F ↦ p.eval z = q.eval z).card < d := by
  have h_sub : p - q ≠ 0 := sub_ne_zero.mpr h_ne
  have h_deg : (p - q).degree < d := (Polynomial.degree_sub_le p q).trans_lt (max_lt h_p h_q)
  calc (univ.filter fun z : F ↦ p.eval z = q.eval z).card
      ≤ (p - q).roots.toFinset.card := card_le_card fun z h_z ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots h_sub, Polynomial.IsRoot,
          Polynomial.eval_sub, (mem_filter.mp h_z).2, sub_self]
    _ ≤ (p - q).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p - q).natDegree := Polynomial.card_roots' _
    _ < d := (Polynomial.natDegree_lt_iff_degree_lt h_sub).mpr h_deg

omit [DecidableEq F] [Fintype F] in
/-- Polynomials of degree less than `2 ^ m` with the same evaluations on a domain with
`|L| ≥ 2 ^ m` are equal. -/
theorem evalOnPoints_injOn
    (domain : Domain.SmoothCosetFftDomain log_order F) {m : ℕ} (h_domain : m ≤ log_order)
    {p q : Polynomial F} (h_p : p.degree < (2 ^ m : ℕ)) (h_q : q.degree < (2 ^ m : ℕ))
    (h : ReedSolomon.evalOnPoints (domain : Fin (2 ^ log_order) ↪ F) p =
      ReedSolomon.evalOnPoints (domain : Fin (2 ^ log_order) ↪ F) q) :
    p = q := by
  have h_card : (2 ^ m : ℕ) ≤ (univ : Finset (Fin (2 ^ log_order))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) h_domain
  exact Polynomial.eq_of_degrees_lt_of_eval_index_eq (univ : Finset (Fin (2 ^ log_order)))
    ((domain : Fin (2 ^ log_order) ↪ F).injective.injOn)
    (h_p.trans_le (by exact_mod_cast h_card)) (h_q.trans_le (by exact_mod_cast h_card))
    fun i _ ↦ congrFun h i

/-- Out-of-domain sample: two distinct polynomials `δ`-close to `f` agree at a uniform point with
probability at most `2 ^ m · ℓ² / (2 · |F|)`. -/
theorem oodCollision_mass
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (m : ℕ)
    (δ ℓ : ℝ≥0)
    (h_domain : m ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain : Fin (2 ^ log_order) ↪ F) (2 ^ m) :
        Set (Fin (2 ^ log_order) → F)) δ ℓ)
    (f : Fin (2 ^ log_order) → F) :
    uniformMass (α := F) {z | OodCollision domain m f δ z} ≤
      (outOfDomainError F m ℓ : ℝ≥0) := by
  classical
  let ev : Polynomial F → Fin (2 ^ log_order) → F :=
    ReedSolomon.evalOnPoints (domain : Fin (2 ^ log_order) ↪ F)
  let T : Finset (Fin (2 ^ log_order) → F) := univ.filter fun c ↦
    c ∈ Code.closeCodewordsRel
      (ReedSolomon.code (domain : Fin (2 ^ log_order) ↪ F) (2 ^ m) :
        Set (Fin (2 ^ log_order) → F)) f δ
  have h_T : (T.card : ℝ) ≤ ℓ := h_list.finset_card_le f T fun c h ↦ (mem_filter.mp h).2
  let bad : Finset (Fin (2 ^ log_order) → F) → F → Prop := fun A z ↦
    ∃ p p' : Polynomial F, p.degree < (2 ^ m : ℕ) ∧ p'.degree < (2 ^ m : ℕ) ∧
      ev p ∈ A ∧ ev p' ∈ A ∧ ev p ≠ ev p' ∧ p.eval z = p'.eval z
  have h_bad : ∀ A ∈ T.powersetCard 2, (univ.filter (bad A)).card ≤ 2 ^ m - 1 := by
    intro A h_A
    obtain ⟨c, c', h_ne, rfl⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp h_A).2
    by_cases h_ex : ∃ q q' : Polynomial F, q.degree < (2 ^ m : ℕ) ∧ q'.degree < (2 ^ m : ℕ) ∧
        ev q = c ∧ ev q' = c'
    · obtain ⟨q, q', h_q, h_q', rfl, rfl⟩ := h_ex
      have h_qq : q ≠ q' := fun h ↦ h_ne (h ▸ rfl)
      refine Nat.le_sub_one_of_lt (lt_of_le_of_lt (card_le_card fun z h_z ↦ ?_)
        (card_filter_eval_eq_lt h_q h_q' h_qq))
      obtain ⟨p, p', h_p, h_p', h_pA, h_pA', h_pp, h_eval⟩ := (mem_filter.mp h_z).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at h_pA h_pA'
      rcases h_pA with h_1 | h_1 <;> rcases h_pA' with h_2 | h_2
      · exact absurd (h_1.trans h_2.symm) h_pp
      · rw [← evalOnPoints_injOn domain h_domain h_p h_q h_1,
          ← evalOnPoints_injOn domain h_domain h_p' h_q' h_2]
        exact h_eval
      · rw [← evalOnPoints_injOn domain h_domain h_p h_q' h_1,
          ← evalOnPoints_injOn domain h_domain h_p' h_q h_2]
        exact h_eval.symm
      · exact absurd (h_1.trans h_2.symm) h_pp
    · refine le_trans (le_of_eq (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun z _ h_z ↦ ?_)))
        (Nat.zero_le _)
      obtain ⟨p, p', h_p, h_p', h_pA, h_pA', h_pp, -⟩ := h_z
      simp only [mem_insert, mem_singleton] at h_pA h_pA'
      rcases h_pA with h_1 | h_1 <;> rcases h_pA' with h_2 | h_2
      · exact h_pp (h_1.trans h_2.symm)
      · exact h_ex ⟨p, p', h_p, h_p', h_1, h_2⟩
      · exact h_ex ⟨p', p, h_p', h_p, h_2, h_1⟩
      · exact h_pp (h_1.trans h_2.symm)
  have h_count := card_filter_exists_le (T.powersetCard 2) bad h_bad
  have h_sub : (univ.filter (· ∈ {z | OodCollision domain m f δ z})) ⊆
      univ.filter fun z ↦ ∃ A ∈ T.powersetCard 2, bad A z := by
    intro z h_z
    obtain ⟨p, h_p, p', h_p', h_ne, h_d, h_d', h_eval⟩ := (mem_filter.mp h_z).2
    rw [Polynomial.mem_degreeLT] at h_p h_p'
    have h_ev : ev p ≠ ev p' := fun h ↦ h_ne (evalOnPoints_injOn domain h_domain h_p h_p' h)
    have h_mem (q : Polynomial F) (h_q : q.degree < (2 ^ m : ℕ))
        (h_dq : (δᵣ(f, ev q) : ℝ≥0) ≤ δ) : ev q ∈ T :=
      mem_filter.mpr ⟨mem_univ _, Code.mem_closeCodewordsRel_iff.mpr
        ⟨ReedSolomon.evalOnPoints_mem_code_of_degree_lt h_q, by exact_mod_cast h_dq⟩⟩
    refine mem_filter.mpr ⟨mem_univ _, {ev p, ev p'},
      mem_powersetCard.mpr ⟨?_, card_pair h_ev⟩, p, p', h_p, h_p', by simp, by simp, h_ev, h_eval⟩
    intro c h_c
    rcases mem_insert.mp h_c with rfl | h_c
    · exact h_mem p h_p h_d
    · rw [mem_singleton.mp h_c]
      exact h_mem p' h_p' h_d'
  have h_card : ((univ.filter (· ∈ {z | OodCollision domain m f δ z})).card : ℝ) ≤
      2 ^ m * ℓ ^ 2 / 2 := by
    have h_1 : ((univ.filter (· ∈ {z | OodCollision domain m f δ z})).card : ℝ) ≤
        (T.card.choose 2 : ℝ) * ((2 ^ m - 1 : ℕ) : ℝ) := by
      have := (card_le_card h_sub).trans h_count
      rw [card_powersetCard] at this
      exact_mod_cast this
    have h_2 : (T.card.choose 2 : ℝ) ≤ ℓ ^ 2 / 2 := by
      rw [Nat.cast_choose_two]
      have h_0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
      nlinarith [h_T, h_0]
    have h_3 : ((2 ^ m - 1 : ℕ) : ℝ) ≤ 2 ^ m := by
      exact_mod_cast Nat.sub_le _ _
    calc _ ≤ (T.card.choose 2 : ℝ) * ((2 ^ m - 1 : ℕ) : ℝ) := h_1
      _ ≤ ℓ ^ 2 / 2 * 2 ^ m := mul_le_mul h_2 h_3 (Nat.cast_nonneg _) (by positivity)
      _ = 2 ^ m * ℓ ^ 2 / 2 := by ring
  have h_F : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h_nn : ((univ.filter (· ∈ {z | OodCollision domain m f δ z})).card : ℝ≥0) /
      (Fintype.card F : ℝ≥0) ≤ 2 ^ m * ℓ ^ 2 / (2 * Fintype.card F) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← div_div]
    exact div_le_div_of_nonneg_right h_card h_F.le
  rw [uniformMass_eq, outOfDomainError, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
    ← ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact ENNReal.coe_le_coe.mpr h_nn

end OutOfDomain

section Shift

open ENNReal Finset MvPolynomial

variable {m : ℕ}

omit [DecidableEq F] in
/-- A multilinear polynomial is the multilinear extension of its values on the hypercube. -/
theorem sum_eval_mul_eval_eqPolynomial (p : MvPolynomial (Fin m) F)
    (h_p : p ∈ restrictDegree (Fin m) F 1) (z : Fin m → F) :
    ∑ b : Fin m → Fin 2, eval (fun i ↦ ((b i : ℕ) : F)) p *
      eval (fun i ↦ ((b i : ℕ) : F)) (eqPolynomial z) = eval z p := by
  have h_mle : p = MLE p.toEvalsZeroOne := by
    rw [← sub_eq_zero]
    refine eq_zero_of_degreeOf_le_one_of_eval_zeroOne_eq_zero _ (fun i ↦ ?_) fun x ↦ ?_
    · exact (degreeOf_sub_le i _ _).trans (max_le
        ((mem_restrictDegree_iff_degreeOf_le _ _).mp h_p i) (MLE_degreeOf _ i))
    · rw [map_sub, MLE_eval_zeroOne, toEvalsZeroOne, sub_self]
  conv_rhs => rw [h_mle, MLE_eval]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm, eqTilde, eqPolynomial_symm]
  simp [toEvalsZeroOne]

omit [DecidableEq F] in
/-- The weight constraint of `ŵ + Z · ∑ᵢ γ^(i+1) · eq(zᵢ, X)` on a multilinear `û` is
`∑_b ŵ(û(b), b) + ∑ᵢ γ^(i+1) · û(zᵢ) = σ`. -/
theorem weightConstraint_add_iff {q : ℕ} (u : MvPolynomial (Fin m) F)
    (h_u : u ∈ restrictDegree (Fin m) F 1) (w : MvPolynomial (Fin (m + 1)) F) (γ : F)
    (zs : Fin (q + 1) → Fin m → F) (σ : F) :
    ReedSolomon.weightConstraint u
        (w + X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) * rename Fin.succ (eqPolynomial (zs i)))
        σ ↔
      (∑ b : Fin m → Fin 2, w.eval (ReedSolomon.toWeightAssignment u b)) +
        ∑ i : Fin (q + 1), γ ^ (i.val + 1) * eval (zs i) u = σ := by
  unfold ReedSolomon.weightConstraint
  have h_term (b : Fin m → Fin 2) :
      eval (ReedSolomon.toWeightAssignment u b)
        (w + X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
          rename Fin.succ (eqPolynomial (zs i))) =
      eval (ReedSolomon.toWeightAssignment u b) w +
        ∑ i : Fin (q + 1), γ ^ (i.val + 1) *
          (eval (fun i ↦ ((b i : ℕ) : F)) u *
            eval (fun i ↦ ((b i : ℕ) : F)) (eqPolynomial (zs i))) := by
    simp only [map_add, map_mul, eval_X, map_sum, map_pow, eval_C, eval_rename,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h_0 : ReedSolomon.toWeightAssignment u b 0 = eval (fun i ↦ ((b i : ℕ) : F)) u := rfl
    have h_s : ReedSolomon.toWeightAssignment u b ∘ Fin.succ = fun i ↦ ((b i : ℕ) : F) := rfl
    rw [h_0, h_s]
    ring
  simp only [h_term, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_eval_mul_eval_eqPolynomial u h_u]

variable {degZ degX : ℕ}

omit [Field F] in
/-- A word that is `δ`-far from a code agrees with each codeword on at most a `1 - δ` fraction of
the positions. -/
theorem card_agree_div_le
    (C : Set (Fin (2 ^ log_order) → F)) (δ : ℝ≥0)
    (f u : Fin (2 ^ log_order) → F)
    (h_u : u ∈ C)
    (h_state : ¬ δᵣ(f, C) ≤ δ) :
    ((univ.filter fun i ↦ f i = u i).card : ℝ≥0∞) / Fintype.card (Fin (2 ^ log_order)) ≤
      ((1 - δ : ℝ≥0) : ℝ≥0∞) := by
  have h_far : (δ : ℝ≥0∞) < δᵣ(f, u) :=
    lt_of_not_ge fun h ↦ h_state ((Code.relDistFromCode_le_relDist_to_mem f u h_u).trans h)
  have h_card : (univ.filter fun i ↦ f i = u i).card + hammingDist f u =
      Fintype.card (Fin (2 ^ log_order)) := by
    rw [hammingDist, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not (fun i ↦ f i = u i)
  have h_dist : ((δᵣ(f, u) : ℚ≥0) : ℝ≥0∞) =
      (hammingDist f u : ℝ≥0∞) / Fintype.card (Fin (2 ^ log_order)) := by
    rw [Code.relHammingDist, NNRat.cast, NNRatCast.nnratCast, ENNReal.instNNRatCast]
    simp only [NNRat.cast_div, NNRat.cast_natCast, ne_eq, Nat.cast_eq_zero, Fintype.card_ne_zero,
      not_false_eq_true, ENNReal.coe_div, ENNReal.coe_natCast]
  have h_sum : ((univ.filter fun i ↦ f i = u i).card : ℝ≥0∞) /
        Fintype.card (Fin (2 ^ log_order)) +
      (hammingDist f u : ℝ≥0∞) / Fintype.card (Fin (2 ^ log_order)) = 1 := by
    rw [ENNReal.div_add_div_same, ← Nat.cast_add, h_card]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.eq_sub_of_add_eq
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    h_sum]
  exact tsub_le_tsub_left (h_dist ▸ h_far).le 1

variable [Fintype F]

/-- Shift queries and combination randomness. If `f` is `δ`-far from the constrained code and no two
candidates for `g` agree at the out-of-domain point, then `g` is `δ'`-close to the constrained code
of the next statement with probability at most `(1 - δ) ^ t + ℓ · (t + 1) / |F|` over the shift
queries and the combination randomness. -/
theorem shift_mass
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_domain : m ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F) (2 ^ m) :
        Set (Fin (2 ^ log_order') → F)) δ' ℓ)
    (weight : WeightPolynomial F m degZ degX)
    (target : F)
    (f : Fin (2 ^ log_order) → F)
    (g : Fin (2 ^ log_order') → F)
    (z0 y0 : F)
    (h_state : ¬ δᵣ(f, ReedSolomon.constrainedCode domain m weight.val target) ≤ δ)
    (h_ood : ¬ OodCollision domain' m g δ' z0) :
    uniformMass (α := (Fin t → Fin (2 ^ log_order)) × F)
      {c | δᵣ(g, ReedSolomon.constrainedCode domain' m
        (nextStatement domain weight target z0 y0 c.1 c.2
          (fun j ↦ f (c.1 j))).weightPolynomial.val
        (nextStatement domain weight target z0 y0 c.1 c.2 (fun j ↦ f (c.1 j))).target) ≤ δ'} ≤
      (shiftError F t δ ℓ : ℝ≥0) := by
  classical
  let code' : Set (Fin (2 ^ log_order') → F) :=
    ReedSolomon.code (domain' : Fin (2 ^ log_order') ↪ F) (2 ^ m)
  let T : Finset (Fin (2 ^ log_order') → F) := univ.filter fun c ↦
    c ∈ Code.closeCodewordsRel code' g δ'
  have h_T : (T.card : ℝ) ≤ ℓ := h_list.finset_card_le g T fun c h ↦ (mem_filter.mp h).2
  let dec : (Fin (2 ^ log_order') → F) → MvPolynomial (Fin m) F := fun c ↦
    if h : c ∈ code' then linearMvExtension (ReedSolomon.toPolynomialLT ⟨c, h⟩) else 0
  have h_dec_mem (c : Fin (2 ^ log_order') → F) : dec c ∈ restrictDegree (Fin m) F 1 := by
    simp only [dec]
    split_ifs
    · exact (mem_restrictDegree_iff_degreeOf_le _ _).mpr fun _ ↦ degreeOf_linearMvExtension_le
    · exact zero_mem _
  let D : (Fin (2 ^ log_order') → F) → (Fin t → Fin (2 ^ log_order)) → Fin (t + 2) → F :=
    fun c zs ↦ Fin.cons
      ((∑ b : Fin m → Fin 2, weight.val.eval (ReedSolomon.toWeightAssignment (dec c) b)) - target)
      (Fin.cons (eval (powPoint m z0) (dec c) - y0)
        fun j ↦ eval (powPoint m (domain (zs j))) (dec c) - f (zs j))
  have h_event : ∀ c : (Fin t → Fin (2 ^ log_order)) × F,
      δᵣ(g, ReedSolomon.constrainedCode domain' m
        (nextStatement domain weight target z0 y0 c.1 c.2
          (fun j ↦ f (c.1 j))).weightPolynomial.val
        (nextStatement domain weight target z0 y0 c.1 c.2 (fun j ↦ f (c.1 j))).target) ≤ δ' →
      ∃ u ∈ T, ∑ i : Fin (t + 2), D u c.1 i * c.2 ^ (i : ℕ) = 0 := by
    rintro ⟨zs, γ⟩ h_c
    obtain ⟨u, ⟨h_code, h_w⟩, h_du⟩ :=
      (Code.relCloseToCode_iff_relCloseToCodeword_of_minDist g δ').mp h_c
    refine ⟨u, mem_filter.mpr ⟨mem_univ _, Code.mem_closeCodewordsRel_iff.mpr
      ⟨h_code, by exact_mod_cast h_du⟩⟩, ?_⟩
    have h_dec : dec u = linearMvExtension (ReedSolomon.toPolynomialLT ⟨u, h_code⟩) :=
      dite_eq_left h_code
    change ReedSolomon.weightConstraint
      (linearMvExtension (ReedSolomon.toPolynomialLT ⟨u, h_code⟩))
      (weight.val + X 0 * ∑ i : Fin (t + 1), C γ ^ (i.val + 1) *
        rename Fin.succ (eqPolynomial (powPoint m
          ((Fin.cases z0 (domain ∘ zs) : Fin (t + 1) → F) i))))
      (target + γ * y0 + ∑ j : Fin t, γ ^ (j.1 + 2) * f (zs j)) at h_w
    rw [← h_dec, weightConstraint_add_iff _ (h_dec_mem u)] at h_w
    rw [Fin.sum_univ_succ] at h_w
    simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, Function.comp_apply,
      zero_add, pow_one] at h_w
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [D, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one,
      zero_add, pow_one]
    have h_s : ∑ j : Fin t, (eval (powPoint m (domain (zs j))) (dec u) - f (zs j)) *
          γ ^ (j.val + 1 + 1) =
        ∑ j : Fin t, γ ^ (j.val + 1 + 1) * eval (powPoint m (domain (zs j))) (dec u) -
          ∑ j : Fin t, γ ^ (j.val + 2) * f (zs j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h_s]
    linear_combination h_w
  have h_T_mem : ∀ u ∈ T, u ∈ code' ∧ (δᵣ(g, u) : ℝ) ≤ δ' := fun u h_u ↦
    Code.mem_closeCodewordsRel_iff.mp (mem_filter.mp h_u).2
  have h_unique : ∀ u ∈ T, ∀ u' ∈ T, eval (powPoint m z0) (dec u) = y0 →
      eval (powPoint m z0) (dec u') = y0 → u = u' := by
    intro u h_u u' h_u' h_0 h_0'
    by_contra h_ne
    obtain ⟨h_c, h_d⟩ := h_T_mem u h_u
    obtain ⟨h_c', h_d'⟩ := h_T_mem u' h_u'
    have h_eval (v : Fin (2 ^ log_order') → F) (h_v : v ∈ code') :
        (ReedSolomon.toPolynomialLT ⟨v, h_v⟩).val.eval z0 = eval (powPoint m z0) (dec v) := by
      rw [show dec v = linearMvExtension (ReedSolomon.toPolynomialLT ⟨v, h_v⟩) from
          dite_eq_left h_v,
        ← powAlgHom_linearMvExtension (ReedSolomon.toPolynomialLT ⟨v, h_v⟩), eval_powAlgHom]
      rfl
    have h_ev (v : Fin (2 ^ log_order') → F) (h_v : v ∈ code') :
        ReedSolomon.evalOnPoints (domain' : Fin (2 ^ log_order') ↪ F)
          (ReedSolomon.toPolynomialLT ⟨v, h_v⟩).val = v :=
      funext fun i ↦ ReedSolomon.toPolynomial_eval_at_domain (c := ⟨v, h_v⟩)
    refine h_ood ⟨(ReedSolomon.toPolynomialLT ⟨u, h_c⟩).val,
      (ReedSolomon.toPolynomialLT ⟨u, h_c⟩).2,
      (ReedSolomon.toPolynomialLT ⟨u', h_c'⟩).val, (ReedSolomon.toPolynomialLT ⟨u', h_c'⟩).2,
      fun h ↦ h_ne ?_, ?_, ?_, ?_⟩
    · rw [← h_ev u h_c, ← h_ev u' h_c', h]
    · rw [h_ev u h_c]
      exact_mod_cast h_d
    · rw [h_ev u' h_c']
      exact_mod_cast h_d'
    · rw [h_eval u h_c, h_eval u' h_c', h_0, h_0']
  let good : Finset (Fin (2 ^ log_order)) := univ.filter fun i ↦ ∃ u ∈ T,
    (∑ b : Fin m → Fin 2, weight.val.eval (ReedSolomon.toWeightAssignment (dec u) b)) = target ∧
    eval (powPoint m z0) (dec u) = y0 ∧ eval (powPoint m (domain i)) (dec u) = f i
  have h_good : (good.card : ℝ≥0∞) / Fintype.card (Fin (2 ^ log_order)) ≤
      ((1 - δ : ℝ≥0) : ℝ≥0∞) := by
    by_cases h_ne : good.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp h_ne]
      simp
    obtain ⟨i₀, h_i₀⟩ := h_ne
    obtain ⟨u, h_u, h_A, h_0, -⟩ := (mem_filter.mp h_i₀).2
    refine le_trans (ENNReal.div_le_div_right (Nat.cast_le.mpr (card_le_card fun i h_i ↦ ?_)) _)
      (card_agree_div_le (ReedSolomon.constrainedCode domain m weight.val target) δ f
        (encode domain ⟨dec u, h_dec_mem u⟩)
        (encode_mem_constrainedCode domain h_domain ⟨dec u, h_dec_mem u⟩ weight.val target h_A)
        h_state)
    obtain ⟨u', h_u', -, h_0', h_i'⟩ := (mem_filter.mp h_i).2
    rw [← h_unique u h_u u' h_u' h_0 h_0'] at h_i'
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [← h_i']
    exact (eval_powAlgHom _ _).symm
  let E1 : Finset ((Fin t → Fin (2 ^ log_order)) × F) := univ.filter fun c ↦
    ∃ u ∈ T, (∃ i, D u c.1 i ≠ 0) ∧ ∑ i : Fin (t + 2), D u c.1 i * c.2 ^ (i : ℕ) = 0
  let E2 : Finset ((Fin t → Fin (2 ^ log_order)) × F) :=
    (univ.filter fun zs : Fin t → Fin (2 ^ log_order) ↦ ∀ j, zs j ∈ good) ×ˢ univ
  have h_sub : (univ.filter (· ∈ {c : (Fin t → Fin (2 ^ log_order)) × F |
      δᵣ(g, ReedSolomon.constrainedCode domain' m
        (nextStatement domain weight target z0 y0 c.1 c.2
          (fun j ↦ f (c.1 j))).weightPolynomial.val
        (nextStatement domain weight target z0 y0 c.1 c.2 (fun j ↦ f (c.1 j))).target) ≤ δ'})) ⊆
      E1 ∪ E2 := by
    intro c h_c
    obtain ⟨u, h_u, h_sum⟩ := h_event c (mem_filter.mp h_c).2
    by_cases h_D : ∃ i, D u c.1 i ≠ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, u, h_u, h_D, h_sum⟩)
    · simp only [ne_eq, not_exists, not_not] at h_D
      refine mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun j ↦ ?_⟩,
        mem_univ _⟩)
      refine mem_filter.mpr ⟨mem_univ _, u, h_u, ?_, ?_, ?_⟩
      · exact sub_eq_zero.mp (h_D 0)
      · exact sub_eq_zero.mp (h_D 1)
      · exact sub_eq_zero.mp (h_D j.succ.succ)
  have h_E1 : E1.card ≤ (2 ^ log_order) ^ t * (T.card * (t + 1)) := by
    have h_fiber (zs : Fin t → Fin (2 ^ log_order)) :
        (univ.filter fun γ : F ↦ ∃ u ∈ T, (∃ i, D u zs i ≠ 0) ∧
          ∑ i : Fin (t + 2), D u zs i * γ ^ (i : ℕ) = 0).card ≤ T.card * (t + 1) := by
      refine card_filter_exists_le T
        (fun u γ ↦ (∃ i, D u zs i ≠ 0) ∧ ∑ i : Fin (t + 2), D u zs i * γ ^ (i : ℕ) = 0)
        fun u _ ↦ ?_
      by_cases h_D : ∃ i, D u zs i ≠ 0
      · exact le_trans
          (card_le_card fun γ h ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩)
          (Polynomial.card_powerBatch_eq_zero_le (D u zs) h_D)
      · rw [filter_eq_empty_iff.mpr fun γ _ h ↦ h_D h.1, card_empty]
        exact Nat.zero_le _
    calc E1.card = ∑ zs : Fin t → Fin (2 ^ log_order), (E1.filter (·.1 = zs)).card :=
          card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _
      _ ≤ ∑ _zs : Fin t → Fin (2 ^ log_order), T.card * (t + 1) :=
          sum_le_sum fun zs _ ↦ le_trans
            (card_le_card_of_injOn Prod.snd
              (fun a h_a ↦ by
                obtain ⟨h_E, h_zs⟩ := mem_filter.mp h_a
                exact mem_filter.mpr ⟨mem_univ _, h_zs ▸ (mem_filter.mp h_E).2⟩)
              (fun a h_a b h_b h ↦ Prod.ext
                ((mem_filter.mp h_a).2.trans (mem_filter.mp h_b).2.symm) h))
            (h_fiber zs)
      _ = (2 ^ log_order) ^ t * (T.card * (t + 1)) := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
            smul_eq_mul]
  have h_E2 : E2.card = good.card ^ t * Fintype.card F := by
    rw [card_product, card_filter_forall_mem_fin, card_univ]
  have h_E : ((univ.filter (· ∈ {c : (Fin t → Fin (2 ^ log_order)) × F |
      δᵣ(g, ReedSolomon.constrainedCode domain' m
        (nextStatement domain weight target z0 y0 c.1 c.2
          (fun j ↦ f (c.1 j))).weightPolynomial.val
        (nextStatement domain weight target z0 y0 c.1 c.2
          (fun j ↦ f (c.1 j))).target) ≤ δ'})).card : ℝ≥0∞) ≤
      ((2 ^ log_order) ^ t : ℕ) * ((T.card * (t + 1) : ℕ) : ℝ≥0∞) +
        (good.card : ℝ≥0∞) ^ t * (Fintype.card F : ℝ≥0∞) := by
    have h := (card_le_card h_sub).trans ((card_union_le _ _).trans
      (add_le_add h_E1 (le_of_eq h_E2)))
    exact_mod_cast h
  have h_N0 : (((2 ^ log_order) ^ t : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have h_NT : (((2 ^ log_order) ^ t : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have h_F0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h_FT : (Fintype.card F : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [uniformMass_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul]
  refine (ENNReal.div_le_div_right h_E _).trans ?_
  rw [ENNReal.add_div, ENNReal.mul_div_mul_left _ _ h_N0 h_NT,
    ENNReal.mul_div_mul_right _ _ h_F0 h_FT, shiftError, ENNReal.coe_add, add_comm]
  refine add_le_add ?_ ?_
  · rw [Nat.cast_pow, div_eq_mul_inv, ENNReal.inv_pow, ← mul_pow, ← div_eq_mul_inv,
      ENNReal.coe_pow]
    refine pow_le_pow_left' ?_ t
    rwa [Fintype.card_fin] at h_good
  · have h_T' : (T.card : ℝ≥0) ≤ ℓ := by exact_mod_cast h_T
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
      ← ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    refine ENNReal.coe_le_coe.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
    push_cast
    exact mul_le_mul_of_nonneg_right h_T' (by positivity)

end Shift

end Spec

end Whir

end
