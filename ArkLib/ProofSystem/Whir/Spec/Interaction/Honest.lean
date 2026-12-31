/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Whir.Spec.Interaction.Basic
public import ArkLib.ProofSystem.Whir.Spec.SumcheckRound

/-!
# WHIR: the relations of completeness and the honest prover

`roundRelation` and `relation` say that the oracle is the encoding of the witness and that the
weighted sum has the claimed value. The `honest_*` theorems state that each move of the honest
prover passes the verifier's check and keeps the relation. They are stated on Mathlib polynomials
and do not depend on the scripts.

## Correspondence with [ACFY24]

* `honest_foldOracle`: Claim 4.15.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose]
public section

namespace Whir

namespace Spec

open Interactive Interactive.Choreo OracleComp Polynomial MvPolynomial

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

/-- `IsHonest` after `k` sumcheck rounds. -/
def roundRelation
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : ℕ) :
    Set
      ((SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) ×
        Witness F num_vars) :=
  { x | ∃ h : k ≤ num_vars,
    IsHonest domain ⟨k, Nat.lt_succ_of_le h⟩ x.1.1.1 x.1.1.1.target x.1.1.2 x.1.2 x.2.f_hat }

omit [DecidableEq F] in
/-- The word is the encoding of `f̂` and `∑_b ŵ(f̂(b), b) = σ`. -/
def relation
    (domain : Domain.SmoothCosetFftDomain log_order F) :
    Set
      ((Statement F num_vars degZ degX × (wordSlot F log_order).bundle.Data) ×
        Witness F num_vars) :=
  { x | x.1.2 = encode domain x.2.f_hat ∧
    ReedSolomon.weightConstraint x.2.f_hat.val x.1.1.weightPolynomial.val x.1.1.target }

section Honest

omit [DecidableEq F] in
/-- `∑_b ŵ(f̂(α, b), α, b)`, the sum in the weight constraint after the rounds `α`, is the
sumcheck sum of `ŵ(f̂(X), X)` over the hypercube with the prefix `α`. -/
theorem sum_eval_foldWeight_fixPrefix
    (k : Fin (num_vars + 1))
    (weight : WeightPolynomial F num_vars degZ degX)
    (f_hat : F⦃≤ 1⦄[X Fin num_vars])
    (α : Fin k → F) :
    ∑ b : Fin (num_vars - k) → Fin 2,
        eval (ReedSolomon.toWeightAssignment (fixPrefix _ k f_hat α).val b)
          (Utils.foldWeight weight.val α) =
      ∑ x ∈ (Finset.univ.map (booleanDomain F)) ^ᶠ (num_vars - k),
        eval (Fin.append α x ∘ Fin.cast (by omega))
          (Witness.composePolynomials f_hat weight).val := by
  classical
  rw [Finset.map_eq_image, Fintype.piFinset_image, Fintype.piFinset_univ,
    Finset.sum_image fun b _ b' _ h ↦ funext fun i ↦ (booleanDomain F).injective (congrFun h i)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Utils.foldWeight, eval_eval₂_C, Witness.composePolynomials, eval_eval₂_C]
  refine congrArg (fun x ↦ eval x weight.val) (funext fun i ↦ ?_)
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp only [Fin.cases_zero, MvPolynomial.eval_X]
    exact eval_fixFirstVariablesOfMQP_append _ _ _ _
  · simp only [Fin.cases_succ, MvPolynomial.eval_X]
    split_ifs with h_i
    · simp [Fin.append, Fin.addCases, h_i]
      rfl
    · simp [Fin.append, Fin.addCases, h_i, ReedSolomon.toWeightAssignment, booleanDomain,
        Fin.subNat]

omit [DecidableEq F] in
/-- The honest round polynomial passes the sumcheck check and keeps the relation. -/
theorem honest_sumcheckRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : Fin (num_vars + 1)}
    (j : Fin k)
    (statement : Statement F num_vars degZ degX)
    (α : Fin j → F)
    (f : Fin (2 ^ log_order) → F)
    (w : Witness F num_vars)
    (h_rel : (((statement, α), f), w) ∈ roundRelation domain j) :
    letI h :=
      Sumcheck.Spec.SingleRound.projectedRoundPolynomial F num_vars (degZ + degX)
        (booleanDomain F) (j.castLE (by omega)) α
        (Witness.composePolynomials w.f_hat statement.weightPolynomial)
    h.val.eval 0 + h.val.eval 1 = statement.target ∧
    ∀ a, ((({ statement with target := h.val.eval a }, Fin.snoc α a), f), w) ∈
      roundRelation domain (j + 1) := by
  obtain ⟨h_j, h_enc, h_w⟩ := h_rel
  let i : Fin num_vars := j.castLE (by omega)
  let p := Witness.composePolynomials w.f_hat statement.weightPolynomial
  have h_round : (((⟨statement.target, α⟩ : Sumcheck.Spec.StatementRound F num_vars i.castSucc),
      fun _ ↦ p), ()) ∈
      Sumcheck.Spec.relationRound F num_vars (degZ + degX) (booleanDomain F) i.castSucc := by
    change _ = _
    rw [← h_w]
    exact (sum_eval_foldWeight_fixPrefix ⟨j, by omega⟩ _ _ α).symm
  refine ⟨?_, fun a ↦ ⟨by omega, h_enc, ?_⟩⟩
  · have h_sum := Sumcheck.Spec.SingleRound.projected_sum_of_relationRound F num_vars
      (degZ + degX) (booleanDomain F) i _ p h_round
    rw [Finset.sum_map_toList] at h_sum
    simpa [Fin.sum_univ_two, booleanDomain] using h_sum
  · unfold ReedSolomon.weightConstraint
    rw [sum_eval_foldWeight_fixPrefix ⟨j + 1, by omega⟩]
    exact Sumcheck.Spec.SingleRound.relationRound_projected_output F num_vars (degZ + degX)
      (booleanDomain F) i ⟨statement.target, α⟩ p a

/-- The fold of the honest word is the encoding of `f̂(α, ·)`. -/
theorem honest_foldOracle
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (w : Witness F num_vars)
    (h_rel : (((statement, α), f), w) ∈ roundRelation domain k) :
    (((⟨statement.target, statement.weightPolynomial.fold α⟩ :
          Statement F (num_vars - k) degZ degX),
        ProximityGap.iteratedFoldWord domain f k α),
      (⟨fixPrefix _ k w.f_hat α⟩ : Witness F (num_vars - k))) ∈
      relation (domain.subdomain k) := by
  obtain ⟨_, h_enc, h_w⟩ := h_rel
  refine ⟨?_, h_w⟩
  change ProximityGap.iteratedFoldWord domain f k α =
    encode (domain.subdomain k) (fixPrefix _ k w.f_hat α)
  change f = encode domain w.f_hat at h_enc
  subst h_enc
  obtain ⟨_ | k, h_k⟩ := k
  · have h_α : α = Fin.elim0 := funext fun i ↦ i.elim0
    subst h_α
    have h_fix : fixPrefix num_vars ⟨0, h_k⟩ w.f_hat Fin.elim0 = w.f_hat :=
      Subtype.ext (fixFirstVariablesOfMQP_zero _ _)
    change encode domain w.f_hat = encode (domain.subdomain 0) _
    rw [h_fix, Domain.CosetFftDomain.subdomain_zero_eq_self]
  · have : ProximityGap.FoldingContext (k + 1) num_vars log_order :=
      ProximityGap.FoldingContext.mk' (by omega) (by omega) h_domain
    rw [encode, ProximityGap.iteratedFoldWord_eq_evalOnPoints_powAlgHom (g := w.f_hat) rfl, encode]
    have h_fix : (fixPrefix num_vars ⟨k + 1, h_k⟩ w.f_hat α).val =
        MvPolynomial.aeval (fun i : Fin num_vars ↦ if h : i.val < k + 1 then
          MvPolynomial.C (α ⟨i.val, h⟩) else MvPolynomial.X
            (⟨i.val - (k + 1), by have := i.isLt; omega⟩ : Fin (num_vars - (k + 1))))
          w.f_hat.val :=
      fixFirstVariablesOfMQP_eq_aeval _ _ _
    rw [h_fix]

omit [DecidableEq F] in
/-- The honest code switch keeps the relation. -/
theorem honest_codeSwitch
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {log_order' : ℕ}
    (domain' : Domain.SmoothCosetFftDomain log_order' F)
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (f : Fin (2 ^ log_order) → F)
    (w : Witness F num_vars)
    (h_rel : ((statement, f), w) ∈ relation domain)
    (z0 : F)
    (c : (Fin t → Fin (2 ^ log_order)) × F) :
    (((nextStatement domain statement.weightPolynomial statement.target z0
          ((LinearMvExtension.powAlgHom w.f_hat.val).eval z0) c.1 c.2 (fun j ↦ f (c.1 j)),
        (Fin.elim0 : Fin 0 → F)),
      encode domain' w.f_hat), w) ∈
      roundRelation domain' 0 := by
  obtain ⟨h_enc, h_w⟩ := h_rel
  change f = encode domain w.f_hat at h_enc
  subst h_enc
  refine ⟨Nat.zero_le _, rfl, ?_⟩
  rw [show ∀ h, fixPrefix num_vars ⟨0, h⟩ w.f_hat Fin.elim0 = w.f_hat from
    fun _ ↦ Subtype.ext (fixFirstVariablesOfMQP_zero _ _)]
  erw [Utils.foldWeight_elim0]
  change ReedSolomon.weightConstraint w.f_hat.val
    (statement.weightPolynomial.val + MvPolynomial.X 0 * ∑ i : Fin (t + 1),
      MvPolynomial.C c.2 ^ (i.val + 1) *
      rename Fin.succ (eqPolynomial (powPoint num_vars
        ((Fin.cases z0 (domain ∘ c.1) : Fin (t + 1) → F) i))))
    (statement.target + c.2 * (LinearMvExtension.powAlgHom w.f_hat.val).eval z0 +
      ∑ j : Fin t, c.2 ^ (j.val + 2) * encode domain w.f_hat (c.1 j))
  unfold ReedSolomon.weightConstraint at h_w
  rw [weightConstraint_add_iff _ w.f_hat.property, h_w, Fin.sum_univ_succ, add_assoc]
  congr 1
  simp only [Fin.cases_zero, Fin.cases_succ, Function.comp_apply, Fin.val_zero, Fin.val_succ,
    zero_add, pow_one, encode, ReedSolomon.evalOnPoints, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMvExtension.eval_powAlgHom]
  rfl

omit [DecidableEq F] in
/-- The honest final polynomial passes the final checks. -/
theorem honest_finalRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (f : Fin (2 ^ log_order) → F)
    (w : Witness F num_vars)
    (h_rel : ((statement, f), w) ∈ relation domain)
    (rs : Fin t → Fin (2 ^ log_order)) :
    finalCheck domain statement.weightPolynomial statement.target w.f_hat rs
      (fun ℓ ↦ f (rs ℓ)) :=
  ⟨fun ℓ ↦ (congrFun h_rel.1 (rs ℓ)).symm, h_rel.2⟩

end Honest

end Spec

end Whir

end
