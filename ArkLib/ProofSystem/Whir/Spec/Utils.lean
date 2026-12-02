/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.Constrained
public import ArkLib.ProofSystem.Fri.Spec.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Spec.General


@[expose]
public section Public

namespace Whir.Spec.Utils

open MvPolynomial in
lemma composePolynomials_degree
  {F : Type} [Field F]
  {num_vars : ℕ}
  (f : F⦃≤ 1⦄[X Fin num_vars])
  (w : F⦃≤ 1⦄[X Fin (num_vars + 1)])
:
  MvPolynomial.eval₂
    MvPolynomial.C
    (Fin.cases f.val MvPolynomial.X)
    w
  ∈ F⦃≤2⦄[X Fin num_vars]
:= by
  rw [mem_restrictDegree]
  intros s h i
  simp only [eval₂_eq', MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply, coeff_C_mul, ne_eq] at h
  have h : ∃ x ∈ w.1.support,
    w.1.coeff x *
    (∏ i, ((Fin.cases f.val MvPolynomial.X i) : F[X Fin num_vars]) ^ x i).coeff s ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero h
  rcases h with ⟨x, ⟨x_in, h⟩⟩
  simp only [ne_eq, mul_eq_zero, not_or] at h
  have x_le : ∀ i, x i ≤ 1 := by
        have bla := w.2
        rw [mem_restrictDegree] at bla
        exact bla x x_in
  have : x 0 = 0 ∨ x 0 = 1 := by grind
  rcases this with x_eq | x_eq
  · have : ∀ i, s i = x i.succ := by
      intros i
      have h := h.2
      have :
          MvPolynomial.monomial
            ⟨
              (x.1 \ {0}).image
                (fun n ↦
                  ⟨n.1 - 1, by rcases num_vars <;> [(exfalso; exact Fin.elim0 i); omega]⟩
                ),
              fun (i : Fin num_vars) ↦ x i.succ,
              by
                intros a
                simp only [Finset.mem_image, Finset.mem_sdiff, Finsupp.mem_support_iff, ne_eq,
                  Finset.mem_singleton]
                apply Iff.intro
                · rintro ⟨a', h'⟩
                  rw [←h'.2]
                  grind
                · intros h
                  exists a.succ
                  simpa using h
            ⟩ (1 : F) = ∏ i, X i ^ x i.succ := by
        simp [MvPolynomial.monomial_eq]
      simp only [Fin.prod_univ_succ, Fin.cases_zero, x_eq, pow_zero, Fin.cases_succ,
        one_mul] at h
      rw [←this] at h
      simp only [coeff_monomial, ite_eq_right_iff, one_ne_zero, imp_false,
        Decidable.not_not] at h
      rw [←h]
      simp
    rw [this]
    grind
  · have h := h.2
    simp only [
      Fin.prod_univ_succ, Fin.cases_zero, x_eq, pow_one, Fin.cases_succ, MvPolynomial.coeff_mul
    ] at h
    have h := Finset.exists_ne_zero_of_sum_ne_zero h
    rcases h with ⟨⟨s₀, s₁⟩, hₛ, h⟩
    simp at hₛ
    simp only [← hₛ, Finsupp.coe_add, Pi.add_apply, ge_iff_le]
    simp only [ne_eq, mul_eq_zero, not_or] at h
    have : s₀ i ≤ 1 := by
      have bla := f.2
      rw [mem_restrictDegree] at bla
      specialize bla s₀
      apply bla
      simpa using h.1
    have : s₁ i ≤ 1 := by
      have : s₁ i = x i.succ := by
        have h := h.2
        have :
            MvPolynomial.monomial
              ⟨
                (x.1 \ {0}).image
                  (fun n ↦
                    ⟨n.1 - 1, by rcases num_vars <;> [(exfalso; exact Fin.elim0 i); omega]⟩
                  ),
                fun (i : Fin num_vars) ↦ x i.succ,
                by
                  intros a
                  simp only [Finset.mem_image, Finset.mem_sdiff, Finsupp.mem_support_iff, ne_eq,
                    Finset.mem_singleton]
                  apply Iff.intro
                  · rintro ⟨a', h'⟩
                    rw [←h'.2]
                    grind
                  · intros h
                    exists a.succ
                    simpa using h
              ⟩ (1 : F) = ∏ i, X i ^ x i.succ := by
          simp [MvPolynomial.monomial_eq]
        rw [←this] at h
        simp only [coeff_monomial, ite_eq_right_iff, one_ne_zero, imp_false,
          Decidable.not_not] at h
        rw [←h]
        simp
      grind
    linarith

universe u v w in
theorem _root_.Fin.fflatten₂_eq_splitSum
  {A : Sort u} {B : Sort v}
  {F : A → B → Sort w}
  {m : ℕ} {n : Fin m → ℕ}
  {α : (i : Fin m) → (j : Fin (n i)) → A}
  {β : (i : Fin m) → (j : Fin (n i)) → B}
  {v : (i : Fin m) → (j : Fin (n i)) → F (α i j) (β i j)}
  {k : Fin (Fin.vsum n)}
:
  Fin.fflatten₂ v k =
  cast (by {
    congr
    all_goals {
      conv_rhs=>rw! (castMode := .all) [←Fin.embedSum_splitSum k]
      rw [Fin.vflatten_embedSum]
    }
  }) (v k.splitSum.fst k.splitSum.snd)
:= by
  conv_lhs =>
    rw! (castMode := .all) [←Fin.embedSum_splitSum k]
  rw [Fin.fflatten₂_embedSum]
  grind

universe u v w in
theorem _root_.Fin.fflatten₂_heq_splitSum
  {A : Sort u} {B : Sort v}
  {F : A → B → Sort w}
  {m : ℕ} {n : Fin m → ℕ}
  {α : (i : Fin m) → (j : Fin (n i)) → A}
  {β : (i : Fin m) → (j : Fin (n i)) → B}
  {v : (i : Fin m) → (j : Fin (n i)) → F (α i j) (β i j)}
  {k : Fin (Fin.vsum n)}
:
  Fin.fflatten₂ v k ≍
  (v k.splitSum.fst k.splitSum.snd)
:= by
  simp [Fin.fflatten₂_eq_splitSum]

theorem _root_.ProtocolSpec.seqCompose_message_eq
  {m : ℕ}
  {n : Fin m → ℕ}
  {pSpec : ∀ i, ProtocolSpec (n i)}
  (i : (ProtocolSpec.seqCompose pSpec).MessageIdx)
:
  (ProtocolSpec.seqCompose pSpec).Message i =
  (pSpec (ProtocolSpec.seqComposeMessageIdxToSigma i).1).Message
    (ProtocolSpec.seqComposeMessageIdxToSigma i).2 := by
  unfold ProtocolSpec.Message ProtocolSpec.seqComposeMessageIdxToSigma
  simp only [ProtocolSpec.seqCompose_type]
  conv_lhs => rw [← Fin.embedSum_splitSum i.1]
  rw [Fin.vflatten_embedSum]

section EqualByParts

variable
  {m : ℕ}
  {n : Fin m → ℕ}
  {pSpec : ∀ i, ProtocolSpec (n i)}
  [inst : ∀ i j, OracleInterface ((pSpec i).Message j)]
  {i : Fin m}
  {j : (pSpec i).MessageIdx}

open ProtocolSpec

/-
A few notes:
The `heq_apply` bit is just `dcongr_heq` in Mathlib (it also has a redundant `hα` hypothesis, ehh)

The trick is to talk about the instance in isolation `seqCompose_message_inst`, and handwave
the definitional type mismatch with `heq` at an abstract level, then immediately prove it in
`seqCompose_message_type`. The `heq` proofs don't make you want to strangle baby seals
if they're in a small abstract context without any detail.
-/

/--
Composition preserves oracle interfaces of messages.
-/
@[simp, grind =]
theorem seqCompose_message_inst
:
  ProtocolSpec.instOracleInterfaceMessageSeqCompose (sigmaMessageIdxToSeqCompose i j) ≍
  inst i j
:= by
  cbv
  simp only [Fin.fflatten₂_embedSum]
  exact dcongr_heq (by simp) (by simp) (fun _ _ => cast_heq _ _)

omit inst in
/--
Composition preserves types of messages.
-/
@[simp, grind =]
theorem seqCompose_message_type
:
  (seqCompose pSpec).Message (sigmaMessageIdxToSeqCompose i j) = (pSpec i).Message j
:= by
  simp [sigmaMessageIdxToSeqCompose]

open ProtocolSpec in
/--
Composition preserves types of queries.
-/
@[simp]
theorem seqCompose_query_eq
:
  OracleInterface.Query ((seqCompose pSpec).Message (sigmaMessageIdxToSeqCompose i j)) =
  OracleInterface.Query ((pSpec i).Message j)
:= by
  grind

end EqualByParts

lemma snd_heq_inr
  {pSpecLength1 pSpecLength2}
  {pSpec1 : ProtocolSpec pSpecLength1}
  {pSpec2 : ProtocolSpec pSpecLength2}
  (challenges : (pSpec1 ++ₚ pSpec2).Challenges)
  (idx)
:
  challenges.snd idx ≍
  challenges (ProtocolSpec.ChallengeIdx.inr idx)
:= by
  apply heq_of_eq_cast
  rfl

lemma snd_eq_cast_inr
  {pSpecLength1 pSpecLength2}
  {pSpec1 : ProtocolSpec pSpecLength1}
  {pSpec2 : ProtocolSpec pSpecLength2}
  (challenges : (pSpec1 ++ₚ pSpec2).Challenges)
  (idx)
:
  challenges.snd idx =
  cast (ProtocolSpec.challenge_append_inr idx) (challenges (ProtocolSpec.ChallengeIdx.inr idx))
:= by
  rfl

section ByPartsAgain

/-
A few notes:

Once again, don't deal with `heq` 'concretely', wrap in lemmas a'la the old `heq_apply` but not bad.

I still dislike 'this' indentation, just so you know.
-/

variable {α β : Type}
         {Oracle₁ : OracleInterface α} {Oracle₂ : OracleInterface β}
         {query₁ : Oracle₁.Query} {query₂ : Oracle₂.Query}
         {message₁ : α} {message₂ : β}

/--
Response congruence.
-/
@[grind .]
theorem response_congr (h₁ : α = β) (h₂ : Oracle₁ ≍ Oracle₂) (h₃ : query₁ ≍ query₂)
:
  Oracle₁.Response query₁ = Oracle₂.Response query₂
:= by grind

/--
Answer congruence.
-/
@[grind .]
theorem answer_congr (h₁ : α = β) (h₂ : Oracle₁ ≍ Oracle₂)
                     (h₃ : message₁ ≍ message₂) (h₄ : query₁ ≍ query₂)
:
  Oracle₁.answer message₁ query₁ ≍ Oracle₂.answer message₂ query₂
:= by grind

end ByPartsAgain

section SimOracle2

open OracleSpec OracleComp

variable {ι : Type} {oSpec : OracleSpec ι}
  {ι₁ : Type} {T₁ : ι₁ → Type} [∀ i, OracleInterface (T₁ i)]
  {ι₂ : Type} {T₂ : ι₂ → Type} [∀ i, OracleInterface (T₂ i)]

/-- Simulating a query to a statement oracle with `simOracle2` answers it from that oracle. -/
theorem simulateQ_simOracle2_queryBind_stmt (t₁ : ∀ i, T₁ i) (t₂ : ∀ i, T₂ i) {α : Type}
    (i : ι₁) (q : OracleInterface.Query (T₁ i))
    (k : _ → OracleComp (oSpec + ([T₁]ₒ + [T₂]ₒ)) α) :
    simulateQ (OracleInterface.simOracle2 oSpec t₁ t₂)
        (OracleComp.queryBind (Sum.inr (Sum.inl ⟨i, q⟩)) k) =
      simulateQ (OracleInterface.simOracle2 oSpec t₁ t₂)
        (k (OracleInterface.answer (t₁ i) q)) := by
  rw [show OracleComp.queryBind (Sum.inr (Sum.inl ⟨i, q⟩)) k =
      liftM ((oSpec + ([T₁]ₒ + [T₂]ₒ)).query (Sum.inr (Sum.inl ⟨i, q⟩))) >>= k from rfl,
    simulateQ_bind, simulateQ_spec_query]
  simp only [OracleInterface.simOracle2, QueryImpl.addLift_def, QueryImpl.add_apply_inr,
    QueryImpl.liftTarget_apply]
  exact pure_bind _ _

/-- Simulating a query to a message oracle with `simOracle2` answers it from that message. -/
theorem simulateQ_simOracle2_queryBind_msg (t₁ : ∀ i, T₁ i) (t₂ : ∀ i, T₂ i) {α : Type}
    (i : ι₂) (q : OracleInterface.Query (T₂ i))
    (k : _ → OracleComp (oSpec + ([T₁]ₒ + [T₂]ₒ)) α) :
    simulateQ (OracleInterface.simOracle2 oSpec t₁ t₂)
        (OracleComp.queryBind (Sum.inr (Sum.inr ⟨i, q⟩)) k) =
      simulateQ (OracleInterface.simOracle2 oSpec t₁ t₂)
        (k (OracleInterface.answer (t₂ i) q)) := by
  rw [show OracleComp.queryBind (Sum.inr (Sum.inr ⟨i, q⟩)) k =
      liftM ((oSpec + ([T₁]ₒ + [T₂]ₒ)).query (Sum.inr (Sum.inr ⟨i, q⟩))) >>= k from rfl,
    simulateQ_bind, simulateQ_spec_query]
  simp only [OracleInterface.simOracle2, QueryImpl.addLift_def, QueryImpl.add_apply_inr,
    QueryImpl.liftTarget_apply]
  exact pure_bind _ _

end SimOracle2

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

/-- A product of polynomials of degree at most one in `v`, at most one of which involves `v`,
has degree at most one in `v`. -/
private theorem degreeOf_prod_le_one_of_unique {σ ι F : Type} [CommRing F]
    (v : σ) (s : Finset ι) (f : ι → MvPolynomial σ F)
    (hf : ∀ i ∈ s, degreeOf v (f i) ≤ 1)
    (huniq : ∀ i ∈ s, ∀ j ∈ s, degreeOf v (f i) ≠ 0 → degreeOf v (f j) ≠ 0 → i = j) :
    degreeOf v (∏ i ∈ s, f i) ≤ 1 := by
  refine (degreeOf_prod_le v s f).trans ?_
  by_cases h : ∃ i ∈ s, degreeOf v (f i) ≠ 0
  · obtain ⟨i, hi, hne⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => by
      by_contra hj'
      exact hji (huniq j hj i hi hj' hne)]
    exact hf i hi
  · push Not at h
    simp [Finset.sum_eq_zero h]

/-- Substituting polynomials of degree at most one in each variable, no two of which share a
variable, into a polynomial of degree at most one in each variable gives a polynomial of degree
at most one in each variable. -/
theorem eval₂_C_mem_restrictDegree_one {σ τ F : Type} [CommRing F]
    (p : MvPolynomial σ F) (hp : p ∈ restrictDegree σ F 1)
    (φ : σ → MvPolynomial τ F)
    (hφ : ∀ i v, degreeOf v (φ i) ≤ 1)
    (huniq : ∀ v i j, degreeOf v (φ i) ≠ 0 → degreeOf v (φ j) ≠ 0 → i = j) :
    eval₂ C φ p ∈ restrictDegree τ F 1 := by
  rw [mem_restrictDegree_iff_degreeOf_le]
  intro v
  rw [eval₂_eq]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (degreeOf_C_mul_le _ v _).trans ?_
  have hd1 : ∀ i, d i ≤ 1 := (mem_restrictDegree _ _ _).mp hp d hd
  have hpow : ∀ i, degreeOf v (φ i ^ d i) ≤ d i * degreeOf v (φ i) :=
    fun i => degreeOf_pow_le v (φ i) (d i)
  refine degreeOf_prod_le_one_of_unique v _ _ (fun i _ => ?_) (fun i _ j _ hi hj => ?_)
  · exact (hpow i).trans (by nlinarith [hd1 i, hφ i v])
  · refine huniq v i j (fun h => hi ?_) (fun h => hj ?_)
    · exact Nat.le_zero.mp (by simpa [h] using hpow i)
    · exact Nat.le_zero.mp (by simpa [h] using hpow j)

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
`ŵ(Z, α, X) + Z · ∑ᵢ γ^(i+1) · eq(zᵢ, X)`, is multilinear. -/
theorem whirWeightPolynomial_mem_restrictDegree_one {F : Type} [Field F]
    {n k q : ℕ}
    (ω : MvPolynomial (Fin (n + 1)) F) (hω : ω ∈ restrictDegree (Fin (n + 1)) F 1)
    (α : Fin k → F) (zs : Fin (q + 1) → Fin (n - k) → F) (γ : F) :
    eval₂ C
        (Fin.cases (X 0) (fun (x : Fin n) => if h : x.val < k
          then C (α ⟨x.val, h⟩)
          else X (Fin.mk (x.val - k + 1) (by omega))) :
          Fin (n + 1) → MvPolynomial (Fin (n - k + 1)) F) ω +
      X 0 * ∑ i : Fin (q + 1), C γ ^ (i.val + 1) *
        ∏ j : Fin (n - k), (C (zs i j) * X j.succ + (1 - C (zs i j)) * (1 - X j.succ))
      ∈ restrictDegree (Fin (n - k + 1)) F 1 := by
  refine Submodule.add_mem _ ?_ ?_
  · refine eval₂_C_mem_restrictDegree_one ω hω _ ?_ ?_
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
      · refine degreeOf_prod_le_one_of_unique v _ _ (fun j _ => ?_) (fun j _ j' _ h h' => ?_)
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
    split_ifs at hsum ⊢ <;> omega

end WeightPolynomialDegree

open MvPolynomial in
theorem eval₂_vappend_C_X_mem_restrictDegree_one {F : Type} [Field F] {n k m : ℕ}
    (h : n = k + m) (c : Fin k → MvPolynomial (Fin m) F) (hc : ∀ i, ∃ a, c i = C a)
    (p : MvPolynomial (Fin n) F) (hp : p ∈ restrictDegree (Fin n) F 1) :
    eval₂ C (fun i => Fin.vappend c (fun j : Fin m => MvPolynomial.X j) (Fin.cast h i)) p
      ∈ restrictDegree (Fin m) F 1
:= by
  have key : ∀ (v : Fin m) (j : Fin (k + m)),
      degreeOf v (Fin.vappend c (fun j : Fin m => MvPolynomial.X j) j) ≠ 0 → j = Fin.natAdd k v
  := by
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
  refine eval₂_C_mem_restrictDegree_one p hp _ (fun i v => ?_) (fun v i j hi hj => ?_)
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
