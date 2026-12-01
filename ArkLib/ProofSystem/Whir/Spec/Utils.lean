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

end Whir.Spec.Utils

end Public
