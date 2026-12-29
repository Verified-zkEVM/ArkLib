/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.OracleReduction.Composition.Sequential.Append.StateFunction

/-!
# Round-by-round soundness of sequential composition

Bounding every fixed transcript prefix avoids restricting an arbitrary combined prover to a
component. A pure first verifier determines the intermediate statement at the seam. Its state
function rules out an intermediate statement in the second language whenever a bad transition
can occur in the second component.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ProbabilityTheory

namespace Verifier

variable {ι : Type} {oSpec : OracleSpec ι}
  {Stmt₁ Stmt₂ Stmt₃ : Type} {m n : ℕ}
  {pSpec₁ : ProtocolSpec m} {pSpec₂ : ProtocolSpec n}
  [∀ i, SampleableType (pSpec₁.Challenge i)]
  [∀ i, SampleableType (pSpec₂.Challenge i)]
  {σ : Type} {init : ProbComp σ} {impl : QueryImpl oSpec (StateT σ ProbComp)}
  {lang₁ : Set Stmt₁} {lang₂ : Set Stmt₂} {lang₃ : Set Stmt₃}

/-- Round-by-round soundness composes when the first verifier is pure. The
challenge error at each round is inherited from the corresponding component. No assumptions
on an honest prover or on the shared oracle's state transitions are needed. -/
theorem append_rbrSoundness_of_pure_first
    (V₁ : Verifier oSpec Stmt₁ Stmt₂ pSpec₁)
    (V₂ : Verifier oSpec Stmt₂ Stmt₃ pSpec₂) (V : V₁.PureForm)
    {ε₁ : pSpec₁.ChallengeIdx → ℝ≥0} {ε₂ : pSpec₂.ChallengeIdx → ℝ≥0}
    (h₁ : V₁.rbrSoundness init impl lang₁ lang₂ ε₁)
    (h₂ : V₂.rbrSoundness init impl lang₂ lang₃ ε₂) :
    (V₁.append V₂).rbrSoundness init impl lang₁ lang₃
      (Sum.elim ε₁ ε₂ ∘ ChallengeIdx.sumEquiv.symm) := by
  classical
  obtain ⟨S₁, h₁⟩ := h₁
  obtain ⟨S₂, h₂⟩ := h₂
  have hVerify : V₁ = ⟨fun stmt tr => pure (V.verify stmt tr)⟩ := by
    cases V₁
    congr 1
    funext stmt tr
    exact V.verify_eq stmt tr
  let S := StateFunction.append init impl V₁ V₂ S₁ S₂ V.verify hVerify
  refine ⟨S, ?_⟩
  intro stmt hstmt i
  obtain ⟨i, rfl⟩ := ChallengeIdx.sumEquiv.surjective i
  rcases i with i | i
  · change ∀ tr : (pSpec₁ ++ₚ pSpec₂).Transcript (ChallengeIdx.inl i).val.castSucc,
      Pr{let c ← $ᵗ ((pSpec₁ ++ₚ pSpec₂).Challenge (ChallengeIdx.inl i))}[
        ¬ S _ stmt tr ∧ S _ stmt (tr.concat c)] ≤ _
    intro tr
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    by_cases hnot : ¬ S _ stmt tr
    · obtain ⟨tr₁, hnot₁, hnext⟩ := StateFunction.append_transition_left
        init impl S₁ S₂ V.verify hVerify i.val stmt tr hnot
      calc
        _ ≤ Pr{let c ← $ᵗ ((pSpec₁ ++ₚ pSpec₂).Challenge (ChallengeIdx.inl i))}[
              ¬ S₁ i.val.castSucc stmt tr₁ ∧
                S₁ i.val.succ stmt (tr₁.concat (cast (challenge_append_inl i) c))] :=
          prEvent_mono _ _ _ fun c hc => ⟨hnot₁, hnext c hc.2⟩
        _ = Pr{let c ← $ᵗ (pSpec₁.Challenge i)}[
              ¬ S₁ i.val.castSucc stmt tr₁ ∧ S₁ i.val.succ stmt (tr₁.concat c)] := by
          rw [← uniformSample_challenge_append_inl (pSpec₂ := pSpec₂) i, prEvent_map]
        _ ≤ _ := h₁ stmt hstmt i tr₁
    · simp only [hnot, false_and, prEvent_false, zero_le]
  · change ∀ tr : (pSpec₁ ++ₚ pSpec₂).Transcript (ChallengeIdx.inr i).val.castSucc,
      Pr{let c ← $ᵗ ((pSpec₁ ++ₚ pSpec₂).Challenge (ChallengeIdx.inr i))}[
        ¬ S _ stmt tr ∧ S _ stmt (tr.concat c)] ≤ _
    intro tr
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    by_cases hnot : ¬ S _ stmt tr
    · obtain ⟨stmt₂, hstmt₂, tr₂, hnot₂, hnext⟩ := StateFunction.append_transition_right
        init impl S₁ S₂ V.verify hVerify i.val stmt tr hnot
      calc
        _ ≤ Pr{let c ← $ᵗ ((pSpec₁ ++ₚ pSpec₂).Challenge (ChallengeIdx.inr i))}[
              ¬ S₂ i.val.castSucc stmt₂ tr₂ ∧
                S₂ i.val.succ stmt₂ (tr₂.concat (cast (challenge_append_inr i) c))] :=
          prEvent_mono _ _ _ fun c hc => ⟨hnot₂, hnext c hc.2⟩
        _ = Pr{let c ← $ᵗ (pSpec₂.Challenge i)}[
              ¬ S₂ i.val.castSucc stmt₂ tr₂ ∧ S₂ i.val.succ stmt₂ (tr₂.concat c)] := by
          rw [← uniformSample_challenge_append_inr (pSpec₁ := pSpec₁) i, prEvent_map]
        _ ≤ _ := h₂ stmt₂ hstmt₂ i tr₂
    · simp only [hnot, false_and, prEvent_false, zero_le]

end Verifier
