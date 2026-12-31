/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Zook.Interaction.Protocol

/-! # ZOOK: perfect completeness

Perfect completeness of the base case, the code switch, the zero-knowledge sumcheck, a stage and the
whole protocol, for the relation `R_{C,sl}` of Definition 5.7 of [CFW26] with the message and the
randomness as the witness.

The input relation of the sumcheck, of a stage and of the protocol is `relationPreZK`: the
randomness of the interleaved code is a mask and the seeds of the rows, as in Construction 6.4.

During the sumcheck the prover's state is the folded message, the mask with its first variables
fixed, and the folded seeds. `roundRelation` says that the fold of the word is their encoding and
that the claim holds for them.

## Correspondence with [CFW26]

* `exactRelation`: Definition 5.7.
* `honest_codeSwitch`: the completeness paragraph of Construction 9.9.
* `outputRelation_exact`: the completeness paragraph of Construction 6.4.
* `stage_perfectlyComplete`: Theorem 9.12.
* `zook_perfectlyComplete`: Theorem 10.2.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open Interactive Interactive.Choreo Interaction OracleComp
open scoped ENNReal RightActions

section Base

variable {R M «Σ» A ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] [DecidableEq «Σ»]
  {ℓ r t n s : ℕ} {Ch : Set R}

/-- The relation `R_{C,sl}` with the message and the randomness as the witness. -/
def exactRelation (Enc_C : Encoding R n s ι A) (sl : ⟨M{n}|(St)) :
    Set (((M × St) × (ι → A)) × ((Fin n → R) × (Fin s → R))) :=
  { x | R_C_sl Enc_C sl x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2 }

/-- Perfect completeness of the base case. -/
theorem baseCase_perfectlyComplete [SampleableType R]
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (sl : ⟨M{ℓ}|(St)) :
    PerfectlyComplete (baseCase (Ch := Ch) (t := t) Enc_C sl)
      (exactRelation Enc_C sl) Set.univ := by
  rintro ⟨⟨μ, st⟩, y⟩ ⟨f, rnd⟩ ⟨h_y, h_μ⟩ obs h_obs
  simp only [Choreo.jointRun, baseCase, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.support_simulateQ_liftChalMessage, Choreo.support_simulateQ_liftChalChallenge,
    Choreo.support_simulateQ_liftChalOracle, Choreo.support_drawRootChal, Set.mem_univ,
    true_and, VerifierComp.eval_monadBind, VerifierComp.eval_check,
    VerifierComp.eval_monadPure, Choreo.support_liftUnif, support_map, Set.mem_image] at h_obs
  obtain ⟨_, ⟨mask, -, rfl⟩, _, ⟨_, ⟨γ, _, ⟨_, ⟨Q, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h_obs
  refine ⟨?_, Set.mem_univ _⟩
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl,
    VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  simp only [List.append_nil, List.cons_append, List.nil_append, List.all_cons, List.all_nil,
    Bool.and_true, decide_eq_true_eq, ite_eq_left_iff, reduceCtorEq, imp_false,
    Decidable.not_not, Bool.and_eq_true]
  change y = Enc_C (f, rnd) at h_y
  change ⟪sl st 0, f⟫ = μ at h_μ
  refine ⟨trivial, ?_, fun i ↦ ?_⟩
  · rw [innerProd_add_smul, h_μ]
  · change Enc_C (mask + (f, rnd) <• (γ : R)) (Q i) = Enc_C mask (Q i) + y (Q i) <• (γ : R)
    rw [h_y, map_add, map_smul]
    rfl

end Base

section CodeSwitch

variable {R M «Σ'» ι ι' St Dood Dze W' : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {ℓ r rood r' w t tood : ℕ}

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [Ring R] in
@[simp]
theorem switchMain_switchMessage (x : (Fin ℓ → R) × (Fin r → R)) (ood : Fin rood → R) :
    switchMain (switchMessage x ood) = x.1 := by
  funext i
  simp [switchMain, switchMessage]

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [Ring R] in
@[simp]
theorem switchRand_switchMessage (x : (Fin ℓ → R) × (Fin r → R)) (ood : Fin rood → R) :
    switchRand (switchMessage x ood) = x.2 := by
  funext i
  simp [switchRand, switchMessage]

/-- The honest claim of the code switch: the output form at the new message is the batched claim. -/
theorem honest_codeSwitch
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{ℓ}|(St))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (h_central : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (st : St) (x : (Fin ℓ → R) × (Fin r → R)) (ood : Fin rood → R) (ρood : Dood)
    (xs : Fin t → ι) (ρ : Dze) :
    ⟪switchForm sl Enc_C zeood ze (switchState st ρood xs ρ) 0, switchMessage x ood⟫ =
      (switchClaims ⟪sl st 0, x.1⟫ (zeood ρood ⋆ᵥ switchMessage x ood)
        (fun i ↦ Enc_C x (xs i)) ᵥ⋆ ze ρ) 0 := by
  rw [innerProd_switchForm _ _ _ _ h_central, innerProd_switchRows, switchMain_switchMessage,
    switchRand_switchMessage]

/-- Perfect completeness of the code switch. -/
theorem codeSwitch_perfectlyComplete [SampleableType R]
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (Enc_C' : Encoding R (ℓ + r + rood) r' ι' «Σ'»)
    (sl : ⟨M{ℓ}|(St))
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (h_central : ∀ ρ i (x : R), Commute (ze ρ i 0) x)
    (next : (Fin (ℓ + r + rood) → R) × (Fin r' → R) → W') :
    PerfectlyComplete (codeSwitch (ι := ι) (St := St) Enc_C' zeood ze next)
      (exactRelation Enc_C sl)
      { x | ∃ G rnd, x.2 = next (G, rnd) ∧
        R_C_sl Enc_C' (switchForm sl Enc_C zeood ze) x.1.1.1 x.1.1.2 x.1.2 G rnd } := by
  rintro ⟨⟨μ, st⟩, y⟩ ⟨f, rnd⟩ ⟨h_y, h_μ⟩ obs h_obs
  simp only [Choreo.jointRun, codeSwitch, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, Choreo.support_simulateQ_liftChalMessage,
    Choreo.support_simulateQ_liftChalChallenge, Choreo.support_simulateQ_liftChalOracle,
    Choreo.support_drawRootChal, Set.mem_univ, true_and, VerifierComp.eval_monadBind,
    VerifierComp.eval_monadPure, Choreo.support_liftUnif, support_map, Set.mem_image] at h_obs
  obtain ⟨_, ⟨fresh, -, rfl⟩, _, ⟨ρood, _, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h_obs
  rw [VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ ↦ rfl]
  change y = Enc_C (f, rnd) at h_y
  change ⟪sl st 0, f⟫ = μ at h_μ
  refine ⟨rfl, switchMessage (f, rnd) fresh.1, fresh.2, rfl, rfl, ?_⟩
  rw [honest_codeSwitch Enc_C sl zeood ze h_central st (f, rnd) fresh.1 ρood c.1 c.2, h_μ, h_y]
  rfl

end CodeSwitch

section Sumcheck

variable {R M «Σ» ι St : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»]
  {K ℓ a dₘ dₛ r : ℕ} {Ch : Set R}

omit [DecidableEq M] [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»] in
/-- The exact relation of the interleaved code with a mask and the seeds of the rows as its
randomness is the relation `relationPreZK`. -/
theorem mem_exactRelation_iff_relationPreZK
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (x : ((M × St) × InterleavedWord ι «Σ» K) × MaskedWitness R K ℓ a dₘ dₛ r) :
    x ∈ exactRelation (Function.uncurry (Enc_C_flat' (k := K) Enc_C)) (slsla sl slₐ) ↔
      relationPreZK Enc_C sl slₐ x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2 :=
  Iff.rfl

/-- The state of the honest sumcheck after `j` rounds: `k` variables are left, the fold of the
word is the encoding of the folded message with the masks of the fixed mask and the folded seeds,
and the claim holds for them. -/
def roundRelation (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (j : ℕ) :
    Set ((RoundStatement M St Ch j × (interleavedSlot ι «Σ» (K + 0)).bundle.Data) ×
      FoldedWitness R ℓ a dₘ dₛ r) :=
  { x | ∃ h : K = j + x.2.1,
    fold j (splitRows h x.1.2) (fun i ↦ (x.1.1.2 i : R)) =
      Enc_C_flat Enc_C x.2.2.1 (flatRand x.2.2.2.1 x.2.2.2.2) ∧
    Ψ j m (fun i ↦ (x.1.1.2 i : R)) (fun b ↦ s_b x.2.2.2.1 b) +
      ⟪slsla (⊙[j] (castForm (two_pow_split h ℓ) sl)) (⊙[j] (castForm (two_pow_split h a) slₐ))
        (x.1.1.1.2.1, fun i ↦ (x.1.1.2 i : R)) 0, x.2.2.1⟫ <• (x.1.1.1.2.2 : R) = x.1.1.1.1 }

omit [DecidableEq M] in
/-- The round relation is `relationMid` at distance `0`, for the randomness `flatRand σ seed` of
the prover's mask and seeds and for the codeword that encodes the folded message with it. -/
theorem mem_roundRelation_iff_relationMid [Fintype ι] [Nonempty ι] [DecidableEq «Σ»]
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) (j : ℕ)
    (x : (RoundStatement M St Ch j × (interleavedSlot ι «Σ» (K + 0)).bundle.Data) ×
      FoldedWitness R ℓ a dₘ dₛ r) :
    x ∈ roundRelation Enc_C sl slₐ m j ↔ ∃ h : K = j + x.2.1,
      relationMid Enc_C j (castForm (two_pow_split h ℓ) sl) (castForm (two_pow_split h a) slₐ) m 0
        x.1.1.1.1 x.1.1.1.2.1 (x.1.1.1.2.2 : R) (fun i ↦ (x.1.1.2 i : R)) (splitRows h x.1.2)
        x.2.2.1 (flatRand x.2.2.2.1 x.2.2.2.2)
        (Enc_C_flat Enc_C x.2.2.1 (flatRand x.2.2.2.1 x.2.2.2.2)) := by
  refine exists_congr fun h ↦ ?_
  have h_dist (u v : InterleavedWord ι «Σ» x.2.1) :
      (Code.relHammingDist u v : ℝ) ≤ 0 ↔ u = v := by
    rw [(show (0 : ℝ) ≤ Code.relHammingDist u v by positivity).ge_iff_eq']
    simp [Code.relHammingDist]
  unfold relationMid
  rw [rowMasks_flatRand, h_dist]
  exact (and_iff_right rfl).symm


omit [DecidableEq M] in
/-- The honest prover's state before the first round satisfies the round relation: the claim is
the mask sum plus `ε` times the input claim. -/
theorem roundRelation_zero
    (h_d : 3 ≤ dₛ)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (μ : M) (st : St) (f : Fin (2 ^ K * ℓ + 2 ^ K * a) → R) (σ : Mask R K dₘ dₛ)
    (seed : Rows R K r) (h_μ : ⟪slsla sl slₐ st 0, f⟫ = μ) (ε : Ch) :
    (((((∑ b : BHypercube K, U σ m (b : Fin K → R)) + μ <• (ε : R), st, ε),
        (Fin.elim0 : Fin 0 → Ch)), Enc_C_flat Enc_C f (flatRand σ seed)),
      (⟨K, f, σ, seed⟩ : FoldedWitness R ℓ a dₘ dₛ r)) ∈ roundRelation Enc_C sl slₐ m 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, dₛ = d + 2 := ⟨dₛ - 2, by omega⟩
  refine ⟨(Nat.zero_add K).symm, ?_, ?_⟩
  · change fold 0 (splitRows (Nat.zero_add K).symm (Enc_C_flat Enc_C f (flatRand σ seed)))
      (fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)) = Enc_C_flat Enc_C f (flatRand σ seed)
    rw [fold_zero_splitRows]
  · have h_form : slsla (⊙[0] (castForm (two_pow_split (Nat.zero_add K).symm ℓ) sl))
        (⊙[0] (castForm (two_pow_split (Nat.zero_add K).symm a) slₐ))
        (st, fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)) = slsla sl slₐ st := by
      unfold slsla
      rw [fixing_zero_castForm, fixing_zero_castForm]
    have h_pre : (fun i ↦ ((Fin.elim0 : Fin 0 → Ch) i : R)) = (Fin.elim0 : Fin 0 → R) :=
      funext fun i ↦ i.elim0
    change Ψ 0 m _ (fun b ↦ s_b σ b) + ⟪_, f⟫ <• (ε : R) = _
    rw [h_form, h_μ, h_pre, Ψ_s_b m _ _ fun i ↦ i.elim0, roundWeights_elim0, sum_U]

omit [DecidableEq M] in
/-- Perfect completeness of the mask round. -/
theorem maskRound_perfectlyComplete
    (h_d : 3 ≤ dₛ)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) :
    PerfectlyComplete (maskRound (Ch := Ch) m)
      (exactRelation (Function.uncurry (Enc_C_flat' (k := K) Enc_C)) (slsla sl slₐ))
      (roundRelation Enc_C sl slₐ m 0) := by
  rintro ⟨⟨μ, st⟩, y⟩ w ⟨h_y, h_μ⟩ obs h_obs
  simp only [Choreo.jointRun, maskRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.support_simulateQ_liftChalMessage, Choreo.support_drawRootChal, Set.mem_univ,
    true_and, VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨ε, rfl⟩, rfl⟩ := h_obs
  change y = Enc_C_flat Enc_C w.1 (flatRand (witnessMask w) (witnessSeed w)) at h_y
  subst h_y
  exact ⟨rfl, roundRelation_zero h_d Enc_C sl slₐ m μ st w.1 (witnessMask w) (witnessSeed w)
    h_μ ε⟩

omit [DecidableEq M] in
/-- One round of the honest sumcheck: the values of the honest round polynomial at `0` and `1`
add up to the claim, and after the challenge `g` the folded state satisfies the round relation
with the value of the polynomial at `g` as its claim. -/
theorem roundRelation_succ
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_d : 3 ≤ dₛ)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (j : ℕ) (h_j : j < K) (μ : M) (st : St) (ε : Ch) (γ : Fin j → Ch)
    (y : (interleavedSlot ι «Σ» (K + 0)).bundle.Data) (w : FoldedWitness R ℓ a dₘ dₛ r)
    (h_w : ((((μ, st, ε), γ), y), w) ∈ roundRelation Enc_C sl slₐ m j) (g : Ch) :
    UniPoly.eval (honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R)) w) (0 : R) +
        UniPoly.eval (honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R)) w) (1 : R) = μ ∧
      ((((UniPoly.eval (honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R)) w) (g : R), st,
          ε), (Fin.snoc γ g : Fin (j + 1) → Ch)), y), foldWitness (g : R) w) ∈
        roundRelation Enc_C sl slₐ m (j + 1) := by
  obtain ⟨k, f, σ, seed⟩ := w
  obtain ⟨h, h_fold, h_claim⟩ := h_w
  obtain _ | k := k
  · change K = j + 0 at h
    omega
  change K = j + (k + 1) at h
  subst h
  have h₁ : j + (k + 1) = j + 1 + k := by omega
  have h_spec := honestStepPoly_spec h_d (two_pow_split h₁ ℓ) (two_pow_split rfl ℓ)
    (two_pow_split h₁ a) (two_pow_split rfl a) sl slₐ m st (ε : R) (fun i ↦ (γ i : R))
    (fun i ↦ h_central (γ i)) f σ
  have h_poly : honestRoundPoly m sl slₐ st (ε : R) (fun i ↦ (γ i : R))
      (⟨k + 1, f, σ, seed⟩ : FoldedWitness R ℓ a dₘ dₛ r) =
      honestStepPoly (two_pow_split rfl ℓ) (two_pow_split rfl a) sl slₐ m st (ε : R)
        (fun i ↦ (γ i : R)) f σ := by
    simp [honestRoundPoly]
  have h_snoc : (fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R)) =
      Fin.snoc (fun i ↦ (γ i : R)) (g : R) := by
    funext i
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
  rw [h_poly]
  refine ⟨h_spec.1.trans h_claim, h₁, ?_, ?_⟩
  · change fold (j + 1) (splitRows h₁ y) (fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R)) =
      Enc_C_flat Enc_C (foldMsg f (g : R)) (flatRand (maskFix σ (g : R)) (foldRows seed (g : R)))
    rw [h_snoc, ← foldFlat_flatRand σ seed (g : R) (h_central g)]
    funext z c
    rw [fold_succ h₁.symm, Enc_C_flat_fold, ← h_fold]
    rfl
  · change Ψ (j + 1) m (fun i ↦ ((Fin.snoc γ g : Fin (j + 1) → Ch) i : R))
        (fun c ↦ s_b (maskFix σ (g : R)) c) + _ <• (ε : R) = _
    rw [h_snoc]
    exact (h_spec.2 (g : R) (h_central g)).symm

/-- Perfect completeness of sumcheck round `j`. -/
theorem sumcheckRound_perfectlyComplete
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_d : 3 ≤ dₛ)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (j : ℕ) (h_j : j < K) :
    PerfectlyComplete (sumcheckRound (ι := ι) («Σ» := «Σ») (Ch := Ch) m sl slₐ j)
      (roundRelation Enc_C sl slₐ m j) (roundRelation Enc_C sl slₐ m (j + 1)) := by
  rintro ⟨⟨⟨μ, st, ε⟩, γ⟩, y⟩ w h_w obs h_obs
  simp only [Choreo.jointRun, sumcheckRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_check, Choreo.jointRunAux_challenge, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.support_simulateQ_liftChalMessage, Choreo.support_drawRootChal, Set.mem_univ,
    true_and, VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨g, rfl⟩, rfl⟩ := h_obs
  obtain ⟨h_sum, h_next⟩ :=
    roundRelation_succ h_central h_d Enc_C sl slₐ m j h_j μ st ε γ y w h_w g
  exact ⟨by simp [h_sum], h_next⟩

/-- The state of the honest sumcheck at its end: no variable is left, the folded word is the
encoding of the folded message, and the output claim holds for it. -/
def outputRelation (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) :
    Set ((OutputStatement M St R Ch K dₘ × (interleavedSlot ι «Σ» 0).bundle.Data) ×
      FoldedWitness R ℓ a dₘ dₛ r) :=
  { x | ∃ f σ seed, x.2 = ⟨0, f, σ, seed⟩ ∧ x.1.2 = Enc_C_flat Enc_C f (flatRand σ seed) ∧
    Ψ K m (fun i ↦ (x.1.1.2.1.1.2 i : R)) (fun b ↦ s_b σ b) +
      ⟪slsla (⊙[K] (castForm (two_pow_split (Nat.add_zero K).symm ℓ) sl))
        (⊙[K] (castForm (two_pow_split (Nat.add_zero K).symm a) slₐ))
        (x.1.1.2.1.1.1, fun i ↦ (x.1.1.2.1.1.2 i : R)) 0, f⟫ <• (x.1.1.2.1.2 : R) = x.1.1.1 }

omit [DecidableEq M] in
/-- After the last round, the state of the honest sumcheck satisfies the output relation, with
the fold of the word as the output oracle. -/
theorem roundRelation_output
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (μ : M) (st : St) (ε : Ch) (γ : Fin K → Ch)
    (y : (interleavedSlot ι «Σ» (K + 0)).bundle.Data) (w : FoldedWitness R ℓ a dₘ dₛ r)
    (h_w : ((((μ, st, ε), γ), y), w) ∈ roundRelation Enc_C sl slₐ m K) :
    (((μ, ((st, γ), ε), (fun i ↦ (γ i : R), m)), fold K y fun i ↦ (γ i : R)), w) ∈
      outputRelation Enc_C sl slₐ m := by
  obtain ⟨k, f, σ, seed⟩ := w
  obtain ⟨h, h_fold, h_claim⟩ := h_w
  change K = K + k at h
  obtain rfl : k = 0 := by omega
  exact ⟨f, σ, seed, rfl, h_fold, h_claim⟩

omit [DecidableEq M] in
/-- Perfect completeness of the output step. -/
theorem foldOutput_perfectlyComplete
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r → ι → «Σ»)
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) :
    PerfectlyComplete (foldOutput (ι := ι) («Σ» := «Σ») (Ch := Ch) (ℓ := ℓ) (a := a) (dₛ := dₛ)
        (r := r) m)
      (roundRelation Enc_C sl slₐ m K) (outputRelation Enc_C sl slₐ m) := by
  rintro ⟨⟨⟨μ, st, ε⟩, γ⟩, y⟩ w h_w obs h_obs
  simp only [Choreo.jointRun, foldOutput, withInputOracles, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, support_pure,
    Set.mem_singleton_iff, VerifierComp.eval_monadPure] at h_obs
  subst h_obs
  exact ⟨rfl, roundRelation_output Enc_C sl slₐ m μ st ε γ y w h_w⟩

end Sumcheck

section Stage

variable {R M «Σ₂» ι ι' St Dood Dze : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [DecidableEq M]
  {K ℓ a r K' ℓ' a' r' dₘ dₛ rood w t tood : ℕ} {Ch : Set R}

omit [DecidableEq M] in
/-- The form `sl_sc` at a message `(main, aux, mask)` of `C^{+p}` is the output claim of the
sumcheck. -/
theorem innerProd_sumcheckForm
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (m : Fin dₘ → M) (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St))
    (s : SumcheckState M St R Ch K dₘ) (F : Fin (ℓ + a + p dₘ dₛ) → R) :
    ⟪sumcheckForm m sl slₐ s 0, F⟫ =
      Ψ K m (fun i ↦ (s.1.1.2 i : R))
          (fun _ : BHypercube 0 ↦ fun i ↦ F (Fin.natAdd (ℓ + a) i)) +
        ⟪slsla (⊙[K] (castForm (two_pow_split (Nat.add_zero K).symm ℓ) sl))
          (⊙[K] (castForm (two_pow_split (Nat.add_zero K).symm a) slₐ))
          (s.1.1.1, fun i ↦ (s.1.1.2 i : R)) 0,
          Fin.append
            ((rowBlocks R 0 ℓ).symm fun _ ↦ fun i ↦ F (Fin.castAdd _ (Fin.castAdd a i)))
            ((rowBlocks R 0 a).symm fun _ ↦ fun i ↦ F (Fin.castAdd _ (Fin.natAdd ℓ i)))⟫ <•
          (s.1.2 : R) := by
  have h_comm (w : M) (c : R) : (w <• (s.1.2 : R)) <• c = (w <• c) <• (s.1.2 : R) := by
    rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, h_central s.1.2 c]
  rw [slsla_apply, innerProd_rowBlocks_zero (by simp), innerProd_rowBlocks_zero (by simp), Ψ,
    Fintype.sum_subsingleton _ (Fin.elim0 : BHypercube 0)]
  simp only [innerProd, sumcheckForm, Matrix.of_apply, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right, h_comm, ← Finset.smul_sum, smul_add]
  abel

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M] in
theorem plusMessage_apply {p : ℕ} (x : (Fin (ℓ + a + p) → R) × (Fin r → R)) :
    plusMessage x = ⟨fun i ↦ x.1 (Fin.castAdd p (Fin.castAdd a i)),
      fun i ↦ x.1 (Fin.castAdd p (Fin.natAdd ℓ i)), fun i ↦ x.1 (Fin.natAdd (ℓ + a) i), x.2⟩ :=
  rfl

omit [DecidableEq M] in
/-- The state of the honest sumcheck at its end, read as a message of `C^{+p}` with its seed, is a
witness of the exact relation of `C^{+p}` for the form `sl_sc`. -/
theorem outputRelation_exact
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (x : OutputStatement M St R Ch K dₘ) (y : (interleavedSlot ι (Fin w → M) 0).bundle.Data)
    (wit : FoldedWitness R ℓ a dₘ dₛ r)
    (h_w : ((x, y), wit) ∈ outputRelation Enc_C sl slₐ m) :
    ((x, fun z ↦ y z Fin.elim0), plusWitness wit) ∈
      exactRelation (plusEnc Enc_C) (sumcheckForm m sl slₐ) := by
  obtain ⟨f, σ, seed, rfl, h_y, h_claim⟩ := h_w
  change y = Enc_C_flat Enc_C f (flatRand σ seed) at h_y
  have h_sym (n : ℕ) (g : Fin (2 ^ 0 * n) → R) :
      ((rowBlocks R 0 n).symm fun _ ↦ rowBlocks R 0 n g Fin.elim0) = g := by
    rw [show (fun _ : BHypercube 0 ↦ rowBlocks R 0 n g Fin.elim0) = rowBlocks R 0 n g from
      funext fun b ↦ by rw [Subsingleton.elim b Fin.elim0], Equiv.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · change (fun z ↦ y z Fin.elim0) = plusEnc Enc_C (plusWitness ⟨0, f, σ, seed⟩)
    funext z
    rw [h_y, Enc_C_flat_eq]
    simp [plusEnc, plusMessage_apply, plusWitness, flatRand, equivAppend, equivProd]
  · change ⟪sumcheckForm m sl slₐ x.2 0, (plusWitness ⟨0, f, σ, seed⟩).1⟫ = x.1
    rw [innerProd_sumcheckForm h_central, ← h_claim]
    have h_masks : (fun _ : BHypercube 0 ↦ fun i ↦
        (plusWitness (⟨0, f, σ, seed⟩ : FoldedWitness R ℓ a dₘ dₛ r)).1
          (Fin.natAdd (ℓ + a) i)) = fun b ↦ s_b σ b := by
      funext b i
      simp [plusWitness, Subsingleton.elim b Fin.elim0]
    have h_f : Fin.append
        ((rowBlocks R 0 ℓ).symm fun _ ↦ fun i ↦
          (plusWitness (⟨0, f, σ, seed⟩ : FoldedWitness R ℓ a dₘ dₛ r)).1
            (Fin.castAdd _ (Fin.castAdd a i)))
        ((rowBlocks R 0 a).symm fun _ ↦ fun i ↦
          (plusWitness (⟨0, f, σ, seed⟩ : FoldedWitness R ℓ a dₘ dₛ r)).1
            (Fin.castAdd _ (Fin.natAdd ℓ i))) = f := by
      simp only [plusWitness, Fin.append_left, Fin.append_right]
      rw [h_sym, h_sym, Fin.append_castAdd_natAdd]
    rw [h_masks, h_f]

omit [DecidableEq M] in
/-- Perfect completeness of `toSwitch`. -/
theorem toSwitch_perfectlyComplete
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M) :
    PerfectlyComplete (toSwitch (ι := ι) (w := w) (K := K) (ℓ := ℓ) (a := a) (dₘ := dₘ)
        (dₛ := dₛ) (r := r) (M := M) (St := St) (Ch := Ch))
      (outputRelation Enc_C sl slₐ m)
      (exactRelation (plusEnc Enc_C) (sumcheckForm m sl slₐ)) := by
  rintro ⟨x, y⟩ wit h_w obs h_obs
  simp only [Choreo.jointRun, toSwitch, withInputOracles, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, support_pure,
    Set.mem_singleton_iff, VerifierComp.eval_monadPure] at h_obs
  subst h_obs
  exact ⟨rfl, outputRelation_exact h_central Enc_C sl slₐ m x y wit h_w⟩

/-- Perfect completeness is monotone in the output relation. -/
theorem perfectlyComplete_mono {m : Mode} {In Out : OracleBundle} {StmtIn P Q StmtOut : Type}
    {p : m.Tree} {s : StmtIn → Choreo m (.base In) Out P Q StmtOut p}
    {relIn : Set ((StmtIn × In.Data) × P)} {relOut relOut' : Set ((StmtOut × Out.Data) × Q)}
    (h : PerfectlyComplete s relIn relOut) (h_sub : relOut ⊆ relOut') :
    PerfectlyComplete s relIn relOut' :=
  fun stmt w h_rel obs h_obs ↦ ⟨(h stmt w h_rel obs h_obs).1, h_sub (h stmt w h_rel obs h_obs).2⟩

omit [DecidableEq M] in
theorem innerProd_castForm {n n' : ℕ} (h : n' = n) (sl : ⟨M{n'}|(St)) (st : St)
    (G : Fin n' → R) :
    ⟪castForm h.symm sl st 0, fun i ↦ G (Fin.cast h.symm i)⟫ = ⟪sl st 0, G⟫ := by
  subst h
  rfl

/-- Perfect completeness of a stage, from the relation of the interleaved code to the relation of
the next one. -/
theorem stage_perfectlyComplete [SampleableType R]
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_d : 3 ≤ dₛ)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    (sl : ⟨M{2 ^ K * ℓ}|(St)) (slₐ : ⟨M{2 ^ K * a}|(St)) (m : Fin dₘ → M)
    (Enc_C₂ : MessageWithRandomness R ℓ' a' (p dₘ dₛ) r' → ι' → «Σ₂»)
    (h_dim : ℓ + a + p dₘ dₛ + r + rood = 2 ^ K' * ℓ' + 2 ^ K' * a')
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + a + p dₘ dₛ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (h_central_ze : ∀ ρ i (x : R), Commute (ze ρ i 0) x) :
    PerfectlyComplete (stage (Ch := Ch) m sl slₐ Enc_C₂ h_dim zeood ze)
      (exactRelation (Function.uncurry (Enc_C_flat' (k := K) Enc_C)) (slsla sl slₐ))
      (exactRelation (Function.uncurry (Enc_C_flat' (k := K') Enc_C₂))
        (slsla
          (leftForm (castForm h_dim.symm
            (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)))
          (rightForm (castForm h_dim.symm
            (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze))))) := by
  have h_cs := perfectlyComplete_mono (codeSwitch_perfectlyComplete (plusEnc Enc_C)
    (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂)))
    (sumcheckForm (Ch := Ch) m sl slₐ) zeood ze h_central_ze
    (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)))
    (relOut' := exactRelation (Function.uncurry (Enc_C_flat' (k := K') Enc_C₂))
      (slsla
        (leftForm (castForm h_dim.symm
          (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)))
        (rightForm (castForm h_dim.symm
          (switchForm (sumcheckForm m sl slₐ) (plusEnc Enc_C) zeood ze)))))
    (by
      rintro x ⟨G, rnd, h_w, h_y, h_claim⟩
      refine ⟨?_, ?_⟩
      · rw [h_w]
        exact h_y
      · rw [h_w, slsla_leftForm_rightForm]
        exact (innerProd_castForm h_dim _ _ G).trans h_claim)
  have h_tail := (foldOutput_perfectlyComplete (Ch := Ch) Enc_C sl slₐ m).bind
    ((toSwitch_perfectlyComplete h_central Enc_C sl slₐ m).bind h_cs)
  have h_loop := PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun j ↦ RoundStatement M St Ch j)
    (B := fun _ ↦ (interleavedSlot ι (Fin w → M) (K + 0)).bundle)
    (W := fun _ ↦ FoldedWitness R ℓ a dₘ dₛ r)
    (p := fun _ ↦ roundProtocolSpec M Ch dₛ)
    K (body := fun j x ↦ sumcheckRound m sl slₐ j x)
    (tail := fun x ↦ (foldOutput m x).bind fun y ↦ (toSwitch y).bind fun z ↦
      codeSwitch (castEncoding h_dim (Function.uncurry (Enc_C_flat' Enc_C₂))) zeood ze
        (fun x ↦ (fun i ↦ x.1 (Fin.cast h_dim.symm i), x.2)) z)
    (roundRelation Enc_C sl slₐ m)
    (fun j ↦ sumcheckRound_perfectlyComplete h_central h_d Enc_C sl slₐ m j j.isLt)
    h_tail
  exact (maskRound_perfectlyComplete h_d Enc_C sl slₐ m).bind h_loop

end Stage

section Protocol

variable {R M St₀ : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] [DecidableEq M]
  {Ch : Set R} {dₘ dₛ w : ℕ}
  {ι Dood Dze : ℕ → Type} {K ℓ a r rood tood t : ℕ → ℕ}

omit [DecidableEq M] in
/-- Perfect completeness of `toBase`. -/
theorem toBase_perfectlyComplete {«Σ» ι St : Type} [AddCommMonoid «Σ»] [Module Rᵐᵒᵖ «Σ»]
    {K ℓ a r : ℕ}
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ dₛ) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))
    (S : ⟨M{2 ^ K * ℓ + 2 ^ K * a}|(St)) :
    PerfectlyComplete
      (toBase (R := R) (ι := ι) («Σ» := «Σ») (M := M) (St := St) (K := K) (ℓ := ℓ) (a := a)
        (dₘ := dₘ) (dₛ := dₛ) (r := r))
      (exactRelation (Function.uncurry (Enc_C_flat' (k := K) Enc_C)) S)
      (exactRelation (Enc_C_flatₗ Enc_C) S) := by
  rintro ⟨x, y⟩ wit h_rel obs h_obs
  simp only [Choreo.jointRun, toBase, withInputOracles, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, support_pure,
    Set.mem_singleton_iff, VerifierComp.eval_monadPure] at h_obs
  subst h_obs
  exact ⟨rfl, h_rel⟩

/-- Perfect completeness of ZOOK. -/
theorem zook_perfectlyComplete [SampleableType R]
    (N : ℕ)
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_d : 3 ≤ dₛ)
    (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ dₛ) (r i) →ₗ[Rᵐᵒᵖ] (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ dₛ + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ dₛ + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (h_central_ze : ∀ i ρ j (x : R), Commute (ze i ρ j 0) x)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀)) :
    PerfectlyComplete (zook (Ch := Ch) N m Enc h_dim zeood ze S₀)
      (exactRelation (Function.uncurry (Enc_C_flat' (k := K 0) (Enc 0))) S₀) Set.univ := by
  have h_stage (i : ℕ) := stage_perfectlyComplete (Ch := Ch) h_central h_d (Enc i)
    (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
    (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) m (Enc (i + 1)) (h_dim i)
    (zeood i) (ze i) (h_central_ze i)
  simp only [slsla_leftForm_rightForm] at h_stage
  exact PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun i ↦ M × zookState M St₀ R Ch ι Dood Dze K dₘ t tood w i)
    (B := fun i ↦ (interleavedSlot (ι i) (Fin w → M) (K i + 0)).bundle)
    (W := fun i ↦ MaskedWitness R (K i) (ℓ i) (a i) dₘ dₛ (r i))
    (p := fun i ↦ stageProtocolSpec M (Fin w → M) (ι i) (ι (i + 1)) Ch (Dood i) (Dze i) (K i)
      (K (i + 1)) dₛ (t i) (tood i))
    N
    (body := fun i x ↦ stage m (leftForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
      (rightForm (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i)) (Enc (i + 1))
      (h_dim i) (zeood i) (ze i) x)
    (tail := fun x ↦ (toBase x).bind fun y ↦
      baseCase (Enc_C_flatₗ (Enc N)) (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N) y)
    (fun i ↦ exactRelation (Function.uncurry (Enc_C_flat' (k := K i) (Enc i)))
      (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ i))
    (fun i ↦ h_stage i)
    ((toBase_perfectlyComplete (Enc N) (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N)).bind
      (baseCase_perfectlyComplete (Ch := Ch) (t := t N) (Enc_C_flatₗ (Enc N))
        (zookForm (Ch := Ch) m Enc h_dim zeood ze S₀ N)))

/-- Completeness of ZOOK with error `0`, for every challenge oracle. -/
theorem zook_completeness [SampleableType R]
    [∀ i, SampleableType (ι i)] [∀ i, SampleableType (Dood i)] [∀ i, SampleableType (Dze i)]
    [SampleableType Ch]
    (N : ℕ)
    (h_central : ∀ (c : Ch) (x : R), (c : R) * x = x * c)
    (h_d : 3 ≤ dₛ)
    (m : Fin dₘ → M)
    (Enc : ∀ i, MessageWithRandomness R (ℓ i) (a i) (p dₘ dₛ) (r i) →ₗ[Rᵐᵒᵖ] (ι i → Fin w → M))
    (h_dim : ∀ i, ℓ i + a i + p dₘ dₛ + r i + rood i =
      2 ^ K (i + 1) * ℓ (i + 1) + 2 ^ K (i + 1) * a (i + 1))
    (zeood : ∀ i, Dood i →
      Matrix (Fin (tood i)) (Fin (ℓ i + a i + p dₘ dₛ + r i + rood i)) M)
    (ze : ∀ i, Dze i → Matrix (Fin (1 + tood i + t i * w)) (Fin 1) R)
    (h_central_ze : ∀ i ρ j (x : R), Commute (ze i ρ j 0) x)
    (S₀ : ⟨M{2 ^ K 0 * ℓ 0 + 2 ^ K 0 * a 0}|(St₀))
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (zookProtocolSpec R M Ch ι Dood Dze K ℓ a r dₘ dₛ w t tood N))) :
    (Choreo.oracleReduction
      (zook (Ch := Ch) N m Enc h_dim zeood ze S₀)).completenessWithOracle oracle
      (exactRelation (Function.uncurry (Enc_C_flat' (k := K 0) (Enc 0))) S₀) Set.univ 0 :=
  (zook_perfectlyComplete N h_central h_d m Enc h_dim zeood ze h_central_ze S₀).completeness
    oracle

end Protocol

end Zook

end Whir

end
