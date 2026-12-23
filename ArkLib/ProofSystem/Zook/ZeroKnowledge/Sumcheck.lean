/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.MaskTranscript
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Interleave
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Masking

/-! # ZOOK: zero knowledge of the sumcheck

Lemma 6.5 of [CFW26]: the zero-knowledge sumcheck of Construction 6.4 is honest-verifier
zero-knowledge on fresh inputs, with error `2^k ζ_C`, for a simulator that makes as many uniform
queries to the input oracle as the distinguisher makes to the output oracle.

The honest prover sends the sumcheck transcript of the mask polynomial plus a part `claim` that
does not depend on the mask. The proof uses of `claim` only that it is consistent. The simulator
samples a mask of its own and uses a consistent part `base` that it computes from the statement.
By Lemma 6.2 the two transcripts have the same distribution, which is uniform over the consistent
transcripts in [CFW26].

The masking degree is `dₛ = d + 2`. The execution draws all the challenges at the start.

## Correspondence with [CFW26]

* `maskedEnc`, `sumcheckExecution`: Construction 6.4.
* `sumcheckSimulator`, `sumcheckExecution_hvzk`: Lemma 6.5.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped RightActions

section Consistent

variable {R M : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] {D : ℕ}

/-- The difference of two consistent transcripts is consistent. -/
theorem Consistent.sub : ∀ (k : ℕ) (γ : Fin k → R) (μ μ' : M) (h h' : Fin k → UniPoly M D),
    Consistent k γ μ h → Consistent k γ μ' h' → Consistent k γ (μ - μ') (h - h')
  | 0, _, _, _, _, _, _, _ => trivial
  | k + 1, γ, μ, μ', h, h', h₁, h₂ => by
    refine ⟨?_, ?_⟩
    · rw [Pi.sub_apply, UniPoly.eval_sub, UniPoly.eval_sub, ← h₁.1, ← h₂.1]
      abel
    · have h_tail : Fin.tail (h - h') = Fin.tail h - Fin.tail h' := rfl
      rw [Pi.sub_apply, UniPoly.eval_sub, h_tail]
      exact Consistent.sub k _ _ _ _ _ h₁.2 h₂.2

/-- Round polynomials that are consistent with the claim `μ₀` and computed from it alone: the
polynomial of round `j` is `c · X`, where `c` is the claim before the round. The simulator of the
sumcheck uses them for the claim on the message. -/
def baseRounds : (k : ℕ) → M → (Fin k → R) → Fin k → UniPoly M (D + 2)
  | 0, _, _ => Fin.elim0
  | k + 1, μ₀, γ => Fin.cons (Fin.cons 0 (Fin.cons μ₀ 0))
      (baseRounds k (μ₀ <• γ 0) (Fin.tail γ))

theorem consistent_baseRounds : ∀ (k : ℕ) (μ₀ : M) (γ : Fin k → R),
    Consistent k γ μ₀ (baseRounds (D := D) k μ₀ γ)
  | 0, _, _ => trivial
  | k + 1, μ₀, γ => by
    have h_eval (x : R) :
        UniPoly.eval (Fin.cons 0 (Fin.cons μ₀ 0) : UniPoly M (D + 2)) x = μ₀ <• x := by
      rw [UniPoly.eval_cons, UniPoly.eval_cons, UniPoly.eval_zero]
      simp
    refine ⟨?_, ?_⟩
    · change UniPoly.eval (Fin.cons 0 (Fin.cons μ₀ 0) : UniPoly M (D + 2)) (0 : R) +
        UniPoly.eval (Fin.cons 0 (Fin.cons μ₀ 0) : UniPoly M (D + 2)) (1 : R) = μ₀
      rw [h_eval, h_eval]
      simp
    · change Consistent k (Fin.tail γ)
        (UniPoly.eval (Fin.cons 0 (Fin.cons μ₀ 0) : UniPoly M (D + 2)) (γ 0))
        (baseRounds k (μ₀ <• γ 0) (Fin.tail γ))
      rw [h_eval]
      exact consistent_baseRounds k _ _

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] in
theorem s_b_add {k dₘ dₛ : ℕ} (σ σ' : Mask R k dₘ dₛ) (b : BHypercube k) :
    s_b (σ + σ') b = s_b σ b + s_b σ' b := by
  funext ue
  simp [s_b, s_hat, add_mul, Finset.sum_add_distrib]

end Consistent

variable {R M «Σ» ι X X' W' A' S O : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»] {k ℓ a dₘ d r t : ℕ} {Ch : Set R}

variable (M Ch) in
/-- The verifier's view of the sumcheck: the mask sum `μ̃`, the combination randomness `ε`, the
challenges `γ` and the round polynomials. -/
abbrev SumcheckView (k d : ℕ) : Type :=
  M × Ch × (Fin k → Ch) × (Fin k → UniPoly M (d + 2))

/-- The encoding of the input oracle of the sumcheck: the masks of the rows are those of the mask
`σ`, and the randomness is `σ` and the seeds of the rows. -/
def maskedEnc (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r → ι → «Σ») :
    (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Mask R k dₘ (d + 2) × Rows R k r) →
      ι → BHypercube k → «Σ» :=
  fun x ↦ rowsEnc Enc_C ((x.1, fun b ↦ s_b x.2.1 b), x.2.2)

/-- The view of the sumcheck for the mask `σ`: the sumcheck transcript of the mask polynomial,
plus the round polynomials `u` of the claim. -/
def maskView (m : Fin dₘ → M) (σ : Mask R k dₘ (d + 2)) (ε : Ch) (γ : Fin k → Ch)
    (u : Fin k → UniPoly M (d + 2)) : SumcheckView M Ch k d :=
  (maskTotal k (maskCols m σ) (0 : Fin d → R), ε, γ,
    maskRounds k (maskCols m σ) (0 : Fin d → R) (fun i ↦ (γ i : R)) + u)

variable [SampleableType Ch] [SampleableType ι]

/-- The honest execution of the sumcheck. The round polynomials are those of the mask polynomial
plus `claim`, the round polynomials of the claim on the message. The verifier makes no query; a
query to the output oracle reads the input oracle at the same position. The output statement, the
output witness and the output oracle are parameters. -/
def sumcheckExecution (m : Fin dₘ → M)
    (claim : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) → Ch → (Fin k → Ch) →
      Fin k → UniPoly M (d + 2))
    (stmtOut : X → SumcheckView M Ch k d → X')
    (witOut : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Mask R k dₘ (d + 2) × Rows R k r) →
      SumcheckView M Ch k d → W')
    (ans : X' → (BHypercube k → «Σ») → A') :
    Execution X ι (BHypercube k → «Σ»)
      ((Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Mask R k dₘ (d + 2) × Rows R k r))
      (SumcheckView M Ch k d) 0 X' W' ι (BHypercube k → «Σ») A' where
  run x y w := do
    let ε ← $ᵗ Ch
    let γ ← $ᵗ (Fin k → Ch)
    pure ⟨maskView m w.2.1 ε γ (claim x w.1 ε γ), Fin.elim0,
      stmtOut x (maskView m w.2.1 ε γ (claim x w.1 ε γ)),
      witOut x w (maskView m w.2.1 ε γ (claim x w.1 ε γ)), y⟩
  ans := ans

/-- The simulator of the sumcheck. It samples the challenges and a mask, and sends the transcript of
the mask polynomial plus `base`, round polynomials of the claim that it computes from the statement.
It forwards the queries of the distinguisher to the input oracle. -/
def sumcheckSimulator [SampleableType R] (m : Fin dₘ → M)
    (base : X → Ch → (Fin k → Ch) → Fin k → UniPoly M (d + 2))
    (stmtOut : X → SumcheckView M Ch k d → X')
    (ans : X' → (BHypercube k → «Σ») → A')
    (D : UniformQuery X' ι A' t S O) :
    UniformQuery X ι (BHypercube k → «Σ») t (X' × SumcheckView M Ch k d × S)
      (SumcheckView M Ch k d × ((Fin t → ι) × (Fin t → BHypercube k → «Σ»)) × O) where
  init x := do
    let ε ← $ᵗ Ch
    let γ ← $ᵗ (Fin k → Ch)
    let σ ← $ᵗ (Mask R k dₘ (d + 2))
    let s ← D.init (stmtOut x (maskView m σ ε γ (base x ε γ)))
    pure (stmtOut x (maskView m σ ε γ (base x ε γ)), maskView m σ ε γ (base x ε γ), s)
  decide s Q ay := do
    let o ← D.decide s.2.2 Q fun i ↦ ans s.1 (ay i)
    pure (s.2.1, (Q, ay), o)

/-- The part of the views of the sumcheck that follows the transcript and the answers to the
queries of the distinguisher. -/
def sumcheckTail (stmtOut : X → SumcheckView M Ch k d → X')
    (ans : X' → (BHypercube k → «Σ») → A') (D : UniformQuery X' ι A' t S O) (x : X) (ε : Ch)
    (γ : Fin k → Ch)
    (c : (Fin t → ι) × (M × (Fin k → UniPoly M (d + 2))) × (Fin t → BHypercube k → «Σ»)) :
    ProbComp (ExtView (SumcheckView M Ch k d) ι (BHypercube k → «Σ») 0 ι
      (BHypercube k → «Σ») t O) := do
  let s ← D.init (stmtOut x (c.2.1.1, ε, γ, c.2.1.2))
  let o ← D.decide s c.1 fun i ↦ ans (stmtOut x (c.2.1.1, ε, γ, c.2.1.2)) (c.2.2 i)
  pure ((c.2.1.1, ε, γ, c.2.1.2), (Fin.elim0, Fin.elim0), (c.1, c.2.2), o)

variable [SampleableType R] [SampleableType (Rows R k r)]

omit [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»] in
/-- The extended view of the sumcheck on a fresh input: the challenges, then the queries, the
transcript and the answers, then the distinguisher. -/
theorem sumcheckExecution_extView_fresh (m : Fin dₘ → M)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r → ι → «Σ»)
    (claim : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) → Ch → (Fin k → Ch) →
      Fin k → UniPoly M (d + 2))
    (stmtOut : X → SumcheckView M Ch k d → X')
    (witOut : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Mask R k dₘ (d + 2) × Rows R k r) →
      SumcheckView M Ch k d → W')
    (ans : X' → (BHypercube k → «Σ») → A') (D : UniformQuery X' ι A' t S O) (x : X)
    (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) :
    (freshInput (maskedEnc Enc_C) f >>= fun yw ↦
      (sumcheckExecution m claim stmtOut witOut ans).extView D x yw.1 yw.2) =ᵈ (do
        let ε ← $ᵗ Ch
        let γ ← $ᵗ (Fin k → Ch)
        (do
          let Q ← $ᵗ (Fin t → ι)
          let rnd ← $ᵗ (Mask R k dₘ (d + 2) × Rows R k r)
          pure (Q, ((maskView m rnd.1 ε γ (claim x f ε γ)).1,
            (maskView m rnd.1 ε γ (claim x f ε γ)).2.2.2),
            fun i ↦ maskedEnc Enc_C (f, rnd) (Q i))) >>= sumcheckTail stmtOut ans D x ε γ) := by
  simp only [freshInput, Execution.extView, sumcheckExecution, sumcheckTail, bind_assoc,
    pure_bind]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun ε ↦ ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun γ ↦ ?_)
  refine (EvalDistEq.bind_right _ fun rnd ↦ EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun Q ↦ EvalDistEq.bind_right _ fun rnd ↦
    EvalDistEq.bind_right _ fun s ↦ EvalDistEq.bind_right _ fun o ↦ ?_
  rw [Subsingleton.elim (fun i : Fin 0 ↦ maskedEnc Enc_C (f, rnd) (Fin.elim0 i)) Fin.elim0]
  exact EvalDistEq.rfl

omit [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»] in
/-- The simulated view of the sumcheck on a fresh input, in the same form. The mask of the
transcript is the simulator's, and the mask of the answers is the mask of the input. -/
theorem sumcheckSimulator_simView_fresh (m : Fin dₘ → M)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r → ι → «Σ»)
    (base : X → Ch → (Fin k → Ch) → Fin k → UniPoly M (d + 2))
    (stmtOut : X → SumcheckView M Ch k d → X')
    (ans : X' → (BHypercube k → «Σ») → A') (D : UniformQuery X' ι A' t S O) (x : X)
    (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) :
    (freshInput (maskedEnc Enc_C) f >>= fun yw ↦
      (sumcheckSimulator m base stmtOut ans D).simView (V := SumcheckView M Ch k d)
        (b := 0) Fin.elim0 x yw.1) =ᵈ (do
        let ε ← $ᵗ Ch
        let γ ← $ᵗ (Fin k → Ch)
        (do
          let Q ← $ᵗ (Fin t → ι)
          let σ ← $ᵗ (Mask R k dₘ (d + 2))
          let rnd ← $ᵗ (Mask R k dₘ (d + 2) × Rows R k r)
          pure (Q, ((maskView m σ ε γ (base x ε γ)).1,
            (maskView m σ ε γ (base x ε γ)).2.2.2),
            fun i ↦ maskedEnc Enc_C (f, rnd) (Q i))) >>= sumcheckTail stmtOut ans D x ε γ) := by
  simp only [freshInput, UniformQuery.simView, sumcheckSimulator, sumcheckTail, bind_assoc,
    pure_bind]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun ε ↦ ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun γ ↦ ?_)
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun σ ↦ EvalDistEq.bind_right _ fun rnd ↦
    EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_right _ fun σ ↦ EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun Q ↦ EvalDistEq.bind_right _ fun σ ↦
    EvalDistEq.bind_right _ fun rnd ↦ EvalDistEq.bind_right _ fun s ↦
    EvalDistEq.bind_right _ fun o ↦ ?_
  rw [Subsingleton.elim (fun i : Fin 0 ↦ maskedEnc Enc_C (f, rnd) (Q (Fin.elim0 i))) Fin.elim0,
    Subsingleton.elim (fun i : Fin 0 ↦ Q (Fin.elim0 i)) Fin.elim0]
  exact EvalDistEq.rfl

section Answers

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»]
  [SampleableType ι] [SampleableType R] [SampleableType (Rows R k r)] in
/-- The message of a row is the sum of its mask and of the message of the row without a mask. -/
theorem rowMessage_eq (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) (s : Rows R k (p dₘ (d + 2)))
    (b : BHypercube k) :
    rowMessage f s b = Fin.append (0 : Fin (ℓ + a) → R) (s b) +
      rowMessage f (0 : Rows R k (p dₘ (d + 2))) b := by
  unfold rowMessage
  rw [← append_add]
  simp

variable (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))

/-- The part of the answers at the positions `q` that comes from the mask. -/
def maskAnswers (q : Fin t → ι) : Mask R k dₘ (d + 2) →+ (Fin t → BHypercube k → «Σ») :=
  AddMonoidHom.mk'
    (fun σ i b ↦ plusEnc Enc_C (Fin.append (0 : Fin (ℓ + a) → R) (s_b σ b), 0) (q i)) (by
      intro σ σ'
      funext i b
      have h : (Fin.append (0 : Fin (ℓ + a) → R) (s_b (σ + σ') b), (0 : Fin r → R)) =
          (Fin.append 0 (s_b σ b), 0) + (Fin.append 0 (s_b σ' b), 0) := by
        rw [s_b_add, Prod.mk_add_mk, ← append_add, add_zero, add_zero]
      simp only [h, map_add]
      rfl)

/-- The part of the answers at the positions `q` that comes from the seeds of the rows. -/
def seedAnswers (q : Fin t → ι) : Rows R k r →+ (Fin t → BHypercube k → «Σ») :=
  AddMonoidHom.mk'
    (fun seed i b ↦ plusEnc Enc_C ((0 : Fin (ℓ + a + p dₘ (d + 2)) → R), seed b) (q i)) (by
      intro seed seed'
      funext i b
      have h : ((0 : Fin (ℓ + a + p dₘ (d + 2)) → R), (seed + seed') b) =
          (0, seed b) + (0, seed' b) := by
        rw [Prod.mk_add_mk, add_zero]
        rfl
      simp only [h, map_add]
      rfl)

omit [AddCommGroup M] [Module Rᵐᵒᵖ M] [SampleableType ι] [SampleableType R]
  [SampleableType (Rows R k r)] in
/-- The answers of the input oracle are the sum of a part that is additive in the mask, a part
that is additive in the seeds, and a part that depends on the message only. -/
theorem maskedEnc_eq (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) (σ : Mask R k dₘ (d + 2))
    (seed : Rows R k r) (q : Fin t → ι) :
    (fun i ↦ maskedEnc Enc_C (f, (σ, seed)) (q i)) =
      maskAnswers Enc_C q σ +
        (fun i b ↦ plusEnc Enc_C (rowMessage f (0 : Rows R k (p dₘ (d + 2))) b, 0) (q i)) +
        seedAnswers Enc_C q seed := by
  funext i b
  have h : (rowMessage f (fun b ↦ s_b σ b) b, seed b) =
      (Fin.append (0 : Fin (ℓ + a) → R) (s_b σ b), (0 : Fin r → R)) +
        (rowMessage f (0 : Rows R k (p dₘ (d + 2))) b, 0) + (0, seed b) := by
    rw [rowMessage_eq]
    simp
  change rowsEnc Enc_C ((f, fun b ↦ s_b σ b), seed) (q i) b = _
  rw [rowsEnc_apply]
  change plusEnc Enc_C (rowMessage f (fun b ↦ s_b σ b) b, seed b) (q i) = _
  rw [h, map_add, map_add]
  rfl

end Answers

section Main

variable (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → «Σ»))

omit [SampleableType Ch] in
/-- The transcript and the answers of the sumcheck, for fixed challenges: the honest ones, and
those with the transcript of an independent mask and other round polynomials for the claim. -/
theorem sumcheck_transcript_tvDist_le (m : Fin dₘ → M)
    {simC : (Fin t → ι) → ProbComp (Fin t → «Σ»)} {ζ : ℝ}
    (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ)
    (h_zk : IsZKEncoding
      (fun x : (Fin (ℓ + a + p dₘ (d + 2)) → R) × (Fin r → R) ↦ Enc_C (plusMessage x)) t simC ζ)
    (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R) (ε : Ch) (γ : Fin k → Ch)
    (h_γ : ∀ i y, Commute (γ i : R) y) (u u₀ : Fin k → UniPoly M (d + 2)) (μc : M)
    (h_u : Consistent k (fun i ↦ (γ i : R)) μc u)
    (h_u₀ : Consistent k (fun i ↦ (γ i : R)) μc u₀) :
    discreteTVDist
      (do
        let Q ← $ᵗ (Fin t → ι)
        let rnd ← $ᵗ (Mask R k dₘ (d + 2) × Rows R k r)
        pure (Q, ((maskView m rnd.1 ε γ u).1, (maskView m rnd.1 ε γ u).2.2.2),
          fun i ↦ maskedEnc Enc_C (f, rnd) (Q i)))
      (do
        let Q ← $ᵗ (Fin t → ι)
        let σ ← $ᵗ (Mask R k dₘ (d + 2))
        let rnd ← $ᵗ (Mask R k dₘ (d + 2) × Rows R k r)
        pure (Q, ((maskView m σ ε γ u₀).1, (maskView m σ ε γ u₀).2.2.2),
          fun i ↦ maskedEnc Enc_C (f, rnd) (Q i))) ≤ 2 ^ k * ζ := by
  obtain ⟨σ₁, h_tot, h_rnds⟩ := exists_mask_of_consistent h_m (0 : Fin d → R)
    (fun i ↦ (γ i : R)) h_γ 0 (u - u₀)
    (by simpa using Consistent.sub k _ μc μc u u₀ h_u h_u₀)
  have h_shift (σ : Mask R k dₘ (d + 2)) :
      ((maskView m (σ + σ₁) ε γ u₀).1, (maskView m (σ + σ₁) ε γ u₀).2.2.2) =
        ((maskView m σ ε γ u).1, (maskView m σ ε γ u).2.2.2) := by
    simp only [maskView, maskCols_add, maskTotal_add, maskRounds_add, h_tot, h_rnds, add_zero]
    congr 1
    abel
  have h_bij : Function.Bijective fun σ : Mask R k dₘ (d + 2) ↦ σ + σ₁ :=
    (Equiv.addRight σ₁).bijective
  have h_sim : (do
      let Q ← $ᵗ (Fin t → ι)
      let σ ← $ᵗ (Mask R k dₘ (d + 2))
      let rnd ← $ᵗ (Mask R k dₘ (d + 2) × Rows R k r)
      pure (Q, ((maskView m σ ε γ u₀).1, (maskView m σ ε γ u₀).2.2.2),
        fun i ↦ maskedEnc Enc_C (f, rnd) (Q i))) =ᵈ (do
      let Q ← $ᵗ (Fin t → ι)
      let σ ← $ᵗ (Mask R k dₘ (d + 2))
      let rnd ← $ᵗ (Mask R k dₘ (d + 2) × Rows R k r)
      pure (Q, ((maskView m σ ε γ u).1, (maskView m σ ε γ u).2.2.2),
        fun i ↦ maskedEnc Enc_C (f, rnd) (Q i))) := by
    refine EvalDistEq.bind_right _ fun Q ↦ ?_
    refine EvalDistEq.trans ((SampleableType.map_uniformSample_evalDistEq_of_bijective
      h_bij).bind_left fun σ ↦ (do
        let rnd ← $ᵗ (Mask R k dₘ (d + 2) × Rows R k r)
        pure (Q, ((maskView m σ ε γ u₀).1, (maskView m σ ε γ u₀).2.2.2),
          fun i ↦ maskedEnc Enc_C (f, rnd) (Q i)))).symm ?_
    rw [bind_map_left]
    simp only [h_shift]
    exact EvalDistEq.rfl
  rw [discreteTVDist.congr_evalDistEq EvalDistEq.rfl h_sim]
  simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind, maskedEnc_eq]
  refine tvDist_masked_le ($ᵗ (Fin t → ι))
    (fun q σ w ↦ (q, ((maskView m σ ε γ u).1, (maskView m σ ε γ u).2.2.2), w))
    (maskAnswers Enc_C) (seedAnswers Enc_C)
    (fun q i b ↦ plusEnc Enc_C (rowMessage f (0 : Rows R k (p dₘ (d + 2))) b, 0) (q i))
    (rowsSim simC) (2 ^ k * ζ) fun σ ↦ ?_
  have h_rows := (h_zk.rows (k := k)) (f, fun b ↦ s_b σ b)
  have h_eq (Q : Fin t → ι) (seed : Rows R k r) :
      (fun i ↦ rowsEnc Enc_C ((f, fun b ↦ s_b σ b), seed) (Q i)) = _ :=
    maskedEnc_eq Enc_C f σ seed Q
  simpa only [encAnswers, simAnswers, h_eq] using h_rows

/-- **Zero knowledge of the sumcheck.** Let `m` generate `M`, let the challenges be central, and let
`Enc_C` be zero-knowledge with `p` spare coordinates and error `ζ`. On a fresh input, and for every
distinguisher that makes `t` uniform queries, the simulated view is at distance at most `2^k ζ` from
the extended view. The round polynomials `claim` of the honest prover and `base` of the simulator
must be consistent with the same claim. -/
theorem sumcheckExecution_hvzk (m : Fin dₘ → M)
    {simC : (Fin t → ι) → ProbComp (Fin t → «Σ»)} {ζ : ℝ}
    (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ)
    (h_Ch : ∀ (c : Ch) (y : R), Commute (c : R) y)
    (h_zk : IsZKEncoding
      (fun x : (Fin (ℓ + a + p dₘ (d + 2)) → R) × (Fin r → R) ↦ Enc_C (plusMessage x)) t simC ζ)
    (claim : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) → Ch → (Fin k → Ch) →
      Fin k → UniPoly M (d + 2))
    (base : X → Ch → (Fin k → Ch) → Fin k → UniPoly M (d + 2))
    (stmtOut : X → SumcheckView M Ch k d → X')
    (witOut : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Mask R k dₘ (d + 2) × Rows R k r) →
      SumcheckView M Ch k d → W')
    (ans : X' → (BHypercube k → «Σ») → A') (D : UniformQuery X' ι A' t S O) (x : X)
    (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R)
    (h_cons : ∀ (ε : Ch) (γ : Fin k → Ch), ∃ μc : M,
      Consistent k (fun i ↦ (γ i : R)) μc (claim x f ε γ) ∧
        Consistent k (fun i ↦ (γ i : R)) μc (base x ε γ)) :
    HVZKOn (sumcheckExecution m claim stmtOut witOut ans) D
      (sumcheckSimulator m base stmtOut ans D) Fin.elim0 x
      (freshInput (maskedEnc Enc_C) f) (2 ^ k * ζ) := by
  unfold HVZKOn
  rw [discreteTVDist.congr_evalDistEq
    (sumcheckExecution_extView_fresh m Enc_C claim stmtOut witOut ans D x f)
    (sumcheckSimulator_simView_fresh m Enc_C base stmtOut ans D x f)]
  refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun ε _ ↦ ?_
  refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun γ _ ↦ ?_
  obtain ⟨μc, h_u, h_u₀⟩ := h_cons ε γ
  exact (discreteTVDist.bind_le _ _ _).trans
    (sumcheck_transcript_tvDist_le Enc_C m h_m h_zk f ε γ (fun i ↦ h_Ch (γ i)) _ _ μc h_u h_u₀)

end Main

end Zook





end Whir
