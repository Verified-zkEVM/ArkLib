/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.ZeroKnowledge.CodeSwitch
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Sumcheck

/-! # ZOOK: zero knowledge of a stage

Theorem 9.12 of [CFW26], the zero-knowledge part: the sumcheck followed by the code switch is
honest-verifier zero-knowledge on fresh inputs with error `2^k ζ_C + ζ_C' + ζ_ze`, and it has
fresh output. It follows from Lemma 6.5, Lemma 9.10 and the composition theorem (Theorem 4.7): the
code switch is zero-knowledge on every input, so the sumcheck need not have fresh output.

## Correspondence with [CFW26]

* `stageExecution`, `stageExecution_eq_fresh`, `stageExecution_hvzk`: Theorem 9.12.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped RightActions

variable {R M ι ι' «Σ'» X St' Dood Dze N Rn S O : Type} [Ring R] [AddCommGroup M]
  [Module Rᵐᵒᵖ M] {k ℓ a dₘ d r ℓ₁ r₁ rood w t t' tood : ℕ} {Ch : Set R}
  [SampleableType Ch] [SampleableType ι] [SampleableType ι'] [SampleableType R]
  [SampleableType Dood] [SampleableType Dze] [SampleableType Rn]
  [SampleableType (Rows R k r)]

/-- The honest execution of a stage: the sumcheck, then the code switch on its output. -/
def stageExecution (m : Fin dₘ → M)
    (claim : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) → Ch → (Fin k → Ch) →
      Fin k → UniPoly M (d + 2))
    (stmtOut : X → SumcheckView M Ch k d → M × St')
    (witOut : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Mask R k dₘ (d + 2) × Rows R k r) →
      SumcheckView M Ch k d → (Fin ℓ₁ → R) × (Fin r₁ → R))
    (ans : M × St' → (BHypercube k → Fin w → M) → Fin w → M)
    (enc : N × Rn → ι' → «Σ'») (toMsg : (Fin (ℓ₁ + r₁ + rood) → R) → N)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ₁ + r₁ + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    Execution X ι (BHypercube k → Fin w → M)
      ((Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Mask R k dₘ (d + 2) × Rows R k r))
      (CompView (SumcheckView M Ch k d) ι (BHypercube k → Fin w → M)
        (SwitchView M Dood Dze tood) t) 0
      (M × SwitchState St' Dood ι Dze t tood w) (N × Rn) ι' «Σ'» «Σ'» :=
  (sumcheckExecution m claim stmtOut witOut ans).comp (switchExecution enc toMsg zeood ze)

omit [SampleableType ι'] [SampleableType (Rows R k r)] in
/-- A stage has fresh output, because the code switch has. -/
theorem stageExecution_eq_fresh (m : Fin dₘ → M)
    (claim : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) → Ch → (Fin k → Ch) →
      Fin k → UniPoly M (d + 2))
    (stmtOut : X → SumcheckView M Ch k d → M × St')
    (witOut : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Mask R k dₘ (d + 2) × Rows R k r) →
      SumcheckView M Ch k d → (Fin ℓ₁ → R) × (Fin r₁ → R))
    (ans : M × St' → (BHypercube k → Fin w → M) → Fin w → M)
    (enc : N × Rn → ι' → «Σ'») (toMsg : (Fin (ℓ₁ + r₁ + rood) → R) → N)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ₁ + r₁ + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    ∃ pre, stageExecution (ι := ι) m claim stmtOut witOut ans enc toMsg zeood ze =
      Execution.fresh pre enc :=
  ⟨_, Execution.comp_fresh _ _ _⟩

/-- The simulator of a stage: the simulator of the sumcheck for the distinguisher that runs the
simulator of the code switch. -/
def stageSimulator (m : Fin dₘ → M)
    (base : X → Ch → (Fin k → Ch) → Fin k → UniPoly M (d + 2))
    (stmtOut : X → SumcheckView M Ch k d → M × St')
    (ans : M × St' → (BHypercube k → Fin w → M) → Fin w → M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (simze : ProbComp (Dood × (Fin tood → M)))
    (simC' : (Fin t' → ι') → ProbComp (Fin t' → «Σ'»))
    (D : UniformQuery (M × SwitchState St' Dood ι Dze t tood w) ι' «Σ'» t' S O) :=
  (sumcheckSimulator m base stmtOut ans (switchSimulator ze simze simC' D)).comp
    (b₂ := t) (V₁ := SumcheckView M Ch k d) (V₂ := SwitchView M Dood Dze tood) id

/-- **Zero knowledge of a stage.** Let `m` generate `M`, let the challenges be central, let `Enc_C`
be zero-knowledge with `p` spare coordinates and error `ζ`, let the new encoding be zero-knowledge
with error `ζ_C'` and let the out-of-domain zero-evader be private with error `ζ_ze`. On a fresh
input, the simulated view of a stage is at distance at most `2^k ζ + (ζ_C' + ζ_ze)` from the
extended view. -/
theorem stageExecution_hvzk (m : Fin dₘ → M)
    (Enc_C : MessageWithRandomness R ℓ a (p dₘ (d + 2)) r →ₗ[Rᵐᵒᵖ] (ι → Fin w → M))
    {simC : (Fin t → ι) → ProbComp (Fin t → Fin w → M)} {ζ : ℝ}
    (h_m : ∀ θ : M, ∃ c : Fin dₘ → R, ∑ u, m u <• c u = θ)
    (h_Ch : ∀ (c : Ch) (y : R), Commute (c : R) y)
    (h_zk : IsZKEncoding
      (fun x : (Fin (ℓ + a + p dₘ (d + 2)) → R) × (Fin r → R) ↦ Enc_C (plusMessage x)) t simC ζ)
    (claim : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) → Ch → (Fin k → Ch) →
      Fin k → UniPoly M (d + 2))
    (base : X → Ch → (Fin k → Ch) → Fin k → UniPoly M (d + 2))
    (stmtOut : X → SumcheckView M Ch k d → M × St')
    (witOut : X → (Fin (2 ^ k * ℓ + 2 ^ k * a) → R) × (Mask R k dₘ (d + 2) × Rows R k r) →
      SumcheckView M Ch k d → (Fin ℓ₁ → R) × (Fin r₁ → R))
    (ans : M × St' → (BHypercube k → Fin w → M) → Fin w → M)
    (enc : N × Rn → ι' → «Σ'») (toMsg : (Fin (ℓ₁ + r₁ + rood) → R) → N)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ₁ + r₁ + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    {simze : ProbComp (Dood × (Fin tood → M))}
    {simC' : (Fin t' → ι') → ProbComp (Fin t' → «Σ'»)} {ζze ζC' : ℝ}
    (h_ze : IsPrivateZeroEvader (R := R) (n := ℓ₁ + r₁) zeood simze ζze)
    (h_C' : IsZKEncoding enc t' simC' ζC')
    (D : UniformQuery (M × SwitchState St' Dood ι Dze t tood w) ι' «Σ'» t' S O) (x : X)
    (f : Fin (2 ^ k * ℓ + 2 ^ k * a) → R)
    (h_cons : ∀ (ε : Ch) (γ : Fin k → Ch), ∃ μc : M,
      Consistent k (fun i ↦ (γ i : R)) μc (claim x f ε γ) ∧
        Consistent k (fun i ↦ (γ i : R)) μc (base x ε γ)) :
    HVZKOn (stageExecution m claim stmtOut witOut ans enc toMsg zeood ze) D
      (stageSimulator m base stmtOut ans ze simze simC' D) Fin.elim0 x
      (freshInput (maskedEnc Enc_C) f) (2 ^ k * ζ + (ζC' + ζze)) :=
  HVZKOn.comp
    (sumcheckExecution_hvzk Enc_C m h_m h_Ch h_zk claim base stmtOut witOut ans
      (switchSimulator ze simze simC' D) x f h_cons)
    fun _ _ e₁ _ ↦ switchExecution_hvzk enc toMsg zeood ze h_ze h_C' D e₁.stmt _ e₁.wit

end Zook

end Whir
