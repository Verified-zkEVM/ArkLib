/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Shared.Base
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.View

/-! # ZOOK: zero knowledge of the base case

Lemma 7.3 of [CFW26]: the non-succinct protocol of Construction 7.2 is perfect honest-verifier
zero-knowledge on every input of `R_{C,sl}`, with a uniform-query simulator that makes `t` queries
to the input oracle.

## Correspondence with [CFW26]

* `baseExecution`: Construction 7.2.
* `baseSimulator`, `baseExecution_hvzk`: Lemma 7.3.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped RightActions

variable {R M «Σ» ι St S O : Type} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
  [AddCommGroup «Σ»] [Module Rᵐᵒᵖ «Σ»] [SampleableType R] [SampleableType ι]
  {ℓ r t t' : ℕ} {Ch : Set R} [SampleableType Ch]

variable (R M «Σ» Ch) in
/-- The verifier's view of the base case, except for the spot-check positions: the combination
randomness `γ`, the values of the mask word `g` at the spot-check positions, the mask claim `μ̃`,
and the answer `(f*, r*)`. -/
abbrev BaseView (ℓ r t : ℕ) : Type :=
  Ch × (Fin t → «Σ») × M × ((Fin ℓ → R) × (Fin r → R))

/-- The honest execution of the base case. The verifier queries the input oracle and the mask word
at the same `t` uniform positions. The output relation is trivial. -/
def baseExecution (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St)) :
    Execution (M × St) ι «Σ» ((Fin ℓ → R) × (Fin r → R)) (BaseView R M «Σ» Ch ℓ r t) t
      Unit Unit Unit Unit Unit where
  run x _ w := do
    let mask ← $ᵗ ((Fin ℓ → R) × (Fin r → R))
    let γ ← $ᵗ Ch
    let Q ← $ᵗ (Fin t → ι)
    pure ⟨(γ, fun i ↦ Enc_C mask (Q i), ⟪sl x.2 0, mask.1⟫, mask + w <• (γ : R)),
      Q, (), (), fun _ ↦ ()⟩
  ans _ _ := ()

/-- The simulator of the base case. It samples the combination randomness and the answer, and
computes the mask claim and the queried values of the mask word from the checks of the verifier. -/
def baseSimulator (Enc_C : Encoding R ℓ r ι «Σ») (sl : ⟨M{ℓ}|(St))
    (D : UniformQuery Unit Unit Unit t' S O) :
    UniformQuery (M × St) ι «Σ» t ((M × St) × Ch × ((Fin ℓ → R) × (Fin r → R)))
      (BaseView R M «Σ» Ch ℓ r t × ((Fin t' → Unit) × (Fin t' → Unit)) × O) where
  init x := do
    let γ ← $ᵗ Ch
    let ans ← $ᵗ ((Fin ℓ → R) × (Fin r → R))
    pure (x, γ, ans)
  decide s Q ay := do
    let d ← D.init ()
    let Qd ← $ᵗ (Fin t' → Unit)
    let o ← D.decide d Qd fun _ ↦ ()
    pure ((s.2.1, fun i ↦ Enc_C s.2.2 (Q i) - ay i <• (s.2.1 : R),
      ⟪sl s.1.2 0, s.2.2.1⟫ - s.1.1 <• (s.2.1 : R), s.2.2), (Qd, fun _ ↦ ()), o)

/-- **Zero knowledge of the base case.** On every input of `R_{C,sl}` and for every distinguisher,
the simulated view has the distribution of the extended view. -/
theorem baseExecution_hvzk
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»)) (sl : ⟨M{ℓ}|(St))
    (D : UniformQuery Unit Unit Unit t' S O)
    (μ : M) (st : St) (y : ι → «Σ») (f : Fin ℓ → R) (rnd : Fin r → R)
    (h : R_C_sl Enc_C sl μ st y f rnd) :
    HVZKOn (baseExecution (Ch := Ch) (t := t) Enc_C sl) D (baseSimulator Enc_C sl D) id (μ, st)
      (pure (y, (f, rnd))) 0 := by
  obtain ⟨h_y, h_μ⟩ := h
  unfold HVZKOn
  rw [pure_bind, pure_bind]
  refine (discreteTVDist.eq_zero_of_evalDistEq ?_).le
  simp only [Execution.extView, baseExecution, UniformQuery.simView, baseSimulator, bind_assoc,
    pure_bind]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun γ ↦ ?_)
  have h_bij : Function.Bijective fun mask : (Fin ℓ → R) × (Fin r → R) ↦
      mask + (f, rnd) <• (γ : R) :=
    (Equiv.addRight ((f, rnd) <• (γ : R))).bijective
  refine EvalDistEq.trans ?_
    ((SampleableType.map_uniformSample_evalDistEq_of_bijective h_bij).bind_left _)
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun mask ↦ EvalDistEq.bind_right _ fun Q ↦ ?_
  have h_enc : ∀ i, Enc_C mask (Q i) =
      Enc_C (mask + (f, rnd) <• (γ : R)) (Q i) - y (Q i) <• (γ : R) := by
    intro i
    rw [h_y, map_add, map_smul]
    simp
  have h_claim : ⟪sl st 0, mask.1⟫ =
      ⟪sl st 0, (mask + (f, rnd) <• (γ : R)).1⟫ - μ <• (γ : R) := by
    change _ = ⟪sl st 0, mask.1 + f <• (γ : R)⟫ - _
    rw [innerProd_add_smul, h_μ, add_sub_cancel_right]
  simp only [h_enc, h_claim]
  exact EvalDistEq.rfl

/-- **Zero knowledge of the base case on fresh inputs.** The base case can end a chain of
reductions whose last encoding `enc` has its own types of messages and randomness: the map `g`
reads a witness of `enc` as a witness of `Enc_C`. -/
theorem baseExecution_hvzk_fresh {Msg Rn : Type} [SampleableType Rn]
    (Enc_C : (Fin ℓ → R) × (Fin r → R) →ₗ[Rᵐᵒᵖ] (ι → «Σ»)) (sl : ⟨M{ℓ}|(St))
    (D : UniformQuery Unit Unit Unit t' S O)
    (enc : Msg × Rn → ι → «Σ») (g : Msg × Rn → (Fin ℓ → R) × (Fin r → R))
    (μ : M) (st : St) (m : Msg)
    (h : ∀ rnd, R_C_sl Enc_C sl μ st (enc (m, rnd)) (g (m, rnd)).1 (g (m, rnd)).2) :
    HVZKOn ((baseExecution (Ch := Ch) (t := t) Enc_C sl).comapWit g) D
      (baseSimulator Enc_C sl D) id (μ, st) (freshInput enc m) 0 := by
  refine HVZKOn.of_forall fun yw h_yw ↦ ?_
  simp only [freshInput, bind_pure_comp, support_map, Set.mem_image] at h_yw
  obtain ⟨rnd, -, rfl⟩ := h_yw
  exact baseExecution_hvzk Enc_C sl D μ st _ _ _ (h rnd)

end Zook


end Whir
