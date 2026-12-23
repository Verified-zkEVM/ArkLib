/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Interaction.CodeSwitch
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.Encoding

/-! # ZOOK: zero knowledge of the code switch

Lemma 9.10 of [CFW26]: the code switch of Construction 9.9 is honest-verifier zero-knowledge on
every input, with error `ζ_C' + ζ_ze`, and it has fresh output. The simulator makes `t` uniform
queries to the input oracle.

## Correspondence with [CFW26]

* `switchPre`, `switchExecution`: Construction 9.9.
* `switchSimulator`, `switchExecution_hvzk`: Lemma 9.10.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped RightActions

variable {R M «Σ'» ι ι' St Dood Dze S O N Rn : Type} [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M]
  [SampleableType R] [SampleableType ι] [SampleableType ι'] [SampleableType Dood]
  [SampleableType Dze] [SampleableType Rn]
  {ℓ r rood w t t' tood : ℕ}

variable (M) in
/-- The verifier's view of the code switch, except for its queries: the out-of-domain sample, the
out-of-domain answers and the batching randomness. -/
abbrev SwitchView (Dood Dze : Type) (tood : ℕ) : Type :=
  Dood × (Fin tood → M) × Dze

/-- The code switch up to the randomness of the new encoding: the view, the queried positions, the
output statement and the message of the new code. The map `toMsg` reads the message `(f, r, r_ood)`
as a message of the new encoding, so that another reduction can follow. -/
def switchPre (toMsg : (Fin (ℓ + r + rood) → R) → N)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (x : M × St) (y : ι → Fin w → M) (wit : (Fin ℓ → R) × (Fin r → R)) :
    ProbComp (SwitchView M Dood Dze tood × (Fin t → ι) ×
      (M × SwitchState St Dood ι Dze t tood w) × N) := do
  let ood ← $ᵗ (Fin rood → R)
  let ρood ← $ᵗ Dood
  let Q ← $ᵗ (Fin t → ι)
  let ρ ← $ᵗ Dze
  pure ((ρood, zeood ρood ⋆ᵥ switchMessage wit ood, ρ), Q,
    ((switchClaims x.1 (zeood ρood ⋆ᵥ switchMessage wit ood) (fun i ↦ y (Q i)) ᵥ⋆ ze ρ) 0,
      switchState x.2 ρood Q ρ), toMsg (switchMessage wit ood))

/-- The honest execution of the code switch. It has fresh output: the output oracle is the new word,
whose randomness is used nowhere else. -/
def switchExecution
    (Enc_C' : N × Rn → ι' → «Σ'») (toMsg : (Fin (ℓ + r + rood) → R) → N)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R) :
    Execution (M × St) ι (Fin w → M) ((Fin ℓ → R) × (Fin r → R)) (SwitchView M Dood Dze tood) t
      (M × SwitchState St Dood ι Dze t tood w) (N × Rn) ι' «Σ'» «Σ'» :=
  Execution.fresh (switchPre toMsg zeood ze) Enc_C'

/-- The views of the code switch after the out-of-domain sample `ρood` and its answers `ys`. The
computation `qa` gives the queries of the distinguisher and their answers. -/
def switchTail
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (D : UniformQuery (M × SwitchState St Dood ι Dze t tood w) ι' «Σ'» t' S O)
    (x : M × St) (y : ι → Fin w → M) (ρood : Dood) (ys : Fin tood → M)
    (qa : ProbComp ((Fin t' → ι') × (Fin t' → «Σ'»))) :
    ProbComp (ExtView (SwitchView M Dood Dze tood) ι (Fin w → M) t ι' «Σ'» t' O) := do
  let Q ← $ᵗ (Fin t → ι)
  let ρ ← $ᵗ Dze
  let d ← D.init ((switchClaims x.1 ys (fun i ↦ y (Q i)) ᵥ⋆ ze ρ) 0, switchState x.2 ρood Q ρ)
  let p ← qa
  let o ← D.decide d p.1 p.2
  pure ((ρood, ys, ρ), (Q, fun i ↦ y (Q i)), p, o)

/-- The simulator of the code switch. It runs the simulator `simze` of the out-of-domain zero-evader
and answers the queries of the distinguisher with the simulator `simC` of the new encoding. -/
def switchSimulator
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (simze : ProbComp (Dood × (Fin tood → M)))
    (simC : (Fin t' → ι') → ProbComp (Fin t' → «Σ'»))
    (D : UniformQuery (M × SwitchState St Dood ι Dze t tood w) ι' «Σ'» t' S O) :
    UniformQuery (M × St) ι (Fin w → M) t ((M × St) × Dood × (Fin tood → M))
      (SwitchView M Dood Dze tood × ((Fin t' → ι') × (Fin t' → «Σ'»)) × O) where
  init x := do
    let z ← simze
    pure (x, z)
  decide s Q ay := do
    let ρ ← $ᵗ Dze
    let d ← D.init ((switchClaims s.1.1 s.2.2 ay ᵥ⋆ ze ρ) 0, switchState s.1.2 s.2.1 Q ρ)
    let Q' ← $ᵗ (Fin t' → ι')
    let a' ← simC Q'
    let o ← D.decide d Q' a'
    pure ((s.2.1, s.2.2, ρ), (Q', a'), o)

omit [SampleableType R] [SampleableType ι'] [SampleableType Dood] in
/-- Two views of the code switch that differ in the answers to the distinguisher are as close as
these answers. -/
theorem switchTail_tvDist_le
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    (D : UniformQuery (M × SwitchState St Dood ι Dze t tood w) ι' «Σ'» t' S O)
    (x : M × St) (y : ι → Fin w → M) (ρood : Dood) (ys : Fin tood → M)
    (qa qa' : ProbComp ((Fin t' → ι') × (Fin t' → «Σ'»))) :
    discreteTVDist (switchTail ze D x y ρood ys qa) (switchTail ze D x y ρood ys qa') ≤
      discreteTVDist qa qa' := by
  unfold switchTail
  refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun Q _ ↦ ?_
  refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun ρ _ ↦ ?_
  refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun d _ ↦ ?_
  exact discreteTVDist.bind_le _ _ _

/-- **Zero knowledge of the code switch.** Let the new encoding be zero-knowledge for `t'` queries
with error `ζ_C'` and let the out-of-domain zero-evader be private with error `ζ_ze`. On every input
and for every distinguisher that makes `t'` uniform queries, the simulated view is at distance at
most `ζ_C' + ζ_ze` from the extended view. -/
theorem switchExecution_hvzk
    (Enc_C' : N × Rn → ι' → «Σ'») (toMsg : (Fin (ℓ + r + rood) → R) → N)
    (zeood : Dood → Matrix (Fin tood) (Fin (ℓ + r + rood)) M)
    (ze : Dze → Matrix (Fin (1 + tood + t * w)) (Fin 1) R)
    {simze : ProbComp (Dood × (Fin tood → M))}
    {simC : (Fin t' → ι') → ProbComp (Fin t' → «Σ'»)} {ζze ζC : ℝ}
    (h_ze : IsPrivateZeroEvader (R := R) (n := ℓ + r) zeood simze ζze)
    (h_C : IsZKEncoding Enc_C' t' simC ζC)
    (D : UniformQuery (M × SwitchState St Dood ι Dze t tood w) ι' «Σ'» t' S O)
    (x : M × St) (y : ι → Fin w → M) (wit : (Fin ℓ → R) × (Fin r → R)) :
    HVZKOn (switchExecution Enc_C' toMsg zeood ze) D (switchSimulator ze simze simC D) id x
      (pure (y, wit)) (ζC + ζze) := by
  unfold HVZKOn
  rw [pure_bind, pure_bind]
  have h_real : (switchExecution Enc_C' toMsg zeood ze).extView D x y wit =ᵈ (do
      let ood ← $ᵗ (Fin rood → R)
      let ρood ← $ᵗ Dood
      switchTail ze D x y ρood (zeood ρood ⋆ᵥ switchMessage wit ood)
        (encAnswers Enc_C' t' (toMsg (switchMessage wit ood)))) := by
    simp only [Execution.extView, switchExecution, Execution.fresh, switchPre, switchTail,
      encAnswers, bind_assoc, pure_bind]
    refine EvalDistEq.bind_right _ fun ood ↦ EvalDistEq.bind_right _ fun ρood ↦
      EvalDistEq.bind_right _ fun Q ↦ EvalDistEq.bind_right _ fun ρ ↦ ?_
    refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun d ↦ ?_)
    exact EvalDistEq.bind_bind_swap _ _ _
  have h_sim : (switchSimulator ze simze simC D).simView id x y = (do
      let z ← simze
      switchTail ze D x y z.1 z.2 (simAnswers simC)) := by
    simp only [UniformQuery.simView, switchSimulator, switchTail, simAnswers, bind_assoc,
      pure_bind, id_eq]
  rw [discreteTVDist.congr_evalDistEq h_real EvalDistEq.rfl, h_sim]
  refine (discreteTVDist.triangle _ (do
      let ood ← $ᵗ (Fin rood → R)
      let ρood ← $ᵗ Dood
      switchTail ze D x y ρood (zeood ρood ⋆ᵥ switchMessage wit ood) (simAnswers simC)) _).trans
    (add_le_add ?_ ?_)
  · refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun ood _ ↦ ?_
    refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun ρood _ ↦ ?_
    exact (switchTail_tvDist_le _ _ _ _ _ _ _ _).trans (h_C _)
  · have h_swap : (do
        let ood ← $ᵗ (Fin rood → R)
        let ρood ← $ᵗ Dood
        switchTail ze D x y ρood (zeood ρood ⋆ᵥ switchMessage wit ood) (simAnswers simC)) =ᵈ (do
        let ρood ← $ᵗ Dood
        let ood ← $ᵗ (Fin rood → R)
        pure (ρood, zeood ρood ⋆ᵥ Fin.append (Fin.append wit.1 wit.2) ood)) >>= fun z ↦
          switchTail ze D x y z.1 z.2 (simAnswers simC) := by
      simp only [bind_assoc, pure_bind]
      exact EvalDistEq.bind_bind_swap _ _ _
    rw [discreteTVDist.congr_evalDistEq h_swap EvalDistEq.rfl]
    exact (discreteTVDist.bind_le _ _ _).trans (h_ze _)

end Zook

end Whir
