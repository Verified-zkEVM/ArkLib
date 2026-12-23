/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Zook.Defs
public import ArkLib.ProofSystem.Zook.ZeroKnowledge.View

/-! # ZOOK: zero-knowledge encodings and private zero-evaders

The zero-knowledge property of an encoding (Definition 3.21 of [CFW26]) and the privacy of a
zero-evader over `R` (Definition 9.2). Both name their simulator, and neither asks that it is
efficient.

## Correspondence with [CFW26]

* `IsZKEncoding`: Definition 3.21.
* `IsPrivateZeroEvader`: Definition 9.2.
* `IsZKEncoding.comap`: Claim 3.26, item 1.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped RightActions

variable {Msg Rn ι A D R M : Type} {t n r : ℕ}

/-- The encoding of the message `v` under uniform randomness, read at `t` uniform positions. -/
def encAnswers [SampleableType ι] [SampleableType Rn] (enc : Msg × Rn → ι → A) (t : ℕ) (v : Msg) :
    ProbComp ((Fin t → ι) × (Fin t → A)) := do
  let Q ← $ᵗ (Fin t → ι)
  let rnd ← $ᵗ Rn
  pure (Q, fun i ↦ enc (v, rnd) (Q i))

/-- The answers of a simulator `sim` of an encoding at `t` uniform positions. -/
def simAnswers [SampleableType ι] (sim : (Fin t → ι) → ProbComp (Fin t → A)) :
    ProbComp ((Fin t → ι) × (Fin t → A)) := do
  let Q ← $ᵗ (Fin t → ι)
  let a ← sim Q
  pure (Q, a)

/-- The zero-knowledge property of an encoding: for every message, the encoding under uniform
randomness, read at `t` uniform positions, is at distance at most `ζ` from the output of `sim` on
these positions. That the encoding is injective, linear and onto the code are separate hypotheses
where they are needed. -/
def IsZKEncoding [SampleableType ι] [SampleableType Rn] (enc : Msg × Rn → ι → A) (t : ℕ)
    (sim : (Fin t → ι) → ProbComp (Fin t → A)) (ζ : ℝ) : Prop :=
  ∀ v : Msg, discreteTVDist (encAnswers enc t v) (simAnswers sim) ≤ ζ

/-- A private zero-evader over `R`: the sample `ρ` and the product of `ze ρ` with a vector whose
last `r` coordinates are uniform are at distance at most `ζ` from the output of `sim`, for every
choice of the other coordinates. -/
def IsPrivateZeroEvader [Semiring R] [AddCommMonoid M] [Module Rᵐᵒᵖ M] [SampleableType D]
    [SampleableType R] (ze : D → Matrix (Fin t) (Fin (n + r)) M)
    (sim : ProbComp (D × (Fin t → M))) (ζ : ℝ) : Prop :=
  ∀ f : Fin n → R, discreteTVDist
    (do
      let ρ ← $ᵗ D
      let rnd ← $ᵗ (Fin r → R)
      pure (ρ, ze ρ ⋆ᵥ Fin.append f rnd))
    sim ≤ ζ

section Transport

variable {Msg' Mk Rn' : Type} [SampleableType ι] {sim : (Fin t → ι) → ProbComp (Fin t → A)}
  {ζ : ℝ}

/-- A zero-knowledge encoding stays zero-knowledge when its messages are computed from other
messages. -/
theorem IsZKEncoding.comp_message [SampleableType Rn] {enc : Msg × Rn → ι → A}
    (h : IsZKEncoding enc t sim ζ) (φ : Msg' → Msg) :
    IsZKEncoding (fun x : Msg' × Rn ↦ enc (φ x.1, x.2)) t sim ζ :=
  fun v ↦ h (φ v)

/-- Part of the message of a zero-knowledge encoding may be regarded as randomness. The randomness
`Rn` is read as a pair of a part `Mk` of the message and the randomness `Rn'` of the encoding. -/
theorem IsZKEncoding.comap [SampleableType Rn] [SampleableType Mk] [SampleableType Rn']
    {enc : (Msg × Mk) × Rn' → ι → A} (h : IsZKEncoding enc t sim ζ) (e : Rn ≃ Mk × Rn') :
    IsZKEncoding (fun x : Msg × Rn ↦ enc ((x.1, (e x.2).1), (e x.2).2)) t sim ζ := by
  intro v
  have h_real : encAnswers (fun x : Msg × Rn ↦ enc ((x.1, (e x.2).1), (e x.2).2)) t v =ᵈ
      ($ᵗ Mk >>= fun m ↦ encAnswers enc t (v, m)) := by
    simp only [encAnswers]
    refine EvalDistEq.trans (EvalDistEq.bind_right _ fun Q ↦ ?_)
      (EvalDistEq.bind_bind_swap _ _ _)
    refine EvalDistEq.trans ?_ (((SampleableType.map_uniformSample_evalDistEq_of_bijective
      e.bijective).bind_left fun z : Mk × Rn' ↦
        (pure (Q, fun i ↦ enc ((v, z.1), z.2) (Q i)) : ProbComp _)).trans ?_)
    · rw [bind_map_left]
    · rw [SampleableType.uniformSample_prod_eq_bind]
      simp only [bind_assoc, pure_bind]
      exact EvalDistEq.refl _
  rw [discreteTVDist.congr_evalDistEq h_real (EvalDistEq.bind_const ($ᵗ Mk) _).symm]
  exact discreteTVDist.bind_bind_le_of_support _ _ _ _ fun m _ ↦ h (v, m)

end Transport

end Zook


end Whir
