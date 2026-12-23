/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julian Sutherland
-/
module

public import VCVio.OracleComp.EvalDist.DiscreteTVDistBind
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.ProbabilityBounds

/-! # ZOOK: masked answers

The statistical core of Lemma 6.5 of [CFW26], without the protocol. A mask `σ` and a seed `r` are
uniform. One observes a transcript `out σ` and answers `α σ + c + β r`, where `α` and `β` are
additive. Replace the transcript by the transcript of an independent mask. The change is at most
the distance of the answers from the output of a simulator that does not know `σ`.

The answers lie in a coset of the range of `β`, and they are uniform on it. Two masks are in the
same class if their answers lie in the same coset (`SameCoset`).

* If the mask of the transcript and the mask of the answers are in the same class, exchanging them
  does not change the distribution. So the change is at most the probability that two independent
  masks are in different classes (`ofReal_tvDist_masked_le`).
* An output of the simulator lies in the coset of at most one class, and all classes are equally
  likely. So with at least that probability the simulator misses the coset of the mask
  (`prEvent_not_sameCoset_le`), which the real answers never do.

This gives the bound `2^k ζ_C` of [CFW26], with no factor `2`.

## Correspondence with [CFW26]

* `tvDist_masked_le`: the statistical core of Lemma 6.5.

## References

* [Chiesa, A., Fenzi, G., and Weissenberg, G., *Zero-Knowledge IOPPs for Constrained
    Interleaved Codes*][CFW26]
-/

@[expose] public section

namespace Whir

namespace Zook

open OracleComp
open scoped ENNReal

variable {Qt G H W B : Type} [AddCommGroup G] [SampleableType G] [AddGroup H] [SampleableType H]
  [AddCommGroup W]

/-- The answers of the masks `σ'` and `σ` lie in the same coset of the range of `β`. -/
def SameCoset (α : G →+ W) (β : H →+ W) (σ' σ : G) : Prop :=
  ∃ r₀, α σ' - α σ = β r₀

/-- Two independent uniform masks. -/
def maskPair (G : Type) [SampleableType G] : ProbComp (G × G) := do
  let σ' ← $ᵗ G
  let σ ← $ᵗ G
  pure (σ', σ)

/-- Replacing the mask of the transcript by an independent mask changes the distribution by at
most the probability that the two masks are in different classes. -/
theorem ofReal_tvDist_masked_le (out : G → W → B) (α : G →+ W) (β : H →+ W) (c : W) :
    ENNReal.ofReal (discreteTVDist
      (do let σ ← $ᵗ G; let r ← $ᵗ H; pure (out σ (α σ + c + β r)))
      (do let σ' ← $ᵗ G; let σ ← $ᵗ G; let r ← $ᵗ H; pure (out σ' (α σ + c + β r)))) ≤
      Pr{let x ← maskPair G}[¬ SameCoset α β x.1 x.2] := by
  classical
  have h_left : (do let σ ← $ᵗ G; let r ← $ᵗ H; pure (out σ (α σ + c + β r))) =ᵈ
      (maskPair G >>= fun x ↦ do let r ← $ᵗ H; pure (out x.1 (α x.1 + c + β r))) := by
    simp only [maskPair, bind_assoc, pure_bind]
    exact EvalDistEq.bind_right _ fun σ' ↦ (EvalDistEq.bind_const _ _).symm
  have h_right : (do
      let σ' ← $ᵗ G
      let σ ← $ᵗ G
      let r ← $ᵗ H
      pure (out σ' (α σ + c + β r))) =
      (maskPair G >>= fun x ↦ do let r ← $ᵗ H; pure (out x.1 (α x.2 + c + β r))) := by
    simp only [maskPair, bind_assoc, pure_bind]
  rw [discreteTVDist.congr_evalDistEq h_left EvalDistEq.rfl, h_right]
  have h_bound := discreteTVDist.ofReal_bind_bind_le_prEvent (maskPair G)
    (fun x ↦ do let r ← $ᵗ H; pure (out x.1 (α x.1 + c + β r)))
    (fun x ↦ do let r ← $ᵗ H; pure (out x.1 (α x.2 + c + β r)))
    (fun x ↦ pure x) (fun x ↦ ¬ SameCoset α β x.1 x.2) fun x ↦ ?_
  · simpa only [bind_pure] using h_bound
  · by_cases h_x : SameCoset α β x.1 x.2
    · obtain ⟨r₀, h_r₀⟩ := h_x
      have h_bij : Function.Bijective fun r : H ↦ r₀ + r := (Equiv.addLeft r₀).bijective
      have h_eq : (do let r ← $ᵗ H; pure (out x.1 (α x.1 + c + β r))) =ᵈ
          (do let r ← $ᵗ H; pure (out x.1 (α x.2 + c + β r))) := by
        refine EvalDistEq.trans ?_
          ((SampleableType.map_uniformSample_evalDistEq_of_bijective h_bij).bind_left
            fun r ↦ (pure (out x.1 (α x.2 + c + β r)) : ProbComp B))
        rw [bind_map_left]
        refine EvalDistEq.bind_right _ fun r ↦ ?_
        have h_ans : α x.1 + c + β r = α x.2 + c + β (r₀ + r) := by
          rw [map_add, ← h_r₀]
          abel
        rw [h_ans]
      rw [discreteTVDist.eq_zero_of_evalDistEq h_eq, ENNReal.ofReal_zero]
      exact bot_le
    · rw [prEvent_pure]
      simp only [h_x, not_false_eq_true, ↓reduceIte]
      exact ENNReal.ofReal_le_one.mpr (discreteTVDist.le_one _ _)

omit [SampleableType H] in
/-- A fixed `w` misses the coset of a uniform mask with at least the probability that two
independent masks are in different classes. -/
theorem prEvent_not_sameCoset_le (α : G →+ W) (β : H →+ W) (c w : W) :
    Pr{let x ← maskPair G}[¬ SameCoset α β x.1 x.2] ≤
      Pr{let σ ← $ᵗ G}[¬ ∃ r₀, w = α σ + c + β r₀] := by
  by_cases h_w : ∃ σ₀ r₁, w = α σ₀ + c + β r₁
  · obtain ⟨σ₀, r₁, rfl⟩ := h_w
    refine prEvent_bind_le_of_forall_le _ _ _ fun σ' ↦ ?_
    rw [bind_pure_comp, prEvent_map]
    have h_bij : Function.Bijective fun σ : G ↦ σ + (σ' - σ₀) :=
      (Equiv.addRight (σ' - σ₀)).bijective
    rw [← SampleableType.prEvent_uniformSample_comp_of_bijective h_bij
      (fun σ ↦ ¬ SameCoset α β σ' σ)]
    refine (prEvent_congr _ _ _ fun σ ↦ not_congr ?_).le
    have h_key : α σ' - α (σ + (σ' - σ₀)) = α σ₀ - α σ := by
      simp only [map_add, map_sub]
      abel
    unfold SameCoset
    rw [h_key]
    constructor
    · rintro ⟨r₀, h_r₀⟩
      refine ⟨r₀ + r₁, ?_⟩
      rw [map_add, ← h_r₀]
      abel
    · rintro ⟨r₀, h_r₀⟩
      refine ⟨r₀ - r₁, ?_⟩
      have h' : α σ₀ + β r₁ + c = β r₀ + α σ + c := by
        rw [show α σ₀ + β r₁ + c = α σ₀ + c + β r₁ by abel, h_r₀]
        abel
      rw [map_sub, sub_eq_sub_iff_add_eq_add]
      exact add_right_cancel h'
  · refine (prEvent_le_one _).trans (ge_of_eq ?_)
    rw [prEvent_eq_one_iff]
    rintro σ - ⟨r₀, h_r₀⟩
    exact h_w ⟨σ, r₀, h_r₀⟩

/-- **Masked answers.** The queries `q` are drawn from `μ`. For every mask `σ`, the answers
`α q σ + c q + β q r` under a uniform seed `r` are at distance at most `ζ` from the output of
`sim q`. Then replacing the mask in `out q σ` by an independent mask changes the distribution by at
most `ζ`. -/
theorem tvDist_masked_le (μ : ProbComp Qt) (out : Qt → G → W → B) (α : Qt → G →+ W)
    (β : Qt → H →+ W) (c : Qt → W) (sim : Qt → ProbComp W) (ζ : ℝ)
    (h : ∀ σ : G, discreteTVDist
      (do let q ← μ; let r ← $ᵗ H; pure (q, α q σ + c q + β q r))
      (do let q ← μ; let w ← sim q; pure (q, w)) ≤ ζ) :
    discreteTVDist
      (do let q ← μ; let σ ← $ᵗ G; let r ← $ᵗ H; pure (out q σ (α q σ + c q + β q r)))
      (do
        let q ← μ
        let σ' ← $ᵗ G
        let σ ← $ᵗ G
        let r ← $ᵗ H
        pure (out q σ' (α q σ + c q + β q r))) ≤ ζ := by
  have h_ζ : 0 ≤ ζ := (discreteTVDist.nonneg _ _).trans (h 0)
  let miss : (Qt × W) × G → Prop := fun y ↦ ¬ ∃ r₀, y.1.2 = α y.1.1 y.2 + c y.1.1 + β y.1.1 r₀
  let real : ProbComp ((Qt × W) × G) := $ᵗ G >>= fun σ ↦
    (fun x ↦ (x, σ)) <$> (do let q ← μ; let r ← $ᵗ H; pure (q, α q σ + c q + β q r))
  let fake : ProbComp ((Qt × W) × G) := $ᵗ G >>= fun σ ↦
    (fun x ↦ (x, σ)) <$> (do let q ← μ; let w ← sim q; pure (q, w))
  have h_upper := discreteTVDist.ofReal_bind_bind_le_prEvent μ
    (fun q ↦ do let σ ← $ᵗ G; let r ← $ᵗ H; pure (out q σ (α q σ + c q + β q r)))
    (fun q ↦ do
      let σ' ← $ᵗ G
      let σ ← $ᵗ G
      let r ← $ᵗ H
      pure (out q σ' (α q σ + c q + β q r)))
    (fun q ↦ (fun x ↦ ¬ SameCoset (α q) (β q) x.1 x.2) <$> maskPair G) (fun b ↦ b) fun q ↦ by
      rw [prEvent_map]
      exact ofReal_tvDist_masked_le (out q) (α q) (β q) (c q)
  have h_swap : fake =ᵈ (do
      let q ← μ
      let w ← sim q
      let σ ← $ᵗ G
      pure (((q, w), σ) : (Qt × W) × G)) := by
    simp only [fake, map_bind, map_pure]
    exact (EvalDistEq.bind_bind_swap _ _ _).trans
      (EvalDistEq.bind_right _ fun q ↦ EvalDistEq.bind_bind_swap _ _ _)
  have h_lower : prEvent ((fun b : Prop ↦ b) <$> (μ >>= fun q ↦
      (fun x ↦ ¬ SameCoset (α q) (β q) x.1 x.2) <$> maskPair G)) ≤ prEvent (miss <$> fake) := by
    rw [h_swap.prEvent_eq miss]
    refine prEvent_bind_mono_of_forall_le μ
      (fun q ↦ (fun x ↦ ¬ SameCoset (α q) (β q) x.1 x.2) <$> maskPair G)
      (fun q ↦ do let w ← sim q; let σ ← $ᵗ G; pure (((q, w), σ) : (Qt × W) × G))
      (fun b ↦ b) miss fun q ↦ ?_
    refine le_prEvent_bind_of_forall_le (sim q) (prEvent_true_eq_one _)
      (fun w ↦ do let σ ← $ᵗ G; pure (((q, w), σ) : (Qt × W) × G)) miss fun w ↦ ?_
    rw [prEvent_map, bind_pure_comp, prEvent_map]
    exact prEvent_not_sameCoset_le (α q) (β q) (c q) w
  have h_real : Pr{let y ← real}[miss y] = 0 := by
    rw [prEvent_eq_zero_iff]
    intro y h_y h_miss
    simp only [real, map_bind, map_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at h_y
    obtain ⟨σ, -, q, -, r, -, rfl⟩ := h_y
    exact h_miss ⟨r, rfl⟩
  have h_dist : discreteTVDist fake real ≤ ζ := by
    rw [discreteTVDist.comm]
    refine discreteTVDist.bind_bind_le_of_support _ _ _ _ fun σ _ ↦ ?_
    exact (discreteTVDist.map_le _ _ _).trans (h σ)
  have h_transfer := prEvent_le_prEvent_add_ofReal_discreteTVDist fake real miss
  rw [h_real, zero_add] at h_transfer
  exact (ENNReal.ofReal_le_ofReal_iff h_ζ).mp
    (h_upper.trans (h_lower.trans (h_transfer.trans (ENNReal.ofReal_le_ofReal h_dist))))

end Zook


end Whir
