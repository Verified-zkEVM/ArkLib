/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import VCVio.EvalDist.EvalDistEq

public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.EvalDist.MeasureTVDist.Bind
public import VCVio.EvalDist.FiniteSupport
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Restricting a uniform sample

Sampling uniformly outside a forbidden set costs at most the probability that an unrestricted
uniform sample lands in that set. A reversible repair coupling proves this without treating
adaptive sampling as unconditional uniform sampling.
The reversible repair equivalence is computable; its uniform-law comparison is a proof view.

-/

@[expose] public section

section

open OracleComp MeasureTheory

namespace OracleComp.UniformRestriction

variable {α : Type}

/-- Repair a sample outside a predicate using an independent sample satisfying it, retaining
information to reverse the repair. -/
def repairSubtypeEquiv (P : α → Prop) [DecidablePred P] : α × Subtype P ≃ Subtype P × α where
  toFun := fun z => if h : P z.1 then (⟨z.1, h⟩, z.2.1) else (z.2, z.1)
  invFun := fun z => if h : P z.2 then (z.1.1, ⟨z.2, h⟩) else (z.2, z.1)
  left_inv := by
    rintro ⟨a, b⟩
    by_cases ha : P a <;> simp [ha, b.2]
  right_inv := by
    rintro ⟨b, a⟩
    by_cases ha : P a <;> simp [ha, b.2]

/-- Keeping a uniform sample when it satisfies `P`, otherwise resampling uniformly on `P`,
has exactly the uniform law on `P`. The repair bijection proves the law without counting. -/
theorem evalDist_repair_subtype [SampleableType α]
    (P : α → Prop) [DecidablePred P] [SampleableType (Subtype P)] :
    (letI : MeasurableSpace (Subtype P) := ⊤;
      𝒟[($ᵗ α : ProbComp α) >>= fun a =>
        if h : P a then (pure ⟨a, h⟩ : ProbComp (Subtype P)) else $ᵗ (Subtype P)]
        = 𝒟[$ᵗ (Subtype P)]) := by
  let : MeasurableSpace (Subtype P) := ⊤
  calc
    _ = 𝒟[(do
        let a ← $ᵗ α
        let b ← $ᵗ (Subtype P)
        pure (repairSubtypeEquiv P (a, b)).1 : ProbComp (Subtype P))] := by
      refine evalDist_bind_congr _ _ _ fun a => ?_
      by_cases ha : P a
      · simp only [repairSubtypeEquiv, Equiv.coe_fn_mk, dite_eq_left ha]
        exact (OracleComp.evalDist_bind_const ($ᵗ (Subtype P) : ProbComp _)
          (pure ⟨a, ha⟩ : ProbComp (Subtype P))).symm
      · simp [repairSubtypeEquiv, ha]
    _ = _ := by
      refine evalDistEq_iff_evalDist_eq.mp (.of_forall_prEvent_eq fun Q => ?_)
      simp only [prEvent_norm]
      rw [SampleableType.prEvent_uniformSample_pair_of_bijective
        (g := fun a b => repairSubtypeEquiv P (a, b)) (repairSubtypeEquiv P).bijective
        (fun z => Q z.1)]
      exact SampleableType.prEvent_uniformSample_fst Q

/-- Restricting a uniform sample cannot increase an event containing every rejected value.
The repair coupling proves this directly, without subtracting cardinalities. -/
theorem prEvent_uniformSubtype_le_of_contains_complement [SampleableType α]
    (R : α → Prop) [SampleableType (Subtype R)]
    (T : α → Prop) (hT : ∀ a, ¬ R a → T a) :
    Pr{let y ← $ᵗ (Subtype R)}[T y.1] ≤ Pr{let a ← $ᵗ α}[T a] := by
  classical
  let : MeasurableSpace (Subtype R) := ⊤
  have hrepair := (evalDistEq_iff_evalDist_eq.mpr (evalDist_repair_subtype R)).prEvent_eq
    (fun y : Subtype R => T y.1)
  rw [← hrepair]
  have hbound := prEvent_bind_mono_of_forall_le ($ᵗ α)
    (fun a => if h : R a then (pure ⟨a, h⟩ : ProbComp (Subtype R)) else $ᵗ (Subtype R))
    (fun a => (pure a : ProbComp α)) (fun y => T y.1) T (by
      intro a
      by_cases ha : R a
      · simp [ha]
      · simp [ha, hT a ha])
  simpa only [bind_pure] using hbound

end OracleComp.UniformRestriction
