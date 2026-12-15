/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.Lattices.ModuleSIS
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Module-SIS with shared setup

A finder sees one uniform setup and can choose any one matrix view to solve. Each view
splits the setup into a challenge and a tail. Sampling both independently reconstructs
the setup law, even when different views overlap. Only the probability of success
(`advantage`) uses noncomputable measure evaluation.

This proves the probability reduction of [DBKVBGLZT26], Lemma 10.20(i), equation (168),
for arbitrary such splits. It does not bound running time.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
    Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open OracleComp CompPoly
open scoped ENNReal

namespace ArkLib.Lattices.SharedSetup

open CyclotomicModulus

variable {ι Setup : Type} {Tail : ι → Type}
variable {R : Type} [Field R] [DecidableEq R] {α rows cols : ι → ℕ}

/-- Failure or one tag with a candidate of the corresponding degree and length. -/
abbrev Output (R : Type) [Field R] [DecidableEq R] (α cols : ι → ℕ) :=
  Option (Σ i, ModuleSIS.Solution (powTwoCyclotomic (R := R) (α i)) (cols i))

variable (view : ∀ i, Setup ≃ PolyMatrix (Rq (powTwoCyclotomic (R := R) (α i)))
  (rows i) (cols i) × Tail i)
variable (isShort : ∀ i, ModuleSIS.Solution (powTwoCyclotomic (R := R) (α i)) (cols i) → Bool)
variable (finder : Setup → ProbComp (Output R α cols))

/-- Keep the tag exactly when its matrix and shortness test accept the candidate. -/
def successTag (s : Setup) : Output R α cols → Option ι
  | none => none
  | some ⟨i, x⟩ =>
    if ModuleSIS.relation _ (isShort i) (view i s).1 x then some i else none

/-- Run the finder on one uniform setup, returning only a successful tag. -/
def experiment [SampleableType Setup] : ProbComp (Option ι) := do
  let s ← $ᵗ Setup
  let out ← finder s
  return successTag view isShort s out

/-- Probability that the finder solves its chosen instance. -/
noncomputable def advantage [SampleableType Setup] : ℝ≥0∞ :=
  Pr{let tag ← experiment view isShort finder}[tag.isSome]

variable [DecidableEq ι]

/-- Return the candidate for `i`. Failure and other tags give the invalid zero vector. -/
def extract (i : ι) : Output R α cols →
    ModuleSIS.Solution (powTwoCyclotomic (R := R) (α i)) (cols i)
  | none => 0
  | some ⟨j, x⟩ => if h : j = i then h ▸ x else 0

/-- A solver wins precisely when the finder succeeds with the solver's own tag. -/
theorem successTag_eq_some_iff (s : Setup) (out : Output R α cols) (i : ι) :
    successTag view isShort s out = some i ↔
      ModuleSIS.relation _ (isShort i) (view i s).1 (extract i out) = true := by
  rcases out with _ | ⟨j, x⟩
  · simp [successTag, extract, ModuleSIS.relation]
  by_cases h : j = i
  · subst j
    simp [successTag, extract]
  · simp [successTag, extract, h, ModuleSIS.relation]

variable [∀ i, SampleableType (Tail i)]

/-- Complete the challenge with an independent uniform tail and run the finder once. -/
def solver (i : ι) (A : PolyMatrix (Rq (powTwoCyclotomic (R := R) (α i))) (rows i) (cols i)) :
    ProbComp (ModuleSIS.Solution (powTwoCyclotomic (R := R) (α i)) (cols i)) := do
  let t ← $ᵗ (Tail i)
  let out ← finder ((view i).symm (A, t))
  return extract i out

private theorem evalDist_complete {S M T : Type} [SampleableType S] [SampleableType M]
    [SampleableType T] (e : S ≃ M × T) (f : M → S → ProbComp Bool) :
    𝒟[do let A ← $ᵗ M; let t ← $ᵗ T; f A (e.symm (A, t))] =
      𝒟[do let s ← $ᵗ S; f (e s).1 s] := by
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSpace (M × T) := ⊤
  simpa only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind,
    Equiv.apply_symm_apply] using
    evalDist_bind_bijective_uniform_cross ($ᵗ (M × T)) ($ᵗ S)
      SampleableType.evalDist_uniformSample SampleableType.evalDist_uniformSample
      e.symm e.symm.bijective (fun s ↦ f (e s).1 s)

variable [SampleableType Setup]
variable [∀ i, SampleableType (PolyMatrix (Rq (powTwoCyclotomic (R := R) (α i)))
  (rows i) (cols i))]

/-- Completing a uniform challenge preserves the joint law of the setup and that challenge.
Hence the solver's advantage is exactly the probability of a win tagged `i`. -/
theorem prEvent_eq_moduleSIS_advantage (i : ι) :
    Pr{let tag ← experiment view isShort finder}[tag = some i] =
      ModuleSIS.advantage _ (rows i) (cols i) (isShort i) (solver view finder i) := by
  unfold ModuleSIS.advantage SIS.advantage SIS.experiment ModuleSIS.problem solver
  simp only [bind_assoc, pure_bind]
  rw [evalDist_complete (view i) (fun A s ↦ do
    let out ← finder s
    return ModuleSIS.relation _ (isShort i) A (extract i out))]
  change _ = 𝒟[_] {b : Bool | b = true}
  rw [← prEvent_eq_evalDist_of_discrete]
  simp only [experiment, prEvent_norm, successTag_eq_some_iff]

variable [Fintype ι]

/-- The finder wins with at most one tag, so the solver advantages add exactly. -/
theorem advantage_eq_sum :
    advantage view isShort finder =
      ∑ i, ModuleSIS.advantage _ (rows i) (cols i) (isShort i) (solver view finder i) := by
  exact (prEvent_isSome_eq_sum (experiment view isShort finder) id).trans
    (Finset.sum_congr rfl fun i _ ↦ prEvent_eq_moduleSIS_advantage view isShort finder i)

/-- Any bounds on the individual solver advantages sum to a bound for the finder. -/
theorem advantage_le_sum (bound : ι → ℝ≥0∞)
    (h : ∀ i, ModuleSIS.advantage _ (rows i) (cols i) (isShort i) (solver view finder i) ≤
      bound i) :
    advantage view isShort finder ≤ ∑ i, bound i := by
  rw [advantage_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ h i

end ArkLib.Lattices.SharedSetup
