/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.SetupView
public import ArkLib.Data.Lattices.ModuleSIS
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.ProgramLogic.NotationCore

/-!
# Module-SIS with shared setup

A finder sees one uniform setup and can choose any one matrix view to solve. Each view
splits the setup into a challenge and a tail. Sampling both independently reconstructs
the setup law, even when different views overlap. The success probability and expected
reported time use noncomputable measure evaluation.

For arbitrary such splits, we prove the probability bounds of [DBKVBGLZT26],
Lemma 10.20(i)–(ii), equations (168) and (169). The timeout filters completed runs by
their reported time. It neither interrupts execution nor bounds the solver's running time.

The `Prefix` namespace specializes the reduction to Akita's prefix layout in equation (35).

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

variable (timed : Setup → ProbComp (ℕ × Output R α cols))

/-- Discard the output if the reported time exceeds `t`. Earlier failures remain failures. -/
def timeout (t : ℕ) (s : Setup) : ProbComp (Output R α cols) := do
  let (time, out) ← timed s
  return if time ≤ t then out else none

/-- If the expected reported time over setup and finder randomness is at most `T`, the
probability of exceeding a positive cutoff contributes at most `T / t` across all tags. -/
theorem advantage_le_div_add_sum (t : ℕ) (ht : 0 < t) (T : ℝ≥0∞)
    (hT : ProgramLogic.wp (($ᵗ Setup) >>= timed) (fun run ↦ run.1) ≤ T) :
    advantage view isShort (fun s ↦ Prod.snd <$> timed s) ≤
      T / t + ∑ i, ModuleSIS.advantage _ (rows i) (cols i) (isShort i)
        (solver view (timeout timed t) i) := by
  have hlate : Pr{let run ← ($ᵗ Setup) >>= timed}[t < run.1] ≤ T / t := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), mul_comm]
    exact (ProgramLogic.markov_bound _ _ _ _ fun _ h ↦ Nat.cast_le.mpr h.le).trans hT
  rw [← advantage_eq_sum]
  refine le_trans ?_ (add_le_add hlate le_rfl)
  unfold advantage experiment
  apply prEvent_bind_le_add_of_forall_le
  intro s
  simp only [timeout, bind_map_left, prEvent_norm]
  apply prEvent_le_prEvent_add_prEvent_of_imp
  rintro ⟨time, out⟩ hwin hloss
  exact lt_of_not_ge fun h ↦ hloss (by simpa [h] using hwin)

end ArkLib.Lattices.SharedSetup

namespace ArkLib.Lattices.SharedSetup.Prefix

open CyclotomicModulus

variable {ι R : Type} [Field R] [DecidableEq R] {N : ℕ}
variable (α rows cols : ι → ℕ) (fit : ∀ i, rows i * cols i * 2 ^ α i ≤ N)

/-- Akita's prefix layout splits the same setup into a matrix and its unused suffix for each
tag. The prefixes may overlap. -/
abbrev view (i : ι) := SetupView.split (R := R) (α i) (rows i) (cols i) (fit i)

variable [SampleableType R]

/-- Sample a matrix entry by drawing its coefficients uniformly and independently. -/
scoped instance instSampleableTypeRq (a : ℕ) :
    SampleableType (Rq (powTwoCyclotomic (R := R) a)) :=
  SampleableType.ofEquiv (Rq.powTwoCoeffEquiv a).symm

variable [DecidableEq ι]
variable (isShort : ∀ i, ModuleSIS.Solution (powTwoCyclotomic (R := R) (α i)) (cols i) → Bool)
variable (finder : (Fin N → R) → ProbComp (Output R α cols))

/-- In the prefix layout, the solver for tag `i` wins with exactly the probability that the
finder wins with that tag. -/
theorem prEvent_eq_moduleSIS_advantage (i : ι) :
    Pr{let tag ← experiment (view α rows cols fit) isShort finder}[tag = some i] =
      ModuleSIS.advantage _ (rows i) (cols i) (isShort i)
        (solver (view α rows cols fit) finder i) :=
  SharedSetup.prEvent_eq_moduleSIS_advantage (view α rows cols fit) isShort finder i

variable [Fintype ι]

/-- In the prefix layout, the finder's advantage is the sum of the solver advantages. -/
theorem advantage_eq_sum :
    advantage (view α rows cols fit) isShort finder =
      ∑ i, ModuleSIS.advantage _ (rows i) (cols i) (isShort i)
        (solver (view α rows cols fit) finder i) :=
  SharedSetup.advantage_eq_sum (view α rows cols fit) isShort finder

/-- In the prefix layout, the finder's advantage is at most the sum of the bounds on the
individual solver advantages. -/
theorem advantage_le_sum (bound : ι → ℝ≥0∞)
    (h : ∀ i, ModuleSIS.advantage _ (rows i) (cols i) (isShort i)
      (solver (view α rows cols fit) finder i) ≤ bound i) :
    advantage (view α rows cols fit) isShort finder ≤ ∑ i, bound i :=
  SharedSetup.advantage_le_sum (view α rows cols fit) isShort finder bound h

end ArkLib.Lattices.SharedSetup.Prefix
