/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
public import ArkLib.ProofSystem.RingSwitching.Residue.Kernel
public import ArkLib.ProofSystem.RingSwitching.Packing.Batching
public import VCVio.EvalDist.ProbabilityBounds
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Checking reduced residuals at a shared point

Each ring row supplies a fixed residual reduced modulo its own $X^{2^{α i}} + 1$. The check
evaluates the canonical representatives at a single field point, which may be a root of a
modulus. One false row bounds the number of points where all the evaluations vanish.

`batch` samples the shared point and an independent multilinear challenge. It computes
the weighted sum with `batchValue` and `CoreDefinitions.eqGenerator`. The specification
`BatchingRule.eqFold` uses the noncomputable polynomial evaluation `MvPolynomial.eqTilde`.
`batchValue_eq_eqFold` proves that the two sums agree. Batching and perfect completeness
hold over commutative rings. The error bounds use a finite field.

For the mixed dimensions in [DBKVBGLZT26, §7.3, Theorem 7.4], the caller supplies a
table and a fixed Boolean slot for each ring row. If the dimensions are at most $D$
and some row is false, `pr_batch_eq_zero_le_of_mixed` bounds the acceptance probability
by $(D - 1 + s) / |F|$ as in (122), where $s$ is the number of slot bits.
`pr_batch_eq_zero_le` needs only one false ring row in a fixed slot and leaves all
other slots unrestricted. A false scalar row incurs only the batching error.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
  Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace RingSwitching.Residue

open ArkLib.Lattices.CyclotomicModulus
open scoped NNReal

variable {R F ι : Type*} [Field R] [BEq R] [LawfulBEq R] [Field F] {α : ι → ℕ}

/-- All reduced residuals vanish at the same challenge `a` after mapping coefficients by `φ`. -/
def Vanishes (φ : R →+* F) (z : ∀ i, Rq (powTwoCyclotomic (R := R) (α i))) (a : F) : Prop :=
  ∀ i, evalAt φ a (z i).val.toPoly = 0

variable {φ : R →+* F} {z : ∀ i, Rq (powTwoCyclotomic (R := R) (α i))} {S : Finset F}

/-- True ring rows pass at every challenge. -/
theorem vanishes_of_eq_zero (hz : ∀ i, z i = 0) (a : F) : Vanishes φ z a := by
  intro i
  simp [hz, CompPoly.CPolynomial.toPoly_zero]

/-- A nonzero residual in row `i` limits the passing set to one less than its dimension. -/
theorem card_le_of_ne_zero (i : ι) (hi : z i ≠ 0) (hS : ∀ a ∈ S, Vanishes φ z a) :
    S.card ≤ 2 ^ α i - 1 := by
  apply Nat.le_sub_one_of_lt
  by_contra! h
  have hdeg := Rq.natDegree_val_toPoly_lt (α i) (z i)
  rw [powTwoCyclotomic_natDegree] at hdeg
  apply hi
  apply Subtype.ext
  apply CompPoly.CPolynomial.toPoly_injective
  rw [Rq.zero_val, CompPoly.CPolynomial.toPoly_zero]
  refine eq_of_evalAt_eq φ.injective (hdeg.trans_le h) (by rw [Polynomial.natDegree_zero]; omega)
    (Subtype.val_injective.comp S.equivFin.symm.injective) ?_
  intro j
  rw [map_zero]
  exact hS _ (S.equivFin.symm j).property i

/-- If some row is false, a common upper bound `D` on the row dimensions gives at most
`D - 1` passing points, independently of the number of rows. -/
theorem card_le {D : ℕ} (hd : ∀ i, 2 ^ α i ≤ D) (hz : ∃ i, z i ≠ 0)
    (hS : ∀ a ∈ S, Vanishes φ z a) : S.card ≤ D - 1 := by
  obtain ⟨i, hi⟩ := hz
  exact (card_le_of_ne_zero i hi hS).trans (Nat.sub_le_sub_right (hd i) 1)

/-- If some row is false and all row dimensions are at most `D`, a uniform point from a
nonempty set `S` passes every row with probability at most $(D - 1) / |S|$. For empty `S`,
both sides are zero because division by zero in `ℝ≥0` gives zero. -/
theorem uniform_error_le {D : ℕ} (hd : ∀ i, 2 ^ α i ≤ D) (hz : ∃ i, z i ≠ 0)
    [DecidablePred (Vanishes φ z)] :
    ((S.filter (Vanishes φ z)).card : ℝ≥0) / S.card ≤ ((D - 1 : ℕ) : ℝ≥0) / S.card := by
  have hcard := card_le hd hz (S := S.filter (Vanishes φ z))
    (fun _ ha => (Finset.mem_filter.mp ha).2)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

open scoped ENNReal in
/-- A uniform draw from a nonempty challenge set passes every row with probability at most
$(D - 1) / |S|$ if some residual is nonzero and all row dimensions are at most `D`. -/
theorem pr_vanishes_le {K : Type} [Field K] {φ : R →+* K} {S : Finset K} [SampleableType ↥S]
    {D : ℕ} (hd : ∀ i, 2 ^ α i ≤ D) (hz : ∃ i, z i ≠ 0) :
    Pr{let a ← $ᵗ ↥S}[Vanishes φ z a] ≤ ((D - 1 : ℕ) : ℝ≥0∞) / S.card := by
  classical
  rw [SampleableType.prEvent_uniformSample, Fintype.card_coe, Finset.univ_eq_attach,
    Finset.filter_attach (Vanishes φ z), Finset.card_map, Finset.card_attach]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr
    (card_le hd hz (fun _ ha ↦ (Finset.mem_filter.mp ha).2))) _

end RingSwitching.Residue

namespace RingSwitching.Residue

open ArkLib.Lattices.CyclotomicModulus OracleComp
open scoped ENNReal
open Packing

section

variable {F : Type} [CommRing F] {s : ℕ}

/-- Evaluate the multilinear extension of a residual table at the row challenge `r`. -/
def batchValue (table : (Fin s → Fin 2) → F) (r : Fin s → F) : F :=
  CoreDefinitions.eqGenerator F s r ⬝ᵥ table

variable [SampleableType F]

/-- The computed sum agrees with the equality weights of `BatchingRule.eqFold`. -/
theorem batchValue_eq_eqFold (table : (Fin s → Fin 2) → F) (r : Fin s → F) :
    batchValue table r = ∑ j, (BatchingRule.eqFold F s).weight r j * table j := by
  rw [batchValue, CoreDefinitions.dotProduct_eqGenerator, MvPolynomial.MLE_eval]
  rfl

/-- Sample a common evaluation point and an independent multilinear row challenge.
The table can include scalar residuals and zero padding. -/
def batch (table : F → (Fin s → Fin 2) → F) : ProbComp F := do
  let a ← $ᵗ F
  let r ← $ᵗ (Fin s → F)
  return batchValue (table a) r

/-- With all rows satisfied at all points, the batched residual is always zero. -/
theorem pr_batch_eq_zero (table : F → (Fin s → Fin 2) → F) (hz : ∀ a, table a = 0) :
    Pr{let y ← batch table}[y = 0] = 1 := by
  simp [batch, batchValue_eq_eqFold, hz, prEvent_norm]

end

variable {F : Type} [Field F] [Fintype F] [SampleableType F] {s : ℕ}

/-- A table vanishing at most `n` times incurs an additional loss of at most
$s / |F|$ when the rows are combined with multilinear weights. -/
theorem pr_batch_eq_zero_le_of_card {table : F → (Fin s → Fin 2) → F} {n : ℕ}
    (h : ∀ S : Finset F, (∀ a ∈ S, table a = 0) → S.card ≤ n) :
    Pr{let y ← batch table}[y = 0] ≤ ((n + s : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  rw [Nat.cast_add, ENNReal.add_div]
  unfold batch
  refine (prEvent_bind_le_prEvent_add _ _ (fun a ↦ table a = 0) (· = 0)
    (ε := (s : ℝ≥0∞) / Fintype.card F) ?_).trans (add_le_add ?_ le_rfl)
  · intro a ha
    simpa only [prEvent_norm, batchValue] using
      CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le (table a) ha
  · rw [SampleableType.prEvent_uniformSample]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr
      (h _ fun a ha ↦ (Finset.mem_filter.mp ha).2)) _

/-- If some residual is nonzero and all dimensions are at most `D`, batching adds at most
$s / |F|$ to the shared-point error. Each row must occupy its fixed slot at every point. -/
theorem pr_batch_eq_zero_le_of_mixed {R ι : Type*} [Field R] [BEq R] [LawfulBEq R]
    {α : ι → ℕ} {D : ℕ} (φ : R →+* F) (z : ∀ i, Rq (powTwoCyclotomic (R := R) (α i)))
    (hd : ∀ i, 2 ^ α i ≤ D) (hz : ∃ i, z i ≠ 0)
    (table : F → (Fin s → Fin 2) → F) (slot : ι → Fin s → Fin 2)
    (hslot : ∀ a i, table a (slot i) = evalAt φ a (z i).val.toPoly) :
    Pr{let y ← batch table}[y = 0] ≤ ((D - 1 + s : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine pr_batch_eq_zero_le_of_card fun S hS ↦ card_le (φ := φ) hd hz ?_
  intro a ha i
  rw [← hslot, hS a ha]
  rfl

/-- Once a fixed slot contains a false row, arbitrary other slots are allowed. In
particular the other rows can have different native degrees and can share coefficients. -/
theorem pr_batch_eq_zero_le {R : Type*} [Field R] [BEq R] [LawfulBEq R] [DecidableEq R]
    {α : ℕ} {O : Type*} [Fintype O] (φ : R →+* F)
    (A W : O → Rq (powTwoCyclotomic (R := R) α))
    (Y : Rq (powTwoCyclotomic (R := R) α)) (hne : ∑ o, A o * W o ≠ Y)
    (table : F → (Fin s → Fin 2) → F) (i : Fin s → Fin 2)
    (hi : ∀ a, table a i =
      (∑ o, ∑ j : Fin (2 ^ α), kernel φ a (A o) j * φ ((W o).val.coeff j)) -
        evalAt φ a Y.val.toPoly) :
    Pr{let y ← batch table}[y = 0] ≤ ((2 ^ α - 1 + s : ℕ) : ℝ≥0∞) / Fintype.card F := by
  apply pr_batch_eq_zero_le_of_card
  intro S hS
  refine card_le_of_ne_zero (φ := φ) (α := fun _ : Unit ↦ α)
    (z := fun _ ↦ (∑ o, A o * W o) - Y) () (sub_ne_zero.mpr hne) ?_
  intro a ha _
  rw [evalAt_sum_mul_sub, ← hi, hS a ha]
  rfl

/-- A nonzero scalar residual persists at every point, so only the row batching
challenge contributes to the error. -/
theorem pr_batch_eq_zero_le_of_scalar (table : F → (Fin s → Fin 2) → F)
    (i : Fin s → Fin 2) (hne : ∀ a, table a i ≠ 0) :
    Pr{let y ← batch table}[y = 0] ≤ (s : ℝ≥0∞) / Fintype.card F := by
  suffices h : ∀ S : Finset F, (∀ a ∈ S, table a = 0) → S.card ≤ 0 by
    simpa using pr_batch_eq_zero_le_of_card h
  intro S hS
  apply le_of_eq
  apply Finset.card_eq_zero.mpr
  exact Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ hne a (congrFun (hS a ha) i)

end RingSwitching.Residue
