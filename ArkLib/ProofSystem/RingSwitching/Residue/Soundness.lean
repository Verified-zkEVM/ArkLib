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
public import Mathlib.Data.Fintype.EquivFin

/-!
# Probability bounds for quotient-free ring checks

This file proves the bounds in [DBKVBGLZT26, §7.3, Theorem 7.4(2), (3) and (122)].
Each ring row has a fixed residual reduced modulo its own $X^{2^{α i}} + 1$. The check
evaluates all representatives at one uniform point, which may be a root of a modulus.
If some residual is nonzero and all dimensions are at most $D$, at most $D - 1$ points
pass every row. For a uniform draw from a nonempty finite set $S$, `prEvent_vanishes_le`
bounds the probability of passing by $(D - 1) / |S|$.

The caller supplies a table with a fixed Boolean slot for each ring row. `batch` samples
the shared point and an independent multilinear challenge. It computes the weighted sum
with `batchValue` and `CoreDefinitions.eqGenerator`. The specification `BatchingRule.eqFold`
uses the noncomputable polynomial evaluation `MvPolynomial.eqTilde`. The two sums agree
by `batchValue_eq_eqFold`. Over a finite field $F$, `prEvent_batch_eq_zero_le_of_mixed`
bounds the probability of a zero batch by $(D - 1 + s) / |F|$, where $s$ is the number
of slot bits. The single-row case `prEvent_batch_eq_zero_le_of_kernel` leaves the other
slots unrestricted. A false scalar row alone gives the bound $s / |F|$.

`batch` and `prEvent_batch_eq_zero` need only a commutative ring with a uniform sampler.
For Theorem 7.4(1), we prove only that an already zero table batches to zero. No theorem
builds the table from the rows in (110). Without a quotient-free reduction, we have no
proof of `dmax`-special soundness in `α`. The counting step is `card_le_of_vanishes`.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
  Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace RingSwitching.Residue

open ArkLib.Lattices.CyclotomicModulus OracleComp Packing
open scoped ENNReal

variable {R ι : Type*} [Field R] [BEq R] [LawfulBEq R] {α : ι → ℕ}

section Counting

variable {F : Type*} [Field F]

/-- All reduced residuals vanish at the same challenge `a` after mapping coefficients by `φ`. -/
def Vanishes (φ : R →+* F) (z : ∀ i, Rq (powTwoCyclotomic (R := R) (α i))) (a : F) : Prop :=
  ∀ i, evalAt φ a (z i).val.toPoly = 0

variable {φ : R →+* F} {z : ∀ i, Rq (powTwoCyclotomic (R := R) (α i))} {S : Finset F}

/-- True ring rows pass at every challenge. -/
theorem vanishes_of_eq_zero (hz : ∀ i, z i = 0) (a : F) : Vanishes φ z a := by
  intro i
  simp [hz, CompPoly.CPolynomial.toPoly_zero]

/-- A nonzero residual in row `i` limits the passing set to one less than its dimension. -/
theorem card_le_of_vanishes_of_ne_zero (i : ι) (hi : z i ≠ 0) (hS : ∀ a ∈ S, Vanishes φ z a) :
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
theorem card_le_of_vanishes {D : ℕ} (hd : ∀ i, 2 ^ α i ≤ D) (hz : ∃ i, z i ≠ 0)
    (hS : ∀ a ∈ S, Vanishes φ z a) : S.card ≤ D - 1 := by
  obtain ⟨i, hi⟩ := hz
  exact (card_le_of_vanishes_of_ne_zero i hi hS).trans (Nat.sub_le_sub_right (hd i) 1)

end Counting

variable {F : Type} {s : ℕ}

section Batching

variable [CommRing F]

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

/-- If the table is zero at every point, the batch is zero with probability one. -/
theorem prEvent_batch_eq_zero (table : F → (Fin s → Fin 2) → F) (hz : ∀ a, table a = 0) :
    Pr{let y ← batch table}[y = 0] = 1 := by
  simp [batch, batchValue_eq_eqFold, hz, prEvent_norm]

end Batching

variable [Field F]

/-- A uniform draw from a nonempty challenge set passes every row with probability at most
$(D - 1) / |S|$ if some residual is nonzero and all row dimensions are at most `D`. -/
theorem prEvent_vanishes_le {φ : R →+* F} {z : ∀ i, Rq (powTwoCyclotomic (R := R) (α i))}
    {S : Finset F} [SampleableType ↥S] {D : ℕ} (hd : ∀ i, 2 ^ α i ≤ D) (hz : ∃ i, z i ≠ 0) :
    Pr{let a ← $ᵗ ↥S}[Vanishes φ z a] ≤ ((D - 1 : ℕ) : ℝ≥0∞) / S.card := by
  classical
  rw [← Fintype.card_coe, SampleableType.prEvent_uniformSample_le_div_iff,
    Finset.univ_eq_attach, Finset.filter_attach (Vanishes φ z), Finset.card_map,
    Finset.card_attach]
  exact card_le_of_vanishes hd hz (fun _ ha ↦ (Finset.mem_filter.mp ha).2)

variable [Fintype F] [SampleableType F]

/-- If the table is zero at a uniform point with probability at most `ε`, batching with
an independent multilinear challenge increases the bound by at most $s / |F|$. -/
theorem prEvent_batch_eq_zero_le {table : F → (Fin s → Fin 2) → F} {ε : ℝ≥0∞}
    (h : Pr{let a ← $ᵗ F}[table a = 0] ≤ ε) :
    Pr{let y ← batch table}[y = 0] ≤ ε + (s : ℝ≥0∞) / Fintype.card F := by
  unfold batch
  refine (prEvent_bind_le_prEvent_add _ _ (fun a ↦ table a = 0) (· = 0)
    (ε := (s : ℝ≥0∞) / Fintype.card F) ?_).trans (add_le_add h le_rfl)
  intro a ha
  simpa only [prEvent_norm, batchValue] using
    CoreDefinitions.prob_dotProduct_eqGenerator_eq_zero_le (table a) ha

/-- If some residual is nonzero and all dimensions are at most `D`, batching adds at most
$s / |F|$ to the shared-point error. Each row must occupy its fixed slot at every point. -/
theorem prEvent_batch_eq_zero_le_of_mixed {D : ℕ}
    (φ : R →+* F) (z : ∀ i, Rq (powTwoCyclotomic (R := R) (α i)))
    (hd : ∀ i, 2 ^ α i ≤ D) (hz : ∃ i, z i ≠ 0)
    (table : F → (Fin s → Fin 2) → F) (slot : ι → Fin s → Fin 2)
    (hslot : ∀ a i, table a (slot i) = evalAt φ a (z i).val.toPoly) :
    Pr{let y ← batch table}[y = 0] ≤ ((D - 1 + s : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  rw [Nat.cast_add, ENNReal.add_div]
  apply prEvent_batch_eq_zero_le
  rw [SampleableType.prEvent_uniformSample_le_div_iff]
  refine card_le_of_vanishes (φ := φ) hd hz ?_
  intro a ha i
  rw [← hslot, (Finset.mem_filter.mp ha).2]
  rfl

/-- The single-row special case of `prEvent_batch_eq_zero_le_of_mixed`. One fixed slot
contains the kernel sum for a false ring row. The other slots are unrestricted. -/
theorem prEvent_batch_eq_zero_le_of_kernel [DecidableEq R]
    {α : ℕ} {O : Type*} [Fintype O] (φ : R →+* F)
    (A W : O → Rq (powTwoCyclotomic (R := R) α))
    (Y : Rq (powTwoCyclotomic (R := R) α)) (hne : ∑ o, A o * W o ≠ Y)
    (table : F → (Fin s → Fin 2) → F) (i : Fin s → Fin 2)
    (hi : ∀ a, table a i =
      (∑ o, ∑ j : Fin (2 ^ α), kernel φ a (A o) j * φ ((W o).val.coeff j)) -
        evalAt φ a Y.val.toPoly) :
    Pr{let y ← batch table}[y = 0] ≤ ((2 ^ α - 1 + s : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine prEvent_batch_eq_zero_le_of_mixed (α := fun _ : Unit ↦ α) φ
    (fun _ ↦ (∑ o, A o * W o) - Y) (fun _ ↦ le_rfl) ⟨(), sub_ne_zero.mpr hne⟩
    table (fun _ ↦ i) ?_
  intro a _
  exact (hi a).trans (evalAt_sum_mul_sub φ a A W Y).symm

/-- If one scalar residual is nonzero at every point, only the batching challenge
contributes to the error. -/
theorem prEvent_batch_eq_zero_le_of_scalar (table : F → (Fin s → Fin 2) → F)
    (i : Fin s → Fin 2) (hne : ∀ a, table a i ≠ 0) :
    Pr{let y ← batch table}[y = 0] ≤ (s : ℝ≥0∞) / Fintype.card F := by
  have h : Pr{let a ← $ᵗ F}[table a = 0] = 0 :=
    prEvent_eq_zero_of_forall_not _ _ fun a ha ↦ hne a (congrFun ha i)
  simpa only [zero_add] using prEvent_batch_eq_zero_le (table := table) h.le

end RingSwitching.Residue
