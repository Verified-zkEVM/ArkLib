/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Basis
public import ArkLib.Data.Lattices.Vectors
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Matrix views of a shared setup

Equation (35) of [DBKVBGLZT26] reads a matrix from a prefix of one vector.
Each entry uses consecutive coefficients, with columns varying faster than rows.
The unused suffix lets us replace a matrix and recover the whole vector.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.SetupView

open CyclotomicModulus OracleComp

variable {R : Type} [Field R] [BEq R] [LawfulBEq R] [DecidableEq R] {N : ℕ}

variable (α rows cols : ℕ) (fit : rows * cols * 2 ^ α ≤ N)

/-- Split off a row-major matrix using the first `rows * cols * 2 ^ α` setup coefficients. -/
def split :
    (Fin N → R) ≃ (PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols ×
      (Fin (N - rows * cols * 2 ^ α) → R)) :=
  let width := rows * cols * 2 ^ α
  let indices : Fin width ⊕ Fin (N - width) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le fit))
  let entries : (Fin width → R) ≃ PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl R)).trans <|
    (Equiv.curry _ _ _).trans <|
    (finProdFinEquiv.symm.arrowCongr (Rq.powTwoCoeffEquiv α).symm).trans <|
    (Equiv.curry _ _ _).trans Matrix.of
  (indices.symm.arrowCongr (Equiv.refl R)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (entries.prodCongr (Equiv.refl _))

/-- Read the matrix occupying the setup prefix. -/
def read (s : Fin N → R) :
    PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols :=
  (split α rows cols fit s).1

/-- Write the given matrix into the prefix and retain all remaining coefficients. -/
def replace (s : Fin N → R)
    (M : PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols) : Fin N → R :=
  (split α rows cols fit).symm (M, (split α rows cols fit s).2)

/-- The coefficient at column `j` and degree `k` has offset `j * 2 ^ α + k` within its row. -/
theorem read_coeff (s : Fin N → R) (i : Fin rows) (j : Fin cols) (k : Fin (2 ^ α)) :
    (read α rows cols fit s i j).val.coeff k.val =
      s ⟨(i.val * cols + j.val) * 2 ^ α + k.val, by
        have h := (finProdFinEquiv (finProdFinEquiv (i, j), k)).isLt.trans_le fit
        simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using h⟩ := by
  change Rq.powTwoCoeffEquiv α ((Rq.powTwoCoeffEquiv α).symm _) k = _
  rw [Equiv.apply_symm_apply]
  apply congrArg s
  apply Fin.ext
  change k.val + 2 ^ α * (j.val + cols * i.val) = _
  ac_rfl

/-- Reading a replacement returns exactly the inserted matrix. -/
@[simp] theorem read_replace (s : Fin N → R)
    (M : PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols) :
    read α rows cols fit (replace α rows cols fit s M) = M := by
  simp [read, replace]

/-- Writing the current matrix leaves the setup unchanged. -/
@[simp] theorem replace_read (s : Fin N → R) :
    replace α rows cols fit s (read α rows cols fit s) = s := by
  simp [read, replace]

/-- Of two writes to the same view, only the last affects the setup. -/
@[simp] theorem replace_replace (s : Fin N → R)
    (M M' : PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols) :
    replace α rows cols fit (replace α rows cols fit s M) M' = replace α rows cols fit s M' := by
  simp [replace]

variable [SampleableType R]
  [SampleableType (PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols)]

/-- Reading a setup sampled by VCVio from `SampleableType R` gives the same distribution
as sampling the matrix directly from its `SampleableType` instance. -/
theorem read_uniform (fit : rows * cols * 2 ^ α ≤ N) :
    (do let s ← $ᵗ (Fin N → R); pure (read α rows cols fit s)) =ᵈ
      ($ᵗ (PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols) : ProbComp _) := by
  apply evalDistEq_iff_evalDist_eq.mpr
  let : MeasurableSpace (PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols) := ⊤
  refine (SampleableType.evalDist_uniformSample_bind_equiv_symm
    (split (R := R) α rows cols fit) (fun M _ ↦ pure M)).symm.trans ?_
  exact (evalDist_bind_congr _ _ pure fun _ ↦ evalDist_bind_const _ _).trans (by simp)

/-- Replacing the prefix of a fresh setup with an independent uniform matrix preserves
the law of the entire vector. -/
theorem replace_uniform (fit : rows * cols * 2 ^ α ≤ N) :
    (do
      let M ← $ᵗ (PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols)
      let s ← $ᵗ (Fin N → R)
      pure (replace α rows cols fit s M)) =ᵈ ($ᵗ (Fin N → R) : ProbComp _) := by
  apply evalDistEq_iff_evalDist_eq.mpr
  let : MeasurableSpace (Fin N → R) := ⊤
  exact (SampleableType.evalDist_uniformSample_bind_equiv_symm
    (split (R := R) α rows cols fit) (fun _ s ↦ pure s)).trans (by simp)

/-- Any two views of the updated setup have their original joint law, even if they overlap. -/
theorem read_pair_replace_uniform (fit : rows * cols * 2 ^ α ≤ N)
    (β r c : ℕ) (left : r * c * 2 ^ β ≤ N)
    (γ m n : ℕ) (right : m * n * 2 ^ γ ≤ N) :
    (do
      let M ← $ᵗ (PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols)
      let s ← $ᵗ (Fin N → R)
      let t := replace α rows cols fit s M
      pure (read β r c left t, read γ m n right t)) =ᵈ
    (do
      let s ← $ᵗ (Fin N → R)
      pure (read β r c left s, read γ m n right s)) := by
  simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using
    (replace_uniform (R := R) α rows cols fit).map
      fun s ↦ (read β r c left s, read γ m n right s)

end ArkLib.Lattices.SetupView
