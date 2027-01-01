/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Basis
public import ArkLib.Data.Probability.Uniform
public import ArkLib.Data.Lattices.Vectors
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Matrix views of a shared setup

Equation (35) of [DBKVBGLZT26] reads a matrix from a prefix of one vector.
Each entry uses consecutive coefficients, with columns varying faster than rows.
`read_uniform` shows that reading a uniform setup gives the same joint distribution of
matrix and setup as sampling a uniform matrix and completing it with an independent tail.
The scoped instance `Rq.instSampleableTypeRq` samples a ring element by drawing its
coefficients uniformly and independently.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.CyclotomicModulus.Rq

/-- Sample a ring element by drawing its coefficients uniformly and independently. -/
scoped instance instSampleableTypeRq {R : Type} [Field R] [BEq R] [LawfulBEq R]
    [DecidableEq R] [SampleableType R] (a : ℕ) :
    SampleableType (Rq (powTwoCyclotomic (R := R) a)) :=
  SampleableType.ofEquiv (Rq.powTwoCoeffEquiv a).symm

end ArkLib.Lattices.CyclotomicModulus.Rq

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

/-- In (35), entry `(i, j)` takes its coefficient of degree `k` from setup index
`(i * cols + j) * 2 ^ α + k`. -/
theorem read_coeff (s : Fin N → R) (i : Fin rows) (j : Fin cols) (k : Fin (2 ^ α)) :
    (read α rows cols fit s i j).val.coeff k.val =
      s ⟨(i.val * cols + j.val) * 2 ^ α + k.val, by
        have h := (finProdFinEquiv (finProdFinEquiv (i, j), k)).isLt.trans_le fit
        simpa [Nat.mul_comm, Nat.add_comm] using h⟩ := by
  have coeff (x : Rq (powTwoCyclotomic (R := R) α)) :
      x.val.coeff k.val = Rq.powTwoCoeffEquiv α x k := rfl
  let pos := finProdFinEquiv (finProdFinEquiv (i, j), k)
  calc
    _ = s (finCongr (Nat.add_sub_of_le fit) (finSumFinEquiv (Sum.inl pos))) := by
      rw [coeff]
      simp [read, split, Function.curry, pos]
    _ = _ := by
      apply congrArg s
      apply Fin.ext
      simp [pos, Nat.mul_comm, Nat.add_comm]

/-- The matrix view of a uniform setup is a uniform matrix. A computation that uses the matrix
and the setup has the same law as one that draws the matrix and the tail independently and
rebuilds the setup. -/
theorem read_uniform [SampleableType R]
    [SampleableType (PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols)] {X : Type}
    (f : PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols → (Fin N → R) → ProbComp X) :
    (do let s ← $ᵗ (Fin N → R); f (read α rows cols fit s) s) =ᵈ
      (do
        let A ← $ᵗ (PolyMatrix (Rq (powTwoCyclotomic (R := R) α)) rows cols)
        let t ← $ᵗ (Fin (N - rows * cols * 2 ^ α) → R)
        f A ((split α rows cols fit).symm (A, t))) :=
  ProbabilityTheory.evalDistEq_uniformSample_bind_equiv_prod (split α rows cols fit) f

end ArkLib.Lattices.SetupView
