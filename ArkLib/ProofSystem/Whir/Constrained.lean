/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.ProductEncoding
public import ArkLib.Data.CodingTheory.ReedSolomon.Constrained

/-!
# Linear claims as constrained Reed–Solomon codes

[ACFY24] (Definition 4.5) defines the constrained Reed–Solomon code: the codewords `f` of the
Reed–Solomon code of degree `2 ^ c` on a smooth domain whose decoded multilinear polynomial `f̂`
satisfies `∑ b ∈ {0,1}^c, w(f̂(b), b) = σ`. A linear claim with weight `W` is the case
`w(Z, b) = Z * Ŵ(b)`, where `Ŵ` is the multilinear extension of `W.table`.

This file reads the constrained code back as the codewords of the `powMultilinear` encoding whose
messages satisfy the linear claim. The decoded polynomial of the paper is the multilinear
extension of the message, and the constraint sum is the inner product `W.inner m`.

`linearWeightPoly` is a noncomputable view: it is a Mathlib `MvPolynomial`, used only in the
statement that links to the paper's definition. Executable code uses `EvaluableWeight`.

## Main definitions

* `Whir.linearWeightPoly W`: the weight polynomial `Z * Ŵ(b)` of a linear claim with weight `W`,
  with `Z` as variable `0` and `b` as variables `1, …, c`.

## Main statements

* `Whir.mem_constrainedCode_iff`: for `c ≤ n`, a word lies in the constrained code of
  `linearWeightPoly W` and `σ` exactly when it is the `powMultilinear` encoding of a message `m`
  with `W.inner m = σ`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/

@[expose] public section

namespace Whir

open MvPolynomial Domain

variable {F : Type} [Field F] {n c : ℕ}

/-- The weight polynomial `w(Z, b) = Z * Ŵ(b)` of a linear claim with weight `W`. Variable `0`
is `Z`, and variables `1, …, c` carry the multilinear extension of `W.table`. -/
noncomputable def linearWeightPoly (W : EvaluableWeight F c) : MvPolynomial (Fin (c + 1)) F :=
  X 0 * rename Fin.succ (MLE' W.table)

open ReedSolomon LinearMvExtension

/-- The weighted sum on the Boolean cube is the inner product of the two tables. -/
private lemma weightConstraint_mle (W : EvaluableWeight F c) (m : Fin (2 ^ c) → F) (σ : F) :
    weightConstraint (MLE' m) (linearWeightPoly W) σ ↔ W.inner m = σ := by
  unfold weightConstraint EvaluableWeight.inner
  apply iff_of_eq
  apply congrArg (· = σ)
  apply Fintype.sum_equiv finFunctionFinEquiv
  intro b
  rw [linearWeightPoly, map_mul, eval_X, eval_rename]
  change eval (b : Fin c → F) (MLE' m) * eval (b : Fin c → F) (MLE' W.table) = _
  simp [MLE', mul_comm]

/-- Decoding a `powMultilinear` codeword recovers the multilinear extension of its message
when the domain has at least as many points as the message has entries. -/
private lemma decode_powMultilinear (dom : Fin (2 ^ n) ↪ F) (hc : c ≤ n)
    (m : Fin (2 ^ c) → F) {f : Fin (2 ^ n) → F} (hf : f ∈ code dom (2 ^ c))
    (he : f = (ProductEncoding.powMultilinear dom c).toEvaluableCode.enc m) :
    linearMvExtension (toPolynomialLT ⟨f, hf⟩) = MLE' m := by
  have hm : MLE' m ∈ restrictDegree (Fin c) F 1 := MLE_mem_restrictDegree _
  have hword : f = evalOnPoints dom (powAlgHom (MLE' m)) := by
    funext i
    rw [he, ProductEncoding.powMultilinear_enc_apply, tableEval_eq_eval_MLE']
    exact (eval_powAlgHom _ _).symm
  have hdeg : (powAlgHom (MLE' m)).natDegree < 2 ^ c :=
    (natDegree_powAlgHom_le hm).trans_lt (Nat.sub_lt (by positivity) (by decide))
  have hcard : 2 ^ c ≤ Fintype.card (Fin (2 ^ n)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hc
  refine powAlgHom_injOn ?_ hm ?_
  · exact (mem_restrictDegree_iff_degreeOf_le _ _).mpr fun _ => degreeOf_linearMvExtension_le
  · rw [powAlgHom_linearMvExtension]
    subst hword
    exact toPolynomial_evalWord_of_degree_lt (domain := dom) (hcode := hf)
      (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg)) hcard

/-- A word on a smooth domain of size `2 ^ n` lies in the constrained Reed–Solomon code of the
linear weight `W` and the value `σ` exactly when it is the `powMultilinear` encoding of a message
`m` with `W.inner m = σ`. The hypothesis `c ≤ n` makes the decoded polynomial of the encoding
of `m` the encoded polynomial itself, rather than its reduction on the domain. -/
theorem mem_constrainedCode_iff (domain : SmoothCosetFftDomain n F) (hc : c ≤ n)
    (W : EvaluableWeight F c) (σ : F) (f : Fin (2 ^ n) → F) :
    f ∈ ReedSolomon.constrainedCode domain c (linearWeightPoly W) σ ↔
      ∃ m : Fin (2 ^ c) → F,
        f = (ProductEncoding.powMultilinear (domain : Fin (2 ^ n) ↪ F) c).toEvaluableCode.enc m ∧
          W.inner m = σ := by
  have hrange := (ProductEncoding.powMultilinear (domain : Fin (2 ^ n) ↪ F) c).range_enc
  have hmem : f ∈ code domain (2 ^ c) ↔
      ∃ m,
        (ProductEncoding.powMultilinear (domain : Fin (2 ^ n) ↪ F) c).toEvaluableCode.enc m = f :=
    hrange ▸ LinearMap.mem_range
  constructor
  · rintro ⟨hf, hw⟩
    obtain ⟨m, he⟩ := hmem.mp hf
    refine ⟨m, he.symm, (weightConstraint_mle W m σ).mp ?_⟩
    rw [← decode_powMultilinear (f := f) (domain : Fin (2 ^ n) ↪ F) hc m hf he.symm]
    exact hw
  · rintro ⟨m, he, hw⟩
    have hf := hmem.mpr ⟨m, he.symm⟩
    refine ⟨hf, ?_⟩
    change weightConstraint (linearMvExtension (toPolynomialLT ⟨f, hf⟩)) (linearWeightPoly W) σ
    rw [decode_powMultilinear (f := f) (domain : Fin (2 ^ n) ↪ F) hc m hf he,
      weightConstraint_mle]
    exact hw

end Whir
