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

This file reads the constrained code back as the codewords of the `powLagrange` encoding whose
messages satisfy the linear claim. The decoded polynomial of the paper is the multilinear
extension of the message, and the constraint sum is the inner product `W.inner m`.

`linearWeightPoly` is a noncomputable view: it is a Mathlib `MvPolynomial`, used only in the
statement that links to the paper's definition. Executable code uses `EvaluableWeight`.

## Main definitions

* `Whir.linearWeightPoly W`: the weight polynomial `Z * Ŵ(b)` of a linear claim with weight `W`,
  with `Z` as variable `0` and `b` as variables `1, …, c`.

## Main statements

* `Whir.mem_constrainedCode_iff`: for `c ≤ n`, a word lies in the constrained code of
  `linearWeightPoly W` and `σ` exactly when it is the `powLagrange` encoding of a message `m`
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

/-- A word on a smooth domain of size `2 ^ n` lies in the constrained Reed–Solomon code of the
linear weight `W` and the value `σ` exactly when it is the `powLagrange` encoding of a message
`m` with `W.inner m = σ`. The hypothesis `c ≤ n` makes the decoded polynomial of the encoding
of `m` the encoded polynomial itself, rather than its reduction on the domain. -/
theorem mem_constrainedCode_iff (domain : SmoothCosetFftDomain n F) (hc : c ≤ n)
    (W : EvaluableWeight F c) (σ : F) (f : Fin (2 ^ n) → F) :
    f ∈ ReedSolomon.constrainedCode domain c (linearWeightPoly W) σ ↔
      ∃ m : Fin (2 ^ c) → F,
        f = (ProductEncoding.powLagrange (domain : Fin (2 ^ n) ↪ F) c).toLaneCode.enc m ∧
          W.inner m = σ := by
  sorry

end Whir
