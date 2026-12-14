/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.FoldingRound.Affine
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Multiplication by `X` in the novel polynomial basis

This module defines `Whir.MulX.novelBasis`, multiplication by `X` on row messages written in the
novel polynomial basis of [LCH14], and states that it matches the product encoding
`Whir.ProductEncoding.novelBasis` (`Whir.MulX.novelBasis_spec`). The affine folding rounds of
`ArkLib.ProofSystem.Whir.FoldingRound.Affine` need such a shift: the folded row
`G + (α + β X) F` multiplies the even row by `X`.

The novel basis of `2 ^ c` polynomials is `X_w = ∏ l, Ŵ_l ^ (w_l)`, where `w_l` is bit `l` of
`w` and `Ŵ_l` is the normalized subspace polynomial of the basis `β`
(`AdditiveNTT.Coset.normalized`). Write `W_l` for the subspace polynomial
(`AdditiveNTT.Coset.vanishing`) and `w_l = W_l (β l)`. In characteristic two `W_l` is additive,
so `W_{l+1} (x) = W_l (x) (W_l (x) + w_l)`. Dividing by `w_l²` gives the product rule

  `Ŵ_l² = Ŵ_l + a_l Ŵ_{l+1}`, with `a_l = w_{l+1} / w_l²` (`MulX.novelBasisRatio β l`).

Since `W_0 (x) = x` and `w_0 = β 0`, the variable is `X = β 0 · Ŵ_0`. Multiplying `X_w` by
`Ŵ_l` sets bit `l` of `w` if it is clear. If it is set, the product rule gives `X_w` plus `a_l`
times the product of `Ŵ_{l+1}` with `X_{w - 2 ^ l}`. So `X · X_w` is a sum over the trailing
ones of `w`: with `t` trailing ones,

  `X · X_w = β 0 · (∑ s < t, (∏ r < s, a_r) X_{w - (2 ^ s - 1)} + (∏ r < t, a_r) X_{w + 1})`.

`MulX.novelBasisMulWTerms` computes these terms, and `MulX.novelBasisMatrix` collects them into
the matrix of the shift on `2 ^ c` coefficients. The top term `X_{w + 1}` falls outside the
message for `w = 2 ^ c - 1` and is dropped, as `MulX.Spec` allows.

## Main definitions

* `Whir.MulX.novelBasisRatio`: the ratio `a_l = w_{l+1} / w_l²` of the product rule.
* `Whir.MulX.novelBasisMulWTerms`: the terms of `Ŵ_l · X_w` in the novel basis.
* `Whir.MulX.novelBasisColumn`: the terms of `X · X_w` in the novel basis.
* `Whir.MulX.novelBasisMatrix`: the matrix of multiplication by `X` on `2 ^ c` coefficients.
* `Whir.MulX.novelBasis`: the shift, a computable linear map.

## Main statements

* `Whir.MulX.novelBasis_mulX_apply`: the shift is the product with `novelBasisMatrix`.
* `Whir.MulX.novelBasis_spec`: in characteristic two, for an independent basis `β`, the shift
  matches the encoding `ProductEncoding.novelBasis dom c β hβ`.

## References

* [Lin, S.-J., Chung, W.-H., and Han, Y. S., *Novel polynomial basis and its application to
    Reed–Solomon erasure codes*][LCH14]
* [Chiesa, A., Weissenberg, G., Yogev, E., and Zheng, K. Z.,
    *Affine combiners for Reed–Solomon proximity gaps*][CWYZ26]
-/

@[expose] public section

namespace Whir

open AdditiveNTT.Coset

variable {F : Type*} [Field F]

namespace MulX

/-- **The ratio of the product rule** `Ŵ_l² = Ŵ_l + a_l Ŵ_{l+1}` of the novel basis:
`a_l = W_{l+1} (β (l + 1)) / W_l (β l) ²`. -/
def novelBasisRatio (β : ℕ → F) (l : ℕ) : F :=
  vanishing β (l + 1) (β (l + 1)) / vanishing β l (β l) ^ 2

/-- **The terms of `Ŵ_l · X_w`** in the novel basis, as pairs of an index and a coefficient. If
bit `l` of `w` is clear, the product is `X_{w + 2 ^ l}`. If it is set, the product rule gives
`X_w` plus `a_l` times the terms of `Ŵ_{l+1} · X_{w - 2 ^ l}`. The first argument bounds the
recursion. With no fuel left the result is `X_{w + 2 ^ l}`, which is the product whenever bit `l`
of `w` is clear, so fuel `c` is enough for every `w < 2 ^ c`. -/
def novelBasisMulWTerms (β : ℕ → F) : (fuel l w : ℕ) → List (ℕ × F)
  | 0, l, w => [(w + 2 ^ l, 1)]
  | fuel + 1, l, w =>
    if w.testBit l then
      (w, 1) :: (novelBasisMulWTerms β fuel (l + 1) (w - 2 ^ l)).map
        fun p => (p.1, novelBasisRatio β l * p.2)
    else [(w + 2 ^ l, 1)]

/-- **The terms of `X · X_w`** in the novel basis of `2 ^ c` polynomials: `X = β 0 · Ŵ_0`, so
they are the terms of `Ŵ_0 · X_w` scaled by `β 0`. The top index is `w + 1`. -/
def novelBasisColumn (β : ℕ → F) (c w : ℕ) : List (ℕ × F) :=
  (novelBasisMulWTerms β c 0 w).map fun p => (p.1, β 0 * p.2)

/-- **The matrix of multiplication by `X`** on `2 ^ c` novel-basis coefficients: entry `(i, w)`
is the coefficient of `X_i` in `X · X_w`. The term of index `2 ^ c` in the column of
`w = 2 ^ c - 1` has no row and is dropped. -/
def novelBasisMatrix (c : ℕ) (β : ℕ → F) : Matrix (Fin (2 ^ c)) (Fin (2 ^ c)) F :=
  fun i w => (((novelBasisColumn β c w.val).filter fun p => p.1 == i.val).map Prod.snd).sum

/-- **Multiplication by `X` in the novel basis** of the basis `β`, on `2 ^ c` coefficients. The
coefficient vector of `X · p` is `novelBasisMatrix c β` times that of `p`. The top term of
`X · X_{2 ^ c - 1}` is dropped. -/
def novelBasis (c : ℕ) (β : ℕ → F) : MulX F c where
  mulX := Matrix.mulVecLin (novelBasisMatrix c β)

/-- The shift of the novel basis is the product with `novelBasisMatrix`. -/
theorem novelBasis_mulX_apply (c : ℕ) (β : ℕ → F) (m : Fin (2 ^ c) → F) :
    (novelBasis c β).mulX m = (novelBasisMatrix c β).mulVec m :=
  rfl

/-- **The shift of the novel basis matches the novel-basis encoding.** In characteristic two, for
a basis `β` whose first `c` elements are independent, `MulX.novelBasis c β` satisfies
`MulX.Spec` for `ProductEncoding.novelBasis dom c β hβ` on every domain `dom`: it keeps a
message with room to grow within one more coefficient, and multiplies its encoding by the domain
point. -/
theorem novelBasis_spec [CharP F 2] {ι : Type*} (dom : ι ↪ F) (c : ℕ) (β : ℕ → F)
    (hβ : Independent β c) :
    (novelBasis c β).Spec (ProductEncoding.novelBasis dom c β hβ) := by
  sorry

end MulX

end Whir
