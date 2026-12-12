/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.LaneCode
public import ArkLib.Data.CodingTheory.ReedSolomon
public import CompPoly.Fields.Binary.AdditiveNTT.Coset
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Product encodings: Reed–Solomon codes as lane codes

A product encoding of message length `2 ^ c` over a domain `dom : ι ↪ F` encodes `m` as
`enc m x = ∑ w, m w * ∏ l, b (w_l) l (dom x)`, where `w_l` is bit `l` of `w` and
`b e l = coeff l e 0 + coeff l e 1 * P_l` for a polynomial `P_l` of degree exactly `2 ^ l` and
an invertible `2 × 2` matrix `coeff l`. The products `∏ l, b (w_l) l` span the polynomials of
degree less than `2 ^ c`, so the code is the Reed–Solomon code of degree `2 ^ c` on `dom`
(`ProductEncoding.range_enc`), whatever the choice of `P_l` and `coeff`. Every Reed–Solomon
result on the domain applies to it.

The weight of the functional at a point `y` factors over the bits, so the verifier evaluates
its multilinear extension with `O(c)` field operations.

Three instances are used in practice:

* `powMonomial`: `P_l = X ^ 2 ^ l` and `coeff = 1`, so `enc m x = ∑ w, m w * x ^ w`. Used by the
  reference WHIR implementation, Plonky3 and most prime-field systems.
* `powLagrange`: `P_l = X ^ 2 ^ l`, `b 0 l = 1 - P_l` and `b 1 l = P_l`, so `enc m x` is the
  multilinear extension of `m` at `(x, x ^ 2, x ^ 4, …)`. This is the encoding of [ACFY24].
* `novelMonomial`: `P_l` is the normalized subspace polynomial `Ŵ_l` of [LCH14] and
  `coeff = 1`, so `enc m x` evaluates `m` in the novel polynomial basis. Used by binary-field
  consumers such as leanVM, with the additive NTT of [LCH14] as encoder.

## Main definitions

* `Whir.ProductEncoding F c ι`: the data `dom`, `factor`, `coeff`, with the degree and
  invertibility conditions as `Prop` fields.
* `Whir.ProductEncoding.pointWeight E y`: the weight of the functional at any point `y : F`,
  with its `O(c)` evaluator.
* `Whir.ProductEncoding.evalAt E m y`: the encoded polynomial of `m` evaluated at `y`.
* `Whir.ProductEncoding.toLaneCode E`: the lane code with column weights `pointWeight (dom x)`.
* `Whir.ProductEncoding.powMonomial`, `powLagrange`, `novelMonomial`: the three instances.

## Main statements

* `Whir.ProductEncoding.range_enc`: the code of a product encoding is the Reed–Solomon code of
  degree `2 ^ c` on its domain.
* `Whir.ProductEncoding.levelWord_mem_code`: every lane of a level word is a Reed–Solomon
  codeword.
* `Whir.ProductEncoding.powMonomial_enc_apply`, `powLagrange_enc_apply`,
  `novelMonomial_enc_apply`: the encoders of the instances in closed form.
* `Whir.ProductEncoding.powLagrange_pointWeight`: for `powLagrange`, the weight at an
  out-of-domain point `ζ` is the power equality weight `EvaluableWeight.powEq ζ`.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Lin, S.-J., Chung, W.-H., and Han, Y. S., *Novel polynomial basis and its application to
    Reed–Solomon erasure codes*][LCH14]
-/

@[expose] public section

namespace Whir

open scoped BigOperators
open Polynomial

variable {F : Type*} [Field F] {c : ℕ} {ι : Type*}

/-- A product encoding of message length `2 ^ c` on the domain `dom`. The codeword of `m` at `x`
is `∑ w, m w * ∏ l, b (w_l) l (dom x)` with `b e l = coeff l e 0 + coeff l e 1 * factor l`.
The evaluator `factor l` computes a polynomial of degree exactly `2 ^ l`, and each `coeff l` is
invertible. -/
structure ProductEncoding (F : Type*) [Field F] (c : ℕ) (ι : Type*) where
  /-- The evaluation domain. -/
  dom : ι ↪ F
  /-- The evaluator of the factor polynomial `P_l`. -/
  factor : Fin c → F → F
  /-- The change of basis from `(1, P_l)` to `(b 0 l, b 1 l)`. -/
  coeff : Fin c → Matrix (Fin 2) (Fin 2) F
  /-- `factor l` evaluates a polynomial of degree exactly `2 ^ l`. -/
  factor_poly : ∀ l : Fin c, ∃ p : F[X], p.natDegree = 2 ^ (l : ℕ) ∧ ∀ x, factor l x = p.eval x
  /-- Each change of basis is invertible. -/
  coeff_det : ∀ l : Fin c, (coeff l).det ≠ 0

namespace ProductEncoding

variable (E : ProductEncoding F c ι)

/-- The factor `b e l y = coeff l e 0 + coeff l e 1 * P_l y` used for bit value `e` at
position `l`. -/
def bitFactor (e : Fin 2) (l : Fin c) (y : F) : F :=
  E.coeff l e 0 + E.coeff l e 1 * E.factor l y

/-- The weight of the functional at a point `y : F`: entry `w` is `∏ l, b (w_l) l y`. Its
multilinear extension at `r` is `∏ l, ((1 - r l) * b 0 l y + r l * b 1 l y)`, which takes
`O(c)` field operations. -/
def pointWeight (y : F) : EvaluableWeight F c where
  table := fun w => ∏ l, E.bitFactor (finFunctionFinEquiv.symm w l) l y
  eval := fun r => ∏ l, ((1 - r l) * E.bitFactor 0 l y + r l * E.bitFactor 1 l y)
  eval_eq := by
    sorry

/-- The encoded polynomial of `m`, evaluated at any point `y : F`. At a point outside the domain
this is the out-of-domain value of the codeword. -/
def evalAt (m : Fin (2 ^ c) → F) (y : F) : F :=
  (E.pointWeight y).inner m

/-- The lane code of a product encoding: the column weight at `x` is the weight at `dom x`. -/
def toLaneCode : LaneCode F c ι :=
  ⟨fun x => E.pointWeight (E.dom x)⟩

/-- The codeword of a product encoding at `x` is the encoded polynomial at `dom x`. -/
theorem toLaneCode_enc_apply (m : Fin (2 ^ c) → F) (x : ι) :
    E.toLaneCode.enc m x = E.evalAt m (E.dom x) := rfl

/-- The encoded polynomial of `m` has degree less than `2 ^ c`. -/
theorem exists_polynomial_evalAt (m : Fin (2 ^ c) → F) :
    ∃ p ∈ Polynomial.degreeLT F (2 ^ c), ∀ y, E.evalAt m y = p.eval y := by
  sorry

/-- The code of a product encoding is the Reed–Solomon code of degree `2 ^ c` on its domain. -/
theorem range_enc :
    LinearMap.range E.toLaneCode.enc = ReedSolomon.code E.dom (2 ^ c) := by
  sorry

/-- Every lane of the level word of a product encoding is a Reed–Solomon codeword. -/
theorem levelWord_mem_code (k : ℕ) (m : Fin (2 ^ (k + c)) → F) (u : Fin (2 ^ k)) :
    (fun x => E.toLaneCode.levelWord k m x u) ∈ ReedSolomon.code E.dom (2 ^ c) := by
  sorry

/-! ## Instances -/

/-- The monomial encoding over the power factors: `P_l = X ^ 2 ^ l` and `coeff = 1`, so
`enc m x = ∑ w, m w * x ^ w`. -/
def powMonomial (dom : ι ↪ F) (c : ℕ) : ProductEncoding F c ι where
  dom := dom
  factor := fun l x => x ^ 2 ^ (l : ℕ)
  coeff := fun _ => 1
  factor_poly := fun l => ⟨X ^ 2 ^ (l : ℕ), by simp, fun x => by simp⟩
  coeff_det := fun _ => by simp

/-- The multilinear encoding over the power factors: `P_l = X ^ 2 ^ l`, `b 0 l = 1 - P_l` and
`b 1 l = P_l`, so `enc m x` is the multilinear extension of `m` at `(x, x ^ 2, x ^ 4, …)`. -/
def powLagrange (dom : ι ↪ F) (c : ℕ) : ProductEncoding F c ι where
  dom := dom
  factor := fun l x => x ^ 2 ^ (l : ℕ)
  coeff := fun _ => !![1, -1; 0, 1]
  factor_poly := fun l => ⟨X ^ 2 ^ (l : ℕ), by simp, fun x => by simp⟩
  coeff_det := fun _ => by simp [Matrix.det_fin_two]

/-- The monomial encoding over the normalized subspace polynomials `Ŵ_l` of the basis `β`:
`P_l = AdditiveNTT.Coset.normalized β l` and `coeff = 1`, so `enc m x` evaluates `m` in the
novel polynomial basis. The independence of `β 0, …, β (c - 1)` makes each `Ŵ_l` a polynomial
of degree exactly `2 ^ l`. -/
def novelMonomial (dom : ι ↪ F) (c : ℕ) (β : ℕ → F) (hβ : AdditiveNTT.Coset.Independent β c) :
    ProductEncoding F c ι where
  dom := dom
  factor := fun l x => AdditiveNTT.Coset.normalized β l x
  coeff := fun _ => 1
  factor_poly := by
    sorry
  coeff_det := fun _ => by simp

/-! ## Read-back of the instances -/

/-- The `powMonomial` codeword at `x` is `∑ w, m w * (dom x) ^ w`. -/
theorem powMonomial_enc_apply (dom : ι ↪ F) (m : Fin (2 ^ c) → F) (x : ι) :
    (powMonomial dom c).toLaneCode.enc m x = ∑ w, m w * dom x ^ (w : ℕ) := by
  sorry

/-- The `powLagrange` codeword at `x` is the multilinear extension of `m` at the power point
`(dom x, (dom x) ^ 2, (dom x) ^ 4, …)`. -/
theorem powLagrange_enc_apply (dom : ι ↪ F) (m : Fin (2 ^ c) → F) (x : ι) :
    (powLagrange dom c).toLaneCode.enc m x = tableEval m (fun l => dom x ^ 2 ^ (l : ℕ)) := by
  sorry

/-- For `powLagrange`, the weight at any point `ζ` is the power equality weight at `ζ`. -/
theorem powLagrange_pointWeight (dom : ι ↪ F) (ζ : F) :
    (powLagrange dom c).pointWeight ζ = EvaluableWeight.powEq ζ := by
  sorry

/-- For `powLagrange`, the out-of-domain value of the codeword of `m` at `ζ` is
`(EvaluableWeight.powEq ζ).inner m`. -/
theorem powLagrange_evalAt (dom : ι ↪ F) (m : Fin (2 ^ c) → F) (ζ : F) :
    (powLagrange dom c).evalAt m ζ = (EvaluableWeight.powEq ζ).inner m := by
  rw [evalAt, powLagrange_pointWeight]

/-- The `novelMonomial` codeword at `x` is the novel-basis polynomial with coefficients `m`
(extended by zero) at `dom x`, as computed by the additive NTT. -/
theorem novelMonomial_enc_apply (dom : ι ↪ F) (β : ℕ → F)
    (hβ : AdditiveNTT.Coset.Independent β c) (m : Fin (2 ^ c) → F) (x : ι) :
    (novelMonomial dom c β hβ).toLaneCode.enc m x =
      AdditiveNTT.Coset.novelEval β c (fun k => if h : k < 2 ^ c then m ⟨k, h⟩ else 0)
        (dom x) := by
  sorry

end ProductEncoding

end Whir
