/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.QuadEval.Relations
public import ArkLib.Commitments.Functional.Hachi.EvalSplit

/-!
  # The polynomial-level statement and relation of Hachi's evaluation argument

  `QuadEval` states its evaluation claim over opaque Eq. (12) basis vectors `avec`/`bvec`.
  `EvalSplit.lean` proves that a multilinear evaluation factors as the split bilinear form of a
  reshaped coefficient matrix against the monomial tensor bases. This file states the claim at the
  polynomial level and relates the two: a `CMlPolynomial`-level statement (`PolyEvalStatement`)
  becomes a `QuadEvalStatement` by taking the Eq. (12) bases to be the monomial tensor bases
  `mb(xl)` / `mb(xh)` of the low/high halves of the evaluation point (`toQuadEvalStatement`), and
  the polynomial-level relation `relPolyEval` is exactly the pull-back of `QuadEval`'s `relIn`.
  The zero-round bridge protocol that realizes this reinterpretation is in `QuadEval/Bridge.lean`.

  ## Main definitions

  * `PolyEvalStatement`: the polynomial-level statement — outer commitment `u`, split evaluation
    point `(xl, xh)`, and claimed value `y` (the key `(A, B, D)` is the relations' `pp`
    parameter, not statement data).
  * `toQuadEvalStatement`: the reinterpretation, with `bvec := mb(xl)` and `avec := mb(xh)`.
  * `extractedPoly`: the polynomial read back from a weak opening's Eq. (15) derived-message
    matrix via `Hachi.toPolynomial`.
  * `relPolyEval`: a weak `VerifiedOpening` whose extracted polynomial evaluates to `y` at
    `xl ++ xh`.
  * `relPolyEvalMsgShort`: `relPolyEval` plus the honest committer's message `ℓ∞` bound.

  ## Main statements

  * `extractedPoly_honestOpening`: the honest opening of a reshaped polynomial extracts to it.
  * `mem_relPolyEval_of_relIn`, `mem_relIn_of_relPolyEval`: `relPolyEval` at `s` is `relIn` at
    `toQuadEvalStatement Φ s`, via `splitForm_monomialBasis_eq_eval`.
  * `relPolyEvalMsgShort_subset_relPolyEval`: the forgetful inclusion.

  ## Implementation notes

  The paper's `bᵀ = (x₁^{i₁}⋯x_r^{i_r})ᵢ` ranges over the **first** `r` variables and indexes the
  matrix **rows**; `aᵀ` over the **last** `m` variables indexes the columns. Hence
  `bvec := mb(xl)` and `avec := mb(xh)` is the faithful instantiation, and `evalConsistency`
  (`splitForm M b a`, argument order load-bearing) matches `splitForm_monomialBasis_eq_eval` on
  the nose.

  These declarations were split out of `QuadEval/Bridge.lean` with unchanged names and statements,
  so that they do not depend on the legacy protocol layer.

  ## References

  * [Nguyen, N. K., and Seiler, G., *Greyhound: Fast Polynomial Commitments from Lattices*][NS24]
  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open WeakBinding

/-! ## The polynomial-level statement and its reinterpretation (any coefficient field `R`) -/

section Defs

variable {R : Type} [Field R] [BEq R] [LawfulBEq R] (Φ : CyclotomicModulus R) [IsCyclotomic Φ]
variable {innerRows messageDigits outerRows innerDigits dRows m r : Nat}
/-- Input statement of the composed Hachi evaluation protocol at the polynomial level (Hachi
§4.2/Figure 3, `Rq`-level): the outer commitment `u`, the evaluation point *split as a pair*
`(xl, xh)` (low/first `r` variables and high/last `m` variables — storing the split avoids
`take`/`drop` casts; `xl ++ xh` recovers the paper's point), and the claimed evaluation
`y = f(xl ++ xh)`. As at the `QuadEval` level, the public parameters `(A, B, D)` are the fixed
commitment key — a parameter of the relations, not statement data. -/
structure PolyEvalStatement (Φ : CyclotomicModulus R)
    (innerRows messageDigits outerRows innerDigits dRows m r : Nat) where
  /-- The outer commitment `u`. -/
  u : Commitment Φ outerRows
  /-- The outer/low point half `x₁ … x_r` (the first `r` variables; the matrix-row / `b` split). -/
  xl : Vector (Rq Φ) r
  /-- The inner/high point half `x_{r+1} … x_l` (the last `m` variables; the column / `a` split). -/
  xh : Vector (Rq Φ) m
  /-- The claimed evaluation `y = f(xl ++ xh)`. -/
  y : Rq Φ

/-- Reinterpret the polynomial-level statement as a `QuadEvalStatement` by taking the two Hachi
Eq. (12) evaluation bases to be the monomial tensor bases of the point halves:
`bᵀ := mb(xl)` (outer, over the first `r` variables, indexing rows) and `aᵀ := mb(xh)` (inner, over
the last `m` variables, indexing columns). `.get : Fin (2^·) → Rq Φ` is definitionally the
`PolyVec` the `QuadEvalStatement` fields expect. -/
def toQuadEvalStatement
    (s : PolyEvalStatement Φ innerRows messageDigits outerRows innerDigits dRows m r) :
    QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows where
  u := s.u
  avec := (CMlPolynomial.monomialBasis s.xh).get
  bvec := (CMlPolynomial.monomialBasis s.xl).get
  y := s.y

end Defs

/-! ## The polynomial-level relation and the pull-back (over `ZMod q`) -/

section ZModDefs

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {innerRows messageDigits outerRows innerDigits dRows m r : Nat}
/-- The polynomial extracted from a weak opening: the inverse reshape (`Hachi.toPolynomial`) of the
Eq. (15) derived-message matrix `M`. The reshape is a bijection
(`Hachi.toMatrix_toPolynomial`), so the polynomial reading stays interchangeable with the matrix
reading. -/
def extractedPoly (base : ZMod q)
    (o : Opening Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :
    CMlPolynomial (Rq Φ) (r + m) :=
  Hachi.toPolynomial (derivedMsgMatrix Φ base o)

omit [NeZero q] in
/-- The polynomial extracted from an honest opening of a reshaped polynomial is that polynomial,
for a lawful message decomposition. -/
theorem extractedPoly_honestOpening (base : ZMod q)
    (decomp : Decomposition Φ (2 ^ m) messageDigits innerRows innerDigits)
    (hMessageDecomp : IsLawfulGadgetDecomposition Φ base decomp.message)
    (pp : PublicParams Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits)
    (F : CMlPolynomial (Rq Φ) (r + m)) :
    extractedPoly Φ base (honestOpening Φ decomp pp (Hachi.toMatrix F)) = F := by
  have hM : derivedMsgMatrix Φ base (honestOpening Φ decomp pp (Hachi.toMatrix F)) =
      Hachi.toMatrix F := by
    funext i k
    exact congrFun (generateDecomps_derivedMessage Φ base decomp hMessageDecomp pp
      (Hachi.toMatrix F) i) k
  rw [extractedPoly, hM, Hachi.toPolynomial_toMatrix]

/-- **`relPolyEval` — the polynomial-level input relation** of the composed Hachi evaluation
protocol: a weak `VerifiedOpening` for `u` under the fixed key `pp` whose *extracted polynomial*
evaluates to `y` at `xl ++ xh`. It pulls back `QuadEval`'s ordinary `relIn` (whose second
conjunct is the matrix-level `evalConsistency`) through `toQuadEvalStatement`; this is the
interface into a `CMlPolynomial`-level functional commitment. -/
def relPolyEval
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (βSq γ κ : ℕ) :
    Set (PolyEvalStatement Φ innerRows messageDigits outerRows innerDigits dRows m r ×
         QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :=
  { p |
    VerifiedOpening Φ base βSq γ κ pp.toPublicParams p.1.u p.2 ∧
    CMlPolynomial.eval (extractedPoly Φ base p.2) (p.1.xl ++ p.1.xh) = p.1.y }

omit [NeZero q] in
/-- **Pull-back lemma** (the `hRel` for the bridge's CWSS): a `QuadEvalWitness` accepted by
`QuadEval`'s `relIn` at the reinterpreted statement `toQuadEvalStatement Φ s` is accepted by
`relPolyEval` at the polynomial-level statement `s`. The proof converts the matrix-level
`evalConsistency`
(`splitForm (derivedMsgMatrix …) (mb xl) (mb xh) = y`) to the `CMlPolynomial.eval` claim via
`Hachi.splitForm_monomialBasis_eq_eval`. -/
theorem mem_relPolyEval_of_relIn
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (βSq γ κ : ℕ)
    (s : PolyEvalStatement Φ innerRows messageDigits outerRows innerDigits dRows m r)
    (w : QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (h : (toQuadEvalStatement Φ s, w) ∈ relIn Φ pp base βSq γ κ) :
    (s, w) ∈ relPolyEval Φ pp base βSq γ κ := by
  obtain ⟨hvo, hec⟩ := h
  refine ⟨hvo, ?_⟩
  change CMlPolynomial.eval (Hachi.toPolynomial (derivedMsgMatrix Φ base w)) (s.xl ++ s.xh)
    = s.y
  rw [← Hachi.splitForm_monomialBasis_eq_eval (derivedMsgMatrix Φ base w) s.xl s.xh]
  exact hec

/-! ## The push-forward: the honest direction -/

omit [NeZero q] in
/-- **Push-forward lemma** (the honest direction, converse of `mem_relPolyEval_of_relIn`): a weak
opening whose *extracted polynomial* evaluates to `y` at `xl ++ xh` is, at the reinterpreted
statement `toQuadEvalStatement Φ s`, eval-consistent in the matrix sense of `QuadEval`'s `relIn`.

Same one rewrite as the pull-back, run the other way: `Hachi.splitForm_monomialBasis_eq_eval`
identifies `CMlPolynomial.eval (toPolynomial M) (xl ++ xh)` with
`splitForm M (mb xl) (mb xh)`, and the `VerifiedOpening` conjunct is literally shared (the
reinterpretation leaves `u` alone). Together with `mem_relPolyEval_of_relIn` this makes
`relPolyEval` *exactly* the pull-back of `relIn`, which is what the bridge's completeness needs. -/
theorem mem_relIn_of_relPolyEval
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (βSq γ κ : ℕ)
    (s : PolyEvalStatement Φ innerRows messageDigits outerRows innerDigits dRows m r)
    (w : QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (h : (s, w) ∈ relPolyEval Φ pp base βSq γ κ) :
    (toQuadEvalStatement Φ s, w) ∈ relIn Φ pp base βSq γ κ := by
  obtain ⟨hvo, hev⟩ := h
  refine ⟨hvo, ?_⟩
  change splitForm (derivedMsgMatrix Φ base w) (CMlPolynomial.monomialBasis s.xl).get
    (CMlPolynomial.monomialBasis s.xh).get = s.y
  rw [Hachi.splitForm_monomialBasis_eq_eval]
  exact hev

/-! ## The message-bounded seam, for the bounded-`z` reading of `QuadEval`

`QuadEval`'s bounded-`z` completeness runs from `relInMsgShort` — `relIn` plus an `ℓ∞` bound on
the honest committer's message decomposition, which is what makes the folded witness
`z = Σᵢ cᵢ sᵢ` short and hence `τ`-digit reconstructible (see `relInMsgShort`). The bridge has to
carry that conjunct across, so the polynomial-level relation gets the same strengthening. The
witness type is unchanged by the bridge, so the conjunct passes through literally and the
strengthened equivalence is the old one plus `Iff.rfl` on the new part. -/

/-- **`relPolyEval` with the honest committer's message decomposition pinned `ℓ∞`-short** — the
polynomial-level counterpart of `relInMsgShort`, and the input relation of the bounded-`z` honest
chain. `relPolyEvalMsgShort_subset_relPolyEval` is the forgetful inclusion; the soundness-side
`relPolyEval` is untouched. -/
def relPolyEvalMsgShort
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (βSq γ κ msgBound : ℕ) :
    Set (PolyEvalStatement Φ innerRows messageDigits outerRows innerDigits dRows m r ×
         QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :=
  { p | p ∈ relPolyEval Φ pp base βSq γ κ ∧
      ∀ i, vecLInftyNorm Φ (p.2.message i) ≤ msgBound }

omit [NeZero q] in
/-- **The forgetful inclusion `relPolyEvalMsgShort ⊆ relPolyEval`.** -/
theorem relPolyEvalMsgShort_subset_relPolyEval
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (βSq γ κ msgBound : ℕ) :
    relPolyEvalMsgShort Φ pp base βSq γ κ msgBound ⊆ relPolyEval Φ pp base βSq γ κ :=
  fun _ h => h.1

end ZModDefs

end ArkLib.Lattices.Ajtai.InnerOuter
