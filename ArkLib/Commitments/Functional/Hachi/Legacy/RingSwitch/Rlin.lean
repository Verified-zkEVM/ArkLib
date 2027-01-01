/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann
-/
module

public import ArkLib.Commitments.Functional.Hachi.RingSwitch.RlinRelations
public import ArkLib.Commitments.Functional.Hachi.Legacy.QuadEval.Reduction
public import ArkLib.ProofSystem.Component.ReduceClaim
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.Escape
public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic

/-!
  # Eq. (20) → `R^lin` adapter (Hachi §4.3 entry)

  Hachi §4.3 proves knowledge of a short solution of an **unstructured linear relation**

  `R^lin := {(z, (M, y)) : M z = y ∧ ‖z‖∞ ≤ bound}`   ([NOZ26] §4.3, `R^lin_{q,d,n,μ,b}`)

  and Eq. (20) — the output of the `QuadEval` reduction — *is* such an instance: stacking the
  response `ζ := (ŵ, flatten t̂, ẑ)` as one column and the five verification rows as one block
  matrix (`c := (chalᵢ).val`, `z := J ẑ`):

  ```
             ŵ (cW)               flatten t̂ (cT)      ẑ (cZ)                 rhs
  c1   [ D                    |  0                 |  0              ]   =    v
  c2   [ 0                    |  B                 |  0              ]   =    u
  c3   [ (G_{2^r})ᵀ b   row   |  0                 |  0              ]   =    y
  c4   [ (G_{2^r})ᵀ c   row   |  0                 | −(G_{2^m}J)ᵀ a  ]   =    0
  c5   [ 0                    |  (cᵀ ⊗ G_{n_A})    | −(A J)          ]   =    0
  ```

  Rows c3/c4 use `dot u (G *ᵥ x) = dot (Gᵀ *ᵥ u) x` (`dot_matVecMul_transpose`, from
  `splitForm_transpose`) to move the public gadget onto the coefficient side; the `ẑ`-columns of
  c4/c5 fold `G_{2^m}·J`, `A·J` via `matVecMul_matMul`; the c5 middle block `(cᵀ ⊗ G_{n_A})` is
  the explicit matrix `tensorGMatrix` whose action on `flatten t̂` reproduces `tensorG`. (c6, the
  `S_b` range checks, becomes the single `‖ζ‖∞ ≤ bound` conjunct, equivalent by
  `vecLInftyNorm_append`.) This file is the zero-round `ReduceClaim` bridge realizing that
  reading — **statement reshaping only**: no soundness error, CWSS for any structure, pure
  verifier — assembled from `ReduceClaim.verifier_coordinateWiseSpecialSoundWith`.

  The substance is the block-row equivalence `rlin_iff_relOut` (`M ζ = y ∧ ‖ζ‖∞ ≤ γ`, at the
  assembled statement, ⟺ the Eq. (20) relation `relOut` at the un-stacked response), proved via
  the linear part `rlin_linear_iff` (c1–c5) and the norm part `rlin_norm_iff` (c6). Both
  directions are established: the CWSS pull-back `mem_relOut_of_relRlin` (the bridge's `hRel`)
  and — guarding against a vacuous encoding — the completeness direction
  `mem_relRlin_of_relOut`.

  Seam discipline: this file's `relIn` **is** `QuadEval`'s `relOut` (the Eq. (20) relation), and
  its `relOut` `relRlin` is definitionally the next link's (`RingSwitch/Reduction.lean`) `relIn`.
  The adapter is pure statement reshaping, so it carries no escape event of its own; the
  weak-binding escape enters one link later, in the lift.

  The statement, the stacking maps, the block matrix and the block-row equivalence are in
  `RingSwitch/RlinRelations.lean`, which does not depend on the oracle-reduction layer. This file
  holds the protocol-side pieces: `rlinVerifierPureForm` and `rlinPackage`.

  ## References

  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open WeakBinding
open OracleComp OracleSpec ProtocolSpec CoordinateWise

section Rlin

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {innerRows messageDigits outerRows innerDigits dRows zDigits m r : Nat}
variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}

/-! ## The package -/

/-- **The `R^lin` adapter verifier's purity as data** (`Verifier.PureForm`): the verdict is
`rlinStmt`, read off the zero-round `ReduceClaim` head, so `verify_eq` is `rfl`.

The package carries this instead of a `Verifier.IsPure` instance, because the composed chain must
*run* this verdict at the seam and reading it off the `IsPure` existential would cost
`Classical.choice`. -/
def rlinVerifierPureForm
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (ω γ : ℕ) :
    (ReduceClaim.verifier oSpec (rlinStmt (zDigits := zDigits) Φ pp base ω γ)).PureForm where
  verify := fun stmt _ => rlinStmt (zDigits := zDigits) Φ pp base ω γ stmt
  verify_eq := fun _ _ => rfl

/-- **The `R^lin` adapter as a (plain) `CWSSPackage`** (Hachi [NOZ26] §4.3 entry): the
zero-round `ReduceClaim` head `rlinStmt` with the empty challenge structure, reducing `relOut` to
`relRlin`. Pure statement reshaping with no cryptographic content, hence escape-free. Assembled
from `ReduceClaim.verifier_coordinateWiseSpecialSoundWith` at the block-row pull-back
`mem_relOut_of_relRlin`. -/
def rlinPackage (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (ω γ : ℕ) :
    CWSSPackage init impl
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
          dRows ×
        CarrierCom Φ dRows × (Fin (2 ^ r) → ShortChallenge Φ ω))
      (QuadEvalResponse Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits zDigits)
      (RlinStatement Φ (rlinRows innerRows outerRows dRows)
        (rlinCols innerRows messageDigits innerDigits zDigits m r))
      (PolyVec (Rq Φ) (rlinCols innerRows messageDigits innerDigits zDigits m r))
      (!p[] : ProtocolSpec 0) where
  verifier := ReduceClaim.verifier oSpec (rlinStmt (zDigits := zDigits) Φ pp base ω γ)
  struct := BlockCWSSStructure.ofIsEmpty
  relIn := relOut (zDigits := zDigits) Φ pp base ω γ
  relOut := relRlin Φ
  isPure := rlinVerifierPureForm Φ pp base ω γ
  extractor := ReduceClaim.treeExtractor (fun _ w => unstack Φ w) BlockCWSSStructure.ofIsEmpty
  isCWSS := ReduceClaim.verifier_coordinateWiseSpecialSoundWith
    (relIn := relOut (zDigits := zDigits) Φ pp base ω γ)
    (relOut := relRlin Φ)
    (mapWitInv := fun _ w => unstack Φ w) (D := BlockCWSSStructure.ofIsEmpty)
    (fun X w h => mem_relOut_of_relRlin Φ pp base ω γ X w h)

end Rlin

end ArkLib.Lattices.Ajtai.InnerOuter
