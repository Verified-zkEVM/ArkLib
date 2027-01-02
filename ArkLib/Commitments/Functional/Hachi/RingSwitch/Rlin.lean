/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Pablo Martín Vinuelas, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.RingSwitch.RlinRelations
public import ArkLib.Commitments.Functional.Hachi.Script

/-!
# The `R^lin` adapter as a native script

Hachi [NOZ26, §4.3] reads the Eq. (20) claim of `QuadEval` as one unstructured linear claim
`R^lin`: a block matrix `M`, a right-hand side `y` and a bound, with the stacked response
`ζ = (ŵ, t̂, ẑ)` as witness. This file states that reading as a plain script with no moves. The
verifier outputs `rlinStmt X`, and the prover's final state is `stack w`.

## Main definitions

* `rlin`: the adapter as a `Choreo.PlainScript` with no moves.

## Main statements

* `rlin_perfectlyComplete`: the adapter is perfectly complete from `relOut` to the honest seam
  `relRlinImage`, with no hypothesis.
* `rlin_perfectlyComplete_relRlin`: the same, into the soundness relation `relRlin`.

## Implementation notes

The honest seam `relRlinImage` is the image of `relOut` under the adapter's two maps. It keeps the
Eq. (20) provenance that the lift needs: the public bound is `γ` and the stacked witness is
short. `mem_relRlin_of_mem_relRlinImage` coarsens it to `relRlin`.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open WeakBinding
open OracleComp Interactive

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {innerRows messageDigits outerRows innerDigits dRows zDigits m r : Nat}

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The `R^lin` adapter as a native script.** It has no moves: the
verifier outputs the linear statement `rlinStmt X`, and the prover stacks its response into the
linear witness `stack w`. -/
def rlin
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (ω γ : ℕ) :
    Choreo.PlainScript
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows ×
        CarrierCom Φ dRows × (Fin (2 ^ r) → ShortChallenge Φ ω))
      (RlinStatement Φ (rlinRows innerRows outerRows dRows)
        (rlinCols innerRows messageDigits innerDigits zDigits m r))
      ProtocolSpec.done
      (QuadEvalResponse Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits zDigits)
      (ArkLib.Lattices.PolyVec (Rq Φ) (rlinCols innerRows messageDigits innerDigits zDigits m r)) :=
  protocol
    input X, witness w
    output rlinStmt (zDigits := zDigits) Φ pp base ω γ X, witness stack Φ w

omit [NeZero q] in
/-- **Perfect completeness of the `R^lin` adapter, into the honest seam.** Every honest run
accepts, and its output is the image of its input under the adapter's maps, which is the
defining property of `relRlinImage`. -/
theorem rlin_perfectlyComplete
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (ω γ : ℕ) :
    Choreo.PerfectlyComplete (rlin (zDigits := zDigits) Φ pp base ω γ)
      (plainRel (relOut (zDigits := zDigits) Φ pp base ω γ))
      (plainRel (relRlinImage (zDigits := zDigits) Φ pp base ω γ)) := by
  rintro ⟨X, u⟩ w hIn obs hobs
  simp only [Choreo.jointRun, rlin, Choreo.jointRunAux_proverUpdate, Choreo.liftUnif_pure,
    pure_bind, Choreo.jointRunAux_finish, mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨rfl, X, w, hIn, rfl⟩

omit [NeZero q] in
/-- **Perfect completeness of the `R^lin` adapter, into `relRlin`.** It coarsens
`rlin_perfectlyComplete` along `relRlinImage ⊆ relRlin`. -/
theorem rlin_perfectlyComplete_relRlin
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (ω γ : ℕ) :
    Choreo.PerfectlyComplete (rlin (zDigits := zDigits) Φ pp base ω γ)
      (plainRel (relOut (zDigits := zDigits) Φ pp base ω γ)) (plainRel (relRlin Φ)) := by
  intro stmt w hIn obs hobs
  obtain ⟨hv, hout⟩ := rlin_perfectlyComplete Φ pp base ω γ stmt w hIn obs hobs
  exact ⟨hv, mem_relRlin_of_mem_relRlinImage Φ pp base ω γ hout⟩

end ArkLib.Lattices.Ajtai.InnerOuter
