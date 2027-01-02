/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.QuadEval.PolyEval
public import ArkLib.Commitments.Functional.Hachi.Script

/-!
# The polynomial-level bridge into `QuadEval`, as a native script

The `QuadEval` link of Hachi [NOZ26, §4.2, Figure 3] states its evaluation claim over the
Eq. (12) basis vectors `a` and `b`. An opening claim names a point of a multilinear polynomial
instead. The bridge turns the point `(xl, xh)` into the monomial tensor bases `b = mb(xl)` and
`a = mb(xh)` (`toQuadEvalStatement`). It has no moves: the verifier reinterprets the statement,
and the prover keeps its witness.

## Main definitions

* `quadEvalBridge`: the bridge as a `Choreo.PlainScript` with no moves.

## Main statements

* `quadEvalBridge_perfectlyComplete`: the bridge is perfectly complete from `relPolyEval` to
  `QuadEval`'s input relation `relIn`. This is the output relation of the trace head, so the trace
  head composes with the bridge at this theorem.
* `quadEvalBridge_perfectlyComplete_msgShort`: the same from `relPolyEvalMsgShort` to
  `relInMsgShort`, the message-bounded relations the bounded-`z` reading of `QuadEval` needs.

## Implementation notes

The two statements are those of the legacy `bridgeReduction_perfectCompleteness` and
`bridgeReduction_perfectCompleteness_msgShort`. The pull-back `mem_relIn_of_relPolyEval` of
`QuadEval/PolyEval.lean` is the whole proof. The witness is unchanged by the bridge, so the
message bound of the second statement passes through as it is.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
    Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open WeakBinding
open OracleComp Interactive

section Defs

variable {R : Type} [Field R] [BEq R] [LawfulBEq R] (Φ : CyclotomicModulus R) [IsCyclotomic Φ]
variable {innerRows messageDigits outerRows innerDigits dRows m r : Nat}

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The bridge into `QuadEval`**: a script with no moves that outputs
`toQuadEvalStatement s`, the statement whose evaluation bases are the monomial tensor bases of the
point halves. The prover keeps its witness. -/
def quadEvalBridge :
    Choreo.PlainScript (PolyEvalStatement Φ innerRows messageDigits outerRows innerDigits dRows m r)
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
      ProtocolSpec.done
      (QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
      (QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :=
  protocol
    input s
    output toQuadEvalStatement Φ s

end Defs

section ZModDefs

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {innerRows messageDigits outerRows innerDigits dRows m r : Nat}

omit [NeZero q] in
/-- **Perfect completeness of the bridge.** Every honest run of `quadEvalBridge` accepts, and it
maps a polynomial-level evaluation claim (`relPolyEval`) to a `QuadEval` claim (`relIn`) with the
same witness. The bridge draws no challenge and makes no check, so nothing can fail. -/
theorem quadEvalBridge_perfectlyComplete
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (βSq γ κ : ℕ) :
    Choreo.PerfectlyComplete (quadEvalBridge Φ)
      (plainRel (relPolyEval Φ pp base βSq γ κ))
      (plainRel (relIn Φ pp base βSq γ κ)) := by
  rintro ⟨s, u⟩ w hIn obs hobs
  simp only [Choreo.jointRun, quadEvalBridge, Choreo.jointRunAux_finish,
    mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨rfl, mem_relIn_of_relPolyEval Φ pp base βSq γ κ s w hIn⟩

omit [NeZero q] in
/-- **Perfect completeness of the bridge at the message-bounded relations.** Every honest run of
`quadEvalBridge` accepts, and it maps a message-bounded polynomial-level claim to a
message-bounded `QuadEval` claim with the same witness. -/
theorem quadEvalBridge_perfectlyComplete_msgShort
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows) (base : ZMod q) (βSq γ κ msgBound : ℕ) :
    Choreo.PerfectlyComplete (quadEvalBridge Φ)
      (plainRel (relPolyEvalMsgShort Φ pp base βSq γ κ msgBound))
      (plainRel (relInMsgShort Φ pp base βSq γ κ msgBound)) := by
  rintro ⟨s, u⟩ w hIn obs hobs
  simp only [Choreo.jointRun, quadEvalBridge, Choreo.jointRunAux_finish,
    mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨rfl, mem_relIn_of_relPolyEval Φ pp base βSq γ κ s w hIn.1, hIn.2⟩

end ZModDefs

end ArkLib.Lattices.Ajtai.InnerOuter
