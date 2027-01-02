/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.TraceHead.Relations
public import ArkLib.Commitments.Functional.Hachi.Script

/-!
# Hachi §3.1: the trace head as a native script

The trace head of Hachi [NOZ26, §3.1] turns a scalar evaluation claim into a ring evaluation
claim. The prover sends the evaluation `Y` of the committed ring polynomial at the retained point.
The verifier checks the unnormalized trace equation
`Tr_H(Y · σ₋₁(ψ(xp))) = (d/k) · value` and forwards the commitment and the weak opening to
`relPolyEval` with the claimed value `Y`.

## Main definitions

* `packedMonomialComp`, `honestMessageComp`, `outputComp`: the packed monomial vector, the
  honest ring evaluation and the forwarded statement, computed in `R_q`.
* `checkComp`: the trace check with the computable trace `traceHComp` and the computable
  automorphism `galoisAut`.
* `traceHeadProtocolSpec`: one prover message, a ring element.
* `traceHead`: the trace head as a `Choreo.PlainScript`.

## Main statements

* `packedMonomialComp_eq`, `honestMessageComp_eq`, `outputComp_eq`: the computable forms agree
  with the definitions of `TraceHead/Relations.lean`.
* `checkComp_eq_check`: `checkComp` agrees with the layer-free `check`.
* `traceHead_perfectlyComplete`: the trace head is perfectly complete from `relScalarEval` to
  `relPolyEval`.
* `traceHead_perfectlyComplete_msgShort`: the same with the committer's message bound on both
  sides.

## Implementation notes

`check` (`TraceHead/Relations.lean`) uses the noncomputable `traceH` and `conjAut`. The script
checks `checkComp` instead, so that it runs with `#eval`. The fixed subring `fixedSubring` is
noncomputable, so its ring operations and its `algebraMap` into `R_q` do not compile. The computable
forms therefore work in `R_q` through `Subtype.val`. The statement of completeness still uses
the relations of `TraceHead/Relations.lean`, through `checkComp_eq_check`. The script replaces the
legacy `traceHeadReduction` (`Legacy/TraceHead/Protocol.lean`), and its completeness theorems
replace `traceHeadReduction_perfectCompleteness` and its `_msgShort` variant.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
  Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

open CompPoly ArkLib.Lattices.CyclotomicModulus
open ArkLib.Lattices.Ajtai.InnerOuter ArkLib.Lattices.Ajtai.InnerOuter.WeakBinding
open OracleComp Interactive

namespace ArkLib.Lattices.Hachi.TraceHead

variable {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
variable (α κ : ℕ)
variable {innerRows messageDigits outerRows innerDigits dRows m r : ℕ}
variable (hk : 2 * 2 ^ κ ∣ 2 ^ α)

/-- **The packed monomial vector, computed in `R_q`**: `packedMonomial` with the monomial basis
evaluated at the retained point viewed in `R_q`, so that no arithmetic of the fixed subring is
needed (`packedMonomialComp_eq`). -/
def packedMonomialComp (xp : Vector (fixedSubring (R := ZMod q) α (2 ^ κ)) (α - κ)) :
    Rq (powTwoCyclotomic (R := ZMod q) α) :=
  ∑ j : Fin (2 ^ α / 2 ^ κ),
    (CMlPolynomial.monomialBasis (xp.map Subtype.val)).get
        (finCongr (two_pow_div_two_pow α κ
          (Nat.le_of_succ_le (succ_le_of_two_mul_two_pow_dvd hk))) j) *
      Xpow (powTwoCyclotomic α) (packExp α (2 ^ κ) j.val)

/-- The packed monomial vector computed in `R_q` equals `packedMonomial`: the monomial basis
commutes with the inclusion of the fixed subring (`CMlPolynomial.map_monomialBasis`). -/
theorem packedMonomialComp_eq (xp : Vector (fixedSubring (R := ZMod q) α (2 ^ κ)) (α - κ)) :
    packedMonomialComp α κ hk xp = packedMonomial α κ hk xp := by
  rw [packedMonomialComp, packedMonomial, psi]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [show xp.map Subtype.val = xp.map (fixedSubring (R := ZMod q) α (2 ^ κ)).subtype from rfl,
    ← CMlPolynomial.map_monomialBasis]
  simp only [Vector.get_eq_getElem, Vector.getElem_map, Subring.coe_subtype]

/-- **The honest ring evaluation, computed in `R_q`**: `honestMessage` with the retained point
viewed in `R_q` through `Subtype.val` (`honestMessageComp_eq`). -/
def honestMessageComp (base : ZMod q)
    (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (w : QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :
    Rq (powTwoCyclotomic (R := ZMod q) α) :=
  (extractedPoly (powTwoCyclotomic (R := ZMod q) α) base w).eval
    ((s.xl ++ s.xh).map Subtype.val)

/-- The honest ring evaluation computed in `R_q` equals `honestMessage`. -/
theorem honestMessageComp_eq (base : ZMod q)
    (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (w : QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :
    honestMessageComp α κ base s w = honestMessage α κ base s w :=
  rfl

/-- **The forwarded ring statement, computed in `R_q`**: `TraceHead.output` with the retained
variables viewed in `R_q` through `Subtype.val` (`outputComp_eq`). -/
def outputComp (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (Y : Rq (powTwoCyclotomic (R := ZMod q) α)) :
    PolyEvalStatement (powTwoCyclotomic (R := ZMod q) α)
      innerRows messageDigits outerRows innerDigits dRows m r where
  u := s.u
  xl := s.xl.map Subtype.val
  xh := s.xh.map Subtype.val
  y := Y

/-- The forwarded ring statement computed in `R_q` equals `TraceHead.output`. -/
theorem outputComp_eq (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (Y : Rq (powTwoCyclotomic (R := ZMod q) α)) :
    outputComp α κ s Y = TraceHead.output α κ s Y :=
  rfl

/-- **The computable trace check**: `check` with the trace `traceHComp` and the conjugation
`galoisAut (powTwoCyclotomic α) (conjExp α)` in place of the noncomputable `traceH` and
`conjAut`, and the packed monomial `packedMonomialComp` in place of `packedMonomial`. -/
def checkComp (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (Y : Rq (powTwoCyclotomic (R := ZMod q) α)) : Bool :=
  traceHComp α (2 ^ κ)
      (Y * galoisAut (powTwoCyclotomic α) (conjExp α) (packedMonomialComp α κ hk s.xp)) ==
    (2 ^ α / 2 ^ κ) • (s.value : Rq (powTwoCyclotomic (R := ZMod q) α))

/-- The computable trace check agrees with `check` (`traceHComp_eq`, `packedMonomialComp_eq`). -/
theorem checkComp_eq_check
    (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (Y : Rq (powTwoCyclotomic (R := ZMod q) α)) :
    checkComp α κ hk s Y = check α κ hk s Y := by
  rw [checkComp, check, traceHComp_eq, packedMonomialComp_eq]
  rfl

/-- **The protocol spec of the trace head**: one prover message, a ring element of
`R_q = Z_q[X]/(X^{2^α} + 1)`. -/
abbrev traceHeadProtocolSpec : ProtocolSpec :=
  ProtocolSpec.message (Rq (powTwoCyclotomic (R := ZMod q) α)) fun _ => ProtocolSpec.done

open scoped Interactive.Choreo.ProtocolNotation in
/-- **The trace head**: the prover sends the ring evaluation
`Y := honestMessageComp base s w`, the verifier runs the computable trace check `checkComp`, and
the script outputs the ring-level statement `outputComp s Y`. The prover keeps its weak opening. -/
def traceHead (base : ZMod q) :
    Choreo.PlainScript (Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
      (PolyEvalStatement (powTwoCyclotomic (R := ZMod q) α)
        innerRows messageDigits outerRows innerDigits dRows m r)
      (traceHeadProtocolSpec (q := q) α)
      (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
        innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
      (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
        innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :=
  protocol
    input s, witness w
    prover sends Y : Rq (powTwoCyclotomic (R := ZMod q) α) := honestMessageComp α κ base s w
    verifier checks "trace" : checkComp α κ hk s Y = true
    output outputComp α κ s Y

variable (h2 : (2 : ZMod q) ≠ 0)

/-- **Perfect completeness of the trace head.** From a valid scalar claim, every honest run
accepts: the honest ring evaluation passes the trace check (`check_honestMessage`), and the
forwarded claim lies in `relPolyEval` (`output_mem_relPolyEval_of_mem_relScalarEval`). -/
theorem traceHead_perfectlyComplete
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound : ℕ) :
    Choreo.PerfectlyComplete (traceHead α κ hk base)
      (plainRel (relScalarEval α κ hk h2 pp base βSq γ bound))
      (plainRel (relPolyEval (powTwoCyclotomic (R := ZMod q) α) pp base βSq γ bound)) := by
  rintro ⟨s, u⟩ w hIn obs hobs
  have hc : checkComp α κ hk s (honestMessageComp α κ base s w) = true := by
    rw [checkComp_eq_check, honestMessageComp_eq]
    exact check_honestMessage α κ hk h2 pp base βSq γ bound s w hIn
  simp only [Choreo.jointRun, traceHead, Choreo.jointRunAux, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, mem_support_pure_iff] at hobs
  subst hobs
  exact ⟨by simp [hc],
    output_mem_relPolyEval_of_mem_relScalarEval α κ hk h2 pp base βSq γ bound s w hIn⟩

/-- **Perfect completeness of the trace head with the message bound.** The committer's message
bound passes through unchanged, so the trace head maps `relScalarEvalMsgShort` into
`relPolyEvalMsgShort`, the input relation of the bridge into `QuadEval`. -/
theorem traceHead_perfectlyComplete_msgShort
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound msgBound : ℕ) :
    Choreo.PerfectlyComplete (traceHead α κ hk base)
      (plainRel (relScalarEvalMsgShort α κ hk h2 pp base βSq γ bound msgBound))
      (plainRel (relPolyEvalMsgShort (powTwoCyclotomic (R := ZMod q) α) pp base βSq γ bound
        msgBound)) := by
  rintro ⟨s, u⟩ w hIn obs hobs
  obtain ⟨hv, hres⟩ := traceHead_perfectlyComplete α κ hk h2 pp base βSq γ bound (s, u) w hIn.1
    obs hobs
  exact ⟨hv, hres, by
    simp only [Choreo.jointRun, traceHead, Choreo.jointRunAux, Choreo.liftUnif_pure, pure_bind,
      simulateQ_pure, mem_support_pure_iff] at hobs
    subst hobs
    exact hIn.2⟩

end ArkLib.Lattices.Hachi.TraceHead
