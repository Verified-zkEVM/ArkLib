/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/
module

public import ArkLib.Commitments.Functional.Hachi.TraceHead.Coordinates
public import ArkLib.ProofSystem.RingSwitching.Packing.CheckedObservation
public import ArkLib.Commitments.Functional.Hachi.QuadEval.PolyEval

/-!
# Hachi §3.1: statement, check and relations of the scalar-to-ring trace head

The input polynomial is the coefficientwise decoding of the weak opening of the committed ring
polynomial. The sole message of the trace head is the latter's evaluation at the retained point.
The verifier checks the unnormalized trace equation and forwards the same commitment and weak
opening to `relPolyEval`. This file holds the protocol-free parts of that link: the statement, the
check, the output map, the relations, the honest message and the lemmas relating them. The
legacy-layer protocol is in `Legacy/TraceHead/Protocol.lean`, and the native script in
`TraceHead/Protocol.lean`.

## Main definitions

* `Statement`: a scalar query with retained variables split into low/high blocks, followed by the
  packed suffix.
* `output`: the ring-level statement, which drops the suffix and forwards the sent value.
* `packedMonomial`, `check`: the packed monomial vector and the scaled trace equality.
* `relScalarEval`, `relScalarEvalMsgShort`: the input relation (a norm-conditioned weak opening
  whose coefficientwise decoding has the claimed scalar evaluation) and its strengthening by the
  committer's message bound.
* `honestMessage`, `observation`: the honest message and the checked observation of the link.

## Main statements

* `check_honestMessage`: the honest message passes the check.
* `output_mem_relPolyEval_of_mem_relScalarEval`: the output of an honest input lies in
  `relPolyEval`.
* `mem_relScalarEval_of_output`: the converse, the extraction direction.

## Implementation notes

`check` is stated with the noncomputable `traceH`, so the file is a `noncomputable section`, as
its source was. The computable `traceHComp` agrees with `traceH` (`traceHComp_eq`).

These declarations were split out of the legacy `TraceHead/Protocol.lean` and
`TraceHead/Completeness.lean` with unchanged names and statements, so that they do not depend on
the legacy protocol layer. The native script checks the computable form `checkComp` of `check`.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
  Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

open CompPoly ArkLib.Lattices.CyclotomicModulus
open ArkLib.Lattices.Ajtai.InnerOuter ArkLib.Lattices.Ajtai.InnerOuter.WeakBinding

namespace ArkLib.Lattices.Hachi.TraceHead

noncomputable section

variable {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
variable (α κ : ℕ)
variable {innerRows messageDigits outerRows innerDigits dRows m r : ℕ}
/--
A scalar query with retained variables split into low/high blocks, followed by the packed
suffix.
-/
structure Statement (q : ℕ) [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
    (α κ innerRows messageDigits outerRows innerDigits dRows m r : ℕ) where
  /-- The outer commitment used by the ring-level opening protocol. -/
  u : Commitment (powTwoCyclotomic (R := ZMod q) α) outerRows
  /-- The first retained variables, indexing matrix rows downstream. -/
  xl : Vector (fixedSubring (R := ZMod q) α (2 ^ κ)) r
  /-- The remaining retained variables, indexing matrix columns downstream. -/
  xh : Vector (fixedSubring (R := ZMod q) α (2 ^ κ)) m
  /-- The final variables, whose monomial coefficients are packed. -/
  xp : Vector (fixedSubring (R := ZMod q) α (2 ^ κ)) (α - κ)
  /-- The claimed scalar evaluation. -/
  value : fixedSubring (R := ZMod q) α (2 ^ κ)

/-- The ring-level statement drops the suffix and forwards the sent value. -/
def output (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (Y : Rq (powTwoCyclotomic (R := ZMod q) α)) :
    PolyEvalStatement (powTwoCyclotomic (R := ZMod q) α)
      innerRows messageDigits outerRows innerDigits dRows m r where
  u := s.u
  xl := s.xl.map (algebraMap _ _)
  xh := s.xh.map (algebraMap _ _)
  y := Y

variable (hk : 2 * 2 ^ κ ∣ 2 ^ α)

/-- The packed monomial vector computed by `psi`. -/
def packedMonomial (xp : Vector (fixedSubring (R := ZMod q) α (2 ^ κ)) (α - κ)) :
    Rq (powTwoCyclotomic (R := ZMod q) α) :=
  psi α (2 ^ κ) (fun j => (CMlPolynomial.monomialBasis xp).get
    (finCongr (two_pow_div_two_pow α κ
      (Nat.le_of_succ_le (succ_le_of_two_mul_two_pow_dvd hk))) j))

/-- The scaled trace equality checked in the quotient ring. -/
def check (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (Y : Rq (powTwoCyclotomic (R := ZMod q) α)) : Bool :=
  traceH α (2 ^ κ) (Y * conjAut α (packedMonomial α κ hk s.xp)) ==
    (2 ^ α / 2 ^ κ) • (s.value : Rq (powTwoCyclotomic (R := ZMod q) α))

variable (h2 : (2 : ZMod q) ≠ 0)

/--
A norm-conditioned weak opening of the commitment whose coefficientwise decoding has the
claimed scalar evaluation.
-/
def relScalarEval
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound : ℕ) :
    Set (Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r ×
      QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
        innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :=
  {p | VerifiedOpening (powTwoCyclotomic (R := ZMod q) α) base βSq γ bound
      pp.toPublicParams p.1.u p.2 ∧
    (unpackCoefficients (coefficientEquiv q α κ h2 hk)
      (extractedPoly (powTwoCyclotomic (R := ZMod q) α) base p.2)).eval
        ((p.1.xl ++ p.1.xh) ++ p.1.xp) = p.1.value}

/-- Evaluate the ring polynomial extracted from the weak opening at the retained point. -/
def honestMessage (base : ZMod q)
    (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (w : QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :
    Rq (powTwoCyclotomic (R := ZMod q) α) :=
  (extractedPoly (powTwoCyclotomic (R := ZMod q) α) base w).eval
    ((s.xl ++ s.xh).map (algebraMap _ _))

/--
Checked observation of the ring evaluation, using the coefficient packing equivalence and
preserving the weak-opening witness.
-/
def observation (base : ZMod q) : RingSwitching.Packing.CheckedObservation
    (Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (Rq (powTwoCyclotomic (R := ZMod q) α)) (fixedSubring (R := ZMod q) α (2 ^ κ)) where
  witnessEquiv := Equiv.refl _
  honestMsg := honestMessage α κ base
  scalarEval s w :=
    (unpackCoefficients (coefficientEquiv q α κ h2 hk)
      (extractedPoly (powTwoCyclotomic (R := ZMod q) α) base w)).eval
        ((s.xl ++ s.xh) ++ s.xp)
  observe s Y := ∑ j, (coefficientEquiv q α κ h2 hk).symm Y j *
    (CMlPolynomial.monomialBasis s.xp).get j
  eval_eq_observe s w := unpackCoefficients_eval (coefficientEquiv q α κ h2 hk)
    (extractedPoly (powTwoCyclotomic (R := ZMod q) α) base w) (s.xl ++ s.xh) s.xp

/--
The input relation is the conjunction of the weak-opening predicate and the scalar observation
equation.
-/
theorem mem_relScalarEval_iff_observation
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound : ℕ)
    (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (w : QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :
    (s, w) ∈ relScalarEval α κ hk h2 pp base βSq γ bound ↔
      VerifiedOpening (powTwoCyclotomic (R := ZMod q) α) base βSq γ bound
        pp.toPublicParams s.u w ∧
          s.value = (observation α κ hk h2 base).scalarEval s w := by
  exact and_congr_right fun _ => eq_comm

/-- The scaled-trace guard is equivalent to the observation equality for every sent ring value. -/
theorem check_iff_observation (base : ZMod q)
    (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (Y : Rq (powTwoCyclotomic (R := ZMod q) α)) :
    check α κ hk s Y = true ↔ s.value = (observation α κ hk h2 base).observe s Y := by
  have h := traceH_coefficientEquiv_eq_iff q α κ h2 hk
    ((coefficientEquiv q α κ h2 hk).symm Y) (CMlPolynomial.monomialBasis s.xp).get s.value
  rw [LinearEquiv.apply_symm_apply] at h
  rw [check, beq_iff_eq]
  change traceH α (2 ^ κ) (Y * conjAut α
      (coefficientEquiv q α κ h2 hk (CMlPolynomial.monomialBasis s.xp).get)) =
    (2 ^ α / 2 ^ κ) • (s.value : Rq (powTwoCyclotomic α)) ↔ _
  rw [h]
  exact eq_comm

/-- The existing output relation fixes the honest ring value and keeps the original opening. -/
theorem output_mem_relPolyEval_iff
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound : ℕ)
    (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (Y : Rq (powTwoCyclotomic (R := ZMod q) α))
    (w : QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :
    (output α κ s Y, w) ∈
      relPolyEval (powTwoCyclotomic (R := ZMod q) α) pp base βSq γ bound ↔
      VerifiedOpening (powTwoCyclotomic (R := ZMod q) α) base βSq γ bound
        pp.toPublicParams s.u w ∧
          Y = (observation α κ hk h2 base).honestMsg s w := by
  change (_ ∧ (extractedPoly (powTwoCyclotomic (R := ZMod q) α) base w).eval
    (s.xl.map (algebraMap _ _) ++ s.xh.map (algebraMap _ _)) = Y) ↔ _
  simp only [observation, honestMessage, Vector.map_append]
  exact and_congr_right fun _ => eq_comm

/-- A valid ring-level opening and a passing check imply the original scalar claim. -/
theorem mem_relScalarEval_of_output
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound : ℕ)
    (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (Y : Rq (powTwoCyclotomic (R := ZMod q) α))
    (w : QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (hc : check α κ hk s Y = true)
    (hout : (output α κ s Y, w) ∈
      relPolyEval (powTwoCyclotomic (R := ZMod q) α) pp base βSq γ bound) :
    (s, w) ∈ relScalarEval α κ hk h2 pp base βSq γ bound := by
  apply (mem_relScalarEval_iff_observation α κ hk h2 pp base βSq γ bound s w).2
  have ho := (output_mem_relPolyEval_iff α κ hk h2 pp base βSq γ bound s Y w).1 hout
  have hr := (observation α κ hk h2 base).readback
    ((check_iff_observation α κ hk h2 base s Y).1 hc) ho.2
  exact ⟨by simpa only [Equiv.apply_symm_apply] using ho.1, hr⟩

/-- Scalar source validity makes the honest ring evaluation pass the exact trace check. -/
theorem check_honestMessage
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound : ℕ)
    (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (w : QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (h : (s, w) ∈ relScalarEval α κ hk h2 pp base βSq γ bound) :
    check α κ hk s (honestMessage α κ base s w) = true := by
  apply (check_iff_observation α κ hk h2 base s _).2
  exact (observation α κ hk h2 base).honest_check
    ((mem_relScalarEval_iff_observation α κ hk h2 pp base βSq γ bound s w).1 h).2

/-- The honest output preserves the norm-conditioned opening and gives its ring evaluation. -/
theorem output_mem_relPolyEval_of_mem_relScalarEval
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound : ℕ)
    (s : Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (w : QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (h : (s, w) ∈ relScalarEval α κ hk h2 pp base βSq γ bound) :
    (output α κ s (honestMessage α κ base s w), w) ∈
      relPolyEval (powTwoCyclotomic (R := ZMod q) α) pp base βSq γ bound := by
  refine ⟨h.1, ?_⟩
  simp only [output, honestMessage, Vector.map_append]

/-- The honest-chain source variant carries exactly the existing message-decomposition bound.
The security relation remains the ordinary norm-conditioned weak-opening relation. -/
def relScalarEvalMsgShort (hk : 2 * 2 ^ κ ∣ 2 ^ α) (h2 : (2 : ZMod q) ≠ 0)
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound msgBound : ℕ) :
    Set (Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r ×
      QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
        innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) :=
  {p | p ∈ relScalarEval α κ hk h2 pp base βSq γ bound ∧
    ∀ i, vecLInftyNorm (powTwoCyclotomic (R := ZMod q) α) (p.2.message i) ≤ msgBound}

end

end ArkLib.Lattices.Hachi.TraceHead
