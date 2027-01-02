/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Commitments.Functional.Hachi.TraceHead.Relations
public import ArkLib.Commitments.Functional.Hachi.Legacy.QuadEval.Bridge
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.Guarded
public import ArkLib.OracleReduction.Composition.Sequential.Append.OneMessage

/-!
# Hachi §3.1: the one-message scalar-to-ring trace head

The input polynomial is the coefficientwise decoding of the weak opening of the
committed ring polynomial. The sole message is the latter's evaluation at the retained point.
The verifier checks the unnormalized trace equation and forwards the same commitment and weak
opening to `relPolyEval`. All norm and key parameters of `VerifiedOpening` remain unchanged.
The verifier is stated with the noncomputable `traceH`; the computable `traceHComp` agrees with it
(`traceHComp_eq`), but this protocol is not wired to it.

The statement type, the forwarded output, the scalar check and the relations are in
`TraceHead/Relations.lean`, which does not depend on the legacy oracle-reduction layer. This file
holds the legacy protocol object and its coordinate-wise special-soundness certificate.

## Main definitions

* `pSpecTraceHead`: the one-message protocol specification.
* `traceHeadVerifier`, `traceHeadProver`, `traceHeadReduction`: the verifier, the honest prover
  and the reduction.
* `traceHeadExtractor`, `traceHeadPackage`: the extractor and the soundness certificate.

## References

* [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
  Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

open CompPoly ArkLib.Lattices.CyclotomicModulus
open ArkLib.Lattices.Ajtai.InnerOuter ArkLib.Lattices.Ajtai.InnerOuter.WeakBinding
open OracleComp OracleSpec ProtocolSpec CoordinateWise

namespace ArkLib.Lattices.Hachi.TraceHead

noncomputable section

variable {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
variable (α κ : ℕ)
variable {innerRows messageDigits outerRows innerDigits dRows m r : ℕ}
variable {ι : Type} {oSpec : OracleSpec ι}

/-- Exactly one ring-element message and no challenge. -/
def pSpecTraceHead : ProtocolSpec 1 :=
  ProtocolSpec.oneMessage (Rq (powTwoCyclotomic (R := ZMod q) α))

instance : IsEmpty (pSpecTraceHead (q := q) α).ChallengeIdx :=
  inferInstanceAs (IsEmpty (ProtocolSpec.oneMessage _).ChallengeIdx)
instance : ∀ i, SampleableType ((pSpecTraceHead (q := q) α).Challenge i) :=
  inferInstanceAs (∀ i, SampleableType ((ProtocolSpec.oneMessage _).Challenge i))
instance : ProverOnly (pSpecTraceHead (q := q) α) :=
  inferInstanceAs (ProverOnly (ProtocolSpec.oneMessage _))

variable (hk : 2 * 2 ^ κ ∣ 2 ^ α)

/-- A failed scalar trace check aborts; a passing one forwards the sent ring evaluation. -/
def traceHeadVerifier : Verifier oSpec
    (Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (PolyEvalStatement (powTwoCyclotomic (R := ZMod q) α)
      innerRows messageDigits outerRows innerDigits dRows m r) (pSpecTraceHead (q := q) α) where
  verify := fun s tr => if check α κ hk s (tr 0) then pure (output α κ s (tr 0)) else failure

/-- The exact runtime guard and output are data for guarded composition. -/
def traceHeadGuardedForm : (traceHeadVerifier (q := q) (oSpec := oSpec) α κ hk
    (innerRows := innerRows) (messageDigits := messageDigits) (outerRows := outerRows)
    (innerDigits := innerDigits) (dRows := dRows) (m := m) (r := r)).GuardedForm where
  check := fun s tr => check α κ hk s (tr 0)
  out := fun s tr => output α κ s (tr 0)
  verify_eq := fun _ _ => rfl

variable (h2 : (2 : ZMod q) ≠ 0)

/-- The one-message prover forwards its input weak opening. -/
def traceHeadProver (base : ZMod q) : Prover oSpec
    (Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (PolyEvalStatement (powTwoCyclotomic (R := ZMod q) α)
      innerRows messageDigits outerRows innerDigits dRows m r)
    (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) (pSpecTraceHead (q := q) α) where
  PrvState
    | 0 => Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r ×
        QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
          innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits
    | 1 => Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r ×
        QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
          innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits
  input := id
  sendMessage
    | ⟨0, _⟩ => fun st => pure (honestMessage α κ base st.1 st.2, st)
  receiveChallenge
    | ⟨0, h⟩ => nomatch h
  output := fun st => pure (output α κ st.1 (honestMessage α κ base st.1 st.2), st.2)

/-- The trace head's protocol object uses precisely the verifier certified below. -/
def traceHeadReduction (base : ZMod q) : Reduction oSpec
    (Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (PolyEvalStatement (powTwoCyclotomic (R := ZMod q) α)
      innerRows messageDigits outerRows innerDigits dRows m r)
    (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) (pSpecTraceHead (q := q) α) where
  prover := traceHeadProver α κ base
  verifier := traceHeadVerifier α κ hk

/-- The extractor returns the weak opening from the unique valid leaf. -/
def traceHeadExtractor : Extractor.TreeBased
    (Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
    (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (pSpecTraceHead (q := q) α)
    (BlockCWSSStructure.ofIsEmpty (pSpec := pSpecTraceHead (q := q) α)).toShape.arity :=
  fun _ tree leaves => leaves tree.onlyPath

/--
Zero-challenge coordinate-wise special soundness of the guarded trace head between any relations
for which a passing check and a valid output leaf certify the input, extracting the weak opening
from that leaf.
-/
theorem traceHeadVerifier_coordinateWiseSpecialSoundWith_of_output {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    {relIn' : Set (Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r ×
      QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
        innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)}
    {relOut' : Set (PolyEvalStatement (powTwoCyclotomic (R := ZMod q) α)
        innerRows messageDigits outerRows innerDigits dRows m r ×
      QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
        innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)}
    (h : ∀ s Y w, check α κ hk s Y = true → (output α κ s Y, w) ∈ relOut' → (s, w) ∈ relIn') :
    Verifier.coordinateWiseSpecialSoundWith init impl BlockCWSSStructure.ofIsEmpty relIn' relOut'
      (traceHeadVerifier (oSpec := oSpec) α κ hk) (traceHeadExtractor α κ) := by
  intro s tree _ hAcc leaves hvalid
  obtain ⟨w, hw, out, hout, hrel⟩ := hvalid tree.onlyPath
  have hc : check α κ hk s (tree.onlyPath.fullTranscript 0) = true := by
    by_contra hfail
    exact Verifier.not_accepting_of_failure
      (V := traceHeadVerifier (oSpec := oSpec) α κ hk) (stmt := s)
      (tr := tree.onlyPath.fullTranscript) (by simp [traceHeadVerifier, hfail])
      (hAcc _ tree.onlyPath.mem_fullTranscripts)
  have hout' := Verifier.outputs_guarded_subsingleton init impl
    (traceHeadVerifier (oSpec := oSpec) α κ hk) (traceHeadGuardedForm α κ hk).check
    (traceHeadGuardedForm α κ hk).out (traceHeadGuardedForm α κ hk).verify_eq
    s tree.onlyPath.fullTranscript hout
  rw [hout'] at hrel
  exact ⟨w, hw, h s _ w hc hrel⟩

/--
Zero-challenge coordinate-wise special soundness of the guarded trace head into `relPolyEval`.
-/
theorem traceHeadVerifier_coordinateWiseSpecialSoundWith {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound : ℕ) :
    Verifier.coordinateWiseSpecialSoundWith init impl BlockCWSSStructure.ofIsEmpty
      (relScalarEval α κ hk h2 pp base βSq γ bound)
      (relPolyEval (powTwoCyclotomic (R := ZMod q) α) pp base βSq γ bound)
      (traceHeadVerifier (oSpec := oSpec) α κ hk) (traceHeadExtractor α κ) :=
  traceHeadVerifier_coordinateWiseSpecialSoundWith_of_output α κ hk init impl
    (mem_relScalarEval_of_output α κ hk h2 pp base βSq γ bound)

/--
Guarded coordinate-wise special soundness data for composition with downstream weak-opening
reductions.
-/
def traceHeadPackage {σ : Type} (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (pp : PublicParamsD (powTwoCyclotomic (R := ZMod q) α)
      innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
    (base : ZMod q) (βSq γ bound : ℕ) : GCWSSPackage init impl
      (Statement q α κ innerRows messageDigits outerRows innerDigits dRows m r)
      (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
        innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
      (PolyEvalStatement (powTwoCyclotomic (R := ZMod q) α)
        innerRows messageDigits outerRows innerDigits dRows m r)
      (QuadEvalWitness (powTwoCyclotomic (R := ZMod q) α)
        innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits) (pSpecTraceHead (q := q) α) where
  verifier := traceHeadVerifier α κ hk
  struct := BlockCWSSStructure.ofIsEmpty
  relIn := relScalarEval α κ hk h2 pp base βSq γ bound
  relOut := relPolyEval (powTwoCyclotomic (R := ZMod q) α) pp base βSq γ bound
  isGuarded := traceHeadGuardedForm α κ hk
  extractor := traceHeadExtractor α κ
  isCWSS := traceHeadVerifier_coordinateWiseSpecialSoundWith α κ hk h2 init impl pp base βSq γ bound

end

end ArkLib.Lattices.Hachi.TraceHead
