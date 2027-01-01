/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann
-/
module

public import ArkLib.Commitments.Functional.Hachi.QuadEval.Relations
public import ArkLib.OracleReduction.Security.CoordinateWiseSpecialSoundness.SingleRound

/-!
  # Hachi polynomial-evaluation reduction (`QuadEval`): protocol (Hachi §4.2, Figure 3)

  The legacy-layer protocol of Hachi's polynomial-evaluation reduction. Its statement, relations
  and honest computations are in the layer-free `QuadEval/Relations.lean`; this file adds the
  two-round `pSpec ⟨!v[.P_to_V, .V_to_P], !v[CarrierCom, Fin 2ʳ → C]⟩` of
  `CoordinateWise.SingleRound`, the pure pass-through `verifier`, and the honest `prover`. Round 0
  (P→V) sends the short commitment `v = D ŵ`; round 1 (V→P) is the challenge vector; the triple
  `(ŵ, t̂, ẑ)` is the **output witness** (`QuadEvalResponse`, never sent — §4.3 proves knowledge of
  it instead), so the verifier is a pure pass-through.

  **Hachi Lemma 8** — coordinate-wise special soundness of this reduction (from `2ʳ+1` accepting
  transcripts with challenge vectors in `SS(C, 2ʳ, 2)`), and its subtract-and-divide extractor —
  lives in the companion `QuadEval/Soundness.lean`.

  ## Main definitions

  * `verifier`, `verifierPureForm`: the pass-through verifier and its purity as data.
  * `prover`: the honest prover, parametric in the two honest computations.
  * `quadEvalReduction`: the honest prover at `honestComputeV`/`honestComputeResp` paired with
    `verifier`.

  ## References

  * [Nguyen, N. K., and Seiler, G., *Greyhound: Fast Polynomial Commitments from Lattices*][NS24]
  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open WeakBinding
open OracleComp OracleSpec ProtocolSpec CoordinateWise CoordinateWise.SingleRound

section ZModDefs

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {innerRows messageRows messageDigits outerRows blocks innerDigits dRows zDigits
  zBound m r : Nat}

/-! ## The protocol: pure pass-through verifier and honest prover -/

section Protocol

variable {ι : Type} {oSpec : OracleSpec ι} {ω : ℕ}

/-- The reduction's verifier (Hachi §4.2, Figure 3) is a **pure pass-through**: it re-emits the
statement, the round-0 carrier commitment `v`, and the round-1 challenge vector. The Eq.-(20)
checks live in `relOut` (the `(ŵ, t̂, ẑ)` triple is never sent — §4.3 proves knowledge of it),
so there is no runtime `guard`. -/
def verifier :
    Verifier oSpec
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows ×
        CarrierCom Φ dRows × (Fin (2 ^ r) → ShortChallenge Φ ω))
      (pSpec (CarrierCom Φ dRows) (ShortChallenge Φ ω) r) where
  verify := fun stmt tr => pure (stmt, tr.messages ⟨0, rfl⟩, tr.challenges ⟨1, rfl⟩)

/-- **The pass-through verifier's purity as data** (`Verifier.PureForm`): the verdict is the
pass-through triple itself, so `verify_eq` is `rfl`.

The `QuadEval` package carries this instead of a `Verifier.IsPure` instance, because a composed
chain must *run* the left verdict at the seam to know which statement to extract the right factor
at, and reading that function off the `IsPure` existential would cost `Classical.choice`. -/
def verifierPureForm : (verifier (oSpec := oSpec) (ω := ω) Φ
    (innerRows := innerRows) (messageDigits := messageDigits) (outerRows := outerRows)
    (innerDigits := innerDigits) (dRows := dRows) (m := m) (r := r)).PureForm where
  verify := fun stmt tr => (stmt, tr.messages ⟨0, rfl⟩, tr.challenges ⟨1, rfl⟩)
  verify_eq := fun _ _ => rfl

/-- The honest prover (Hachi §4.2, Figure 3; completeness is out of scope for Lemma 8): round 0
sends the carrier commitment `v`, round 1 receives the challenge vector, and the output witness
is the `QuadEvalResponse` `(ŵ, t̂, ẑ)` of Eq. (20). The honest computations (`v = D ŵ` with
`ŵ = G⁻¹(w)`, `ẑ = J⁻¹(Σᵢ cᵢ sᵢ)`, …) are the parameters `computeV` / `computeResp`, to be
instantiated by the completeness layer from the `QuadEval/Gadgets` carrier/decomposition
definitions. -/
def prover (WitIn : Type)
    (computeV :
      QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows →
      WitIn → CarrierCom Φ dRows)
    (computeResp :
      QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows →
      WitIn → (Fin (2 ^ r) → ShortChallenge Φ ω) →
      QuadEvalResponse Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits zDigits) :
    Prover oSpec
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
      WitIn
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows ×
        CarrierCom Φ dRows × (Fin (2 ^ r) → ShortChallenge Φ ω))
      (QuadEvalResponse Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits zDigits)
      (pSpec (CarrierCom Φ dRows) (ShortChallenge Φ ω) r) where
  PrvState
    | 0 =>
      QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows
        × WitIn
    | 1 =>
      QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows
        × WitIn
    | 2 =>
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows
          × WitIn) × (Fin (2 ^ r) → ShortChallenge Φ ω)
  input := id
  sendMessage
    | ⟨0, _⟩ => fun st => pure (computeV st.1 st.2, st)
    | ⟨1, h⟩ => nomatch h
  receiveChallenge
    | ⟨0, h⟩ => nomatch h
    | ⟨1, _⟩ => fun st => pure fun c => (st, c)
  output := fun ⟨⟨stmt, wit⟩, c⟩ =>
    pure ((stmt, computeV stmt wit, c), computeResp stmt wit c)

/-! ### The protocol object

`prover` above is parametric in the two honest computations. `quadEvalReduction` instantiates them
with `honestComputeV` and `honestComputeResp` (`QuadEval/Relations.lean`), giving the actual
Figure-3 prover, and pairs it with `verifier`. It is the computable object an honest execution
runs, and the one perfect completeness is stated about (`QuadEval/Completeness.lean`). The Lemma-8
certificate `quadEvalPackage` (`QuadEval/Soundness.lean`) is a statement about the *same* verifier;
that they cannot drift apart is recorded there by
`quadEvalPackage_verifier_eq_quadEvalReduction_verifier`. -/

/-- **The `QuadEval` protocol** (Hachi §4.2, Figure 3): the honest prover paired with the
pass-through verifier.

Deliberately computable — this is what an honest execution runs, what perfect completeness is
stated about (`QuadEval/Completeness.lean`), and what the extraction rail consumes. The digit
decompositions `ddCarrier` (for `G⁻¹`, `messageDigits` digits) and `ddZ` (for `J⁻¹`, `zDigits`
digits) must share the gadget base `base`, since the verifier's Eq.-(20) rows recompose both with
the same `base`. They differ in kind: `ddCarrier` is a full-width `DigitDecomposition` (carrier
coefficients are arbitrary residues), while `ddZ` is a `BoundedDigitDecomposition` at the honest
shortness bound on `z`, which is what decouples `τ` from `δ = ⌈log_b q⌉`. -/
def quadEvalReduction
    (pp : Hachi.PublicParamsD Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits
      dRows)
    {base : ZMod q} (ddCarrier : DigitDecomposition base messageDigits)
    (ddZ : BoundedDigitDecomposition base zDigits zBound) :
    Reduction oSpec
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows)
      (QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
      (QuadEvalStatement Φ innerRows (2 ^ m) messageDigits outerRows (2 ^ r) innerDigits dRows ×
        CarrierCom Φ dRows × (Fin (2 ^ r) → ShortChallenge Φ ω))
      (QuadEvalResponse Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits zDigits)
      (pSpec (CarrierCom Φ dRows) (ShortChallenge Φ ω) r) where
  prover := InnerOuter.prover Φ
    (QuadEvalWitness Φ innerRows (2 ^ m) messageDigits (2 ^ r) innerDigits)
    (honestComputeV Φ pp ddCarrier) (honestComputeResp Φ ddCarrier ddZ)
  verifier := InnerOuter.verifier Φ

end Protocol

end ZModDefs

end ArkLib.Lattices.Ajtai.InnerOuter
