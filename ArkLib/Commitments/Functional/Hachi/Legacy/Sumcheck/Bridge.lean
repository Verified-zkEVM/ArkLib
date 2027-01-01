/-
Copyright (c) 2024-2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pablo Martín Vinuelas, Tobias Rothmann
-/
module

public import ArkLib.Commitments.Functional.Hachi.Legacy.ZeroCheck.Reduction
public import ArkLib.Commitments.Functional.Hachi.Sumcheck.Bridge

/-!
  # Sumcheck bridge — point claims to hypercube sums (zero-round)

  Zero-round bridge from the zero-check's *point-evaluation* claims to the *initial sumcheck*
  claims consumed by the round loop:

  * `relIn = relNestedZeroCheck` — `H₀^{w̃}(τ₀) = 0 ∧ H_α^{w̃}(τα) = 0` at the direct points;
  * `relOut = nestedRoundRel 0` — `∑_{x ∈ {0,1}^{m₀}} F_{0,τ₀}(x) = 0` and
    `∑_{x ∈ {0,1}^{m₀}} F_{α,τ_α}(x) = a`, where the initial linear target
    `a := zcTargetAlpha = ∑ᵢ eq̃(τ_α, i)·ŷᵢ(α)` is computed by the verifier from the statement
    alone.

  The statement map installs the empty challenge prefix and the initial target pair
  `(0, zcTargetAlpha)`. The bridge is pure reshaping: both directions are the pair of algebraic
  identities `∑ F_{0,τ₀} = H₀(τ₀)` and `∑ F_{α,τ_α} = H_α(τ_α) + zcTargetAlpha`
  (`sum_sumcheckPolyZero` / `sum_sumcheckPolyAlpha`, `ZeroCheck/Constraints.lean`), read in
  opposite orientations — the pull-back `mem_relNestedZeroCheck_of_nestedRoundRel` for soundness,
  the push-forward `mem_nestedRoundRel_of_relNestedZeroCheck` for the honest side. The latter gives
  `nestedSumcheckBridgeReduction_perfectCompleteness` (error `0`, through
  `ReduceClaim.reduction_completeness_of_imp`), about the same verifier as the package
  (`nestedSumcheckBridgeReduction_verifier`).

  ## References

  * [Nguyen, N. K., O'Rourke, G., and Zhang, J., *Hachi: Efficient Lattice-Based Multilinear
      Polynomial Commitments over Extension Fields*][NOZ26]
-/

@[expose] public section

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly ArkLib.Lattices.CyclotomicModulus
open OracleComp OracleSpec ProtocolSpec CoordinateWise

variable {q : ℕ} [NeZero q] [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
  (Φ : CyclotomicModulus (ZMod q)) [IsCyclotomic Φ]
variable {n μ : ℕ} {F : Type} [Field F] [BEq F] [LawfulBEq F]
variable (m₀ m₁ : ℕ) (bound bDig : ℕ)
variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}

/-- **The sumcheck bridge as a protocol object**: the zero-round `ReduceClaim` reduction at
`mapStmt := nestedToRoundStatement`, with the witness passed through. Its verifier is
`nestedSumcheckBridgePackage`'s on the nose (`nestedSumcheckBridgeReduction_verifier`, stated after
the package). -/
def nestedSumcheckBridgeReduction {TCom : Type} (φF : ZMod q →+* F) :
    Reduction oSpec
      (NestedZeroCheckStatement Φ TCom F n μ m₀ m₁) (LiftedWitness Φ μ n)
      (NestedRoundStatement Φ TCom F n μ m₀ m₁ 0) (LiftedWitness Φ μ n)
      (!p[] : ProtocolSpec 0) :=
  ReduceClaim.reduction oSpec (nestedToRoundStatement Φ m₀ m₁ φF) (fun _ w => w)

omit [NeZero q] in
/-- **Perfect completeness of the zero-round sumcheck bridge**, error `0` and unconditional beyond
the two arity/positivity conditions the sum identities need (`0 < deg φ`,
`(μ + n·δ)·deg φ ≤ 2^{m₀}`).

All of the content is `mem_nestedRoundRel_of_relNestedZeroCheck`; a zero-round `ReduceClaim` head
draws no challenge and performs no check, so `ReduceClaim.reduction_completeness_of_imp` discharges
the execution layer. -/
theorem nestedSumcheckBridgeReduction_perfectCompleteness
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ)
    (hb : 1 < b) (hd : 0 < Φ.φ.natDegree)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ m₀) :
    (nestedSumcheckBridgeReduction (oSpec := oSpec) (TCom := K.TCom)
        Φ m₀ m₁ φF).perfectCompleteness init impl
      (relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b)
      (nestedRoundRel Φ m₀ m₁ bound bDig K φF b 0) :=
  ReduceClaim.reduction_completeness_of_imp
    (relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b)
    (nestedRoundRel Φ m₀ m₁ bound bDig K φF b 0)
    (fun s w h =>
      mem_nestedRoundRel_of_relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b hb hd hμn s w h)

/-- The nested sumcheck bridge verifier's purity as computable data (`Verifier.PureForm`): the
verdict is `nestedToRoundStatement`, read off the zero-round `ReduceClaim` head, so `verify_eq`
is `rfl`.

The package carries this instead of a `Verifier.IsPure` instance, because the composed chain must
*run* this verdict at the seam and reading it off the `IsPure` existential would cost
`Classical.choice`. -/
def nestedSumcheckBridgeVerifierPureForm
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig)) (φF : ZMod q →+* F) :
    (ReduceClaim.verifier oSpec
      (nestedToRoundStatement (TCom := K.TCom) (n := n) (μ := μ) Φ m₀ m₁ φF)).PureForm where
  verify := fun stmt _ => nestedToRoundStatement Φ m₀ m₁ φF stmt
  verify_eq := fun _ _ => rfl

/-- The sumcheck bridge as a (plain) `CWSSPackage`: zero-round `ReduceClaim` at
`mapStmt := nestedToRoundStatement`, reducing `relNestedZeroCheck` to the round-`0`
`nestedRoundRel`. -/
def nestedSumcheckBridgePackage (init : ProbComp σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ) (hb : 1 < b) (hd : 0 < Φ.φ.natDegree)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ m₀) :
    CWSSPackage init impl
      (NestedZeroCheckStatement Φ K.TCom F n μ m₀ m₁) (LiftedWitness Φ μ n)
      (NestedRoundStatement Φ K.TCom F n μ m₀ m₁ 0) (LiftedWitness Φ μ n)
      (!p[] : ProtocolSpec 0) where
  verifier := ReduceClaim.verifier oSpec (nestedToRoundStatement Φ m₀ m₁ φF)
  struct := BlockCWSSStructure.ofIsEmpty
  relIn := relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b
  relOut := nestedRoundRel Φ m₀ m₁ bound bDig K φF b 0
  isPure := nestedSumcheckBridgeVerifierPureForm Φ m₀ m₁ bound bDig K φF
  extractor := ReduceClaim.treeExtractor (fun _ w => w) BlockCWSSStructure.ofIsEmpty
  isCWSS := ReduceClaim.verifier_coordinateWiseSpecialSoundWith
    (relIn := relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b)
    (relOut := nestedRoundRel Φ m₀ m₁ bound bDig K φF b 0)
    (mapWitInv := fun _ w => w) (D := BlockCWSSStructure.ofIsEmpty)
    (fun s w =>
      mem_relNestedZeroCheck_of_nestedRoundRel Φ m₀ m₁ bound bDig K φF b s w hb hd hμn)

omit [NeZero q] in
/-- The bridge's protocol object and its certificate speak about the same verifier. Holds by
`rfl`. -/
@[simp] theorem nestedSumcheckBridgeReduction_verifier (init : ProbComp σ)
    (impl : QueryImpl oSpec (StateT σ ProbComp))
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ)
    (hb : 1 < b) (hd : 0 < Φ.φ.natDegree)
    (hμn : (μ + n * rhoDigitCount q b) * Φ.φ.natDegree ≤ 2 ^ m₀) :
    (nestedSumcheckBridgeReduction (oSpec := oSpec) (TCom := K.TCom) Φ m₀ m₁ φF).verifier
      = (nestedSumcheckBridgePackage Φ m₀ m₁ bound bDig init impl K φF b hb hd hμn).verifier :=
  rfl

end ArkLib.Lattices.Ajtai.InnerOuter
