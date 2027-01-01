/-
Copyright (c) 2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.OracleReduction.Basic
public import ArkLib.OracleReduction.Security.RoundByRound
public import ArkLib.ProofSystem.RingSwitching.Packing.EvalStatement
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# The multilinear opening interface

`MLIOPCS` bundles an opening protocol, perfect completeness and round-by-round knowledge
soundness. The evaluation claims `MLPEvalStatement`, the witnesses `WitMLP` and the commitment
oracle relations `AbstractOStmtIn` that it uses are in `Packing.EvalStatement`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], §2.5.
-/

@[expose] public section

noncomputable section

namespace RingSwitching

open OracleSpec OracleComp ProtocolSpec Finset Polynomial MvPolynomial TensorProduct
open scoped NNReal
open Sumcheck.Structured

/- This section defines generic preliminaries for the ring-switching protocol. -/
section Preliminaries

variable (L : Type) [CommRing L] (ℓ ℓ' : ℕ)

section ProtocolTypes
/-!
## The multilinear opening interface

The evaluation statements and commitment oracle relations are in `Packing.EvalStatement`.
-/

section MLIOPCS

/-- A multilinear opening protocol with completeness and round-by-round knowledge soundness. -/
structure MLIOPCS extends (AbstractOStmtIn L ℓ') where
  /-- Protocol specification -/
  numRounds : ℕ
  pSpec : ProtocolSpec numRounds
  Oₘ: ∀ j, OracleInterface (pSpec.Message j)
  O_challenges: ∀ (i : pSpec.ChallengeIdx), SampleableType (pSpec.Challenge i)
  /-- The evaluation protocol Π' as an oracle proof. -/
  oracleReduction : OracleProof (oSpec := []ₒ)
    (Statement := MLPEvalStatement L ℓ') (OStatement := OStmtIn)
    (Witness := WitMLP L ℓ')
    (pSpec := pSpec)
  -- Security properties
  perfectCompleteness : ∀ {σ : Type} {init : ProbComp σ} {impl : QueryImpl []ₒ (StateT σ ProbComp)},
    OracleProof.perfectCompleteness (oSpec := []ₒ)
      (Statement := MLPEvalStatement L ℓ') (OStatement := OStmtIn)
      (Witness := WitMLP L ℓ') (pSpec := pSpec) (init := init) (impl := impl)
      (relation := toAbstractOStmtIn.toStrictRelInput)
      (oracleProof := oracleReduction)
  -- RBR knowledge error function for the MLIOPCS
  rbrKnowledgeError : pSpec.ChallengeIdx → ℝ≥0
  -- RBR knowledge soundness property
  rbrKnowledgeSoundness : ∀ {σ : Type} {init : ProbComp σ}
    {impl : QueryImpl []ₒ (StateT σ ProbComp)},
    OracleProof.rbrKnowledgeSoundness
      (verifier := oracleReduction.toOracleVerifier)
      (init := init)
      (impl := impl)
      (relIn := toAbstractOStmtIn.toRelInput)
      (rbrKnowledgeError := rbrKnowledgeError)

end MLIOPCS

end ProtocolTypes
end Preliminaries

end RingSwitching
