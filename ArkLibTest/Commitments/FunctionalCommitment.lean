/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Commitments.FunctionalCommitment.Merkle
import ArkLib.Commitments.Functional.KZG.FunctionalCommitment
import ArkLib.Commitments.Functional.KZG.FunctionalCommitmentBounds

/-!
# Functional commitment checks

These examples check that the KZG and Merkle functional commitments have the intended public
parameters, commitments and opening proofs. The examples also check that a plain fixed-claim
adversary converts to a one-message adversary and back, and that a fixed-data chooser gives
the fixed-data correctness game, and that the algebraic group model bound applies to the
functional commitment adversary built from any algebraic adversary.
-/

open OracleComp OracleSpec Interactive Interaction FunctionalCommitment BinaryTree

section KZG

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {G₁ G₂ Gₜ : Type} [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (n : ℕ)

/-- The KZG public parameters are the committer key and the verifier key. -/
example : (KZG.functionalCommitment e g₁ g₂ n).PP = ((Fin (n + 1) → G₁) × (Fin 2 → G₂)) := rfl

/-- A KZG commitment is one group element. -/
example : (KZG.functionalCommitment e g₁ g₂ n).Cm = G₁ := rfl

/-- The KZG opening protocol spec at `q` is one message carrying a group element. -/
example (q : F) :
    (KZG.functionalCommitment e g₁ g₂ n).openProtocolSpec q = oneMessageProtocolSpec G₁ :=
  rfl

/-- The KZG answer to a query is the evaluation of the polynomial. -/
example (c : Fin (n + 1) → F) (q : F) :
    (KZG.oracleInterface F n).answer c q = KZG.evaluate c q := rfl

/-- The AGM bound applies to `KZG.ofAGM L M` for every algebraic adversary `M`, with no
hypothesis on `M`. -/
example [SampleableType F] [DecidableEq G₂] (he : e g₁ g₂ ≠ 0) {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (KZG.functionalCommitment e g₁ g₂ n).ChallengeSampler) (L : ℕ)
    (M : KZG.AGM.Adversary F G₁ G₂ (List (F × F))) (roots : CompPoly.CPolynomial F → List F)
    (complete : ∀ p, p ≠ 0 → ∀ a, p.eval a = 0 → a ∈ roots p) :
    (KZG.functionalCommitment e g₁ g₂ n).fixedClaimBindingAdvantage init impl chal L
        (KZG.ofAGM L M) ≤
      Pr{let b ← (PairingDLog.experiment g₁ g₂
        (KZG.AGM.reduction (n := n) g₂ roots (KZG.padClaims L) M))}[b = true]
        + 1 / (Fintype.card F : ENNReal) :=
  KZG.fixedClaimBindingAdvantage_ofAGM_le_agm e g₁ g₂ he init impl chal M roots complete

end KZG

section Merkle

variable (α : Type) [DecidableEq α] (s : Skeleton)

/-- A Merkle commitment is a root hash. -/
example : (Merkle.functionalCommitment α s).Cm = α := rfl

/-- The Merkle opening protocol spec at a leaf index carries an authentication path. -/
example (idx : SkeletonLeafIndex s) :
    (Merkle.functionalCommitment α s).openProtocolSpec idx =
      oneMessageProtocolSpec (List.Vector α idx.depth) :=
  rfl

end Merkle

/-- The adaptive game recovers the fixed-data game for a one-leaf Merkle tree. -/
example (chal : (Merkle.functionalCommitment Bool .leaf).ChallengeSampler) :
    let FC := Merkle.functionalCommitment Bool .leaf
    let d : LeafData Bool .leaf := .leaf true
    let choose : FC.QueryChooser := fun _ _ => pure .ofLeaf
    FC.correctnessGame chal (FC.fixed d choose) = FC.fixedDataCorrectnessGame chal d choose := by
  simp only [correctnessGame_fixed]

/-- Converting a plain adversary to a one-message adversary and back gives it again. -/
example {ι : Type} {ambient : OracleSpec.{0, 0} ι} {Data : Type} {I : OracleInterface Data}
    {PP Cm : Type} {Proof : I.Query → Type} {L : ℕ} (B : PlainAdversary ambient PP Cm Proof L) :
    toPlainAdversary (ofPlainAdversary B) = B :=
  toPlainAdversary_ofPlainAdversary B
