/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import ArkLib.Interactive.Security.ZeroKnowledge
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# One-message honest-verifier views

A prover sends either a fresh bit or its witness bit. The verifier always rejects.
-/

open PFunctor FreeM Interactive Interaction OracleComp OracleSpec
open scoped ENNReal ProbabilityTheory

namespace Interactive.ZeroKnowledgeTests

abbrev tree : Protocol := .liftBind (.message Bool) fun _ => .pure ⟨⟩
abbrev input := Oracle.PromiseRelation.ofRel (fun (_ : Unit) (_ : Bool) => True)

instance (c : ChallengeNode plainSig tree) : SampleableType (challengeSpec plainSig tree c) :=
  nomatch c

def world : StatefulOracle emptySpec := .ofStateless ⟨fun q => nomatch q⟩

def rejecting : Verifier emptySpec tree Unit (fun _ => Unit) where
  decide _ _ _ := failure

def coinProof : Proof emptySpec tree Unit (fun _ => Bool) where
  prover _ _ := do
    let bit ← samplePrivateUniform Bool
    pure ⟨bit, pure ()⟩
  verifier := rejecting

def revealingProof : Proof emptySpec tree Unit (fun _ => Bool) where
  prover _ bit := pure ⟨bit, pure ()⟩
  verifier := rejecting

def messageView (bit : Bool) : (p : Path tree) × PlainView tree p :=
  ⟨⟨bit, ⟨⟩⟩, toPlainView tree ⟨bit, ⟨⟩⟩⟩

/-- Sampling the message directly simulates the honest coin exactly. -/
example : coinProof.hvzkWith world input (fun _ w => w)
    (fun _ => messageView <$> ($ᵗ Bool)) (fun _ => 0) := by
  intro stmt w _
  have eq : coinProof.honestVerifierView world stmt w = messageView <$> ($ᵗ Bool) := by
    apply congrArg (OracleComp.queryBind (spec := unifSpec) 1)
    funext answer
    change Fin 2 at answer
    fin_cases answer <;> rfl
  rw [eq, discreteTVDist.self, ENNReal.ofReal_zero]

/-- A simulator that always sends false needs error at least one on the true witness. -/
example (ε : Unit → ℝ≥0∞) (h : revealingProof.hvzkWith world input (fun _ w => w)
    (fun _ => pure (messageView false)) ε) : 1 ≤ ε () := by
  have bound := h () true trivial
  change ENNReal.ofReal (discreteTVDist (pure (messageView true) : ProbComp _)
    (pure (messageView false))) ≤ ε () at bound
  rwa [discreteTVDist.pure_pure_of_ne (by intro heq; cases heq), ENNReal.ofReal_one] at bound

end Interactive.ZeroKnowledgeTests
