/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.StateRestoration
public import ArkLib.Interactive.Security.StateRestoration.OfRoundByRound

/-! # Round-by-round knowledge and the state-restoration transfer -/

@[expose] public section

namespace Interactive.WitnessContext

open PFunctor FreeM Oracle OracleComp Interaction.TwoParty.Lens
open scoped ENNReal

variable {ι StmtIn WitIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {StmtOut : Path protocol → Type}
  (inputRelation : StmtIn → WitIn → Prop)
  (outputRelation : IndexedRelation (Path protocol) StmtOut)

/-- Round-by-round knowledge soundness whose terminal check is the output relation on the prover's
witness and the verifier's accepted output statement. -/
abbrev rbrKnowledgeSoundness {σ : Type} [Nonempty σ] (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (draw : PrefixDraw plainRoles ProbComp protocol)
    (roundError : PrefixError plainRoles protocol) : Prop :=
  V.rbrKnowledgeSoundness impl inputRelation
    (fun _ transcript stmtOut wit => outputRelation.rel transcript.path stmtOut wit) draw roundError

/-- The state-restoration extractor of a knowledge state function. It extracts backwards from the
witness submitted at the completed path. -/
def srExtractorDirect
    {validOutput : (stmt : StmtIn) → (transcript : Transcript plainRoles protocol) →
      Submitted outputRelation transcript → Prop}
    (knowledgeState : KnowledgeStateFunction plainRoles protocol StmtIn
      (fun _ => Submitted outputRelation) (fun _ => WitIn) inputRelation validOutput) :
    SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation) :=
  knowledgeState.srExtractor (fun _ _ wit => some wit)

variable (V : Verifier ambient protocol StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ node, SampleableType (challengeSpec plainRoles protocol node)]
  (counts : ℕ ⊕ (ι ⊕ (StmtIn × ChallengeNode plainRoles protocol)) → Prop) [DecidablePred counts]

/-- A round-by-round knowledge certificate bounds state-restoration knowledge soundness at every
query bound: a prover with `queryBound` counted queries gives error at most `queryBound` times the
largest round error plus the largest sum of round errors along one path. -/
theorem srKnowledgeSoundnessWith_of_rbr
    {roundError : ChallengeNode plainRoles protocol → ℝ≥0∞}
    (knowledgeState : KnowledgeStateFunction plainRoles protocol StmtIn
      (fun _ => Submitted outputRelation) (fun _ => WitIn) inputRelation
      (fun stmt transcript wit => V.validAcceptance world.impl stmt transcript
        {stmtOut | outputRelation.rel transcript.path stmtOut wit}))
    (bounded : knowledgeState.LocallyBoundedOfNodes (challengeQueryImpl plainRoles protocol)
      roundError)
    (hcounts : ∀ key, counts (.inr (.inr key))) (queryBound : ℕ) :
    srKnowledgeSoundnessWith outputRelation V world counts inputRelation
      (srExtractorDirect inputRelation outputRelation knowledgeState) queryBound
      (queryBound * (⨆ node, roundError node) +
        ⨆ path, ∑ node ∈ challengeNodesOn plainRoles protocol path, roundError node) := by
  apply (srKnowledgeSoundnessWith_iff ..).mpr
  exact Verifier.srKnowledgeSoundnessWith_of_rbrKnowledgeSoundness
    (inputRelation := Relation.ofRel inputRelation) (outputRelation := outputRelation.toFamily)
    (witness := fun _ _ _ _ wit => some wit) (readWitness := fun _ _ _ wit => wit)
    knowledgeState bounded (fun _ _ wit => some wit) (fun _ _ _ wit _ h => ⟨wit, rfl, h⟩)
    hcounts queryBound

end Interactive.WitnessContext
