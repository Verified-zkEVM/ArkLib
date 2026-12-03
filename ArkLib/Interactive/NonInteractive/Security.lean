/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.NonInteractive.Basic
public import ArkLib.Interactive.Security.StateRestoration.Adaptive
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Adaptive security of non-interactive reductions

The adversary chooses the statement, sends one proof and produces any output payload for the
reduction. The budget counts selected queries across those three steps. The verifier starts from the
adversary's final oracle state. The straight-line extractor starts from the verifier's final
state, including any keyed cache entries that completion added.

Soundness and knowledge soundness specialize the adaptive notions to the one-message protocol.
For reductions, knowledge soundness requires a valid decoded output witness. For unit-output
proofs, `Verifier.proofKnowledgeSoundness` requires extraction on every admissible acceptance.

The existential notions choose one straight-line extractor for every query budget. Straight-line
extraction costs zero reruns. The extractor can use arbitrary functions, private coins, world
queries and both parties' public logs. A classical witness selector can therefore return a valid
witness whenever one exists. With the canonical unit decoder, the unrestricted existential
expresses soundness against the query-bounded adversary.

[ChiesaYogev2024, Definition 7.1.5] bounds randomized extraction time and gives the extractor
both public logs. [CO25, Definition 3.6] requires a deterministic polynomial-time extractor given
the statement, proof and prover's public log. Claims with those resources require the corresponding
restrictions on the same extractor across budgets.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM Oracle OracleComp OracleSpec
open scoped ENNReal

variable {ι StmtIn ProofType : Type} {worldSpec : OracleSpec ι}
  {Out : Transcript plainRoles (Protocol.narg ProofType) → Type}

/-- Run the chooser and both prover steps in one program. A bound on this program counts queries
across statement choice, proof generation and production of the output payload. -/
def AdaptiveProver.nargProgram (adv : AdaptiveProver worldSpec StmtIn (Protocol.narg ProofType)
    Out) : OracleComp (unifSpec + worldSpec) (StmtIn × (proof : ProofType) × Out ⟨proof, ()⟩) := do
  let (stmt, state) ← adv.choose
  let ⟨proof, finish⟩ ← adv.prover stmt state
  let out ← finish
  return (stmt, ⟨proof, out⟩)

namespace NARG

/-- An adaptive prover of the one-message protocol satisfying the given query bound.
The selector `counts` determines which queries count toward the budget. -/
abbrev BoundedProver (worldSpec : OracleSpec ι) (StmtIn ProofType : Type)
    (Out : Transcript plainRoles (Protocol.narg ProofType) → Type)
    (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (queryBound : ℕ) :=
  {adv : AdaptiveProver worldSpec StmtIn (Protocol.narg ProofType) Out //
    IsQueryBoundP adv.nargProgram counts queryBound}

namespace Verifier

variable {StmtOut : ProofType → Type}
  (V : NARG.Verifier worldSpec StmtIn ProofType StmtOut) (world : StatefulOracle unifSpec worldSpec)
  (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
  (input : PromiseRelation StmtIn) (output : PromiseRelation.Family ProofType StmtOut)
  (queryBound : ℕ)

local notation "outputAtPath" => (fun path => output (Protocol.narg.pathEquiv path))

/-- For every adaptive prover within the query budget, the probability that the verifier accepts
an admissible false input and outputs a true claim is at most `ε`. -/
def soundness (ε : ℝ≥0∞) : Prop :=
  ∀ Out : Transcript plainRoles (Protocol.narg ProofType) → Type,
    letI : MeasurableSpace StmtIn := ⊤
    letI : MeasurableSpace (Outcome plainRoles (Protocol.narg ProofType) Out
      (fun path => StmtOut (Protocol.narg.pathEquiv path))) := ⊤
    AdversaryModel.soundness
      (V.adaptiveModelOn world (fun adv : BoundedProver worldSpec StmtIn ProofType
        Out counts queryBound => adv.val))
      input outputAtPath (fun obs => obs.1.path) (fun obs => obs.2.2) ε

variable {Wout : Transcript plainRoles (Protocol.narg ProofType) → Type}

/-- For each adaptive prover within the query budget, `E` preserves the joint law of the statement
and outcome. The probability of an admissible input, a valid output witness decoded for that
statement and no valid extracted input witness is at most `ε`. The extractor can use private coins,
query the shared world and read both parties' public logs. -/
def knowledgeSoundnessWith
    (decoder : StmtIn → Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout)
      outputAtPath)
    (E : Extractor.StraightLine worldSpec (Protocol.narg ProofType) input.Witness Wout)
    (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace StmtIn := ⊤
  letI : MeasurableSpace (Outcome plainRoles (Protocol.narg ProofType) Out
    (fun path => StmtOut (Protocol.narg.pathEquiv path))) := ⊤
  letI : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  V.adaptiveKnowledgeSoundnessWith world
    (fun adv : BoundedProver worldSpec StmtIn ProofType Out counts queryBound => adv.val)
    input outputAtPath decoder E ε

/-- One straight-line extractor achieves the given error bound at every adversary query budget.
The existential imposes no computational resource bound on the extractor. -/
def knowledgeSoundness
    (decoder : StmtIn →
      Extractor.OutputDecoder (l := plainRoles) (Out := Out) (Wout := Wout) outputAtPath)
    (error : ℕ → ℝ≥0∞) : Prop :=
  ∃ E, ∀ queryBound, knowledgeSoundnessWith V world counts input output queryBound decoder E
    (error queryBound)

/-- The output relation for unit-output proofs. The accepting verdict `()` has witness `()` at
every proof. -/
abbrev proofOutput (ProofType : Type) : PromiseRelation.Family ProofType (fun _ => Unit) :=
  PromiseRelation.const (.ofRel (fun (_ _ : Unit) => True)) ProofType

/-- For each adaptive prover within the query budget, `E` preserves the joint law of the statement
and outcome. The probability that the verifier accepts an admissible input and `E` returns no
valid input witness is at most `ε`. The decoder supplies the canonical unit witness for every
accepting verdict. -/
def proofKnowledgeSoundnessWith
    (V : NARG.Verifier worldSpec StmtIn ProofType (fun _ => Unit))
    (world : StatefulOracle unifSpec worldSpec) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (input : PromiseRelation StmtIn) (queryBound : ℕ)
    (E : Extractor.StraightLine worldSpec (Protocol.narg ProofType) input.Witness (fun _ => Unit))
    (ε : ℝ≥0∞) : Prop :=
  knowledgeSoundnessWith (Out := fun _ => Unit) V world counts input (proofOutput ProofType)
    queryBound (fun _ => ⟨fun _ _ => some (), fun _ _ _ => some (), fun _ _ _ => ()⟩) E ε

/-- One straight-line extractor meets the given error bound on unit-output proofs at every
adversary query budget. The existential imposes no computational resource bound on the extractor. -/
def proofKnowledgeSoundness
    (V : NARG.Verifier worldSpec StmtIn ProofType (fun _ => Unit))
    (world : StatefulOracle unifSpec worldSpec) (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
    (input : PromiseRelation StmtIn) (error : ℕ → ℝ≥0∞) : Prop :=
  ∃ E, ∀ queryBound, proofKnowledgeSoundnessWith V world counts input queryBound E
    (error queryBound)

end Verifier

end NARG

end Interactive
