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
reduction. The budget counts selected queries across those three steps. The verifier and
straight-line extractor continue from the state left by the adversary.

Soundness and knowledge soundness specialize the adaptive notions to the one-message protocol.
They generalize [CO25, Definitions 3.5 and 3.6] to reductions with a proof-indexed output relation.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM Oracle OracleComp OracleSpec
open scoped ENNReal

variable {ι StmtIn ProofType : Type} {worldSpec : OracleSpec ι}
  {Out : Transcript plainSig (Protocol.narg ProofType) → Type}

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
    (Out : Transcript plainSig (Protocol.narg ProofType) → Type)
    (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (queryBound : ℕ) :=
  {adv : AdaptiveProver worldSpec StmtIn (Protocol.narg ProofType) Out //
    IsQueryBoundP adv.nargProgram counts queryBound}

namespace Verifier

variable {StmtOut : ProofType → Type}
  (V : NARG.Verifier worldSpec StmtIn ProofType StmtOut) (world : StatefulOracle worldSpec)
  (counts : ℕ ⊕ ι → Prop) [DecidablePred counts]
  (input : PromiseRelation StmtIn) (output : PromiseRelation.Family ProofType StmtOut)
  (queryBound : ℕ)

local notation "outputAtPath" => (fun path => output (Protocol.narg.pathEquiv path))

/-- Adaptive soundness with a query budget, generalizing [CO25, Definition 3.5] and
[ChiesaYogev2024, Definition 7.1.4].
The verifier accepts an admissible false input and outputs a true claim with probability
at most `ε`. -/
def soundness (ε : ℝ≥0∞) : Prop :=
  ∀ Out : Transcript plainSig (Protocol.narg ProofType) → Type,
    letI : MeasurableSpace StmtIn := ⊤
    letI : MeasurableSpace (Outcome plainSig (Protocol.narg ProofType) Out
      (fun path => StmtOut (Protocol.narg.pathEquiv path))) := ⊤
    Interactive.soundness
      (V.adaptiveModelOn world (fun adv : BoundedProver worldSpec StmtIn ProofType
        Out counts queryBound => adv.val))
      input outputAtPath (fun obs => obs.1.path) (fun obs => obs.2.2) ε

variable {Wout : Transcript plainSig (Protocol.narg ProofType) → Type}

/-- Adaptive knowledge soundness with a fixed straight-line extractor and a query budget,
generalizing [CO25, Definition 3.6] and [ChiesaYogev2024, Definition 7.1.5].
On an admissible input, the bad event requires a valid decoded output and failed extraction.
The extractor can query the shared world, use private coins and read both parties' public logs.
The budget applies to the adversary's queries. -/
def knowledgeSoundnessWith
    (decoder : Extractor.OutputDecoder (l := plainSig) (Out := Out) (Wout := Wout) outputAtPath)
    (E : Extractor.StraightLine worldSpec (Protocol.narg ProofType) input.Witness Wout)
    (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace StmtIn := ⊤
  letI : MeasurableSpace (Outcome plainSig (Protocol.narg ProofType) Out
    (fun path => StmtOut (Protocol.narg.pathEquiv path))) := ⊤
  letI : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  V.adaptiveKnowledgeSoundnessWith world
    (fun adv : BoundedProver worldSpec StmtIn ProofType Out counts queryBound => adv.val)
    input outputAtPath decoder E ε

/-- Adaptive knowledge soundness chooses one extractor for all provers within the query budget. -/
def knowledgeSoundness
    (decoder : Extractor.OutputDecoder (l := plainSig) (Out := Out) (Wout := Wout) outputAtPath)
    (ε : ℝ≥0∞) : Prop :=
  ∃ E, knowledgeSoundnessWith V world counts input output queryBound decoder E ε

end Verifier

end NARG

end Interactive
