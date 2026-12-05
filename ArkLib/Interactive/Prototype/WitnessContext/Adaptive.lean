/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.StateRestoration

/-!
# State restoration with an adaptively chosen index

The prover chooses the index (for example, a size) together with the input statement, and the
protocol, the output statement and the witness types all depend on that choice. One random oracle
answers every challenge. Its keys include the whole chosen input, so challenges for different
indices are independent.
-/

@[expose] public section

namespace Interactive.WitnessContext.Adaptive

open PFunctor FreeM Oracle OracleSpec OracleComp

variable {Index : Type} (Stmt : Index → Type) (protocol : Index → Protocol)

/-- An index together with an input statement at that index. -/
abbrev IndexedStmt := (index : Index) × Stmt index

/-- A random-oracle key: the chosen index and input statement, and a challenge node in the
protocol at that index. -/
abbrev Key := (input : IndexedStmt Stmt) × ChallengeNode plainRoles (protocol input.1)

/-- The random oracle answers a key with a challenge of the type at the key's node. -/
abbrev KeyAnswer : OracleSpec (Key Stmt protocol) :=
  fun key => challengeSpec plainRoles (protocol key.1.1) key.2

variable {StmtOut : OutputIndex protocol → Type}
  (outputRelation : IndexedRelation (OutputIndex protocol) StmtOut)

/-- What the prover submits: its chosen input, a path in the protocol at the chosen index, and a
witness at that path. -/
abbrev Submission :=
  (input : IndexedStmt Stmt) × (path : Path (protocol input.1)) ×
    outputRelation.Witness ⟨input.1, path⟩

/-- The chosen input, the outcome at that input, and the extracted witness, if any. -/
abbrev Joint {Input : Type} (OutcomeAt WitIn : Input → Type) :=
  (input : Input) × OutcomeAt input × Option (WitIn input)

/-- Run the prover's choice, then the verifier on the chosen input, then the extractor, as one
oracle computation. -/
def runStages {Input : Type} {ι : Type} {spec : OracleSpec ι}
    {Payload OutcomeAt WitIn : Input → Type}
    (choose : OracleComp spec ((input : Input) × Payload input))
    (verify : ∀ input, Payload input → OracleComp spec (OutcomeAt input))
    (extract : ∀ input, OutcomeAt input → OracleComp spec (Option (WitIn input))) :
    OracleComp spec (Joint OutcomeAt WitIn) := do
  let ⟨input, payload⟩ ← choose
  let outcome ← verify input payload
  return ⟨input, outcome, ← extract input outcome⟩

variable {ι : Type} {ambient : OracleSpec ι}

local notation "World" => unifSpec + (ambient + KeyAnswer Stmt protocol)

/-- The outcome of a run at a chosen input, with the query logs of both parties. -/
structure OutcomeAt (input : IndexedStmt Stmt) where
  /-- The path the prover submitted. -/
  path : Path (protocol input.1)
  /-- The transcript along that path, with challenges read from the shared random oracle. -/
  view : PlainView (protocol input.1) path
  /-- The prover's submitted witness. -/
  witness : outputRelation.Witness ⟨input.1, path⟩
  /-- The verifier's accepted output statement, or `none` for rejection. -/
  verdict : Option (StmtOut ⟨input.1, path⟩)
  /-- The prover's public queries before it submitted. -/
  proverLog : QueryLog (ambient + KeyAnswer Stmt protocol)
  /-- The verifier's ambient queries. -/
  verifierLog : QueryLog ambient

/-- Draw the challenge at a node from the random oracle, keyed by the whole chosen input. -/
def draw (input : IndexedStmt Stmt) (node : ChallengeNode plainRoles (protocol input.1)) :
    OracleComp World (challengeSpec plainRoles (protocol input.1) node) :=
  liftM ((World).query (.inr (.inr ⟨input, node⟩)))

/-- The state-restoration extraction game with an adaptively chosen index. The prover's choice,
the completion of the transcript, the verifier and the extractor share one random oracle. The
extractor runs only when the verifier accepts. -/
def extractionGame
    (V : (index : Index) → Verifier ambient (protocol index) (Stmt index)
      (fun path => StmtOut ⟨index, path⟩))
    {WitIn : Index → Type}
    (E : ∀ input, OutcomeAt Stmt protocol outputRelation (ambient := ambient) input →
      OracleComp World (Option (WitIn input.1)))
    (adv : OracleComp World (Submission Stmt protocol outputRelation)) :
    OracleComp World
      (Joint (OutcomeAt Stmt protocol outputRelation (ambient := ambient))
        (fun input => WitIn input.1)) :=
  runStages (Payload := fun input : IndexedStmt Stmt =>
      ((path : Path (protocol input.1)) × outputRelation.Witness ⟨input.1, path⟩) ×
        QueryLog (ambient + KeyAnswer Stmt protocol))
    ((fun z => ⟨z.1.1, (z.1.2, z.2.publicQueries)⟩) <$> adv.withQueryLog)
    (fun input ⟨⟨path, wit⟩, proverLog⟩ => do
      let view ← completeWith (protocol input.1) path (draw Stmt protocol input)
      let ⟨verdict, verifierLog⟩ ← simulateQ QueryImpl.verifierWithCoins
        ((V input.1).decide input.2 path view).run.withQueryLog
      return ⟨path, view, wit, verdict, proverLog, verifierLog⟩)
    (fun input outcome => if outcome.verdict.isSome then E input outcome else pure none)

section Fixed

variable {StmtIn WitIn : Type} {protocol : Protocol} {StmtOut : Path protocol → Type}
  (outputRelation : IndexedRelation (Path protocol) StmtOut)
  (V : Verifier ambient protocol StmtIn StmtOut)
  (E : SRExtractor ambient StmtIn protocol (fun _ => WitIn) (SRSubmitted outputRelation))
  (adv : SRProver ambient StmtIn protocol (SRSubmitted outputRelation))

local notation "FixedWorld" => unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)
local notation "FixedOutcome" =>
  SROutcome ambient StmtIn protocol (SRSubmitted outputRelation) StmtOut

/-- The fixed-protocol state-restoration extraction game, written with `runStages`. -/
def fixedEmbedding : OracleComp FixedWorld
    (Joint (fun _ : StmtIn => FixedOutcome) (fun _ => WitIn)) :=
  runStages
    (Payload := fun _ : StmtIn => ((path : Path protocol) × outputRelation.Witness path) ×
      QueryLog (ambient + keyedChallengeSpec StmtIn protocol))
    (OutcomeAt := fun _ : StmtIn => FixedOutcome)
    ((fun z => ⟨z.1.1, z.1.2, z.2.publicQueries⟩) <$> adv.withQueryLog)
    (fun stmt ⟨⟨path, wit⟩, proverLog⟩ => do
      let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt path)
      let ⟨verdict, verifierLog⟩ ← simulateQ QueryImpl.verifierWithCoins
        (V.decide stmt path view).run.withQueryLog
      return ⟨stmt, path, view, wit, verdict, proverLog, verifierLog⟩)
    (fun _ outcome => outcome.extractWith (outputRelation := outputRelation.toFamily)
      (fun _ _ _ _ wit => some wit) (fun _ _ _ wit => wit) E)

/-- Writing the fixed-protocol game with `runStages` leaves its joint distribution, including the
extraction result, unchanged. -/
theorem fixedEmbedding_experiment
    (world : StatefulOracle unifSpec (ambient + keyedChallengeSpec StmtIn protocol)) :
    world.experiment (fixedEmbedding outputRelation V E adv) =
      world.experiment (WitnessContext.srExtractionGame outputRelation V E adv) := by
  congr 1
  simp [fixedEmbedding, runStages, WitnessContext.srExtractionGame, Interactive.srExtractionGame,
    srGame, map_eq_bind_pure_comp, bind_assoc]

end Fixed
end Interactive.WitnessContext.Adaptive
