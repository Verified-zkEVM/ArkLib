/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.NonInteractive.Basic
public import ArkLib.Interactive.Security.ProgrammableOracle
public import VCVio.EvalDist.DiscreteTVDist
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Adaptive zero knowledge for non-interactive reductions

Both stages of the distinguisher share a world and a budget for selected queries. The real game
uses the honest prover to produce the proof. The simulated game runs the simulator on the chosen
statement and attempts to install its program before the second stage starts.

[CO25, Definition 7.4] compares the output distributions in total variation. At fixed public
parameters, one simulator must meet the stated error bound at every query budget. The paper's
polynomial-time requirement on the simulator needs a separate efficiency proof.
-/

@[expose] public section

namespace Interactive.NARG

open OracleComp OracleSpec Oracle
open scoped ENNReal

variable {ι StmtIn ProofType Output : Type} {ambient : OracleSpec ι}

/-- The first stage chooses a related statement and witness and retains auxiliary data. The second
stage uses the auxiliary data and the received proof to produce the distinguishing output. -/
structure ZKDistinguisher (ambient : OracleSpec ι) (inputRelation : Relation StmtIn)
    (ProofType Output : Type) where
  /-- The auxiliary data passed from the chooser to the second stage. -/
  State : Type
  /-- Choose a valid input and auxiliary data using the world and private coins. -/
  choose : OracleComp (unifSpec + ambient)
    (((stmt : StmtIn) × {wit : inputRelation.Witness stmt // inputRelation.rel stmt wit}) × State)
  /-- Observe the supplied proof and use the world and private coins to produce an output. -/
  distinguish : State → ProofType → OracleComp (unifSpec + ambient) Output

variable {inputRelation : Relation StmtIn}

/-- The chooser fits the budget for queries selected by `counts`. For each possible proof,
the chooser and second stage together also fit that budget. -/
def ZKDistinguisher.HasQueryBound (adv : ZKDistinguisher ambient inputRelation ProofType Output)
    (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (queryBound : ℕ) : Prop :=
  IsQueryBoundP adv.choose counts queryBound ∧
    ∀ proof, IsQueryBoundP (adv.choose >>= fun choice => adv.distinguish choice.2 proof)
      counts queryBound

/-- A distinguisher within a given query budget also fits any larger budget. -/
theorem ZKDistinguisher.HasQueryBound.mono {adv : ZKDistinguisher ambient inputRelation ProofType
    Output}
    {counts : ℕ ⊕ ι → Prop} [DecidablePred counts] {q q' : ℕ}
    (h : adv.HasQueryBound counts q) (hle : q ≤ q') : adv.HasQueryBound counts q' :=
  ⟨h.1.mono hle, fun proof => (h.2 proof).mono hle⟩

/-- A simulator receives the public statement and uses the shared world and private coins to
produce a proof and a program for the world, or `none` if it fails. A simulator that fails on a
statement the distinguisher chooses is caught: the simulated experiment then returns `none`, and
the real experiment never does. The option lets a simulator exist when the proof type is empty
and no distinguisher can choose a statement. -/
abbrev ZKSimulator (world : ProgrammableOracle ambient) (StmtIn ProofType : Type) :=
  StmtIn → OracleComp (unifSpec + ambient) (Option (ProofType × world.Program))

variable {WitIn StmtOut WitOut : Type}

/-- Run the honest prover, execute its terminal computation for its effects on the shared world,
and return only the proof. The real experiment uses the reduction only through this program
(`zkRealExp_congr`). -/
def zkProofProgram (R : NARG.Reduction ambient StmtIn WitIn ProofType StmtOut WitOut)
    (stmt : StmtIn) (wit : WitIn) : OracleComp (unifSpec + ambient) ProofType := do
  let ⟨proof, finish⟩ ← R.prover stmt wit
  let _ ← finish
  return proof

/-- The real experiment returns the distinguisher's output tagged with `some`. The chooser,
honest proof generation, and second stage use the same stateful oracle. -/
def zkRealExp (R : NARG.Reduction ambient StmtIn WitIn ProofType StmtOut WitOut)
    (world : StatefulOracle unifSpec ambient)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn)
    (adv : ZKDistinguisher ambient inputRelation ProofType Output) : ProbComp (Option Output) :=
  world.runGame do
    let ⟨⟨stmt, wit⟩, aux⟩ ← simulateQ world.withImports.impl adv.choose
    let proof ← simulateQ world.withImports.impl (zkProofProgram R stmt (witness stmt wit.val))
    return some (← simulateQ world.withImports.impl (adv.distinguish aux proof))

/-- The simulated experiment runs the chooser and simulator against the same stateful oracle.
Installation uses the state after the simulator's queries and consumes no queries. If the
simulator fails or the oracle rejects the program, the game returns `none`. On success the second
stage uses the updated state and the game returns its output tagged with `some`. -/
def zkSimExp (world : ProgrammableOracle ambient) (simulator : ZKSimulator world StmtIn ProofType)
    (adv : ZKDistinguisher ambient inputRelation ProofType Output) : ProbComp (Option Output) :=
  let base := world.toStatefulOracle
  base.runGame do
    let (choice, aux) ← simulateQ base.withImports.impl adv.choose
    let some (proof, program) ← simulateQ base.withImports.impl (simulator choice.1)
      | return none
    match world.install program (← get) with
    | none => return none
    | some state =>
      set state
      return some (← simulateQ base.withImports.impl (adv.distinguish aux proof))

variable (R : NARG.Reduction ambient StmtIn WitIn ProofType StmtOut WitOut)
  (world : ProgrammableOracle ambient) (inputRelation : Relation StmtIn)
  (witness : ∀ stmt, inputRelation.Witness stmt → WitIn)
  (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (queryBound : ℕ)

/-- For every distinguisher within `queryBound` for the queries selected by `counts`, the
total variation distance between the real and simulated output distributions is at most `ε`. The
simulated distribution includes `none` for simulator or installation failure. -/
def zeroKnowledgeWith (simulator : ZKSimulator world StmtIn ProofType) (ε : ℝ≥0∞) : Prop :=
  ∀ (Output : Type) (adv : ZKDistinguisher ambient inputRelation ProofType Output),
    adv.HasQueryBound counts queryBound →
      ENNReal.ofReal (discreteTVDist (zkRealExp R world.toStatefulOracle witness adv)
        (zkSimExp world simulator adv)) ≤ ε

/-- Adaptive statistical zero knowledge with one simulator for all budgets and distinguishers.
The error bound may depend on the budget. The simulator has no computational bound. -/
def zeroKnowledge (ε : ℕ → ℝ≥0∞) : Prop :=
  ∃ simulator, ∀ q, zeroKnowledgeWith R world inputRelation witness counts q simulator (ε q)

variable {R world inputRelation witness counts} {queryBound queryBound' : ℕ} {ε δ : ℝ≥0∞}

/-- A fixed simulator also works at a smaller query budget and a larger error bound. -/
theorem zeroKnowledgeWith_mono {simulator : ZKSimulator world StmtIn ProofType}
    (h : zeroKnowledgeWith R world inputRelation witness counts queryBound simulator ε)
    (hq : queryBound' ≤ queryBound) (he : ε ≤ δ) :
    zeroKnowledgeWith R world inputRelation witness counts queryBound' simulator δ :=
  fun Output adv hAdv => (h Output adv (hAdv.mono hq)).trans he

/-- A simulator that meets one error bound also meets any pointwise larger bound. -/
theorem zeroKnowledge_mono {ε δ : ℕ → ℝ≥0∞}
    (h : zeroKnowledge R world inputRelation witness counts ε) (he : ε ≤ δ) :
    zeroKnowledge R world inputRelation witness counts δ := by
  obtain ⟨simulator, hs⟩ := h
  exact ⟨simulator, fun q => zeroKnowledgeWith_mono (hs q) le_rfl (he q)⟩

section ProofProgram

variable {StmtOut' WitOut' : Type}
  {R' : NARG.Reduction ambient StmtIn WitIn ProofType StmtOut' WitOut'}

/-- Two reductions with the same proof program have the same real experiment, whatever their
verifiers and output types. -/
theorem zkRealExp_congr
    (h : ∀ stmt wit, zkProofProgram R stmt wit = zkProofProgram R' stmt wit)
    (world : StatefulOracle unifSpec ambient)
    (adv : ZKDistinguisher ambient inputRelation ProofType Output) :
    zkRealExp R world witness adv = zkRealExp R' world witness adv := by
  simp only [zkRealExp, h]

/-- Two reductions with the same proof program meet the same zero-knowledge bounds with the same
simulator. -/
theorem zeroKnowledgeWith_congr
    (h : ∀ stmt wit, zkProofProgram R stmt wit = zkProofProgram R' stmt wit)
    {simulator : ZKSimulator world StmtIn ProofType} :
    zeroKnowledgeWith R world inputRelation witness counts queryBound simulator ε ↔
      zeroKnowledgeWith R' world inputRelation witness counts queryBound simulator ε := by
  simp only [zeroKnowledgeWith, zkRealExp_congr h]

/-- Two reductions with the same proof program have zero knowledge with the same error. -/
theorem zeroKnowledge_congr {ε : ℕ → ℝ≥0∞}
    (h : ∀ stmt wit, zkProofProgram R stmt wit = zkProofProgram R' stmt wit) :
    zeroKnowledge R world inputRelation witness counts ε ↔
      zeroKnowledge R' world inputRelation witness counts ε := by
  simp only [zeroKnowledge, zeroKnowledgeWith_congr h]

end ProofProgram

end Interactive.NARG
