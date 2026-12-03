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

Both stages of the distinguisher share a world and a query budget. The honest prover sends a
proof. The simulator uses the same interface and supplies a proof and a program. The simulated
game installs that program before the second stage starts.

[CO25, Definition 7.4] compares the output laws in total variation. At fixed public parameters,
one simulator must meet the stated error bound at every query budget. The paper's polynomial-time
requirement on the simulator needs a separate efficiency proof.
-/

@[expose] public section

namespace Interactive.NARG

open OracleComp OracleSpec Oracle
open scoped ENNReal

variable {ι StmtIn ProofType Output : Type} {worldSpec : OracleSpec ι}

/-- The first stage chooses a related statement and witness and retains auxiliary data. The second
stage uses the auxiliary data and the received proof to produce the distinguishing output. -/
structure ZKDistinguisher (worldSpec : OracleSpec ι) (input : PromiseRelation StmtIn)
    (ProofType Output : Type) where
  /-- The auxiliary data passed from the chooser to the second stage. -/
  State : Type
  /-- Choose a valid input and auxiliary data using the world and private coins. -/
  choose : OracleComp (unifSpec + worldSpec)
    (((stmt : StmtIn) × {wit : input.Witness stmt // input.rel stmt wit}) × State)
  /-- Observe the supplied proof and use the world and private coins to produce an output. -/
  distinguish : State → ProofType → OracleComp (unifSpec + worldSpec) Output

variable {input : PromiseRelation StmtIn}

/-- One budget covers the combined queries of both stages for every possible proof. The chooser
must also fit the budget when the proof type is empty. -/
def ZKDistinguisher.HasQueryBound (adv : ZKDistinguisher worldSpec input ProofType Output)
    (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (queryBound : ℕ) : Prop :=
  IsQueryBoundP adv.choose counts queryBound ∧
    ∀ proof, IsQueryBoundP (adv.choose >>= fun choice => adv.distinguish choice.2 proof)
      counts queryBound

/-- A distinguisher within a given query budget also fits any larger budget. -/
theorem ZKDistinguisher.HasQueryBound.mono {adv : ZKDistinguisher worldSpec input ProofType Output}
    {counts : ℕ ⊕ ι → Prop} [DecidablePred counts] {q q' : ℕ}
    (h : adv.HasQueryBound counts q) (hle : q ≤ q') : adv.HasQueryBound counts q' :=
  ⟨h.1.mono hle, fun proof => (h.2 proof).mono hle⟩

/-- A simulator receives the public statement and uses the shared world and private coins to
produce a proof and a program for the world. -/
abbrev ZKSimulator (world : ProgrammableOracle worldSpec) (StmtIn ProofType : Type) :=
  StmtIn → OracleComp (unifSpec + worldSpec) (ProofType × world.Program)

variable {W : StmtIn → Type} {StmtOut : ProofType → Type}
  {Out : Transcript plainSig (Protocol.narg ProofType) → Type}

/-- Run the honest prover to completion and return its proof. The second stage can observe the
terminal computation's effects on the world. Its return value stays private. -/
def zkProofProgram (R : NARG.Reduction worldSpec StmtIn W ProofType StmtOut Out)
    (stmt : StmtIn) (wit : W stmt) : OracleComp (unifSpec + worldSpec) ProofType := do
  let ⟨proof, finish⟩ ← R.prover stmt wit
  let _ ← finish
  return proof

/-- The real experiment returns the distinguisher's output tagged with `some`. The chooser,
honest proof generation, and second stage use the same stateful oracle. -/
def zkRealExp (R : NARG.Reduction worldSpec StmtIn W ProofType StmtOut Out)
    (world : StatefulOracle unifSpec worldSpec) (witness : ∀ stmt, input.Witness stmt → W stmt)
    (adv : ZKDistinguisher worldSpec input ProofType Output) : ProbComp (Option Output) :=
  world.runGame do
    let ⟨⟨stmt, wit⟩, aux⟩ ← simulateQ world.withImports.impl adv.choose
    let proof ← simulateQ world.withImports.impl (zkProofProgram R stmt (witness stmt wit.val))
    return some (← simulateQ world.withImports.impl (adv.distinguish aux proof))

/-- The simulated experiment runs the chooser and simulator against the same stateful oracle.
Installation uses the state after the simulator's queries and consumes no queries. If the oracle
rejects the program, the game returns `none`. On success the second stage uses the updated state
and the game returns its output tagged with `some`. -/
def zkSimExp (world : ProgrammableOracle worldSpec) (simulator : ZKSimulator world StmtIn ProofType)
    (adv : ZKDistinguisher worldSpec input ProofType Output) : ProbComp (Option Output) :=
  let base := world.toStatefulOracle
  base.runGame do
    let (choice, aux) ← simulateQ base.withImports.impl adv.choose
    let (proof, program) ← simulateQ base.withImports.impl (simulator choice.1)
    match world.install program (← get) with
    | none => return none
    | some state =>
      set state
      return some (← simulateQ base.withImports.impl (adv.distinguish aux proof))

variable (R : NARG.Reduction worldSpec StmtIn W ProofType StmtOut Out)
  (world : ProgrammableOracle worldSpec) (input : PromiseRelation StmtIn)
  (witness : ∀ stmt, input.Witness stmt → W stmt)
  (counts : ℕ ⊕ ι → Prop) [DecidablePred counts] (queryBound : ℕ)

/-- The supplied simulator achieves the adaptive zero-knowledge error `ε` of
[CO25, Definition 7.4] at the given budget. As in that definition, the bound concerns the
total variation distance between the two output laws. The simulated law includes a distinct
outcome for installation failure. A proof for a world that can reject a program must bound
the probability of this outcome. -/
def zeroKnowledgeWith (simulator : ZKSimulator world StmtIn ProofType) (ε : ℝ≥0∞) : Prop :=
  ∀ (Output : Type) (adv : ZKDistinguisher worldSpec input ProofType Output),
    adv.HasQueryBound counts queryBound →
      ENNReal.ofReal (discreteTVDist (zkRealExp R world.toStatefulOracle witness adv)
        (zkSimExp world simulator adv)) ≤ ε

/-- Adaptive statistical zero knowledge with one simulator for all budgets and distinguishers.
The error bound may depend on the budget. The simulator has no computational bound. -/
def zeroKnowledge (ε : ℕ → ℝ≥0∞) : Prop :=
  ∃ simulator, ∀ q, zeroKnowledgeWith R world input witness counts q simulator (ε q)

variable {R world input witness counts} {queryBound queryBound' : ℕ} {ε δ : ℝ≥0∞}

/-- A fixed simulator also works at a smaller query budget and a larger error bound. -/
theorem zeroKnowledgeWith_mono {simulator : ZKSimulator world StmtIn ProofType}
    (h : zeroKnowledgeWith R world input witness counts queryBound simulator ε)
    (hq : queryBound' ≤ queryBound) (he : ε ≤ δ) :
    zeroKnowledgeWith R world input witness counts queryBound' simulator δ :=
  fun Output adv hAdv => (h Output adv (hAdv.mono hq)).trans he

/-- A simulator that meets one error bound also meets any pointwise larger bound. -/
theorem zeroKnowledge_mono {ε δ : ℕ → ℝ≥0∞}
    (h : zeroKnowledge R world input witness counts ε) (he : ε ≤ δ) :
    zeroKnowledge R world input witness counts δ := by
  obtain ⟨simulator, hs⟩ := h
  exact ⟨simulator, fun q => zeroKnowledgeWith_mono (hs q) le_rfl (he q)⟩

end Interactive.NARG
