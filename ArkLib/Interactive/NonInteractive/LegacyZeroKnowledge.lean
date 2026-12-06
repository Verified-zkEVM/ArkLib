/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.NonInteractive.ZeroKnowledge
public import ArkLib.NonInteractiveArgument.ZeroKnowledge

/-!
# Adaptive zero knowledge for embedded NARGs

The legacy games sample an oracle realization and specify a total handler for each program.
Their embedding keeps the realization fixed and records the program before the second stage.

The real zero-knowledge experiment runs a reduction only through its proof program
(`NARG.zkProofProgram`). The transfers therefore apply to every reduction whose proof program
equals the legacy prover, whatever its verifier and output types. `embedNARG` is one such
reduction (`zkProofProgram_embedNARG`).
-/

@[expose] public section

namespace Interactive.Legacy

open Oracle OracleComp OracleSpec
open scoped ENNReal ProbabilityTheory

variable {ι StmtIn W Proof Output Carrier Program : Type} {spec : OracleSpec ι}

/-- Build a proof system with the supplied accept-or-reject verifier and a one-message prover
that sends the legacy proof and outputs the unit statement and witness. The legacy prover outputs
nothing besides the proof, so the verifier's output statement is `Unit`. -/
def embedNARG (prover : _root_.Reduction.NARGZKProver spec StmtIn W Proof)
    (verifier : NARG.Verifier spec StmtIn Proof Unit) :
    NARG.Reduction spec StmtIn W Proof Unit Unit where
  prover x w := (fun p => ⟨p, pure ((), ())⟩) <$> prover x w
  verifier := verifier

/-- The proof program of `embedNARG` is the legacy prover. -/
theorem zkProofProgram_embedNARG (prover : _root_.Reduction.NARGZKProver spec StmtIn W Proof)
    (verifier : NARG.Verifier spec StmtIn Proof Unit) (stmt : StmtIn) (wit : W) :
    NARG.zkProofProgram (embedNARG prover verifier) stmt wit = prover stmt wit := by
  simp [NARG.zkProofProgram, embedNARG]

variable (sampleOracle : ProbComp Carrier) (base : Carrier → QueryImpl spec ProbComp)
  (programmed : Carrier → Program → QueryImpl spec ProbComp)

/-- Use the base handler for the saved realization when the state has no installed program.
When the state holds a program, use its handler for that same realization. -/
def legacyNARGHandler (state : Carrier × Option Program) : QueryImpl spec ProbComp :=
  match state.2 with
  | none => base state.1
  | some p => programmed state.1 p

/-- Sample a legacy oracle realization once and retain it through all queries and installations.
Installation accepts every program and selects its handler. -/
abbrev legacyNARGWorld : ProgrammableOracle spec where
  State := Carrier × Option Program
  init := (fun r => (r, none)) <$> sampleOracle
  impl := ⟨fun q state => (fun a => (a, state)) <$> legacyNARGHandler base programmed state q⟩
  Program := Program
  install p state := some (state.1, some p)

private theorem runStage_legacyNARGWorld {α : Type}
    (x : OracleComp (unifSpec + spec) α) (state : Carrier × Option Program) :
    (simulateQ ((QueryImpl.id' unifSpec).liftTarget (StateT (Carrier × Option Program) ProbComp) +
      (⟨fun q st => (fun a => (a, st)) <$> legacyNARGHandler base programmed st q⟩ :
        QueryImpl.Stateful unifSpec spec (Carrier × Option Program))) x).run state =
      (fun a => (a, state)) <$> simulateQ (QueryImpl.id' unifSpec +
        legacyNARGHandler base programmed state) x := by
  apply simulateQ_readOnly_run (fixed := fun st => QueryImpl.id' unifSpec +
    legacyNARGHandler base programmed st)
  rintro (q | q) st <;> rfl

variable {valid : StmtIn → W → Prop}

/-- Adapt the chosen statement and witness to the legacy valid-pair type and wrap the
distinguisher's output in `some`. -/
private def legacyAdversary
    (adv : NARG.ZKDistinguisher spec (.ofRel valid) Proof Output) :
    _root_.Reduction.NARGZKAdversary spec StmtIn W Proof (Option Output) valid where
  State := adv.State
  choose := (fun c => (⟨(c.1.1, c.1.2.val), c.1.2.property⟩, c.2)) <$> adv.choose
  distinguish state proof := some <$> adv.distinguish state proof

private theorem legacyAdversary_bound
    (adv : NARG.ZKDistinguisher spec (.ofRel valid) Proof Output)
    (counts : ι → Prop) [DecidablePred counts] {bound : ℕ}
    (h : adv.HasQueryBound (publicQuerySelector counts) bound) :
    (legacyAdversary adv).HasAggregateQueryBound counts bound := by
  classical
  constructor
  · apply (isQueryBoundP_map_iff ..).2
    exact h.1
  · intro p
    simpa only [legacyAdversary, bind_map_left, ← _root_.map_bind, isQueryBoundP_map_iff]
      using h.2 p

/-- The real experiment of a reduction whose proof program is the legacy prover `P` is the
legacy real experiment. -/
private theorem zkRealExp_of_zkProofProgram_eq {StmtOut WitOut : Type}
    (P : _root_.Reduction.NARGZKProver spec StmtIn W Proof)
    (R : NARG.Reduction spec StmtIn W Proof StmtOut WitOut)
    (hR : ∀ stmt wit, NARG.zkProofProgram R stmt wit = P stmt wit)
    (adv : NARG.ZKDistinguisher spec (.ofRel valid) Proof Output) :
    NARG.zkRealExp R (legacyNARGWorld sampleOracle base programmed).toStatefulOracle
      (fun _ w => w) adv =
    _root_.Reduction.adaptiveNARGZKRealExp sampleOracle base P (legacyAdversary adv) := by
  simp only [NARG.zkRealExp, hR]
  simp [StatefulOracle.runGame, StateT.run'_eq, StateT.run_bind,
    runStage_legacyNARGWorld base programmed, _root_.Reduction.adaptiveNARGZKRealExp,
    legacyAdversary, Functor.map_map, bind_map_left, _root_.map_bind]
  simp [legacyNARGHandler]

/-- Tagging a legacy simulator's output with `some` preserves the simulated experiment. -/
private theorem zkSimExp_embedNARG
    (sim : _root_.Reduction.NARGZKSimulator spec StmtIn Proof Program)
    (adv : NARG.ZKDistinguisher spec (.ofRel valid) Proof Output) :
    NARG.zkSimExp (legacyNARGWorld sampleOracle base programmed)
      (fun stmt => some <$> sim stmt) adv =
    _root_.Reduction.adaptiveNARGZKSimExp sampleOracle base programmed sim
      (legacyAdversary adv) := by
  simp [NARG.zkSimExp, StatefulOracle.runGame, StateT.run'_eq, StateT.run_bind,
    runStage_legacyNARGWorld base programmed, _root_.Reduction.adaptiveNARGZKSimExp,
    legacyAdversary, Functor.map_map, bind_map_left, _root_.map_bind]
  simp [legacyNARGHandler]

section Family

variable {Index Realization StringType Patch : ℕ → ℕ → Type}
  (publicSpec : ∀ l n, OracleSpec (Index l n))
  (sample : ∀ l n, ProbComp (Realization l n))
  (oracleImpl : ∀ l n, Realization l n → QueryImpl (publicSpec l n) ProbComp)
  (programImpl : ∀ l n, Realization l n → Patch l n → QueryImpl (publicSpec l n) ProbComp)
  (prover : ∀ l n, _root_.Reduction.NARGZKProver (publicSpec l n) StmtIn W (StringType l n))
  (rel : Set (StmtIn × W)) (size : StmtIn → ℕ) (error : ℕ → ℕ → ℕ → ℝ≥0∞)

/-- At parameter `l` and size limit `n`, take a reduction `R` whose proof program is the legacy
prover. Tagging the legacy simulator's output with `some` achieves the same error bound for `R`.
The budget counts all public queries across stages. The chosen input pair must satisfy the legacy
relation and size limit. -/
theorem zeroKnowledgeWith_of_zkProofProgram_eq {StmtOut WitOut : Type}
    {sim : ∀ l n, _root_.Reduction.NARGZKSimulator (publicSpec l n) StmtIn (StringType l n)
      (Patch l n)}
    (h : _root_.Reduction.adaptiveNARGZeroKnowledgeWithSimulator publicSpec sample oracleImpl
      programImpl prover rel size sim error)
    (l n budget : ℕ) (R : NARG.Reduction (publicSpec l n) StmtIn W (StringType l n) StmtOut WitOut)
    (hR : ∀ stmt wit, NARG.zkProofProgram R stmt wit = prover l n stmt wit) :
    NARG.zeroKnowledgeWith R
      (legacyNARGWorld (sample l n) (oracleImpl l n) (programImpl l n))
      (.ofRel (fun x w => (x, w) ∈ rel ∧ size x ≤ n)) (fun _ w => w)
      (publicQuerySelector (fun _ => True)) budget (fun stmt => some <$> sim l n stmt)
      (error l n budget) := by
  intro Output adv hbound
  rw [zkRealExp_of_zkProofProgram_eq _ _ _ _ R hR, zkSimExp_embedNARG]
  exact h l n budget (Option Output) (legacyAdversary adv)
    (legacyAdversary_bound adv (fun _ => True) hbound)

/-- If the legacy NARG has adaptive zero knowledge, then at parameter `l` and size limit `n`
every reduction whose proof program is the legacy prover has one simulator that achieves the same
error bound at every public query budget. -/
theorem zeroKnowledge_of_zkProofProgram_eq {StmtOut WitOut : Type}
    (h : _root_.Reduction.adaptiveNARGZeroKnowledge publicSpec sample oracleImpl programImpl
      prover rel size error) (l n : ℕ)
    (R : NARG.Reduction (publicSpec l n) StmtIn W (StringType l n) StmtOut WitOut)
    (hR : ∀ stmt wit, NARG.zkProofProgram R stmt wit = prover l n stmt wit) :
    NARG.zeroKnowledge R
      (legacyNARGWorld (sample l n) (oracleImpl l n) (programImpl l n))
      (.ofRel (fun x w => (x, w) ∈ rel ∧ size x ≤ n)) (fun _ w => w)
      (publicQuerySelector (fun _ => True)) (error l n) := by
  obtain ⟨sim, hs⟩ := h
  refine ⟨fun stmt => some <$> sim l n stmt, fun budget => ?_⟩
  exact zeroKnowledgeWith_of_zkProofProgram_eq publicSpec sample oracleImpl programImpl prover rel
    size error hs l n budget R hR

/-- `zeroKnowledgeWith_of_zkProofProgram_eq` for the embedded NARG `embedNARG`. -/
theorem zeroKnowledgeWith_embedNARG
    {sim : ∀ l n, _root_.Reduction.NARGZKSimulator (publicSpec l n) StmtIn (StringType l n)
      (Patch l n)}
    (h : _root_.Reduction.adaptiveNARGZeroKnowledgeWithSimulator publicSpec sample oracleImpl
      programImpl prover rel size sim error)
    (l n budget : ℕ) (V : NARG.Verifier (publicSpec l n) StmtIn (StringType l n) Unit) :
    NARG.zeroKnowledgeWith (embedNARG (prover l n) V)
      (legacyNARGWorld (sample l n) (oracleImpl l n) (programImpl l n))
      (.ofRel (fun x w => (x, w) ∈ rel ∧ size x ≤ n)) (fun _ w => w)
      (publicQuerySelector (fun _ => True)) budget (fun stmt => some <$> sim l n stmt)
      (error l n budget) :=
  zeroKnowledgeWith_of_zkProofProgram_eq publicSpec sample oracleImpl programImpl prover rel size
    error h l n budget _ (zkProofProgram_embedNARG (prover l n) V)

/-- `zeroKnowledge_of_zkProofProgram_eq` for the embedded NARG `embedNARG`. -/
theorem zeroKnowledge_embedNARG
    (h : _root_.Reduction.adaptiveNARGZeroKnowledge publicSpec sample oracleImpl programImpl
      prover rel size error) (l n : ℕ)
    (V : NARG.Verifier (publicSpec l n) StmtIn (StringType l n) Unit) :
    NARG.zeroKnowledge (embedNARG (prover l n) V)
      (legacyNARGWorld (sample l n) (oracleImpl l n) (programImpl l n))
      (.ofRel (fun x w => (x, w) ∈ rel ∧ size x ≤ n)) (fun _ w => w)
      (publicQuerySelector (fun _ => True)) (error l n) :=
  zeroKnowledge_of_zkProofProgram_eq publicSpec sample oracleImpl programImpl prover rel size
    error h l n _ (zkProofProgram_embedNARG (prover l n) V)

end Family

end Interactive.Legacy
