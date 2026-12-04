/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import ArkLib.Interactive.NonInteractive.ZeroKnowledge
import VCVio.OracleComp.FinRatPMF

/-! A witness-independent proof and a read of a programmed entry in the simulated game. -/

namespace Interactive.Tests.NARGZeroKnowledge

open Oracle OracleSpec OracleComp
open scoped ENNReal

private abbrev worldSpec : OracleSpec Bool := fun _ => Bool

private abbrev world : ProgrammableOracle worldSpec := .cached worldSpec

private abbrev input : Relation Bool := .ofRel (fun (_ _ : Bool) => True)

private abbrev counts (q : ℕ ⊕ Bool) : Prop := q.isRight

private def reduction : NARG.Reduction worldSpec Bool input.Witness Bool
    (fun _ => Unit) (fun _ => Bool) where
  prover _ witness := pure ⟨true, pure witness⟩
  verifier.decide _ _ _ := pure ()

private def emptySimulator : NARG.ZKSimulator world Bool Bool :=
  fun _ => pure (some (true, (∅ : AList worldSpec.Range)))

/-- A simulator that returns the same constant proof and the empty oracle program achieves zero
distinguishing error. The prover returns the witness locally. -/
example :
    NARG.zeroKnowledge reduction world input (fun _ w => w) counts (fun _ => 0) := by
  refine ⟨emptySimulator, ?_⟩
  intro budget Output adv _
  have install_empty (state : world.State) :
      world.install (∅ : AList worldSpec.Range) state = some state :=
    ProgrammableOracle.cached_install_empty state
  have heq : NARG.zkRealExp reduction world.toStatefulOracle (fun _ w => w) adv =
      NARG.zkSimExp world emptySimulator adv := by
    simp [NARG.zkRealExp, NARG.zkSimExp, NARG.zkProofProgram, reduction, emptySimulator,
      StatefulOracle.runGame, StateT.run'_eq, StateT.run_bind, install_empty]
  rw [heq]
  simp

private abbrev readBit (key : Bool) : OracleComp (unifSpec + worldSpec) Bool :=
  liftM ((unifSpec + worldSpec).query (.inr key))

private def readProgrammed : NARG.ZKDistinguisher worldSpec input Bool Bool where
  State := Bool
  choose := do
    let first ← readBit false
    return (⟨first, ⟨false, trivial⟩⟩, first)
  distinguish first proof := do
    let again ← readBit false
    let programmed ← readBit true
    return (first == again && proof && programmed)

private def programmedSimulator (key : Bool) : NARG.ZKSimulator world Bool Bool :=
  fun _ => pure (some (true, AList.singleton key true))

example : readProgrammed.HasQueryBound counts 3 := by
  simp [NARG.ZKDistinguisher.HasQueryBound, readProgrammed, counts]

example : ¬ readProgrammed.HasQueryBound counts 2 := by
  simp [NARG.ZKDistinguisher.HasQueryBound, readProgrammed, counts]

run_cmd do
  let dist (key : Bool) := simulateQ FinRatPMF.finRatImpl
    (NARG.zkSimExp world (programmedSimulator key) readProgrammed)
  unless (dist true).prob (some true) == 1 do
    throwError "the distinguisher should see both the earlier answer and the programmed entry"
  unless (dist false).prob none == 1 / 2 do
    throwError "programming should fail when the earlier answer at that key was false"

private abbrev emptyInput : Relation Unit := .ofRel (fun (_ : Unit) (_ : Empty) => False)

private def emptyProofReduction : NARG.Reduction worldSpec Unit (fun _ => Empty) Empty
    (fun _ => Unit) (fun _ => Unit) where
  prover _ witness := witness.elim
  verifier.decide _ _ _ := pure ()

/-- An empty proof type used to prevent a simulator even when no related input could be chosen.
The simulator can now return `none` and meet error zero. -/
theorem zeroKnowledge_emptyProofType :
    NARG.zeroKnowledge emptyProofReduction world emptyInput (fun _ w => w) counts
      (fun _ => 0) := by
  refine ⟨fun _ => pure none, ?_⟩
  intro _ _ adv _
  have (q : ℕ ⊕ Bool) : Nonempty ((unifSpec + worldSpec).Range q) := by
    cases q <;> infer_instance
  obtain ⟨chosen, _⟩ := OracleComp.support_nonempty adv.choose
  exact chosen.1.2.1.elim

end Interactive.Tests.NARGZeroKnowledge
