/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.D2SSimulator
public import ArkLib.Interactive.NonInteractive.Logged

/-!
# The hybrid games of the soundness proof

Every hybrid runs the same program: the adversary's one-message program followed by the DSFS
verifier's decision. Only the handler of the public duplex-sponge oracle changes. The game keeps
the ambient world and the sponge handler in separate state components and returns the sponge
handler's final state, on which the bad events are read.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} [SpongeSize U] [SpongeUnit U]

/-- The DSFS soundness program: choose a statement and proof, then run the compiled verifier.
It returns the statement with the accepted output, or `none` on rejection. -/
def dsfsSoundnessCore {δ : Nat} {protocol : Protocol} {StmtOut : Type}
    {ProverOut : Transcript plainRoles (Protocol.narg (Proof U δ protocol)) → Type}
    (V : Interactive.Verifier ambient protocol StmtIn (fun _ => StmtOut))
    (codec : Codec protocol U)
    (adv : AdaptiveProver (ambient + duplexSpongeOracle StmtIn U) StmtIn
      (Protocol.narg (Proof U δ protocol)) ProverOut) :
    OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (Option (StmtIn × StmtOut)) := do
  let (stmt, ⟨proof, _⟩) ← adv.nargProgram
  let tr : Transcript plainRoles (Protocol.narg (Proof U δ protocol)) := ⟨proof, ()⟩
  let verdict ← liftComp
    ((Interactive.DuplexSponge.Verifier.duplexSpongeFiatShamir V codec δ).decide stmt tr.path
      (toPlainView _ tr)).run (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
  pure (verdict.map (stmt, ·))

/-- Private coins, an ambient handler and a sponge handler on a product state. -/
def gameImpl {α σ : Type} (ambientImpl : QueryImpl ambient (StateT α ProbComp))
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (StateT (α × σ) ProbComp) where
  toFun
  | .inl n => StateT.lift (query (spec := unifSpec) n)
  | .inr (.inl q) => StateT.mk fun s => do
      let (answer, a) ← (ambientImpl q).run s.1
      pure (answer, (a, s.2))
  | .inr (.inr q) => StateT.mk fun s => do
      let (answer, b) ← (spongeImpl q).run s.2
      pure (answer, (s.1, b))

/-- Run a program with a fresh ambient world and a sponge handler from `start`, returning the
output and the final sponge state. -/
def playGame {α σ : Type} (ambientWorld : StatefulOracle unifSpec ambient)
    (spongeImpl : QueryImpl (duplexSpongeOracle StmtIn U) (StateT σ ProbComp)) (start : σ)
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    ProbComp (α × σ) := do
  let a ← ambientWorld.init
  let (out, s) ← (simulateQ (gameImpl ambientWorld.impl spongeImpl) program).run (a, start)
  pure (out, s.2)

/-! ## Sponge handlers -/

variable [DecidableEq StmtIn] [DecidableEq U] {δ : Nat} {protocol : Protocol}

/-- Interpret the simulator's source oracles with a stateful source handler. -/
noncomputable def simulatorWith {τ : Type} (codec : Codec protocol U)
    [∀ n, SampleableType (Vector U n)]
    (source : QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp)) :
    QueryImpl (duplexSpongeOracle StmtIn U)
      (StateT (SimulatorState StmtIn U δ protocol × τ) ProbComp) where
  toFun q := StateT.mk fun s => do
    let ((answer, sim), t) ← (simulateQ source ((simulatorImpl codec q).run s.1)).run s.2
    pure (answer, (sim, t))

/-- Fresh uniform blocks and private coins, without state. -/
def freshBlockSource [∀ n, SampleableType (Vector U n)] :
    QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT Unit ProbComp) where
  toFun
  | .inl _ => StateT.lift ($ᵗ (Vector U (SpongeSize.R U)))
  | .inr n => StateT.lift (query (spec := unifSpec) n)

/-- Blocks read from a stateful challenge-word handler. -/
def challengeWordSource {τ : Type} [∀ n, SampleableType (Vector U n)]
    (codec : Codec protocol U)
    (words : QueryImpl (challengeWordSpec StmtIn U δ codec) (StateT τ ProbComp)) :
    QueryImpl (squeezeBlockSpec StmtIn U δ protocol + unifSpec) (StateT τ ProbComp) where
  toFun
  | .inl key =>
      let coins : QueryImpl unifSpec (StateT τ ProbComp) :=
        { toFun := fun n => StateT.lift (query (spec := unifSpec) n) }
      simulateQ (words + coins) (challengeWordBlock codec key)
  | .inr n => StateT.lift (query (spec := unifSpec) n)

end Interactive.DuplexSponge
