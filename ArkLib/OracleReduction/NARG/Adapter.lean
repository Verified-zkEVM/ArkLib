/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuxi Zheng, Chung Thai Nguyen, Michele Orrù, Quang Dao
-/
module

public import ArkLib.NonInteractiveArgument.NARG
public import ArkLib.NonInteractiveArgument.ZeroKnowledge
public import ArkLib.OracleReduction.Security.Basic

/-!
# Adapters from legacy one-message reductions to NARGs

The NARG modules in `ArkLib.NonInteractiveArgument` state their experiments on plain prover and
verifier functions and import no protocol layer. This module connects the legacy `OracleReduction`
layer to them:

- `Verifier.toNARG` views a one-message `NonInteractiveVerifier` as a NARG verifier.
- `Reduction.NonInteractiveProver.toNARGZKProver` exposes a one-message prover through the NARG
  zero-knowledge prover interface.

`ArkLib.OracleReduction.InteractiveProof.Soundness` proves each NARG predicate of `V.toNARG` equal
to the adaptive interactive predicate of `V`. The private-coin transport lemmas for the NARG
experiments are in `ArkLib.NonInteractiveArgument.NARG`, since they depend on no protocol layer.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ProbabilityTheory

section AdaptiveNARG

/-- View a one-message verifier as a NARG verifier: the NARG string is the single prover message.
-/
def Verifier.toNARG {ι : Type} {oSpec : OracleSpec ι} {StmtIn Proof StmtOut : Type}
    (verifier : NonInteractiveVerifier Proof oSpec StmtIn StmtOut) :
    NARG.Verifier oSpec StmtIn Proof StmtOut :=
  fun x π => verifier.verify x (Fin.cons π (fun i => i.elim0))

@[simp]
theorem Verifier.toNARG_apply {ι : Type} {oSpec : OracleSpec ι} {StmtIn Proof StmtOut : Type}
    (verifier : NonInteractiveVerifier Proof oSpec StmtIn StmtOut) (x : StmtIn) (π : Proof) :
    verifier.toNARG x π = verifier.verify x (Fin.cons π (fun i => i.elim0)) := rfl

end AdaptiveNARG

namespace Reduction

variable {ιPublic : Type} {publicSpec : OracleSpec ιPublic}
  {StmtIn WitIn Proof : Type}

/-- **[CO25, Definition 7.4]** Expose a one-message ArkLib prover through the prover interface.

The post-protocol output is deliberately not executed: the NARG experiment observes only the
NARG string sent to the verifier. The prover keeps its interface `privateSpec + publicSpec`; with
`privateSpec = unifSpec` the result is a `NARGZKProver`. -/
def NonInteractiveProver.toNARGZKProver
    {ιPrivate : Type} {privateSpec : OracleSpec ιPrivate}
    {StmtOut WitOut : Type}
    (prover : NonInteractiveProver Proof (privateSpec + publicSpec)
      StmtIn WitIn StmtOut WitOut) :
    StmtIn → WitIn → OracleComp (privateSpec + publicSpec) Proof :=
  fun stmt wit => do
    let state := prover.input (stmt, wit)
    let ⟨proof, _⟩ ← prover.sendMessage ⟨0, rfl⟩ state
    pure proof

end Reduction
