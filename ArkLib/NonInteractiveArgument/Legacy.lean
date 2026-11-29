/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuxi Zheng, Chung Thai Nguyen, Michele Orrù
-/
module

public import ArkLib.NonInteractiveArgument.NARG
public import ArkLib.OracleReduction.Security.Basic
public import ArkLib.NonInteractiveArgument.ZeroKnowledge

/-!
# Adapters from legacy OracleReduction interfaces to NARG

This module exposes a legacy one-message prover through the protocol-independent NARG
zero-knowledge interface. The verifier adapter `Verifier.toNARG` is in
`ArkLib.OracleReduction.Security.Basic`, and the private-coin transport lemmas for the NARG
experiments are in `ArkLib.NonInteractiveArgument.NARG`, since they depend on no protocol layer.
The core NARG modules do not import this adapter.
-/

@[expose] public section

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal ProbabilityTheory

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
