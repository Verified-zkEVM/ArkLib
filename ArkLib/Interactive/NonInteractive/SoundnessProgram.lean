/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.NonInteractive.Security

/-!
# The projected soundness experiment of a non-interactive reduction

`Interactive.NARG.Verifier.soundnessProgram` runs the adaptive soundness experiment of
`Interactive.NARG.Verifier.soundness` and keeps only the chosen statement and the accepted output
statement, so a hybrid argument can compare projected runs of verifiers with different proof types
and oracle interfaces.
-/

@[expose] public section

namespace Interactive.NARG

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
open scoped ENNReal

variable {ι StmtIn ProofType StmtOut : Type} {ambient : OracleSpec ι}
  {ProverOut : Transcript plainRoles (Protocol.narg ProofType) → Type}

/-- Forget the transcript and the prover-local result of a one-message run. -/
def soundnessOutcome
    (z : StmtIn × Outcome plainRoles (Protocol.narg ProofType) ProverOut (fun _ => StmtOut)) :
    Option (StmtIn × StmtOut) :=
  z.2.2.2.map (z.1, ·)

/-- The one-message soundness experiment, keeping only the chosen statement and the accepted
output statement. -/
def Verifier.soundnessProgram (V : Verifier ambient StmtIn ProofType (fun _ => StmtOut))
    (world : StatefulOracle unifSpec ambient)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg ProofType) ProverOut) :
    ProbComp (Option (StmtIn × StmtOut)) :=
  soundnessOutcome <$> (world.prod (.fresh _)).experiment (V.adaptiveRun adv)

end Interactive.NARG
