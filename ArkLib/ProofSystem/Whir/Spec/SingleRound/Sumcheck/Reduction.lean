/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.Data.CodingTheory.ReedSolomon.Constrained
public import ArkLib.ProofSystem.Fri.Spec.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.ProofSystem.Sumcheck.Spec.General
public import ArkLib.ProofSystem.Whir.Spec.Data
public import ArkLib.ProofSystem.Whir.Spec.Lenses.OracleContext
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Sumcheck.Utils
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Sumcheck.LiftContextOutput

public import Mathlib.Tactic

@[expose]
public section

namespace Whir

namespace Spec

noncomputable def sumcheckReduction
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
: OracleReduction
    oSpec
    (StmtIn := Statement F num_vars)
    (OStmtIn := OracleStatementPre domain)
    (WitIn := WitnessPreSumcheck F num_vars)
    (StmtOut := (Statement F num_vars) ×
      (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    )
    (OStmtOut := OracleStatementMid domain)
    (WitOut := WitnessPreSumcheck F num_vars)
    (Sumcheck.Spec.pSpec F (deg := 2) num_sumcheck_rounds)
:= (
  Sumcheck.Spec.partialOracleReduction
    (R := F)
    (deg := 2)
    (m := 2)
    (booleanDomain F)
    (n := num_vars)
    oSpec
    num_sumcheck_rounds
  ).liftContext (
    OracleContext.sumcheckLens
      domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds
  ) (
    output
      oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds
  )

end Spec

end Whir

end
