/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Data
public import ArkLib.OracleReduction.LiftContext.Lens
public import ArkLib.ProofSystem.Whir.Spec.Lenses.OracleStatement
public import ArkLib.ProofSystem.Whir.Spec.Lenses.Witness

@[expose]
public section Public

namespace Whir.Spec.OracleContext

noncomputable def sumcheckLens
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  {deg : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
: OracleContext.ExecutableLens
    (OuterStmtIn := Statement F num_vars deg)
    (InnerStmtIn := (Sumcheck.Spec.StatementRound F num_vars 0))
    (InnerStmtOut := (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds))
    (OuterStmtOut :=
      (Statement F num_vars deg) ×
      (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    )
    (OuterOStmtIn := OracleStatementPre domain)
    (InnerOStmtIn := Sumcheck.Spec.OracleStatementRound F num_vars (deg := 2 * deg) 0)
    (InnerOStmtOut :=
      Sumcheck.Spec.OracleStatementRound F num_vars (deg := 2 * deg) num_sumcheck_rounds)
    (OuterOStmtOut := OracleStatementMid domain deg)
    (OuterWitIn := WitnessPreSumcheck F num_vars)
    (InnerWitIn := Sumcheck.Spec.WitnessPoly F num_vars (2 * deg))
    (InnerWitOut := Sumcheck.Spec.WitnessPoly F num_vars (2 * deg))
    (OuterWitOut := WitnessPreSumcheck F num_vars)
where
  stmt := OracleStatement.sumcheckExecutableLens
    domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds
  wit := Witness.sumcheckLens
    domain num_vars num_sumcheck_rounds


end Whir.Spec.OracleContext

end Public
