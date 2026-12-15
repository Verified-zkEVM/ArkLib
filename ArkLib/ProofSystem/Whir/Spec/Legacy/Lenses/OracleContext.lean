/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.Legacy.Lenses.OracleStatement
public import ArkLib.ProofSystem.Whir.Spec.Legacy.Lenses.Witness

/-! # WHIR: oracle context lens into sumcheck -/

@[expose]
public section Public

namespace Whir.Spec.OracleContext

noncomputable def sumcheckLens
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  {degZ degX : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1)) :
  OracleContext.ExecutableLens
    (OuterStmtIn := Statement F num_vars degZ degX)
    (InnerStmtIn := (Sumcheck.Spec.StatementRound F num_vars 0))
    (InnerStmtOut := (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds))
    (OuterStmtOut :=
      (Statement F num_vars degZ degX) ×
      (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    )
    (OuterOStmtIn := OracleStatementPre domain)
    (InnerOStmtIn := Sumcheck.Spec.OracleStatement F num_vars (degZ + degX))
    (InnerOStmtOut := Sumcheck.Spec.OracleStatement F num_vars (degZ + degX))
    (OuterOStmtOut := OracleStatementPre domain)
    (OuterWitIn := WitnessPreSumcheck F num_vars)
    (InnerWitIn := Unit)
    (InnerWitOut := Unit)
    (OuterWitOut := WitnessPreSumcheck F num_vars)
where
  stmt := OracleStatement.sumcheckExecutableLens
    domain num_vars num_sumcheck_rounds
  wit := Witness.sumcheckLens
    domain num_vars num_sumcheck_rounds


end Whir.Spec.OracleContext

end Public
