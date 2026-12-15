/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Sumcheck.LiftContextOutput

/-! # WHIR: sumcheck phase of a round -/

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
  {degZ degX : ℕ}
  (num_sumcheck_rounds : Fin (num_vars + 1)) :
  OracleReduction
    oSpec
    (StmtIn := Statement F num_vars degZ degX)
    (OStmtIn := OracleStatementPre domain)
    (WitIn := WitnessPreSumcheck F num_vars)
    (StmtOut := (Statement F num_vars degZ degX) ×
      (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    )
    (OStmtOut := OracleStatementPre domain)
    (WitOut := WitnessPreSumcheck F num_vars)
    (Sumcheck.Spec.pSpec F (deg := degZ + degX) num_sumcheck_rounds) :=
  (sumcheckRounds oSpec F (booleanDomain F) num_vars (degZ + degX) num_sumcheck_rounds).liftContext
    (OracleContext.sumcheckLens domain num_vars num_sumcheck_rounds)
    (output oSpec domain num_vars num_sumcheck_rounds)

end Spec

end Whir

end
