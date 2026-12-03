/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Sumcheck.Reduction
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.FoldVerifier
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.FoldProver

/-! # WHIR: a single round -/

@[expose]
public section

namespace Whir

namespace Spec

-- TODO why does this need declaring manually?
instance
  {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars deg : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (num_queries : ℕ)
  (i :
    (Sumcheck.Spec.pSpec F (2 * deg) ↑num_sumcheck_rounds ++ₚ
      foldPSpec domain num_sumcheck_rounds num_queries).MessageIdx) :
  OracleInterface
    ((Sumcheck.Spec.pSpec F (2 * deg) ↑num_sumcheck_rounds ++ₚ
      foldPSpec domain num_sumcheck_rounds num_queries).Message
    i) :=
  ProtocolSpec.instOracleInterfaceMessageAppend i

noncomputable def foldReduction
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  {deg : ℕ} [NeZero deg]
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
  (num_queries : ℕ) :
  OracleReduction
    oSpec
    (StmtIn := (Statement F num_vars deg) ×
      (Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds)
    )
    (OStmtIn := (OracleStatementMid domain deg))
    (WitIn := WitnessPreSumcheck F num_vars)
    (StmtOut := (Statement F (num_vars - num_sumcheck_rounds) deg))
    (OStmtOut := (OracleStatementPre (domain.subdomain num_sumcheck_rounds)))
    (WitOut := WitnessPreSumcheck F (num_vars - num_sumcheck_rounds))
    (pSpec := foldPSpec domain num_sumcheck_rounds num_queries)
where
  prover := foldProver oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds num_queries
  verifier :=
    foldVerifier oSpec domain num_vars num_sumcheck_rounds num_queries

noncomputable def oracleReduction
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  {deg : ℕ} [NeZero deg]
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
  (num_queries : ℕ) :
  OracleReduction
    oSpec
    (StmtIn := Statement F num_vars deg)
    (OStmtIn := OracleStatementPre domain)
    (WitIn := WitnessPreSumcheck F num_vars)
    (StmtOut := Statement F (num_vars - num_sumcheck_rounds) deg)
    (OStmtOut := OracleStatementPre (domain.subdomain num_sumcheck_rounds))
    (WitOut := WitnessPreSumcheck F (num_vars - num_sumcheck_rounds))
    (pSpec :=
      Sumcheck.Spec.pSpec F (deg := 2 * deg) num_sumcheck_rounds ++ₚ
      foldPSpec domain num_sumcheck_rounds num_queries
    ) :=
  OracleReduction.append
  (sumcheckReduction oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds)
  (foldReduction oSpec domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds num_queries)

end Spec

end Whir

end
