/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.General.RoundTypes
public import ArkLib.ProofSystem.Whir.Spec.General.PSpec
public import ArkLib.ProofSystem.Whir.Spec.General.FoldingParams
public import ArkLib.ProofSystem.Whir.Spec.General.ProverFinal
public import ArkLib.ProofSystem.Whir.Spec.General.VerifierFinal

@[expose]
public section Public

namespace Whir

namespace Spec

noncomputable def reductionRound
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars)
  (round : Fin params.num_whir_rounds) :
  OracleReduction
    (oSpec    := oSpec)
    (StmtIn   := StatementRound F num_vars params.num_sumcheck_rounds round.castSucc)
    (OStmtIn  := OracleStatementRound domain params.num_sumcheck_rounds round.castSucc)
    (WitIn    := WitnessRound F num_vars params.num_sumcheck_rounds round.castSucc)
    (StmtOut  := StatementRound F num_vars params.num_sumcheck_rounds round.succ)
    (OStmtOut := OracleStatementRound domain params.num_sumcheck_rounds round.succ)
    (WitOut   := WitnessRound F num_vars params.num_sumcheck_rounds round.succ)
    (pSpec    := pSpecDefeqViable domain num_vars params.num_sumcheck_rounds
                  (params.num_queries round.1) round (params.num_sumcheck_rounds_lt
                  (round := round.castSucc))) :=
  oracleReduction
    oSpec
    (subdomainRec domain params.num_sumcheck_rounds round)
    (numVarsRec num_vars params.num_sumcheck_rounds round)
    ⟨params.num_sumcheck_rounds round, params.num_sumcheck_rounds_lt (round := round.castSucc)⟩
    (by simpa [Fin.lt_def] using params.num_sumcheck_rounds_pos round round.isLt.le)
    (params.num_queries round.1)


noncomputable def lastRound
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars) :
  letI round := params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds round
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨
      params.num_sumcheck_rounds round,
      params.num_sumcheck_rounds_lt (round := Fin.last _)
    ⟩
  OracleReduction
    (oSpec    := oSpec)
    (StmtIn   := StatementRound F num_vars params.num_sumcheck_rounds (Fin.last round))
    (OStmtIn  := OracleStatementPre (subdomainRec domain params.num_sumcheck_rounds round))
    (WitIn    := WitnessPreSumcheck F remaining_vars)
    (StmtOut  := StatementRound F num_vars params.num_sumcheck_rounds (Fin.last round) ×
                 Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds)
    (OStmtOut := OracleStatementMid (subdomainRec domain params.num_sumcheck_rounds round))
    (WitOut   := WitnessPreSumcheck F remaining_vars)
    (pSpec    := Sumcheck.Spec.pSpec F 2 last_num_sumcheck_rounds) :=
  letI ω := subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨
      params.num_sumcheck_rounds params.num_whir_rounds,
      (params.num_sumcheck_rounds_lt (round := Fin.last _))
    ⟩
  sumcheckReduction
    oSpec
    ω
    remaining_vars
    last_num_sumcheck_rounds
    (by grind)

noncomputable def reduction
  {OSpecIdx : Type}
  (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  {num_vars : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars) :=
  OracleReduction.seqCompose
    (Stmt  := StatementRound F num_vars params.num_sumcheck_rounds)
    (OStmt := OracleStatementRound domain params.num_sumcheck_rounds)
    (Wit   := WitnessRound F num_vars params.num_sumcheck_rounds)
    (R     := reductionRound oSpec domain params)

noncomputable def reductionWithLastRound
  {OSpecIdx : Type}
  (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order num_vars : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars)
:=
  OracleReduction.append
    (reduction oSpec domain params)
    (lastRound oSpec domain params)

noncomputable def reductionFinal
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars)
:
  letI lastRound := Fin.last params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨params.num_sumcheck_rounds params.num_whir_rounds,
      params.num_sumcheck_rounds_lt (round := lastRound)⟩
  OracleReduction
    (oSpec := oSpec)
    (StmtIn :=
      StatementRound F num_vars params.num_sumcheck_rounds lastRound ×
      Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds)
    (OStmtIn :=
      OracleStatementMid
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds))
    (StmtOut :=
      StatementRound F num_vars params.num_sumcheck_rounds lastRound ×
      Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds)
    (OStmtOut :=
      OracleStatementMid
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds))
    (WitIn := WitnessPreSumcheck F remaining_vars)
    (WitOut := WitnessPreSumcheck F remaining_vars)
    (pSpec :=
      pSpecFinal
        F
        (remaining_vars - last_num_sumcheck_rounds)
        (params.num_queries params.num_whir_rounds)
        last_num_sumcheck_rounds
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds))
where
  prover := proverFinal oSpec domain params
  verifier := verifierFinal oSpec domain params

section

open ProtocolSpec

variable {m n : ℕ} {pSpec₁ : ProtocolSpec m} {pSpec₂ : ProtocolSpec n}
         {dir₁ : Fin m → Direction}
         {dir₂ : Fin n → Direction}
         {τ₁ : Fin m → Type}
         {τ₂ : Fin n → Type}

-- REVIEW: do we need this?
-- /--
-- This should replace the old instance
-- I just call it here with a different interface, so we should pilfer its body instead.
-- -/
-- local instance
--   [O₁ : ∀ i : MessageIdx ⟨dir₁, τ₁⟩, OracleInterface (τ₁ i.1)]
--   [O₂ : ∀ i : MessageIdx ⟨dir₂, τ₂⟩, OracleInterface (τ₂ i.1)]
--   {i : ProtocolSpec.MessageIdx ⟨Fin.vappend dir₁ dir₂, Fin.vappend τ₁ τ₂⟩} :
--   OracleInterface (Fin.vappend τ₁ τ₂ i.1) :=
--   ProtocolSpec.instOracleInterfaceMessageAppend (pSpec₁ := ⟨dir₁, τ₁⟩) (pSpec₂ := ⟨dir₂, τ₂⟩) _

noncomputable def reductionFinalFull
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars)
:=
  OracleReduction.append
    (reductionWithLastRound oSpec domain params)
    (reductionFinal oSpec domain params)

end

-- #print axioms reductionFinalFull

end Spec

end Whir

end Public
