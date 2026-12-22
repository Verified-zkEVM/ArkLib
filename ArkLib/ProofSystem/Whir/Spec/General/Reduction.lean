/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.General.ProverFinal
public import ArkLib.ProofSystem.Whir.Spec.General.VerifierFinal
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Composition

/-! # WHIR: the full oracle reduction -/

@[expose]
public section Public

namespace Whir

namespace Spec

noncomputable def reductionRound
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars)
  (round : Fin params.num_whir_rounds) :
  OracleReduction
    (oSpec    := oSpec)
    (StmtIn   := StatementRound F num_vars degZ degX params.num_sumcheck_rounds round.castSucc)
    (OStmtIn  := OracleStatementRound domain params.num_sumcheck_rounds round.castSucc)
    (WitIn    := WitnessRound F num_vars params.num_sumcheck_rounds round.castSucc)
    (StmtOut  := StatementRound F num_vars degZ degX params.num_sumcheck_rounds round.succ)
    (OStmtOut := OracleStatementRound domain params.num_sumcheck_rounds round.succ)
    (WitOut   := WitnessRound F num_vars params.num_sumcheck_rounds round.succ)
    (pSpec    := pSpecDefeqViable domain num_vars degZ degX params.num_sumcheck_rounds
                  (params.num_queries round.1) round (params.num_sumcheck_rounds_lt
                  (round := round.castSucc))) :=
  oracleReduction
    oSpec
    (subdomainRec domain params.num_sumcheck_rounds round)
    (numVarsRec num_vars params.num_sumcheck_rounds round)
    ⟨params.num_sumcheck_rounds round, params.num_sumcheck_rounds_lt (round := round.castSucc)⟩
    (params.num_queries round.1)


noncomputable def lastRound
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}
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
    (StmtIn   := StatementRound F num_vars degZ degX params.num_sumcheck_rounds (Fin.last round))
    (OStmtIn  := OracleStatementPre (subdomainRec domain params.num_sumcheck_rounds round))
    (WitIn    := WitnessPreSumcheck F remaining_vars)
    (StmtOut  := StatementRound F num_vars degZ degX params.num_sumcheck_rounds (Fin.last round) ×
                 Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds)
    (OStmtOut := OracleStatementPre (subdomainRec domain params.num_sumcheck_rounds round))
    (WitOut   := WitnessPreSumcheck F remaining_vars)
    (pSpec    := Sumcheck.Spec.pSpec F (degZ + degX) last_num_sumcheck_rounds) :=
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

noncomputable def reduction
  {OSpecIdx : Type}
  (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars) :=
  OracleReduction.seqCompose
    (Stmt  := StatementRound F num_vars degZ degX params.num_sumcheck_rounds)
    (OStmt := OracleStatementRound domain params.num_sumcheck_rounds)
    (Wit   := WitnessRound F num_vars params.num_sumcheck_rounds)
    (R     := reductionRound oSpec domain params)

noncomputable def reductionWithLastRound
  {OSpecIdx : Type}
  (oSpec : OracleSpec OSpecIdx)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order num_vars degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars) :=
  OracleReduction.append
    (reduction (degZ := degZ) (degX := degX) oSpec domain params)
    (lastRound (degZ := degZ) (degX := degX) oSpec domain params)

noncomputable def reductionFinal
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars) :
  letI lastRound := Fin.last params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨params.num_sumcheck_rounds params.num_whir_rounds,
      params.num_sumcheck_rounds_lt (round := lastRound)⟩
  letI domainRound := (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
  let whirStatement := StatementRound F num_vars degZ degX params.num_sumcheck_rounds lastRound
  let sumcheckStatement := Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds
  OracleReduction
    (oSpec := oSpec)
    (StmtIn := whirStatement × sumcheckStatement)
    (OStmtIn := OracleStatementPre domainRound)
    (StmtOut := whirStatement × sumcheckStatement)
    (OStmtOut := OracleStatementPre domainRound)
    (WitIn := WitnessPreSumcheck F remaining_vars)
    (WitOut := WitnessPreSumcheck F remaining_vars)
    (pSpec :=
      pSpecFinal
        F
        (remaining_vars - last_num_sumcheck_rounds)
        (params.num_queries params.num_whir_rounds)
        last_num_sumcheck_rounds
        domainRound)
where
  prover := proverFinal oSpec domain params
  verifier := verifierFinal oSpec domain params

section

open ProtocolSpec

/-- The protocol specification of the full WHIR oracle reduction: the WHIR rounds, the last
sumcheck, and the final step. -/
abbrev pSpecFull
    {F : Type} [Field F] [DecidableEq F]
    {log_order : ℕ}
    {num_vars : ℕ}
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (degZ degX : ℕ)
    (params : FoldingParams num_vars) :=
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨params.num_sumcheck_rounds params.num_whir_rounds,
      params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
  (ProtocolSpec.seqCompose fun round : Fin params.num_whir_rounds ↦
    pSpecDefeqViable domain num_vars degZ degX params.num_sumcheck_rounds
      (params.num_queries round.1) round
      (params.num_sumcheck_rounds_lt (round := round.castSucc))) ++ₚ
  Sumcheck.Spec.pSpec F (degZ + degX) last_num_sumcheck_rounds ++ₚ
  pSpecFinal
    F
    (remaining_vars - last_num_sumcheck_rounds)
    (params.num_queries params.num_whir_rounds)
    last_num_sumcheck_rounds
    (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)

-- TODO why do these need declaring manually?
instance
    {F : Type} [Field F] [DecidableEq F]
    {log_order : ℕ}
    {num_vars : ℕ}
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (degZ degX : ℕ)
    (params : FoldingParams num_vars) :
    ∀ i, OracleInterface ((pSpecFull domain degZ degX params).Message i) :=
  instOracleInterfaceMessageAppend

instance
    {F : Type} [Field F] [DecidableEq F] [SampleableType F]
    {log_order : ℕ}
    {num_vars : ℕ}
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (degZ degX : ℕ)
    (params : FoldingParams num_vars) :
    ∀ i, SampleableType ((pSpecFull domain degZ degX params).Challenge i) :=
  instSampleableTypeChallengeAppend

noncomputable def reductionFinalFull
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars degZ degX : ℕ} [NeZero degZ] [NeZero degX]
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars) :
  letI lastRound := Fin.last params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨params.num_sumcheck_rounds params.num_whir_rounds,
      params.num_sumcheck_rounds_lt (round := lastRound)⟩
  letI domainRound := (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
  OracleReduction
    (oSpec := oSpec)
    (StmtIn := StatementRound F num_vars degZ degX params.num_sumcheck_rounds
      (0 : Fin (params.num_whir_rounds + 1)))
    (OStmtIn := OracleStatementRound domain params.num_sumcheck_rounds
      (0 : Fin (params.num_whir_rounds + 1)))
    (WitIn := WitnessRound F num_vars params.num_sumcheck_rounds
      (0 : Fin (params.num_whir_rounds + 1)))
    (StmtOut := StatementRound F num_vars degZ degX params.num_sumcheck_rounds lastRound ×
      Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds)
    (OStmtOut := OracleStatementPre domainRound)
    (WitOut := WitnessPreSumcheck F remaining_vars)
    (pSpec := pSpecFull domain degZ degX params) :=
  OracleReduction.append
    (reductionWithLastRound (degZ := degZ) (degX := degX) oSpec domain params)
    (reductionFinal (degZ := degZ) (degX := degX) oSpec domain params)

end

#print axioms reductionFinalFull -- TODO(remove as the last thing WE EVER DO)

end Spec

end Whir

end Public
