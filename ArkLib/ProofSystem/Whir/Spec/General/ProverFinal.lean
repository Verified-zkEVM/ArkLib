/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.General.RoundTypes
public import ArkLib.ProofSystem.Whir.Spec.General.PSpec
public import ArkLib.ProofSystem.Whir.Spec.General.FoldingParams

@[expose]
public section Public

namespace Whir

namespace Spec

noncomputable def proverFinal
  {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {OSpecIdx : Type}
  {log_order : ℕ}
  {num_vars : ℕ}
  (oSpec : OracleSpec OSpecIdx)
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (params : FoldingParams num_vars) :
  letI lastRound := Fin.last params.num_whir_rounds
  letI remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
  letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
    ⟨params.num_sumcheck_rounds params.num_whir_rounds,
      params.num_sumcheck_rounds_lt (round := lastRound)⟩
  OracleProver
    (oSpec := oSpec)
    (StmtIn :=
      StatementRound F num_vars params.num_sumcheck_rounds lastRound ×
      Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds)
    (OStmtIn :=
      OracleStatementMid
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
    )
    (WitIn := WitnessPreSumcheck F remaining_vars)
    (StmtOut :=
      StatementRound F num_vars params.num_sumcheck_rounds lastRound ×
      Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds)
    (OStmtOut :=
      OracleStatementMid
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds))
    (WitOut := WitnessPreSumcheck F remaining_vars)
    (pSpec :=
      pSpecFinal
        F
        (remaining_vars - last_num_sumcheck_rounds)
        (params.num_queries params.num_whir_rounds)
        last_num_sumcheck_rounds
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
    ) :=
    letI lastRound := Fin.last params.num_whir_rounds
    let remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
    letI last_num_sumcheck_rounds : Fin (remaining_vars + 1) :=
      ⟨params.num_sumcheck_rounds params.num_whir_rounds,
        params.num_sumcheck_rounds_lt (round := lastRound)⟩
    {
    PrvState := fun _ ↦
      (
        (StatementRound F num_vars params.num_sumcheck_rounds lastRound ×
          Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds) ×
        (∀ j, OracleStatementMid (
          subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds) j)
      ) ×
      WitnessPreSumcheck F remaining_vars

    input := id
    sendMessage := fun i state ↦
      match i with
      | ⟨0, _⟩ =>
        let f_hat := state.2.f_hat.val
        letI num_vars := (numVarsRec num_vars params.num_sumcheck_rounds lastRound.val)
        letI num_args := num_vars - params.num_sumcheck_rounds params.num_whir_rounds
        let challenges := MvPolynomial.C ∘ state.1.1.2.challenges
        let args : Fin num_args → MvPolynomial (Fin num_args) F :=
          fun (i : Fin num_args) ↦ MvPolynomial.X i
        let f_hat_applied := MvPolynomial.eval₂
          MvPolynomial.C
          (fun i =>
            (Fin.vappend challenges args)
            (Fin.cast
              (Nat.add_sub_of_le (Nat.lt_succ_iff.mp last_num_sumcheck_rounds.isLt)).symm i))
          f_hat
        pure ⟨⟨f_hat_applied,
          Utils.eval₂_vappend_C_X_mem_restrictDegree_one _ challenges (fun _ => ⟨_, rfl⟩) f_hat
            state.2.f_hat.property⟩, state⟩
      | ⟨1, h⟩ => nomatch h
    receiveChallenge := fun i s ↦
      match i with
      | ⟨0, h⟩ => nomatch h
      | ⟨1, _⟩ => pure fun _ ↦ s
    output := fun x ↦ pure x
    }

end Spec

end Whir

end Public
