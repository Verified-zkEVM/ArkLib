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

noncomputable def verifierFinal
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
  OracleVerifier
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
    (pSpec :=
      pSpecFinal
        F
        (remaining_vars - last_num_sumcheck_rounds)
        (params.num_queries params.num_whir_rounds)
        last_num_sumcheck_rounds
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)) where
  verify s challenges := do
    let remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
    let k := params.num_sumcheck_rounds params.num_whir_rounds
    let αs : Fin k → F := s.2.challenges
    let f_hat_M : MvPolynomial.restrictDegree (Fin (remaining_vars - k)) F 1 ←
      OracleComp.queryBind
      (Sum.inr (Sum.inr ⟨⟨0, rfl⟩, ()⟩))
      (fun x => do return (.some x))
    let rs := challenges ⟨1, rfl⟩
    let gs : Vector F (params.num_queries params.num_whir_rounds) ←
      (Vector.finRange (params.num_queries params.num_whir_rounds)).mapM (fun ℓ => do
        let ω := subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds
        let z := rs ℓ
        let subdomainSize := 2 ^ subdomainRec_aux
          log_order params.num_sumcheck_rounds params.num_whir_rounds
        let values ← (Vector.finRange subdomainSize).mapM
          fun i =>
            if ω i ^ 2 ^ k = z.1
            then OptionT.mk (OracleComp.queryBind
              (Sum.inr (Sum.inl ⟨.CodeWord, ⟨ω i, Domain.CosetFftDomain.mem_toFinset_self⟩⟩))
              (fun y => pure (some y)))
            else pure 0
        return ProximityGap.iteratedFoldWord ω values.get k αs ((ω.subdomain k).log z))
    -- Decision phase - 3) a)
    guard (∀ ℓ : Fin (params.num_queries params.num_whir_rounds),
      MvPolynomial.eval (fun j => ((rs ℓ : F)) ^ (2 ^ j.val)) f_hat_M.val = gs.get ℓ)
    let w_hat_sum : F := ∑ b : Fin (remaining_vars - k) → Fin 2,
      let b : Fin (remaining_vars - k) → F := fun j => ((b j).val : F)
      MvPolynomial.eval
        (Fin.cases (MvPolynomial.eval b f_hat_M.val) (fun v : Fin remaining_vars =>
          if h : v.val < k
          then αs ⟨v.val, h⟩
          else b ⟨v.val - k, by omega⟩))
        s.1.weightPolynomial.val
    -- Decision phase - 3) c)
    guard (w_hat_sum = s.2.target)
    return s
  outputOracle := Sum.inl {
    embed := ⟨Sum.inl, Sum.inl_injective⟩
    hEq _ := rfl
    outputInterface_heq _ := HEq.rfl
  }

end Spec

end Whir

end Public
