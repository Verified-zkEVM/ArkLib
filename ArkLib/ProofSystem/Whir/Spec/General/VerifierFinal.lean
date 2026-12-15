/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland
-/
module

public import ArkLib.ProofSystem.Whir.Spec.General.FoldingParams
public import ArkLib.ProofSystem.Whir.Spec.General.PSpec
public import ArkLib.ProofSystem.Whir.Spec.SingleRound.Folding

/-! # WHIR: verifier of the final step -/

@[expose]
public section Public

namespace Whir

namespace Spec

open MvPolynomial in
noncomputable def verifierFinal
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
  letI whirStatement := StatementRound F num_vars degZ degX params.num_sumcheck_rounds lastRound
  letI sumcheckStatement := Sumcheck.Spec.StatementRound F remaining_vars last_num_sumcheck_rounds
  OracleVerifier
    (oSpec := oSpec)
    (StmtIn := whirStatement × sumcheckStatement)
    (OStmtIn := OracleStatementPre domainRound)
    (StmtOut := whirStatement × sumcheckStatement)
    (OStmtOut := OracleStatementPre domainRound)
    (pSpec :=
      pSpecFinal
        F
        (remaining_vars - last_num_sumcheck_rounds)
        (params.num_queries params.num_whir_rounds)
        last_num_sumcheck_rounds
        domainRound) where
  verify s challenges := do
    let remaining_vars := numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds
    let k := params.num_sumcheck_rounds params.num_whir_rounds
    let αs : Fin k → F := s.2.challenges
    let f_hat_M : F⦃≤1⦄[X Fin (remaining_vars - k)] ←
      OracleComp.queryBind
      (Sum.inr (Sum.inr ⟨⟨0, rfl⟩, ()⟩))
      (fun x => do return (.some x))
    let rs := challenges ⟨1, rfl⟩
    let ω := subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds
    let gs : Vector F (params.num_queries params.num_whir_rounds) ←
      (Vector.finRange (params.num_queries params.num_whir_rounds)).mapM (fun ℓ =>
        foldAtPointRec
          ω
          (fun i => OptionT.mk (OracleComp.queryBind
            (Sum.inr (Sum.inl ⟨.CodeWord, ⟨ω i, Domain.CosetFftDomain.mem_toFinset_self⟩⟩))
            (fun y => pure (some y))))
          αs (rs ℓ))
    -- Decision phase - 3) a)
    guard (∀ ℓ : Fin (params.num_queries params.num_whir_rounds),
      f_hat_M.val.eval (fun j => (ω.subdomain k (rs ℓ)) ^ (2 ^ j.val)) = gs.get ℓ)
    let w_hat_sum : F := ∑ b : Fin (remaining_vars - k) → Fin 2,
      let b : Fin (remaining_vars - k) → F := fun j => ((b j).val : F)
      s.1.weightPolynomial.val.eval
        (Fin.cases (f_hat_M.val.eval b) (fun v : Fin remaining_vars =>
          if h : v.val < k
          then αs ⟨v.val, h⟩
          else b ⟨v.val - k, by omega⟩))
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
