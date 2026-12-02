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

public import Mathlib.Tactic

@[expose]
public section

namespace Whir

namespace Spec

section Composition

def output
  {ι : Type} (oSpec : OracleSpec ι)
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order : ℕ}
  (domain : Domain.SmoothCosetFftDomain log_order F)
  (num_vars : ℕ)
  (num_sumcheck_rounds : Fin (num_vars + 1))
  (h_num_sumcheck_rounds : num_sumcheck_rounds > 0)
: OracleVerifier.LiftContextOutput
  (OracleContext.sumcheckLens domain num_vars num_sumcheck_rounds h_num_sumcheck_rounds).stmt
  (
    Sumcheck.Spec.partialOracleVerifier
      (R := F)
      (deg := 2)
      (m := 2)
      (booleanDomain F)
      (n := num_vars)
      oSpec
      num_sumcheck_rounds
  )
where
  outputOracle := Sum.inr {
    materializeOutput challenges oracleStatement messages oracleIdx := match oracleIdx with
      | .CodeWord => oracleStatement .CodeWord
      | .SumcheckResult =>
        cast (by {
          -- TODO encapsulate
          aesop (add simp [sumcheckResultIdx, ProtocolSpec.sigmaMessageIdxToSeqCompose])
        }) (messages (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds))
    simulateOutputQuery challenges query :=
      let ⟨queryIdx, queryData⟩ := query
      match queryIdx with
        | .CodeWord => OracleComp.queryBind (Sum.inr (Sum.inl ⟨.CodeWord, queryData⟩)) (pure ·)
        | .SumcheckResult => OracleComp.queryBind (Sum.inr (Sum.inr
            ⟨sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds, cast (by {
              rewrite [sumcheckResultMessageType]
              rfl
            }) queryData⟩
          )) (fun data => do return (cast (by {
            simp only [ProtocolSpec.MessageIdx, ProtocolSpec.Message, OracleSpec.add_apply_inr,
                OracleInterface.toOracleSpec]
            have :
                (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds).val.splitSum.snd
                  = 0 := by
              obtain ⟨idx, h_idx⟩ := sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds
              by_contra
              have h_one : idx.splitSum.snd = 1 := by grind
              simp only [ProtocolSpec.seqCompose_dir, Nat.reduceAdd, Nat.add_zero,
                  Fin.vcons_fin_zero, Fin.vappend_zero] at h_idx
              rewrite [←idx.embedSum_splitSum, Fin.vflatten_embedSum, h_one] at h_idx
              reduce at h_idx
              simp at h_idx
            congr
            · simp only [ProtocolSpec.seqCompose_type, Nat.reduceAdd, Nat.add_zero, Nat.cast_ofNat,
                  Fin.vcons_fin_zero, Fin.vappend_zero, OracleStatementMid]
              rewrite [
                ←Fin.embedSum_splitSum
                  (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds).val,
                this,
                Fin.vflatten_embedSum
              ]
              rfl
            · simp only [ProtocolSpec.instOracleInterfaceMessageSeqCompose, Nat.reduceAdd,
                  Nat.add_zero, Fin.vcons_fin_zero, Nat.cast_ofNat, Fin.vappend_zero,
                  Fin.fflatten₂_eq_splitSum]
              rw! [this]
              simp only [Fin.isValue, Sumcheck.Spec.SingleRound.instOracleInterfaceMessagePSpec,
                  ProtocolSpec.instOracleInterfaceMessageAppend, Nat.reduceAdd, Nat.add_zero,
                  Fin.vcons_fin_zero, Nat.cast_ofNat, Fin.vappend_zero,
                  Sumcheck.Spec.SingleRound.instOI₂, Sumcheck.Spec.SingleRound.instOI₁,
                  ProtocolSpec.instOracleInterfaceMessageMkVconsDirectionP_to_VVempty,
                  ProtocolSpec.MessageIdx, ProtocolSpec.Message,
                  OracleInterface.instPolynomialDegreeLE, bind_pure_comp, Fin.fappend₂_zero,
                  Fin.fappend₂_succ, Fin.fconcat₂, Fin.reduceLast, Fin.fcons₂_zero, cast_eq]
              have {Y Z} (y : Y) (z : Z) : (fun x => y) z = y := rfl
              rewrite [←this (oracleInterfaceMid _ _)
                (sumcheckResultIdx F num_sumcheck_rounds h_num_sumcheck_rounds).2]
              clear this
              set lhs_fun := fun h' ↦ {
                Query := F
                toOC := _
                : OracleInterface _
              }
              set lhs_fun_cast := cast _ lhs_fun
              set rhs_fun := fun x ↦ oracleInterfaceMid domain _
              apply heq_apply
              · rfl
              · congr
                simp only [ProtocolSpec.seqCompose_type, Nat.reduceAdd, Nat.add_zero,
                    Nat.cast_ofNat, Fin.vcons_fin_zero, Fin.vappend_zero]
                rewrite [←Fin.embedSum_splitSum (sumcheckResultIdx _ _ _).val,
                  Fin.vflatten_embedSum]
                rewrite [this]
                reduce
                rfl
              · subst lhs_fun_cast
                apply (cast_heq_iff_heq _ _ _).mpr
                subst lhs_fun
                subst rhs_fun
                apply heq_funext
                · simp only [Fin.isValue, ProtocolSpec.seqCompose_dir, Nat.reduceAdd, Nat.add_zero,
                    Fin.vcons_fin_zero, Fin.vappend_zero, eq_iff_iff]
                  rewrite [←Fin.embedSum_splitSum (sumcheckResultIdx _ _ _).val,
                    Fin.vflatten_embedSum]
                  simp [this]
                · rfl
                · intro h h' heq
                  rfl
              · rfl
            · apply (cast_heq_iff_heq (a := queryData) _ _).mpr
              rfl
          }) data))
    simulateOutputQuery_eq challenges oStmt messages q := by
      obtain ⟨queryIdx, queryData⟩ := q
      fin_cases queryIdx
      · rfl
      · simp only [Fin.reduceFinMk, Fin.isValue, ProtocolSpec.MessageIdx, ProtocolSpec.Message,
          OracleSpec.add_apply_inr, PFunctor.FreeM.liftBind_eq, OracleSpec.ofPFunctor_toPFunctor,
          PFunctor.FreeM.bind_eq_bind, bind_pure_comp, simulateQ_map]
        rewrite [answer_cast, pure_cast]
        cbv
        simp only [Fin.isValue, Nat.reduceAdd, Nat.add_zero, Fin.vcons_fin_zero, Nat.cast_ofNat,
            Fin.vappend_zero, PFunctor.FreeM.pure_eq_pure]
        convert pure_cast _ _ _ _
        · simp [cast]
          rfl
  }

  materialize_eq := by
    intro _outerStatement challenges outerOracleStatement messages
    funext idx
    fin_cases idx
    · rfl
    · have := Sumcheck.Spec.partialOracleVerifier_materializeOutput_responsePoly_last
      apply eq_of_heq
      apply HEq.trans _ (this _ _ _ _ _ _ _ _ _ _).symm
      · grind
      · simp [OracleVerifier.materializeOutputOracle]
        rfl

end Composition

end Spec

end Whir

end
