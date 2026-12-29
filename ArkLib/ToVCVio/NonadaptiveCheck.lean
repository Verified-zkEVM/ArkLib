/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import VCVio.CryptoFoundations.VectorCommitment.NonadaptiveCheck
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import VCVio.OracleComp.MapLens

/-!
# Hash queries of nonadaptive vector commitments

`OracleSpec.QueryLog.isTotalQueryBound_recheck` bounds the queries of a log recheck.
`DetVectorCommitment.isTotalQueryBound_check` transfers the prescribed log length to the
deterministic check, including the case of a malformed proof.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open OracleComp OracleSpec

/-- `QueryLog.recheck` makes one query per logged entry. -/
theorem OracleSpec.QueryLog.isTotalQueryBound_recheck {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [∀ t, DecidableEq (spec.Range t)] (log : QueryLog spec) :
    IsTotalQueryBound (QueryLog.recheck log) log.length := by
  rw [QueryLog.recheck]
  generalize true = acc
  induction log generalizing acc with
  | nil => exact isTotalQueryBound_pure _ _
  | cons p log ih =>
      rw [List.foldlM_cons, List.length_cons, Nat.add_comm]
      refine isTotalQueryBound_bind ?_ ih
      rw [QueryLog.recheckStep]
      exact (isTotalQueryBound_query_bind_iff).2 ⟨Nat.one_pos, fun _ => isTotalQueryBound_pure _ _⟩

/-- A commitment with a nonadaptive check makes at most `qVC` hash queries on each batch. -/
theorem DetVectorCommitment.isTotalQueryBound_check {X Y Sym Cm Td Pf : Type} {len : ℕ}
    [DecidableEq Y] (vc : DetVectorCommitment X Y Sym Cm Td Pf len)
    (check : vc.toVectorCommitment.NonadaptiveCheck) (cm : Cm) (ans : PartialVec len Sym)
    (pf : Pf) : IsTotalQueryBound (vc.check cm ans pf) (check.qVC ans.dom.card) := by
  have lift (oa : OracleComp (X →ₒ Y) Bool) (n : ℕ) :
      IsTotalQueryBound (liftComp oa (unifSpec + (X →ₒ Y))) n ↔ IsTotalQueryBound oa n := by
    rw [liftComp_add_right_eq_mapLens, isTotalQueryBound_mapLens_iff _ (fun _ =>
      Function.surjective_id)]
  rw [← lift]
  change IsTotalQueryBound (vc.toVectorCommitment.check cm ans pf) _
  rw [check.check_eq, lift]
  cases h : check.log cm ans pf with
  | none => exact isTotalQueryBound_pure _ _
  | some log => exact (log.isTotalQueryBound_recheck).mono (check.length_le cm ans pf log h)
