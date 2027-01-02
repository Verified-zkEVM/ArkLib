/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Protocol
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Completeness

/-!
# Completeness of generic lifted multi-opening

This module proves that `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProtocol` is
perfectly complete for every field `L` of characteristic `2`, every basis sequence `β : ℕ → L`
with `Wⱼ(βⱼ) ≠ 0` for `j < cfg.logDimension`, and every valid opening-profile schedule
`cfg : LiftedSchedule`: whenever every input relation holds on `w`, `w` matches the mask layout,
and the committed multi-oracle data equals `encodeMultiOracle β cfg w`, every honest run accepts
with error `0` (`liftedMultiOpening_completeness`).

## Main definitions

* `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningInputRel`: honest input relation
  requiring all relations to hold on `w`, `w.matchesLayout`, and `d = encodeMultiOracle β cfg w`.

## Main statements

* `Binius.BinaryBasefold.LiftedMultiOpening.liftedHead_perfectlyComplete`: the lifted
  multi-opening head maps `liftedMultiOpeningInputRel` into `scheduledInputRel`.
* `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_perfectlyComplete`: every honest
  run accepts (`Choreo.PerfectlyComplete`).
* `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_completeness`:
  `completenessWithOracle` with error `0` for every challenge oracle.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.LiftedMultiOpening

open Interactive Interactive.Choreo OracleComp
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled

variable {L : Type} [Field L] [DecidableEq L]

/-- Honest input relation of `liftedMultiOpeningProtocol`: `relations.length ≤ cap`, `w` matches
the mask layout of `cfg`, every relation in `relations` holds on `w`, and the committed oracles
equal `encodeMultiOracle β cfg w`. -/
def liftedMultiOpeningInputRel (β : ℕ → L) (cfg : LiftedSchedule) (cap : ℕ) :
    Set ((List (LiftedRelation L cfg) × (multiOracleBundle L cfg).Data) × LiftedWitness L cfg) :=
  {((relations, d), w) |
    (relations.length ≤ cap) ∧
    w.matchesLayout ∧
    (∀ r ∈ relations, r.holds w) ∧
    d = encodeMultiOracle β cfg w}

omit [DecidableEq L] in
private theorem combineRelations_holds_of_forall {cfg : LiftedSchedule}
    {relations : List (LiftedRelation L cfg)} {w : LiftedWitness L cfg}
    (hholds : ∀ r ∈ relations, r.holds w) (μ : L) :
    (combineRelations relations μ).claim =
      relationSum w.message (combineRelations relations μ) := by
  rw [combineRelations_claim, relationSum_combineRelations]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := hholds (relations.get j) (List.get_mem relations j)
  rw [hj]

/-- Perfect completeness of `unmaskedHeadScript` into `scheduledInputRel`. -/
theorem unmaskedHead_perfectlyComplete (β : ℕ → L) (cfg : LiftedSchedule) (cap : ℕ)
    (hProfile : cfg.hasOpeningProfile = true) :
    PerfectlyComplete (unmaskedHeadScript β cfg)
      (liftedMultiOpeningInputRel β cfg cap)
      (scheduledInputRel β cfg.suffixSchedule) := by
  rintro ⟨relations, d⟩ w ⟨_, hw, hholds, rfl⟩ obs hobs
  simp only [Choreo.jointRun, unmaskedHeadScript, withInputOracles] at hobs
  rw [Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_proverUpdate, Choreo.liftUnif_pure, pure_bind,
    Choreo.jointRunAux_finish, simulateQ_pure, support_bind, support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, VerifierComp.eval_monadPure] at hobs
  obtain ⟨μ, -, rfl⟩ := hobs
  refine ⟨rfl, ?_, ?_⟩
  · rw [tableInnerProduct_combinedMultiplier_eq_relationSum cfg hProfile w none]
    exact combineRelations_holds_of_forall hholds μ
  · funext x lane
    exact virtualInterleavedWord_encodeMultiOracle β cfg hProfile w hw none x lane

/-- Perfect completeness of `maskedHeadScript` into `scheduledInputRel`. -/
theorem maskedHead_perfectlyComplete (β : ℕ → L) (cfg : LiftedSchedule) (cap : ℕ)
    (hProfile : cfg.hasOpeningProfile = true) :
    PerfectlyComplete (maskedHeadScript β cfg)
      (liftedMultiOpeningInputRel β cfg cap)
      (scheduledInputRel β cfg.suffixSchedule) := by
  rintro ⟨relations, d⟩ w ⟨_, hw, hholds, rfl⟩ obs hobs
  simp only [Choreo.jointRun, maskedHeadScript, withInputOracles] at hobs
  rw [Choreo.jointRunAux_challenge] at hobs
  simp only [mem_support_bind_iff, mem_support_pure_iff,
    Choreo.support_simulateQ_liftChalChallenge] at hobs
  obtain ⟨μ, -, obs₁, hobs₁, rfl⟩ := hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs₁
  dsimp only at hobs₁
  simp only [mem_support_bind_iff, mem_support_pure_iff,
    Choreo.support_simulateQ_liftChalMessage] at hobs₁
  obtain ⟨obs₂, hobs₂, rfl⟩ := hobs₁
  rw [Choreo.jointRunAux_challenge] at hobs₂
  simp only [Choreo.jointRunAux_proverUpdate, Choreo.liftUnif_pure, pure_bind,
    Choreo.jointRunAux_finish, simulateQ_pure, mem_support_bind_iff, mem_support_pure_iff,
    VerifierComp.eval_monadPure] at hobs₂
  obtain ⟨γ, -, rfl⟩ := hobs₂
  refine ⟨rfl, ?_, ?_⟩
  · rw [tableInnerProduct_combinedMultiplier_eq_relationSum cfg hProfile w (some γ),
      combineRelations_holds_of_forall hholds μ]
  · funext x lane
    exact virtualInterleavedWord_encodeMultiOracle β cfg hProfile w hw (some γ) x lane

/-- Perfect completeness of `liftedHeadScript` into `scheduledInputRel`. -/
theorem liftedHead_perfectlyComplete (β : ℕ → L) (cfg : LiftedSchedule) (cap : ℕ)
    (hProfile : cfg.hasOpeningProfile = true) :
    PerfectlyComplete (liftedHeadScript β cfg)
      (liftedMultiOpeningInputRel β cfg cap)
      (scheduledInputRel β cfg.suffixSchedule) := by
  have haux : ∀ masked : Bool,
      PerfectlyComplete (liftedHeadScriptAux β cfg masked)
        (liftedMultiOpeningInputRel β cfg cap)
        (scheduledInputRel β cfg.suffixSchedule)
    | false => unmaskedHead_perfectlyComplete β cfg cap hProfile
    | true => maskedHead_perfectlyComplete β cfg cap hProfile
  exact haux cfg.isMasked

/-- **Perfect completeness of generic lifted multi-opening**: every honest run accepts whenever
`CharP L 2`, `Wⱼ(βⱼ) ≠ 0` for `j < cfg.logDimension`, and `cfg.hasOpeningProfile = true`. -/
theorem liftedMultiOpening_perfectlyComplete [CharP L 2] (β : ℕ → L) (cfg : LiftedSchedule)
    (cap : ℕ) (hProfile : cfg.hasOpeningProfile = true)
    (hβ : ∀ j < cfg.logDimension, subspaceVanishing β j (β j) ≠ 0) :
    PerfectlyComplete (liftedMultiOpeningProtocol β cfg)
      (liftedMultiOpeningInputRel β cfg cap) Set.univ := by
  rw [liftedMultiOpeningProtocol_eq_bind]
  exact (liftedHead_perfectlyComplete β cfg cap hProfile).bind
    (scheduledBasefold_perfectlyComplete β cfg.suffixSchedule hβ)

/-- **Completeness of generic lifted multi-opening** (`completenessWithOracle`, error `0` for every
challenge oracle). -/
theorem liftedMultiOpening_completeness [CharP L 2] (β : ℕ → L) (cfg : LiftedSchedule) (cap : ℕ)
    (hProfile : cfg.hasOpeningProfile = true)
    (hβ : ∀ j < cfg.logDimension, subspaceVanishing β j (β j) ≠ 0)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (liftedMultiOpeningProtocolSpec L cfg))) :
    (Choreo.oracleReduction (liftedMultiOpeningProtocol β cfg)).completenessWithOracle oracle
      (liftedMultiOpeningInputRel β cfg cap) Set.univ 0 :=
  (liftedMultiOpening_perfectlyComplete β cfg cap hProfile hβ).completeness oracle

end Binius.BinaryBasefold.LiftedMultiOpening
