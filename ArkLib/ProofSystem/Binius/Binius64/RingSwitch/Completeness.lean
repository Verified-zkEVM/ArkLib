/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Protocol

/-!
# Completeness of the Binius64 single-oracle ring-switched opening protocol

Composes perfect completeness of the ring-switching head (`ringSwitchHead_perfectlyComplete`)
with perfect completeness of `Binius64.Opening.openingProtocol` to obtain
`completenessWithOracle` with error `0` for every challenge oracle.

## Main definitions

* `Binius.Binius64.RingSwitch.ringSwitchInputRel`: honest input relation of
  `ringSwitchProtocol`.
* `Binius.Binius64.RingSwitch.ringSwitchMidInputRel`: intermediate product-sum relation
  between the head and the BaseFold opening tail.

## Main statements

* `Binius.Binius64.RingSwitch.ringSwitchHead_perfectlyComplete`: perfect completeness of the
  ring-switching head.
* `Binius.Binius64.RingSwitch.ringSwitch_perfectlyComplete`: `Choreo.PerfectlyComplete` for
  `ringSwitchProtocol`.
* `Binius.Binius64.RingSwitch.ringSwitch_completeness`: headline `completenessWithOracle` with
  error `0` for every challenge oracle.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Constructions 3.1 and 5.1.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitch

open Interactive Interactive.Choreo OracleComp
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Binius.Binius64.Opening
open Binius.FRIBinius.Protocol (packedOfInput multiplierSeq tableInnerProduct_multiplierSeq)
open RingSwitching.PrefixHead
open Sumcheck (Input)

/-- Honest input relation of `ringSwitchProtocol`: the claimed source evaluation holds for
`packedOfInput t` and the initial interleaved oracle `w₀` is `encodeInterleaved` of `t`. -/
def ringSwitchInputRel (config : AdditiveFri.Config) (s : ℕ) :
    Set ((RingSwitching.PrefixHead.Statement Ghash 7 (toFoldSchedule config).totalRounds s ×
        (Ghash → Fin (2 ^ config.logBatchSize) → Ghash)) ×
      Input Ghash 1 (toFoldSchedule config).totalRounds) :=
  {((stmt, w₀), t) |
    stmt.value = sourceEvaluation stmt.nPack stmt.zLow stmt.z stmt.surplus (packedOfInput t) ∧
    w₀ = encodeInterleaved gaoMateerBasisFn (toFoldSchedule config) t}

/-- Intermediate completeness relation after the ring-switching head. -/
def ringSwitchMidInputRel (config : AdditiveFri.Config) (s : ℕ) :
    Set ((OutputStatement Ghash 7 (toFoldSchedule config).totalRounds s ×
        (Ghash → Fin (2 ^ config.logBatchSize) → Ghash)) ×
      Input Ghash 1 (toFoldSchedule config).totalRounds) :=
  {((out, w₀), t) |
    out.target = tableInnerProduct (toFoldSchedule config).totalRounds
      (multiplierSeq ghashBasis out) t ∧
    w₀ = encodeInterleaved gaoMateerBasisFn (toFoldSchedule config) t}

/-- Perfect completeness of the ring-switching head carrying the packed multilinear witness. -/
theorem ringSwitchHead_perfectlyComplete (config : AdditiveFri.Config) (s : ℕ) :
    PerfectlyComplete (ringSwitchHeadScript config s)
      (ringSwitchInputRel config s) (ringSwitchMidInputRel config s) := by
  rintro ⟨stmt, w₀⟩ t ⟨hval, hw₀⟩ obs hobs
  have hrec : stmt.value = reconstruct stmt.zLow
      (honestColumns stmt.nPack stmt.z stmt.surplus (packedOfInput t)) :=
    hval.trans (reconstruct_honestColumns stmt.nPack stmt.zLow stmt.z stmt.surplus
      (packedOfInput t)).symm
  simp only [Choreo.jointRun, ringSwitchHeadScript, withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_check, Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨row, -, rfl⟩, rfl⟩ := hobs
  simp only [hrec, decide_true, List.all_nil, Bool.and_true, ite_true]
  refine ⟨trivial, ?_, hw₀⟩
  rw [batchColumns_honestColumns, tableInnerProduct_multiplierSeq]

/-- Perfect completeness of the BaseFold opening tail for Binius64 ring switching. -/
theorem ringSwitchTail_perfectlyComplete (config : AdditiveFri.Config) (s : ℕ)
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    PerfectlyComplete (ringSwitchTailScript config s)
      (ringSwitchMidInputRel config s) Set.univ := by
  rintro ⟨out, w₀⟩ t ⟨htarget, hw₀⟩ obs hobs
  exact opening_perfectlyComplete config hValid hDom
    ((out.target, multiplierSeq ghashBasis out), w₀) t ⟨htarget, hw₀⟩ obs hobs

/-- **Perfect completeness (`Choreo.PerfectlyComplete`) of Binius64 single-oracle
ring-switched opening**: every honest run from `ringSwitchInputRel` accepts. -/
theorem ringSwitch_perfectlyComplete (config : AdditiveFri.Config) (s : ℕ)
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength) :
    PerfectlyComplete (ringSwitchProtocol config s)
      (ringSwitchInputRel config s) Set.univ := by
  rw [ringSwitchProtocol_eq_bind]
  exact (ringSwitchHead_perfectlyComplete config s).bind
    (ringSwitchTail_perfectlyComplete config s hValid hDom)

/-- **Completeness of Binius64 single-oracle ring-switched opening**: for every challenge
oracle `oracle`, the projected oracle reduction is complete with error `0` from
`ringSwitchInputRel`. -/
theorem ringSwitch_completeness (config : AdditiveFri.Config) (s : ℕ)
    (hValid : config.IsValid) (hDom : FitsGhash config.logLength)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (ringSwitchProtocolSpec config))) :
    (oracleReduction (ringSwitchProtocol config s)).completenessWithOracle oracle
      (ringSwitchInputRel config s) Set.univ 0 :=
  (ringSwitch_perfectlyComplete config s hValid hDom).completeness oracle

end Binius.Binius64.RingSwitch
