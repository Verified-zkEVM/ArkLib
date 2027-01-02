/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri
public import ArkLib.ProofSystem.Binius.Binius64.Domain
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Protocol

/-!
# Main specification of the Binius64 single-oracle opening protocol

This module defines the main interactive specification of the Binius64 single-oracle opening
proof by directly instantiating `Binius.BinaryBasefold.Scheduled.scheduledBasefold` at the
GHASH field (`Ghash`) with its ordered 128-element Gao–Mateer basis (`gaoMateerBasisFn`) and
the folding schedule `toFoldSchedule config` derived from `AdditiveFri.Config`.

Because it reuses `BinaryBasefold.Scheduled` directly in `protocol` notation on
`ArkLib.Interactive`, every definition is 100% computable, and completeness
(`Opening.Completeness`) and round-by-round knowledge soundness (`Opening.Soundness`) are
direct instantiations of the generalized Binary Basefold theorems. `Opening.ArrayEquiv`
ties this main specification to the Rust-matching array verifier (`Opening.Spec.verify`).

## Main definitions

* `Binius.Binius64.Opening.gaoMateerBasisFn`: total `ℕ → Ghash` extension of `gaoMateerBasis`.
* `Binius.Binius64.Opening.toFoldSchedule`: converts `AdditiveFri.Config` to
  `Binius.BinaryBasefold.Scheduled.FoldSchedule`.
* `Binius.Binius64.Opening.openingProtocolSpec`, `openingProtocol`, `openingVerifier`,
  `openingProver`: main interactive opening specification, verifier, and honest prover.

## Main statements

* `Binius.Binius64.Opening.toFoldSchedule_logDimension`,
  `Binius.Binius64.Opening.toFoldSchedule_logDomain`,
  `Binius.Binius64.Opening.toFoldSchedule_totalRounds`,
  `Binius.Binius64.Opening.toFoldSchedule_blockWidth_pos`: schedule parameter identities for
  valid `AdditiveFri.Config` values.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Section 4.
* [Binius64 opening verifier][binius64-opening]

[binius64-opening]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/opening.rs

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open Interactive Interactive.Choreo
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Sumcheck (Input)

/-- Total `ℕ → Ghash` view of the 128-element ordered Gao–Mateer basis (`0` past index `127`). -/
def gaoMateerBasisFn (j : ℕ) : Ghash :=
  if h : j < ghashDegree then gaoMateerBasis ⟨j, h⟩ else 0

/-- Below `128`, `gaoMateerBasisFn` agrees definitionally with `gaoMateerBasis`. -/
@[simp]
theorem gaoMateerBasisFn_eq (j : Fin ghashDegree) :
    gaoMateerBasisFn j.val = gaoMateerBasis j :=
  dite_eq_left j.isLt

/-- Convert a Binius64 `AdditiveFri.Config` into a `BinaryBasefold.Scheduled.FoldSchedule`. -/
def toFoldSchedule (config : AdditiveFri.Config) : FoldSchedule where
  logBatchSize := config.logBatchSize
  widths := config.foldArities
  logTerm := config.logDimension - config.foldArities.sum
  logInvRate := config.logInvRate
  queryCount := config.queryCount

/-- Interleaved batch size of `toFoldSchedule`. -/
@[simp] theorem toFoldSchedule_logBatchSize (config : AdditiveFri.Config) :
    (toFoldSchedule config).logBatchSize = config.logBatchSize := rfl

/-- Folding widths of `toFoldSchedule`. -/
@[simp] theorem toFoldSchedule_widths (config : AdditiveFri.Config) :
    (toFoldSchedule config).widths = config.foldArities := rfl

/-- Terminal fold depth of `toFoldSchedule`. -/
@[simp] theorem toFoldSchedule_logTerm (config : AdditiveFri.Config) :
    (toFoldSchedule config).logTerm = config.logDimension - config.foldArities.sum := rfl

/-- Inverse rate of `toFoldSchedule`. -/
@[simp] theorem toFoldSchedule_logInvRate (config : AdditiveFri.Config) :
    (toFoldSchedule config).logInvRate = config.logInvRate := rfl

/-- Query count of `toFoldSchedule`. -/
@[simp] theorem toFoldSchedule_queryCount (config : AdditiveFri.Config) :
    (toFoldSchedule config).queryCount = config.queryCount := rfl

/-- Number of committed FRI blocks equals `config.foldArities.length`. -/
@[simp]
theorem toFoldSchedule_numBlocks (config : AdditiveFri.Config) :
    (toFoldSchedule config).numBlocks = config.foldArities.length :=
  rfl

/-- Prefix width at the last block equals `config.foldArities.sum`. -/
theorem toFoldSchedule_prefixWidth_last (config : AdditiveFri.Config) :
    (toFoldSchedule config).prefixWidth config.foldArities.length = config.foldArities.sum := by
  have haux : ∀ (l : List ℕ) (n : ℕ), n ≤ l.length →
      (FoldSchedule.prefixWidth ⟨config.logBatchSize, l,
        config.logDimension - config.foldArities.sum, config.logInvRate, config.queryCount⟩ n) =
        (l.take n).sum := by
    intro l n
    induction n with
    | zero => intro _; simp [FoldSchedule.prefixWidth]
    | succ n ih =>
      intro hn
      rw [FoldSchedule.prefixWidth, ih (by omega), FoldSchedule.blockWidth]
      have hlt : n < l.length := by omega
      rw [List.getD_eq_getElem _ _ hlt, List.take_succ_eq_append_getElem hlt,
        List.sum_append, List.sum_singleton]
  have h := haux config.foldArities config.foldArities.length le_rfl
  simpa [toFoldSchedule] using h

/-- For a valid `config`, `toFoldSchedule` has the same `logDimension`. -/
theorem toFoldSchedule_logDimension {config : AdditiveFri.Config} (hValid : config.IsValid) :
    (toFoldSchedule config).logDimension = config.logDimension := by
  have hsum : config.foldArities.sum ≤ config.logDimension := by
    simp only [AdditiveFri.Config.IsValid, AdditiveFri.Config.isValid, Bool.and_eq_true,
      decide_eq_true_eq] at hValid
    exact hValid.2
  unfold FoldSchedule.logDimension
  rw [toFoldSchedule_numBlocks, toFoldSchedule_prefixWidth_last]
  change config.foldArities.sum + (config.logDimension - config.foldArities.sum) =
    config.logDimension
  omega

/-- For a valid `config`, `toFoldSchedule` has the same `logDomain = config.logLength`. -/
theorem toFoldSchedule_logDomain {config : AdditiveFri.Config} (hValid : config.IsValid) :
    (toFoldSchedule config).logDomain = config.logLength := by
  unfold FoldSchedule.logDomain AdditiveFri.Config.logLength
  rw [toFoldSchedule_logDimension hValid]
  rfl

/-- For a valid `config`, `toFoldSchedule` has the same total number of challenges. -/
theorem toFoldSchedule_totalRounds {config : AdditiveFri.Config} (hValid : config.IsValid) :
    (toFoldSchedule config).totalRounds = config.challengeCount := by
  unfold FoldSchedule.totalRounds AdditiveFri.Config.challengeCount
  rw [toFoldSchedule_logDimension hValid]
  rfl

/-- For a valid `config`, every committed block has positive width. -/
theorem toFoldSchedule_blockWidth_pos {config : AdditiveFri.Config} (hValid : config.IsValid) :
    ∀ b < (toFoldSchedule config).numBlocks, 0 < (toFoldSchedule config).blockWidth b := by
  simp only [AdditiveFri.Config.IsValid, AdditiveFri.Config.isValid, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hValid
  intro b hb
  rw [FoldSchedule.blockWidth]
  change 0 < config.foldArities.getD b 0
  rw [List.getD_eq_getElem config.foldArities 0 hb]
  exact hValid.1 _ (List.getElem_mem hb)

/-- Valid Binius64 configurations with `FitsGhash config.logLength` satisfy the domain-size
inequality required by `BinaryBasefold.Scheduled`. -/
theorem schedule_rate_lt_ghash {config : AdditiveFri.Config} (hValid : config.IsValid)
    (hDom : FitsGhash config.logLength) :
    (toFoldSchedule config).logDimension + (toFoldSchedule config).logInvRate < 128 := by
  have h := toFoldSchedule_logDomain hValid
  unfold FoldSchedule.logDomain at h
  unfold FitsGhash ghashDegree at hDom
  omega

/-- Protocol specification of the Binius64 single-oracle opening proof. -/
abbrev openingProtocolSpec (config : AdditiveFri.Config) : OracleProtocolSpec :=
  scheduledProtocolSpec Ghash (toFoldSchedule config)

/-- **Main specification of the Binius64 single-oracle opening proof**: instantiates
`BinaryBasefold.Scheduled.scheduledBasefold` at `Ghash` with `gaoMateerBasisFn` and
`toFoldSchedule config`. -/
def openingProtocol (config : AdditiveFri.Config) :
    OracleScript (Ghash × (ℕ → Ghash)) (interleavedSlot Ghash config.logBatchSize).bundle
      Unit OracleBundle.empty
      (openingProtocolSpec config)
      (Input Ghash 1 (toFoldSchedule config).totalRounds)
      (Input Ghash 1 (toFoldSchedule config).totalRounds) :=
  scheduledBasefold gaoMateerBasisFn (toFoldSchedule config)

/-- Oracle verifier of the Binius64 single-oracle opening proof. -/
def openingVerifier (config : AdditiveFri.Config) :=
  oracleVerifier (openingProtocol config)

/-- Honest oracle prover of the Binius64 single-oracle opening proof. -/
def openingProver (config : AdditiveFri.Config) :=
  oracleProver (openingProtocol config)

end Binius.Binius64.Opening
