/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Opening.Protocol
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Bridge
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Scheduled.Completeness

/-!
# Completeness of the Binius64 single-oracle opening proof

Instantiates `Binius.BinaryBasefold.Scheduled.scheduledBasefold_completeness` at `Ghash` with
`gaoMateerBasisFn` and `toFoldSchedule config`, giving perfect completeness
(`completenessWithOracle` with error `0`) for every valid configuration fitting inside the
128-element Gao–Mateer basis.

## Main definitions

* `Binius.Binius64.Opening.openingInputRel`: honest input relation of `openingProtocol`.

## Main statements

* `Binius.Binius64.Opening.subspaceVanishing_gaoMateerBasisFn_ne_zero`: `Wⱼ(βⱼ) ≠ 0` for
  every `j < 128`.
* `Binius.Binius64.Opening.opening_perfectlyComplete`: `Choreo.PerfectlyComplete` for
  `openingProtocol`.
* `Binius.Binius64.Opening.opening_completeness`: headline `completenessWithOracle` with
  error `0` for every challenge oracle.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open Interactive Interactive.Choreo OracleComp
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Sumcheck (Input)
open scoped Binius.Binius64

/-- Every ordered Gao–Mateer basis element `j < 128` has nonzero vanishing evaluation
`Wⱼ(βⱼ) ≠ 0`. -/
theorem subspaceVanishing_gaoMateerBasisFn_ne_zero (j : ℕ) (hj : j < ghashDegree) :
    subspaceVanishing gaoMateerBasisFn j (gaoMateerBasisFn j) ≠ 0 := by
  have _ : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have _ : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
  have _ : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  exact subspaceVanishing_self_ne_zero (ZMod 2) (d := 128) (β' := gaoMateerBasis)
    (fun k => gaoMateerBasisFn_eq k) hj

/-- Honest input relation of `openingProtocol`: the product-sum claim equals
`tableInnerProduct` and the initial interleaved oracle equals `encodeInterleaved`. -/
abbrev openingInputRel (config : AdditiveFri.Config) :
    Set (((Ghash × (ℕ → Ghash)) × (Ghash → Fin (2 ^ config.logBatchSize) → Ghash)) ×
      Input Ghash 1 (toFoldSchedule config).totalRounds) :=
  scheduledInputRel gaoMateerBasisFn (toFoldSchedule config)

/-- Perfect completeness (`Choreo.PerfectlyComplete`) of `openingProtocol`. -/
theorem opening_perfectlyComplete (config : AdditiveFri.Config) (hValid : config.IsValid)
    (hDom : FitsGhash config.logLength) :
    PerfectlyComplete (openingProtocol config) (openingInputRel config) Set.univ := by
  have hβ : ∀ j < (toFoldSchedule config).logDimension,
      subspaceVanishing gaoMateerBasisFn j (gaoMateerBasisFn j) ≠ 0 := fun j hj => by
    rw [toFoldSchedule_logDimension hValid] at hj
    have hlt : j < ghashDegree := by
      unfold FitsGhash AdditiveFri.Config.logLength at hDom; omega
    exact subspaceVanishing_gaoMateerBasisFn_ne_zero j hlt
  exact scheduledBasefold_perfectlyComplete gaoMateerBasisFn (toFoldSchedule config) hβ

/-- **Perfect completeness of the Binius64 single-oracle opening proof**: for every valid
configuration fitting in the 128-element GHASH basis and every challenge oracle `oracle`, the
oracle reduction accepts honest runs with error `0`. -/
theorem opening_completeness (config : AdditiveFri.Config) (hValid : config.IsValid)
    (hDom : FitsGhash config.logLength)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (openingProtocolSpec config))) :
    (oracleReduction (openingProtocol config)).completenessWithOracle oracle
      (openingInputRel config) Set.univ 0 :=
  (opening_perfectlyComplete config hValid hDom).completeness oracle

end Binius.Binius64.Opening
