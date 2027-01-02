/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Completeness
public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Completeness

/-!
# Completeness of the Binius64 lifted multi-opening proof

Instantiates `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_completeness` at `Ghash`
with `gaoMateerBasisFn` and `toLiftedSchedule config`, giving perfect completeness
(`completenessWithOracle` with error `0`) for every Binius64 opening-profile configuration fitting
inside the 128-element Gao–Mateer basis.

## Main definitions

* `Binius.Binius64.LiftedMultiOpening.liftedMultiOpeningInputRel`: honest input relation of
  `liftedMultiOpeningProtocol`.

## Main statements

* `Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_perfectlyComplete`:
  `Choreo.PerfectlyComplete` for `liftedMultiOpeningProtocol`.
* `Binius.Binius64.LiftedMultiOpening.liftedMultiOpening_completeness`: headline
  `completenessWithOracle` with error `0` for every challenge oracle.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.LiftedMultiOpening

open Interactive Interactive.Choreo OracleComp
open Binius.BinaryBasefold.LiftedMultiOpening (LiftedRelation LiftedWitness multiOracleBundle)
open Binius.Binius64.Opening (gaoMateerBasisFn subspaceVanishing_gaoMateerBasisFn_ne_zero)
open scoped Binius.Binius64

/-- Honest input relation of `liftedMultiOpeningProtocol`: at most `cap` multi-oracle evaluation
relations hold on the honest witness `w`, and the committed oracles match `encodeMultiOracle`. -/
abbrev liftedMultiOpeningInputRel (config : AdditiveFri.Batch.Config) (cap : ℕ) :
    Set ((List (LiftedRelation Ghash (toLiftedSchedule config)) ×
        (multiOracleBundle Ghash (toLiftedSchedule config)).Data) ×
      LiftedWitness Ghash (toLiftedSchedule config)) :=
  BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningInputRel gaoMateerBasisFn
    (toLiftedSchedule config) cap

/-- Perfect completeness (`Choreo.PerfectlyComplete`) of `liftedMultiOpeningProtocol`. -/
theorem liftedMultiOpening_perfectlyComplete (config : AdditiveFri.Batch.Config) (cap : ℕ)
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength) :
    PerfectlyComplete (liftedMultiOpeningProtocol config)
      (liftedMultiOpeningInputRel config cap) Set.univ := by
  have hValid : config.isValid = true := by
    simp only [hasOpeningProfile, Bool.and_eq_true] at hProfile; exact hProfile.1.1
  have hβ : ∀ j < (toLiftedSchedule config).logDimension,
      BinaryBasefold.subspaceVanishing gaoMateerBasisFn j (gaoMateerBasisFn j) ≠ 0 := fun j hj => by
    rw [toLiftedSchedule_logDimension hValid] at hj
    have hDom' : config.logDimension + config.logInvRate < ghashDegree := hDom
    exact subspaceVanishing_gaoMateerBasisFn_ne_zero j (by omega)
  exact BinaryBasefold.LiftedMultiOpening.liftedMultiOpening_perfectlyComplete
    gaoMateerBasisFn (toLiftedSchedule config) cap
    (toLiftedSchedule_hasOpeningProfile hProfile) hβ

/-- **Perfect completeness of the Binius64 lifted multi-opening proof**: for every valid
opening-profile configuration fitting in the 128-element GHASH basis and every challenge oracle
`oracle`, the oracle reduction accepts honest runs with error `0`. -/
theorem liftedMultiOpening_completeness (config : AdditiveFri.Batch.Config) (cap : ℕ)
    (hProfile : hasOpeningProfile config = true) (hDom : FitsGhash config.toFri.logLength)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (liftedMultiOpeningProtocolSpec config))) :
    (oracleReduction (liftedMultiOpeningProtocol config)).completenessWithOracle oracle
      (liftedMultiOpeningInputRel config cap) Set.univ 0 :=
  (liftedMultiOpening_perfectlyComplete config cap hProfile hDom).completeness oracle

end Binius.Binius64.LiftedMultiOpening
