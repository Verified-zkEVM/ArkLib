/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Binius.BinaryBasefold.LiftedMultiOpening.Encoding

/-!
# Generic lifted multi-opening protocol on top of `BinaryBasefold.Scheduled`

This module defines the computable interactive oracle proof for **lifted multi-opening** over any
binary field `L` and basis sequence `β : ℕ → L`, written directly in ArkLib's `protocol` notation
by composing a lightweight multi-opening head with `BinaryBasefold.Scheduled.scheduledBasefold`:

1. **Horner relation batching (`μ : L`):** combines up to `cap` multi-oracle product-sum relations
   using powers `(1, μ, μ², …)` (`combineRelations`).
2. **Optional 1-bit linear blinding mask (`cfg.isMasked`):** when at least one committed oracle is
   ZK-masked (`logEarlyBatchSize = 1`), the prover sends `maskClaim : L`, the verifier draws
   `γ : L`, and the head folds the claim and every masked oracle linearly via
   `(1 - γ) · msg + γ · mask`.
3. **Lazy virtual lifting (`virtualInterleavedMap`):** packs all committed input oracles into a
   single virtual interleaved oracle in `(interleavedSlot L cfg.suffixSchedule.logBatchSize).bundle`
   whose queries translate lazily via `iteratedQuotient β layout.logLift` (`O(N)` leaf lookups per
   query repetition, zero materialization).
4. **Shared BaseFold tail (`scheduledBasefold`):** runs `BinaryBasefold.Scheduled.scheduledBasefold`
   unchanged on the resulting `(claim, combinedMultiplierSeq)` and virtual interleaved oracle.

Every definition in this file is computable.

## Main definitions

* `Binius.BinaryBasefold.LiftedMultiOpening.headProtocolSpec`: protocol spec of the Horner
  batching and optional 1-bit mask head.
* `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProtocolSpec`: composed
  `OracleProtocolSpec` of the head followed by `scheduledProtocolSpec`.
* `Binius.BinaryBasefold.LiftedMultiOpening.unmaskedHeadScript`,
  `Binius.BinaryBasefold.LiftedMultiOpening.maskedHeadScript`,
  `Binius.BinaryBasefold.LiftedMultiOpening.liftedHeadScript`: head `OracleScript` in `protocol`
  notation.
* `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProtocol`,
  `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningVerifier`,
  `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProver`: composed protocol, verifier,
  and honest prover.

## Main statements

* `Binius.BinaryBasefold.LiftedMultiOpening.liftedMultiOpeningProtocol_eq_bind`: definitional
  `Choreo.bind` decomposition into `liftedHeadScript` and `scheduledBasefold`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24], Section 4.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.BinaryBasefold.LiftedMultiOpening

open Interactive Interactive.Choreo PFunctor
open Binius.BinaryBasefold Binius.BinaryBasefold.Scheduled
open Sumcheck (Input)
open scoped Interactive.Choreo.ProtocolNotation

/-! ### Protocol specifications -/

/-- Protocol spec of the lifted multi-opening head:
* unmasked (`false`): one Horner relation-batching challenge `μ : L`;
* masked (`true`): `μ : L`, prover's scalar `maskClaim : L`, and 1-bit mask challenge `γ : L`. -/
abbrev headProtocolSpec (L : Type) : Bool → OracleProtocolSpec
  | false => .challenge L .done
  | true => .challenge L (.message L fun _ => .challenge L .done)

/-- Composed protocol spec of generic lifted multi-opening: the Horner + optional mask head
followed directly by `BinaryBasefold.Scheduled.scheduledProtocolSpec`. -/
abbrev liftedMultiOpeningProtocolSpec (L : Type) [Field L] (cfg : LiftedSchedule) :
    OracleProtocolSpec :=
  FreeM.append (headProtocolSpec L cfg.isMasked) fun _ =>
    scheduledProtocolSpec L cfg.suffixSchedule

/-- Uniform challenge sampler synthesis for `headProtocolSpec`. -/
instance instHasUniformChallengesHeadProtocolSpec (L : Type) [SampleableType L] :
    (masked : Bool) → HasUniformChallenges (headProtocolSpec L masked)
  | false => HasUniformChallenges.challenge _ _
  | true => HasUniformChallenges.challenge _ _

/-- Uniform challenge sampler synthesis for `liftedMultiOpeningProtocolSpec`. -/
instance instHasUniformChallengesLiftedMultiOpeningProtocolSpec (L : Type) [Field L]
    [SampleableType L] (cfg : LiftedSchedule) :
    HasUniformChallenges (liftedMultiOpeningProtocolSpec L cfg) :=
  HasUniformChallenges.append (headProtocolSpec L cfg.isMasked) fun _ =>
    scheduledProtocolSpec L cfg.suffixSchedule

/-! ### Head and composed protocol scripts -/

section Protocol

variable {L : Type} [Field L] [DecidableEq L] (β : ℕ → L) (cfg : LiftedSchedule)

/-- Unmasked head (`cfg.isMasked = false`): draws `μ : L`, batches `relations`, and routes the
committed multi-oracle bundle into `interleavedSlot` via the lazy `virtualInterleavedMap`. -/
def unmaskedHeadScript :
    OracleScript (List (LiftedRelation L cfg)) (multiOracleBundle L cfg)
      (L × (ℕ → L)) (interleavedSlot L cfg.suffixSchedule.logBatchSize).bundle
      (headProtocolSpec L false)
      (LiftedWitness L cfg) (Input L 1 cfg.totalSuffixRounds) :=
  protocol
    input relations, oracles o, witness w
    verifier sends challenge μ : L
    output ((combineRelations relations μ).claim,
        combinedMultiplierSeq cfg (combineRelations relations μ)),
      oracles (virtualInterleavedMap (iteratedQuotient β) cfg none).comp o,
      witness foldedWitnessInput cfg w none

/-- Masked head (`cfg.isMasked = true`): draws `μ : L`, receives `maskClaim : L`, draws `γ : L`,
interpolates `(1 - γ) * rel.claim + γ * maskClaim`, and routes into `interleavedSlot` via
`virtualInterleavedMap (iteratedQuotient β) cfg (some γ)`. -/
def maskedHeadScript :
    OracleScript (List (LiftedRelation L cfg)) (multiOracleBundle L cfg)
      (L × (ℕ → L)) (interleavedSlot L cfg.suffixSchedule.logBatchSize).bundle
      (headProtocolSpec L true)
      (LiftedWitness L cfg) (Input L 1 cfg.totalSuffixRounds) :=
  protocol
    input relations, oracles o, witness w
    verifier sends challenge μ : L
    prover sends maskClaim : L := relationSum w.maskOrMessage (combineRelations relations μ)
    verifier sends challenge γ : L
    output ((1 - γ) * (combineRelations relations μ).claim + γ * maskClaim,
        combinedMultiplierSeq cfg (combineRelations relations μ)),
      oracles (virtualInterleavedMap (iteratedQuotient β) cfg (some γ)).comp o,
      witness foldedWitnessInput cfg w (some γ)

/-- Lifted multi-opening head parameterized by the mask flag `masked : Bool`. -/
def liftedHeadScriptAux : (masked : Bool) →
    OracleScript (List (LiftedRelation L cfg)) (multiOracleBundle L cfg)
      (L × (ℕ → L)) (interleavedSlot L cfg.suffixSchedule.logBatchSize).bundle
      (headProtocolSpec L masked)
      (LiftedWitness L cfg) (Input L 1 cfg.totalSuffixRounds)
  | false => unmaskedHeadScript β cfg
  | true => maskedHeadScript β cfg

/-- Lifted multi-opening head dispatched on `cfg.isMasked`. -/
abbrev liftedHeadScript :
    OracleScript (List (LiftedRelation L cfg)) (multiOracleBundle L cfg)
      (L × (ℕ → L)) (interleavedSlot L cfg.suffixSchedule.logBatchSize).bundle
      (headProtocolSpec L cfg.isMasked)
      (LiftedWitness L cfg) (Input L 1 cfg.totalSuffixRounds) :=
  liftedHeadScriptAux β cfg cfg.isMasked

/-- **Generic lifted multi-opening protocol** on top of `BinaryBasefold.Scheduled`: composes
`liftedHeadScript` with `scheduledBasefold β cfg.suffixSchedule` via `Choreo.bind`. -/
def liftedMultiOpeningProtocol :
    OracleScript (List (LiftedRelation L cfg)) (multiOracleBundle L cfg)
      Unit OracleBundle.empty
      (liftedMultiOpeningProtocolSpec L cfg)
      (LiftedWitness L cfg) (Input L 1 cfg.totalSuffixRounds) :=
  protocol
    input relations
    run _ ← liftedHeadScript β cfg
    run scheduledBasefold β cfg.suffixSchedule

/-- `liftedMultiOpeningProtocol` is definitionally `Choreo.bind` of `liftedHeadScript` and
`scheduledBasefold`. -/
theorem liftedMultiOpeningProtocol_eq_bind :
    liftedMultiOpeningProtocol β cfg =
      fun relations =>
        (liftedHeadScript β cfg relations).bind (scheduledBasefold β cfg.suffixSchedule) :=
  rfl

/-- Oracle verifier of generic lifted multi-opening. -/
def liftedMultiOpeningVerifier :=
  oracleVerifier (liftedMultiOpeningProtocol β cfg)

/-- Honest oracle prover of generic lifted multi-opening. -/
def liftedMultiOpeningProver :=
  oracleProver (liftedMultiOpeningProtocol β cfg)

end Protocol

end Binius.BinaryBasefold.LiftedMultiOpening
