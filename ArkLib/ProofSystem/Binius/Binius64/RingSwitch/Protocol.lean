/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Table
public import ArkLib.ProofSystem.Binius.FRIBinius.Protocol
public import ArkLib.ProofSystem.RingSwitching.PrefixHead.Protocol

/-!
# Main specification of the Binius64 single-oracle ring-switching protocol

This module composes the generic computable ring-switching head
(`RingSwitching.PrefixHead.headScript`, instantiated at `ghashBasis`) in front of the
Binius64 single-oracle opening protocol (`Binius64.Opening.openingProtocol`, instantiated from
`BinaryBasefold.Scheduled.scheduledBasefold`) in ArkLib's `protocol` notation:

1. **Ring-switching head (`ringSwitchHeadScript`):** the prover sends the 128 polynomial-basis
   columns, the verifier checks reconstruction against `stmt.zLow`, draws a row challenge
   `row : Fin 7 → Ghash`, and outputs the batched product-sum claim and multiplier table
   `multiplierSeq ghashBasis out`.
2. **BaseFold opening (`ringSwitchTailScript`):** runs `Opening.openingProtocol config` on
   that product-sum claim against the same interleaved input oracle.

Every definition is 100% computable. `RingSwitch.ArrayEquiv` ties this main specification to
the Rust-matching array verifier (`RingSwitch.Spec.verify`).

## Main definitions

* `Binius.Binius64.RingSwitch.ringSwitchProtocolSpec`: composed `OracleProtocolSpec` of the
  ring-switching head followed by `Opening.openingProtocolSpec`.
* `Binius.Binius64.RingSwitch.ringSwitchHeadScript`,
  `Binius.Binius64.RingSwitch.ringSwitchTailScript`,
  `Binius.Binius64.RingSwitch.ringSwitchProtocol`: head, BaseFold tail, and composed
  `OracleScript` in `protocol` notation.
* `Binius.Binius64.RingSwitch.ringSwitchVerifier`,
  `Binius.Binius64.RingSwitch.ringSwitchProver`: projected oracle verifier and honest prover.

## Main statements

* `Binius.Binius64.RingSwitch.oracleVerifier_ringSwitchHeadScript`: the head oracle verifier
  is definitionally `RingSwitching.PrefixHead.headVerifier ghashBasis`.
* `Binius.Binius64.RingSwitch.ringSwitchProtocol_eq_bind`: `ringSwitchProtocol` is
  definitionally `Choreo.bind` of `ringSwitchHeadScript` and `ringSwitchTailScript`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], Constructions 3.1 and 5.1.
* [Binius64 ring-switching verifier][binius64-ring-switch]

[binius64-ring-switch]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/verifier/src/ring_switch.rs

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitch

open Interactive Interactive.Choreo PFunctor
open Binius.BinaryBasefold.Scheduled
open Binius.Binius64.Opening
open Binius.FRIBinius.Protocol (packedOfInput multiplierSeq)
open RingSwitching.PrefixHead
open scoped Interactive.Choreo.ProtocolNotation

/-- Composed protocol specification of Binius64 single-oracle ring-switched opening: the
two-move `PrefixHead` block followed by the scheduled BaseFold opening protocol. -/
abbrev ringSwitchProtocolSpec (config : AdditiveFri.Config) : OracleProtocolSpec :=
  FreeM.append (headProtocolSpec 7 Ghash) fun _ => openingProtocolSpec config

/-- The ring-switching head of Binius64 single-oracle opening, carrying the packed
multilinear witness `t : Sumcheck.Input Ghash 1 (toFoldSchedule config).totalRounds` and
forwarding the initial interleaved commitment oracle. -/
def ringSwitchHeadScript (config : AdditiveFri.Config) (s : ℕ) :
    OracleScript
      (RingSwitching.PrefixHead.Statement Ghash 7 (toFoldSchedule config).totalRounds s)
      (interleavedSlot Ghash config.logBatchSize).bundle
      (OutputStatement Ghash 7 (toFoldSchedule config).totalRounds s)
      (interleavedSlot Ghash config.logBatchSize).bundle
      (headProtocolSpec 7 Ghash)
      (Sumcheck.Input Ghash 1 (toFoldSchedule config).totalRounds)
      (Sumcheck.Input Ghash 1 (toFoldSchedule config).totalRounds) :=
  protocol
    input stmt, oracles o, witness t
    prover sends columns : Fin 128 → Ghash :=
      honestColumns stmt.nPack stmt.z stmt.surplus (packedOfInput t)
    verifier checks "reconstruct" : stmt.value = reconstruct stmt.zLow columns
    verifier sends challenge row : Fin 7 → Ghash
    output ⟨stmt.z, stmt.surplus, stmt.nPack, batchColumns columns row, row⟩, oracles o

/-- The oracle verifier of `ringSwitchHeadScript` is definitionally
`RingSwitching.PrefixHead.headVerifier ghashBasis`. -/
theorem oracleVerifier_ringSwitchHeadScript (config : AdditiveFri.Config) (s : ℕ) :
    oracleVerifier (ringSwitchHeadScript config s) =
      headVerifier ghashBasis (interleavedSlot Ghash config.logBatchSize).bundle :=
  rfl

/-- The BaseFold opening tail of Binius64 single-oracle ring-switched opening, running
`Opening.openingProtocol config` on the target and multiplier table produced by the head. -/
def ringSwitchTailScript (config : AdditiveFri.Config) (s : ℕ) :
    OracleScript
      (OutputStatement Ghash 7 (toFoldSchedule config).totalRounds s)
      (interleavedSlot Ghash config.logBatchSize).bundle
      Unit OracleBundle.empty
      (openingProtocolSpec config)
      (Sumcheck.Input Ghash 1 (toFoldSchedule config).totalRounds)
      (Sumcheck.Input Ghash 1 (toFoldSchedule config).totalRounds) :=
  fun out => openingProtocol config (out.target, multiplierSeq ghashBasis out)

/-- **Main specification of the Binius64 single-oracle ring-switched opening protocol** in
`protocol` notation: `RingSwitching.PrefixHead` at `ghashBasis` composed with
`Binius64.Opening.openingProtocol`. -/
def ringSwitchProtocol (config : AdditiveFri.Config) (s : ℕ) :
    OracleScript
      (RingSwitching.PrefixHead.Statement Ghash 7 (toFoldSchedule config).totalRounds s)
      (interleavedSlot Ghash config.logBatchSize).bundle
      Unit OracleBundle.empty
      (ringSwitchProtocolSpec config)
      (Sumcheck.Input Ghash 1 (toFoldSchedule config).totalRounds)
      (Sumcheck.Input Ghash 1 (toFoldSchedule config).totalRounds) :=
  protocol
    input stmt
    run out ← ringSwitchHeadScript config s
    run ringSwitchTailScript config s

/-- `ringSwitchProtocol` is definitionally `Choreo.bind` of `ringSwitchHeadScript` and
`ringSwitchTailScript`. -/
theorem ringSwitchProtocol_eq_bind (config : AdditiveFri.Config) (s : ℕ) :
    ringSwitchProtocol config s =
      fun stmt => (ringSwitchHeadScript config s stmt).bind (ringSwitchTailScript config s) :=
  rfl

/-- Oracle verifier of the Binius64 single-oracle ring-switched opening protocol. -/
def ringSwitchVerifier (config : AdditiveFri.Config) (s : ℕ) :=
  oracleVerifier (ringSwitchProtocol config s)

/-- Honest oracle prover of the Binius64 single-oracle ring-switched opening protocol. -/
def ringSwitchProver (config : AdditiveFri.Config) (s : ℕ) :=
  oracleProver (ringSwitchProtocol config s)

end Binius.Binius64.RingSwitch
