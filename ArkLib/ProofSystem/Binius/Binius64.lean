/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Domain
public import ArkLib.ProofSystem.Binius.Binius64.Encoding
public import ArkLib.ProofSystem.Binius.Binius64.CompressedSumcheck
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri
public import ArkLib.ProofSystem.Binius.Binius64.Opening.ArrayEquiv
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Soundness
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.ArrayEquiv
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Soundness
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.ArrayEquiv
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Soundness
public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Soundness

/-!
# Binius64 interactive oracle proofs

Root barrel module re-exporting the eight layers of the Binius64 formalization:

## Primitive layers

* `Domain` (and `Domain/TypedFold`): GHASH field, Gao–Mateer basis, uniform sampler, and
  typed additive folding agreeing with `BinaryBasefold.fold`.
* `Encoding`: interleaved Reed–Solomon encoding over the GHASH additive-NTT domain.
* `CompressedSumcheck`: degree-2 Boolean compressed sum-check connected to
  `Sumcheck.Codec.omitCoeff 2`.
* `AdditiveFri`: array-based additive FRI folding and honest trace correctness matching
  Binius64's Rust implementation.

## Protocol layers

* `Opening`: single-oracle BaseFold opening proof, instantiated directly from
  `Binius.BinaryBasefold.Scheduled` at GHASH with a verifier-level iff equivalence
  (`Opening.ArrayEquiv`) to the Rust-matching array verifier.
* `RingSwitch`: single-oracle ring-switched opening composing
  `RingSwitching.PrefixHead` at `ghashBasis` with `Opening.openingProtocol` in `protocol`
  notation, with verifier-level iff equivalence (`RingSwitch.ArrayEquiv`) to the array verifier.
* `LiftedMultiOpening`: multi-oracle lifted opening instantiating generic
  `BinaryBasefold.LiftedMultiOpening` over GHASH with virtual dimension lifting, optional
  1-bit blinding masks, Horner relation batching, and exact verifier-level equivalence
  (`LiftedMultiOpening.ArrayEquiv`) to the Rust-matching array verifier.
* `PublicEvaluation`: public-word evaluation proof on `OracleProtocolSpec`, with round-by-round
  and non-adaptive soundness and a read-back connection to the array verifier.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section
