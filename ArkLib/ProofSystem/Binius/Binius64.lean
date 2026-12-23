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
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Soundness
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Soundness
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Soundness
public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.PublicEvaluation.Soundness

/-!
# Binius64 interactive oracle proofs

Root barrel module re-exporting the eight layers of the Binius64 formalization:

## Primitive layers

* `Domain` (and `Domain/TypedFold`): GHASH field, Gao–Mateer basis, uniform sampler, and
  typed additive folding agreeing with `BinaryBasefold.fold`.
* `Encoding`: interleaved Reed–Solomon encoding over the GHASH additive-NTT domain.
* `CompressedSumcheck`: degree-2 Boolean compressed sumcheck connected to
  `Sumcheck.Codec.omitCoeff 2`.
* `AdditiveFri`: array-based additive FRI folding, batching, and query soundness.

## Protocol layers

* `Opening`: single-oracle BaseFold product-sumcheck opening proof.
* `RingSwitch`: single-oracle ring-switched opening instantiated from
  `ArkLib.ProofSystem.RingSwitching.PrefixHead` at `ghashBasis`.
* `Batched`: batched (and optionally masked) BaseFold opening proof.
* `PublicEvaluation`: public-word evaluation proof on `OracleProtocolSpec`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section
