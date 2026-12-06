/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Codec
public import ArkLib.Security.DuplexSponge.Oracle
public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Construction
public import ArkLib.OracleReduction.Security.OracleSampling

/-!
# Duplex-sponge Fiat–Shamir proof payload

`DSFSTypedNARGString` pairs the salt with the prover messages, and `DSFSNARGString` is its byte
representation. The prover and verifier algorithms are in `Construction.lean`. The ideal hash and
permutation oracles, and their sampled realizations, are in
`ArkLib/Security/DuplexSponge/Oracle.lean`.
-/

@[expose] public section

open ProtocolSpec

variable {n : ℕ}

/-- Public DSFS NARG strings are bytes, parsed by a canonical byte serializer. -/
abbrev DSFSNARGString := ByteArray

/-- Salt and typed prover messages before canonical byte serialization. -/
abbrev DSFSTypedNARGString (pSpec : ProtocolSpec n) (U : Type) (δ : Nat) :=
  FiatShamirNARGString pSpec U δ
