/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù, Devon Tuma
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Codec
public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Construction
public import ArkLib.Security.DuplexSponge.Oracle

/-!
# Duplex-sponge Fiat–Shamir proof payloads

## Main definitions

* `DSFSTypedNARGString` pairs the salt with the prover messages.
* `DSFSNARGString` is the byte representation.
-/

@[expose] public section

open ProtocolSpec

variable {n : ℕ}

/-- Public DSFS NARG strings are bytes, parsed by a canonical byte serializer. -/
abbrev DSFSNARGString := ByteArray

/-- Salt and typed prover messages before canonical byte serialization. -/
abbrev DSFSTypedNARGString (pSpec : ProtocolSpec n) (U : Type) (δ : Nat) :=
  FiatShamirNARGString pSpec U δ
