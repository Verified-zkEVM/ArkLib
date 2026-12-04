/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Construction
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Completeness

/-!
# Duplex-sponge Fiat–Shamir

This module exposes the single-salt duplex-sponge construction.
`Completeness.lean` states perfect completeness and a completeness-error bound for structured
and serialized proofs, using a uniform private salt and a stateful ambient oracle. The proofs
live in `Completeness/`.
Downstream code may import specific leaf modules to keep dependencies narrow.

## Main modules

* `Construction.lean` provides the structured and serialized compilers.
* `Completeness.lean` states perfect completeness and a completeness-error bound with a
  uniform private salt and a stateful ambient oracle. The proofs live in `Completeness/`.
-/

@[expose] public section
