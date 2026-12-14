/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Michele Orrù, Quang Dao, Yuxi Zheng
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Construction
public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Completeness
public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Security.Soundness

/-!
# Canonical Fiat–Shamir

This module exports the canonical construction and its security theorems.

## Main modules

* `Construction.lean` provides the reduction, typed argument, and byte argument compilers.
* `Completeness.lean` states completeness for fixed verifier-message functions and for the
  shared lazy random oracle.
* `Security/Soundness.lean` states soundness and knowledge-soundness bounds.
-/

@[expose] public section
