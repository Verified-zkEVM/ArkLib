/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa

/-! # Axiom checks for `ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.EpsCa` -/

/-- info: 'ProximityGap.rs_mcaError_le_of_unique_agreement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProximityGap.rs_mcaError_le_of_unique_agreement
