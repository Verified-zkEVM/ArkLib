/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.OracleReduction.NARG.FiatShamir.Codec
public import ArkLib.OracleReduction.NARG.FiatShamir.DuplexSponge.Sponge
public import ArkLib.Relation.Prelude
public import Mathlib.Basic.NNReal.Defs

/-!
# The duplex-sponge completeness error bound

## Main definitions

* `DuplexSpongeFS.CompletenessError.blockBudget` counts the rounded rate blocks for the
  salt and the encoded protocol messages.
* `DuplexSpongeFS.CompletenessError.spongeLoss` is `min 1 (L² / |U|^C)` for block budget
  `L` over alphabet `U` with capacity `C` measured in units.
-/

@[expose] public section

open ProtocolSpec
open scoped NNReal

namespace DuplexSpongeFS.CompletenessError

variable {n : ℕ} {pSpec : ProtocolSpec n} {U : Type}
  [SpongeSize U] [Codec pSpec U]

namespace TaggedBounds

/-- Conservative cost of one protocol round, using the codec's exact unit length. -/
def roundCost (i : Fin n) : ℕ :=
  match h : pSpec.dir i with
  | .P_to_V => proverMessageSize (pSpec := pSpec) ⟨i, h⟩
  | .V_to_P => verifierMessageSize (pSpec := pSpec) ⟨i, h⟩

/-- The rate-block cost `⌈ℓ / R⌉` for input length `ℓ` and rate `R`. -/
def blockCost (len : ℕ) : ℕ := (len + (SpongeSize.R U) - 1) / (SpongeSize.R U)

/-- Rounded rate-block cost of one round. -/
def blockRoundCost (i : Fin n) : ℕ :=
  blockCost (U := U) (roundCost (pSpec := pSpec) (U := U) i)

/-- Sum of rounded rate-block costs before a stopping index. -/
def blockPrefixCost (i : Fin (n + 1)) : ℕ :=
  Fin.induction 0
    (fun j previous => previous + blockRoundCost (pSpec := pSpec) (U := U) j) i

end TaggedBounds

/-- The block budget `L = ⌈δ / R⌉ + ∑ⱼ ⌈ℓⱼ / R⌉` for salt length `δ`, rate `R`, and
encoded message lengths `ℓⱼ`. -/
def blockBudget (δ : ℕ) : ℕ :=
  TaggedBounds.blockCost (U := U) δ +
    TaggedBounds.blockPrefixCost (pSpec := pSpec) (U := U) (Fin.last n)

/-- The capacity loss `min 1 (L² / |U|^C)` for block budget `L` and capacity `C` in
alphabet units. -/
noncomputable def spongeLoss [VCVCompatible U] (δ : ℕ) : ℝ≥0 :=
  min 1 (((blockBudget (pSpec := pSpec) (U := U) δ : ℕ) : ℝ≥0) ^ 2 /
    (Fintype.card U : ℝ≥0) ^ (SpongeSize.C U))

end DuplexSpongeFS.CompletenessError
