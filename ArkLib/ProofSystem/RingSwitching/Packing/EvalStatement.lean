/-
Copyright (c) 2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import ArkLib.ProofSystem.RingSwitching.Packing.Algebra
public import ArkLib.Relation.OracleInterface

/-!
# Multilinear evaluation claims and commitment oracle relations

This file states what a multilinear opening consumes: an evaluation claim `t(r) = s`, its
multilinear witness `t`, and a family of commitment oracle statements together with the relation
that ties them to `t`.

## Main definitions

* `RingSwitching.MLPEvalStatement`: a claim that a multilinear polynomial evaluates to `s` at `r`.
* `RingSwitching.WitMLP`: a multilinear polynomial witnessing such a claim.
* `RingSwitching.AbstractOStmtIn`: a commitment oracle family with a compatibility relation for
  knowledge soundness and an honest subrelation for completeness.
* `RingSwitching.AbstractOStmtIn.toRelInput`: evaluation equality together with compatibility.
* `RingSwitching.AbstractOStmtIn.toStrictRelInput`: evaluation equality together with honest
  compatibility.

## Implementation notes

The structures use no protocol objects. The opening protocols that consume them state their own
security on top of `AbstractOStmtIn.toRelInput` and `AbstractOStmtIn.toStrictRelInput`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24], §2.5.
-/

@[expose] public section

noncomputable section

namespace RingSwitching

open Sumcheck.Structured

variable (L : Type) [CommRing L] (ℓ ℓ' : ℕ)

/-- A claim that a multilinear polynomial evaluates to `s` at `r`. -/
structure MLPEvalStatement where
  /-- The evaluation point `r = (r₀, …, r_{ℓ-1})` — shared input. -/
  t_eval_point : Fin ℓ → L
  /-- The claimed evaluation `s = t(r)`. -/
  original_claim : L

/-- A multilinear polynomial witnessing an evaluation claim. -/
structure WitMLP where
  /-- The witnessing multilinear polynomial. -/
  t : MultilinearPoly L ℓ

/-- A commitment oracle interface with soundness and honest compatibility relations. -/
structure AbstractOStmtIn where
  /-- The index type of the commitment oracle statements. -/
  ιₛᵢ : Type
  /-- The commitment oracle statements. -/
  OStmtIn : ιₛᵢ → Type
  /-- The oracle interface of each commitment oracle statement. -/
  Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)
  /-- Compatibility between the polynomial and the commitment oracle statements. -/
  initialCompatibility : (MultilinearPoly L ℓ') × (∀ j, OStmtIn j) → Prop
  /-- Honest compatibility, used by completeness. Each consumer supplies compatible oracle
  statements for its honest polynomials. -/
  strictInitialCompatibility : (MultilinearPoly L ℓ') × (∀ j, OStmtIn j) → Prop :=
    initialCompatibility
  /-- Honest compatibility also satisfies the relation used for knowledge soundness. -/
  strictInitialCompatibility_implies_initialCompatibility :
    ∀ oStmt t, strictInitialCompatibility ⟨t, oStmt⟩ → initialCompatibility ⟨t, oStmt⟩ := by
      intros
      assumption

/-- The same oracle interface, with honest compatibility as its input relation. -/
def AbstractOStmtIn.strictView (aOStmtIn : AbstractOStmtIn L ℓ') : AbstractOStmtIn L ℓ' where
  ιₛᵢ := aOStmtIn.ιₛᵢ
  OStmtIn := aOStmtIn.OStmtIn
  Oₛᵢ := aOStmtIn.Oₛᵢ
  initialCompatibility := aOStmtIn.strictInitialCompatibility

/-- Evaluation equality together with commitment compatibility. -/
def AbstractOStmtIn.toRelInput (aOStmtIn : AbstractOStmtIn L ℓ') :
    Set (((MLPEvalStatement L ℓ') × (∀ j, aOStmtIn.OStmtIn j)) × (WitMLP L ℓ')) :=
  { ⟨⟨stmtIn, oStmtIn⟩, witIn⟩ |
    stmtIn.original_claim = witIn.t.val.eval stmtIn.t_eval_point ∧
      aOStmtIn.initialCompatibility ⟨witIn.t, oStmtIn⟩ }

/-- Evaluation equality together with honest commitment compatibility. -/
def AbstractOStmtIn.toStrictRelInput (aOStmtIn : AbstractOStmtIn L ℓ') :=
  aOStmtIn.strictView.toRelInput

section OStmt
variable (aOStmtIn : AbstractOStmtIn L ℓ')

/-- The commitment oracle statements of an interface answer queries through its own oracle
interfaces. -/
instance instOstmtMLIOPCS : ∀ (i : aOStmtIn.ιₛᵢ), OracleInterface (aOStmtIn.OStmtIn i) :=
  fun i => aOStmtIn.Oₛᵢ i

end OStmt

end RingSwitching
