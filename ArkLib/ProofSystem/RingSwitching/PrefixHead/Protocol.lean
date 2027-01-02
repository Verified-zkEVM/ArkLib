/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Alexander Hicks
-/
module

public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Interactive.Choreo.Notation
public import ArkLib.Interactive.Choreo.Projection
public import ArkLib.ProofSystem.RingSwitching.PrefixHead.Basic

/-!
# Interactive protocol and completeness for the prefix-and-surplus ring-switching head

This module states the computable prefix-and-surplus ring-switching head from
`RingSwitching.PrefixHead.Basic` as a `Choreo` script in the `protocol` notation
(`Interactive.Choreo.ProtocolNotation`). The prover sends the `2 ^ κ` tensor columns over `L`,
the verifier checks reconstruction of the claimed evaluation against `zLow` and draws a row
challenge `row : Fin κ → L`, and the protocol outputs the batched product-sum claim carrying
`(z, surplus, nPack, target, row)` while forwarding an arbitrary input oracle bundle `I`
unchanged.

```
protocol
  input stmt, oracles o, witness packed
  prover sends columns : Fin (2 ^ κ) → L :=
    honestColumns B stmt.nPack stmt.z stmt.surplus packed
  verifier checks "reconstruct" : stmt.value = reconstruct B stmt.zLow columns
  verifier sends challenge row : Fin κ → L
  output ⟨stmt.z, stmt.surplus, stmt.nPack, batchColumns B columns row, row⟩, oracles o
```

Every definition in this file is computable.

## Main definitions

* `RingSwitching.PrefixHead.Statement`: the source evaluation claim `(zLow, z, surplus, nPack,
  value)`.
* `RingSwitching.PrefixHead.OutputStatement`: the reduced product-sum claim `(z, surplus, nPack,
  target, row)`.
* `RingSwitching.PrefixHead.headProtocolSpec`: send `Fin (2 ^ κ) → L`, then sample
  `Fin κ → L`.
* `RingSwitching.PrefixHead.headScript`: the two-move `Choreo.OracleScript` in `protocol`
  notation.
* `RingSwitching.PrefixHead.headVerifier`, `RingSwitching.PrefixHead.headProver`,
  `RingSwitching.PrefixHead.head`: the projected oracle verifier, honest prover, and oracle
  reduction of `headScript`.

## Main statements

* `RingSwitching.PrefixHead.eval_headScript`: exact evaluation of the `protocol` script.
* `RingSwitching.PrefixHead.headVerifier_verifyWith`: agreement between `headVerifier.verifyWith`
  and the computable `headVerify` function.
* `RingSwitching.PrefixHead.headVerifier_verify_honest`: honest columns are always accepted with
  the product-sum target.
* `RingSwitching.PrefixHead.head_perfectlyComplete`: `Choreo.PerfectlyComplete` for `headScript`.
* `RingSwitching.PrefixHead.head_perfectCompleteness`: `completenessWithOracle` with error `0`
  for every challenge oracle.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace RingSwitching.PrefixHead

open Interactive Interaction OracleComp OracleSpec
open RingSwitching.Packing.TensorPrefix.Computable (Cube)
open scoped BigOperators ENNReal Interactive.Choreo.ProtocolNotation

/-! ### Protocol specification, script, and projected reduction -/

/-- The source evaluation claim for prefix-and-surplus ring switching. The query point is split
into `κ` low basis coordinates `zLow`, `m` packed-table coordinates `z`, and `s` surplus
coordinates evaluated at zero. -/
structure Statement (L : Type) (κ m s : ℕ) where
  /-- The low query coordinates indexing basis elements of `L / K`. -/
  zLow : Fin κ → L
  /-- The query coordinates of the packed Boolean table. -/
  z : Fin m → L
  /-- The surplus query coordinates fixed to zero on the supported prefix. -/
  surplus : Fin s → L
  /-- The number of supported packed entries in low-bit-first order. -/
  nPack : ℕ
  /-- The claimed source evaluation. -/
  value : L

/-- The reduced product-sum claim: public multiplier parameters, batched target, and row
challenge. -/
structure OutputStatement (L : Type) (κ m s : ℕ) where
  /-- The query coordinates of the packed Boolean table. -/
  z : Fin m → L
  /-- The surplus query coordinates fixed to zero on the supported prefix. -/
  surplus : Fin s → L
  /-- The number of supported packed entries in low-bit-first order. -/
  nPack : ℕ
  /-- The batched product-sum target. -/
  target : L
  /-- The verifier's row challenge. -/
  row : Fin κ → L

/-- Protocol specification for the ring-switching head: the prover sends the `2 ^ κ` tensor
columns and the verifier replies with a `κ`-tuple row challenge. -/
abbrev headProtocolSpec (κ : ℕ) (L : Type) : OracleProtocolSpec :=
  .message (Fin (2 ^ κ) → L) fun _ => .challenge (Fin κ → L) .done

variable {K L : Type} [Field K] [Field L] [Algebra K L] {κ m s : ℕ}

section Protocol

variable [DecidableEq L]

/-- The two-move prefix-and-surplus ring-switching head written as a `Choreo` script in `protocol`
notation. The prover sends the honest `2 ^ κ` tensor columns, the verifier checks reconstruction
of `stmt.value` against `stmt.zLow` and draws a row challenge `row : Fin κ → L`, and the script
outputs the batched product-sum claim while forwarding the input oracle bundle `I` unchanged. -/
def headScript (B : ComputableBasis K L κ) (I : OracleBundle) :
    Choreo.OracleScript (Statement L κ m s) I (OutputStatement L κ m s) I
      (headProtocolSpec κ L) (Cube m → L) (Cube m → L) :=
  protocol
    input stmt, oracles o, witness packed
    prover sends columns : Fin (2 ^ κ) → L :=
      honestColumns B stmt.nPack stmt.z stmt.surplus packed
    verifier checks "reconstruct" : stmt.value = reconstruct B stmt.zLow columns
    verifier sends challenge row : Fin κ → L
    output ⟨stmt.z, stmt.surplus, stmt.nPack, batchColumns B columns row, row⟩, oracles o

/-- The oracle verifier projected from `headScript`. -/
def headVerifier (B : ComputableBasis K L κ) (I : OracleBundle) :
    OracleVerifier (headProtocolSpec κ L) (Statement L κ m s) (OutputStatement L κ m s) I I :=
  Choreo.oracleVerifier (headScript B I (m := m) (s := s))

/-- The honest prover projected from `headScript`. -/
def headProver (B : ComputableBasis K L κ) (I : OracleBundle) :
    OracleProver (headProtocolSpec κ L) (Statement L κ m s) I (Cube m → L)
      (OutputStatement L κ m s) I (Cube m → L) :=
  Choreo.oracleProver (headScript B I (m := m) (s := s))

/-- The full oracle reduction projected from `headScript`. -/
def head (B : ComputableBasis K L κ) (I : OracleBundle) :
    OracleReduction (headProtocolSpec κ L) (Statement L κ m s) I (Cube m → L)
      (OutputStatement L κ m s) I (Cube m → L) :=
  Choreo.oracleReduction (headScript B I (m := m) (s := s))

/-- Exact evaluation of `headScript` on a transcript `(columns, row)`: it checks reconstruction
of `stmt.value` and outputs the batched product-sum claim with the unchanged input oracle. -/
@[simp]
theorem eval_headScript (B : ComputableBasis K L κ) (I : OracleBundle)
    (stmt : Statement L κ m s) (input : I.Data) (columns : Fin (2 ^ κ) → L) (row : Fin κ → L) :
    (headScript B I stmt).eval input ⟨columns, row, ⟨⟩⟩ =
      ([⟨"reconstruct", decide (stmt.value = reconstruct B stmt.zLow columns)⟩],
        ⟨stmt.z, stmt.surplus, stmt.nPack, batchColumns B columns row, row⟩, input) :=
  rfl

/-- The projected oracle verifier agrees with the computable `headVerify` decision on every
statement, column vector, and row challenge. -/
theorem headVerifier_verifyWith (B : ComputableBasis K L κ) (I : OracleBundle)
    (stmt : Statement L κ m s) (input : I.Data) (columns : Fin (2 ^ κ) → L)
    (row : Fin κ → L) :
    (headVerifier B I).verifyWith stmt ⟨columns, row, ⟨⟩⟩ (input, ()) =
      (headVerify B stmt.zLow stmt.value columns row).map
        (fun target => ⟨stmt.z, stmt.surplus, stmt.nPack, target, row⟩) := by
  have h := (Choreo.oracleVerifier_verifyWith_eq (headScript B I (m := m) (s := s))
    stmt input ⟨columns, row, ⟨⟩⟩).1
  rw [eval_headScript] at h
  change (headVerifier B I).verifyWith stmt ⟨columns, row, ⟨⟩⟩ (input, ()) = _ at h
  simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at h
  rw [h]
  unfold headVerify
  split_ifs <;> rfl

/-- The head verifier forwards its input oracle unchanged on every transcript. -/
@[simp]
theorem headVerifier_output_input (B : ComputableBasis K L κ) (I : OracleBundle)
    (stmt : Statement L κ m s) (columns : Fin (2 ^ κ) → L) (row : Fin κ → L)
    (input : I.Data) :
    ((headVerifier B I).outputMap stmt ⟨columns, row, ⟨⟩⟩).f (input, ()) = input :=
  (Choreo.oracleVerifier_verifyWith_eq (headScript B I (m := m) (s := s))
    stmt input ⟨columns, row, ⟨⟩⟩).2

/-- On a true source claim and honest columns, the verifier accepts for every row challenge and
outputs the product-sum target of the packed table with the public multiplier. -/
theorem headVerifier_verify_honest (B : ComputableBasis K L κ) (I : OracleBundle)
    (stmt : Statement L κ m s) (packed : Cube m → L) (input : I.Data) (row : Fin κ → L)
    (hValue : stmt.value = sourceEvaluation B stmt.nPack stmt.zLow stmt.z stmt.surplus packed) :
    let columns := honestColumns B stmt.nPack stmt.z stmt.surplus packed
    (headVerifier B I).verifyWith stmt ⟨columns, row, ⟨⟩⟩ (input, ()) =
      some ⟨stmt.z, stmt.surplus, stmt.nPack,
        ∑ y, packed y * multiplierTable B stmt.nPack stmt.z stmt.surplus row y, row⟩ := by
  have hAcc := headVerify_honestColumns B stmt.nPack stmt.zLow stmt.z stmt.surplus row packed
  rw [← hValue] at hAcc
  dsimp only
  rw [headVerifier_verifyWith, hAcc]
  rfl

/-! ### Perfect completeness -/

/-- `headScript` is perfectly complete: from a true source evaluation claim satisfying any
input-oracle binding predicate `bind`, every possible outcome of the honest joint run accepts and
outputs the product-sum claim of the same witness and oracle. -/
theorem head_perfectlyComplete (B : ComputableBasis K L κ) (I : OracleBundle)
    (bind : I.Data → (Cube m → L) → Prop := fun _ _ => True) :
    Choreo.PerfectlyComplete (headScript B I (m := m) (s := s))
      { ((stmt, input), packed) | bind input packed ∧
          stmt.value = sourceEvaluation B stmt.nPack stmt.zLow stmt.z stmt.surplus packed }
      { ((out, input), packed) | bind input packed ∧
          out.target = ∑ y, packed y *
            multiplierTable B out.nPack out.z out.surplus out.row y } := by
  rintro ⟨stmt, input⟩ packed ⟨hBind, hValue⟩ obs hobs
  have hRecon : stmt.value = reconstruct B stmt.zLow
      (honestColumns B stmt.nPack stmt.z stmt.surplus packed) :=
    hValue.trans (reconstruct_honestColumns B stmt.nPack stmt.zLow stmt.z stmt.surplus packed).symm
  simp only [Choreo.jointRun, headScript, Choreo.withInputOracles] at hobs
  rw [Choreo.jointRunAux_send, Choreo.liftUnif_pure, pure_bind] at hobs
  dsimp only at hobs
  rw [Choreo.jointRunAux_check, Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨_, ⟨row, -, rfl⟩, rfl⟩ := hobs
  simp only [hRecon, decide_true, List.all_nil, Bool.and_true, ite_true]
  refine ⟨trivial, hBind, ?_⟩
  exact batchColumns_honestColumns B stmt.nPack stmt.z stmt.surplus row packed

/-- The ring-switching head is perfectly complete for every challenge sampler: on a true source
evaluation claim satisfying any input-oracle binding predicate `bind`, the verifier accepts with
probability 1 and outputs the product-sum claim of the same witness and oracle. -/
theorem head_perfectCompleteness (B : ComputableBasis K L κ) (I : OracleBundle)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (headProtocolSpec κ L)))
    (bind : I.Data → (Cube m → L) → Prop := fun _ _ => True) :
    (head B I (m := m) (s := s)).completenessWithOracle oracle
      { ((stmt, input), packed) | bind input packed ∧
          stmt.value = sourceEvaluation B stmt.nPack stmt.zLow stmt.z stmt.surplus packed }
      { ((out, input), packed) | bind input packed ∧
          out.target = ∑ y, packed y *
            multiplierTable B out.nPack out.z out.surplus out.row y } 0 :=
  (head_perfectlyComplete B I bind).completeness oracle

end Protocol

end RingSwitching.PrefixHead
