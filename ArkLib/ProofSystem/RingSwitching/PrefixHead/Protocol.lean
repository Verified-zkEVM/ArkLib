/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Oracle.Reduction
public import ArkLib.Interactive.Security.Completeness
public import ArkLib.ProofSystem.RingSwitching.PrefixHead.Basic

/-!
# Interactive protocol and completeness for the prefix-and-surplus ring-switching head

This module wraps the computable prefix-and-surplus ring-switching head tables from
`RingSwitching.PrefixHead.Basic` into an `ArkLib.Interactive` oracle reduction. The prover sends
the `2 ^ κ` tensor columns over `L`, the verifier draws a row challenge `row : Fin κ → L`,
checks reconstruction of the claimed evaluation against `zLow`, and outputs the batched target
together with `row`. An arbitrary input oracle bundle `I` is forwarded unchanged.

Every definition in this file is computable.

## Main definitions

* `RingSwitching.PrefixHead.Statement`: the source evaluation claim `(zLow, z, surplus, nPack,
  value)`.
* `RingSwitching.PrefixHead.OutputStatement`: the reduced product-sum claim `(_target : L) ×
  (Fin κ → L)`.
* `RingSwitching.PrefixHead.headProtocolSpec`: send `Fin (2 ^ κ) → L`, then sample
  `Fin κ → L`.
* `RingSwitching.PrefixHead.headVerifier`: the oracle verifier forwarding `I` unchanged.
* `RingSwitching.PrefixHead.headProver`, `RingSwitching.PrefixHead.head`: the honest prover
  and full oracle reduction.

## Main statements

* `RingSwitching.PrefixHead.headVerifier_verifyWith`: characterizes verifier acceptance.
* `RingSwitching.PrefixHead.headVerifier_verify_honest`: honest columns are always accepted with
  the product-sum target.
* `RingSwitching.PrefixHead.head_perfectCompleteness`: the head reduction is perfectly complete.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over Binary
  Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace RingSwitching.PrefixHead

open Interactive Interaction OracleComp OracleSpec
open PFunctor FreeM Interaction.TwoParty.Lens
open RingSwitching.Packing.TensorPrefix.Computable (Cube)
open scoped BigOperators ENNReal

/-! ### Protocol specification, verifier, and honest prover -/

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

/-- The reduced product-sum claim: batched target paired with the row challenge. -/
abbrev OutputStatement (L : Type) (κ : ℕ) := (_target : L) × (Fin κ → L)

/-- Protocol specification for the ring-switching head: the prover sends the `2 ^ κ` tensor
columns and the verifier replies with a `κ`-tuple row challenge. -/
def headProtocolSpec (κ : ℕ) (L : Type) : OracleProtocolSpec :=
  .message (Fin (2 ^ κ) → L) fun _ => .challenge (Fin κ → L) .done

variable {K L : Type} [Field K] [Field L] [Algebra K L] {κ m s : ℕ}

section Protocol

variable [DecidableEq L]

/-- The oracle verifier for the ring-switching head. It checks reconstruction of `stmt.value`
from the received columns and `stmt.zLow`, outputs the batched target and row challenge, and
forwards the input oracle bundle `I` unchanged. -/
def headVerifier (B : ComputableBasis K L κ) (I : OracleBundle) :
    OracleVerifier (headProtocolSpec κ L) (Statement L κ m s) (OutputStatement L κ) I I where
  verify stmt view := do
    let ⟨columns, row, _⟩ := view
    let target ← OptionT.mk (pure (headVerify B stmt.zLow stmt.value columns row))
    return ⟨target, row⟩
  outputMap _ _ := OracleMap.fst _ _

/-- The verifier decision depends only on the statement, received columns, and row challenge. -/
theorem headVerifier_verifyWith (B : ComputableBasis K L κ) (I : OracleBundle)
    (stmt : Statement L κ m s) (input : I.Data) (columns : Fin (2 ^ κ) → L)
    (row : Fin κ → L) :
    (headVerifier B I).verifyWith stmt ⟨columns, row, ⟨⟩⟩ (input, ()) =
      (headVerify B stmt.zLow stmt.value columns row).map (fun target => ⟨target, row⟩) := by
  simp only [OracleVerifier.verifyWith, headVerifier, OptionT.run, OptionT.mk, Bind.bind]
  cases headVerify B stmt.zLow stmt.value columns row <;> rfl

/-- The head verifier forwards its input oracle unchanged on every transcript. -/
@[simp] theorem headVerifier_output_input (B : ComputableBasis K L κ) (I : OracleBundle)
    (stmt : Statement L κ m s) (columns : Fin (2 ^ κ) → L) (row : Fin κ → L)
    (input : I.Data) :
    ((headVerifier B I).outputMap stmt ⟨columns, row, ⟨⟩⟩).f (input, ()) = input := rfl

/-- On a true source claim and honest columns, the verifier accepts for every row challenge and
outputs the product-sum target of the packed table with the public multiplier. -/
theorem headVerifier_verify_honest (B : ComputableBasis K L κ) (I : OracleBundle)
    (stmt : Statement L κ m s) (packed : Cube m → L) (input : I.Data) (row : Fin κ → L)
    (hValue : stmt.value = sourceEvaluation B stmt.nPack stmt.zLow stmt.z stmt.surplus packed) :
    let columns := honestColumns B stmt.nPack stmt.z stmt.surplus packed
    (headVerifier B I).verifyWith stmt ⟨columns, row, ⟨⟩⟩ (input, ()) =
      some ⟨∑ y, packed y * multiplierTable B stmt.nPack stmt.z stmt.surplus row y, row⟩ := by
  have hAcc := headVerify_honestColumns B stmt.nPack stmt.zLow stmt.z stmt.surplus row packed
  rw [← hValue] at hAcc
  dsimp only
  rw [headVerifier_verifyWith, hAcc]
  rfl

/-- The honest prover strategy for the ring-switching head. It sends the honest tensor columns,
batches them at the row challenge, and passes the input oracle and packed witness through. -/
def headProver (B : ComputableBasis K L κ) (I : OracleBundle) :
    OracleProver (headProtocolSpec κ L) (Statement L κ m s) I (Cube m → L)
      (OutputStatement L κ) I (Cube m → L) :=
  fun stmt data packed =>
    let columns := honestColumns B stmt.nPack stmt.z stmt.surplus packed
    pure ⟨columns, pure fun row =>
      pure ((⟨batchColumns B columns row, row⟩, data), packed)⟩

/-- The full oracle reduction for the ring-switching head. -/
def head (B : ComputableBasis K L κ) (I : OracleBundle) :
    OracleReduction (headProtocolSpec κ L) (Statement L κ m s) I (Cube m → L)
      (OutputStatement L κ) I (Cube m → L) where
  prover := headProver B I
  verifier := headVerifier B I

end Protocol

/-! ### Honest run characterization and perfect completeness -/

/-- The single row-challenge node of `headProtocolSpec` after sending `columns`. -/
def rowNode (columns : Fin (2 ^ κ) → L) :
    ChallengeNode oracleRoles (headProtocolSpec κ L) :=
  ⟨.inr ⟨columns, .inl ⟨⟩⟩, rfl⟩

private abbrev HeadClaim (L : Type) (κ : ℕ) (I : OracleBundle) :=
  OracleVerifier.Output (OutputStatement L κ) I

private abbrev HeadOutcome (L : Type) (κ m : ℕ) (I : OracleBundle) :=
  Outcome oracleRoles (headProtocolSpec κ L)
    (fun _ => HeadClaim L κ I × (Cube m → L)) (HeadClaim L κ I)

private def headStrategy {M : Type → Type} [Pure M] {α : Type}
    (columns : Fin (2 ^ κ) → L) (output : (Fin κ → L) → α) :
    Focal oracleRoles M (headProtocolSpec κ L) (fun _ => α) :=
  pure ⟨columns, pure fun row => pure (output row)⟩

omit [Field L] in
private theorem simulate_headStrategy {M : Type → Type} [Monad M] [LawfulMonad M] {α : Type}
    (impl : QueryImpl unifSpec M) (columns : Fin (2 ^ κ) → L) (output : (Fin κ → L) → α) :
    Generic.ProverStrategy.simulate impl (headStrategy columns output) =
      headStrategy columns output := by
  simp only [headStrategy, headProtocolSpec, OracleProtocolSpec.message,
    OracleProtocolSpec.challenge, OracleProtocolSpec.done, Generic.ProverStrategy.simulate,
    simulateQ_pure, LawfulApplicative.map_pure, owner, oracleRoles, Choice.map]
  rfl

omit [Field L] in
private theorem run_headStrategy {M : Type → Type} [Monad M] [LawfulMonad M] {α β : Type}
    (columns : Fin (2 ^ κ) → L) (output : (Fin κ → L) → α)
    (draw : (node : ChallengeNode oracleRoles (headProtocolSpec κ L)) →
      M (challengeSpec oracleRoles (headProtocolSpec κ L) node))
    (k : ((_ : OracleTranscript (headProtocolSpec κ L)) × α × Unit) → M β) :
    (run (headProtocolSpec κ L) (headStrategy columns output)
      (sampler oracleRoles (headProtocolSpec κ L) draw) >>= k) =
    (do
      let row ← draw (rowNode columns)
      k ⟨⟨columns, row, ⟨⟩⟩, output row, ()⟩) := by
  unfold headStrategy
  erw [run_sampler_sender (roles := oracleRoles) rfl]
  change (pure (⟨columns, pure fun row => pure (output row)⟩ :
    (c : Fin (2 ^ κ) → L) × M ((Fin κ → L) → M α)) >>= _) = _
  erw [LawfulMonad.pure_bind]
  erw [run_sampler_receiver (roles := oracleRoles) rfl]
  change (pure (fun row : Fin κ → L => pure (output row)) >>= _) = _
  erw [LawfulMonad.pure_bind]
  refine bind_congr fun row => ?_
  erw [run_pure]
  erw [LawfulMonad.pure_bind, LawfulMonad.pure_bind, LawfulMonad.pure_bind]
  rfl

/-- On a true source claim, executing the honest head sends the honest columns, samples the row
challenge, and outputs the matching product-sum claim and unchanged oracle to both parties. -/
theorem head_runOutcome [DecidableEq L] (B : ComputableBasis K L κ) (I : OracleBundle)
    (stmt : Statement L κ m s) (input : I.Data) (packed : Cube m → L)
    (hValue : stmt.value = sourceEvaluation B stmt.nPack stmt.zLow stmt.z stmt.surplus packed) :
    (head B I).runOutcome stmt input packed = (do
      let columns := honestColumns B stmt.nPack stmt.z stmt.surplus packed
      let row ← (unifSpec + challengeSpec oracleRoles (headProtocolSpec κ L)).query
        (.inr (rowNode columns))
      let out : OutputStatement L κ := ⟨batchColumns B columns row, row⟩
      pure (⟨⟨columns, row, ⟨⟩⟩, ((out, input), packed), some (out, input)⟩ :
        Outcome oracleRoles (headProtocolSpec κ L)
          (fun _ => OracleVerifier.Output (OutputStatement L κ) I × (Cube m → L))
          (OracleVerifier.Output (OutputStatement L κ) I))) := by
  let columns := honestColumns B stmt.nPack stmt.z stmt.surplus packed
  let output := fun row =>
    (((⟨batchColumns B columns row, row⟩ : OutputStatement L κ), input), packed)
  rw [OracleReduction.runOutcome, OracleVerifier.run_eq]
  change (run (headProtocolSpec κ L)
    (Generic.ProverStrategy.simulate _ (headStrategy columns output))
    (sampler oracleRoles (headProtocolSpec κ L) _) >>= fun r => _) = _
  rw [simulate_headStrategy]
  erw [run_headStrategy columns output]
  refine bind_congr fun row => ?_
  change (Fin κ → L) at row
  have hVerify := headVerifier_verify_honest B I stmt packed input row hValue
  dsimp only at hVerify
  change (pure ⟨_, _, Option.map (fun t => (t, input))
    ((headVerifier B I).verifyWith stmt ⟨columns, row, ⟨⟩⟩ (input, ()))⟩ :
    OracleComp (unifSpec + challengeSpec oracleRoles (headProtocolSpec κ L))
      (HeadOutcome L κ m I)) = _
  dsimp only [output, columns]
  erw [hVerify, batchColumns_honestColumns]
  rfl

/-- The ring-switching head is perfectly complete for every challenge sampler: on a true source
evaluation claim satisfying any input-oracle binding predicate `bind`, the verifier accepts with
probability 1 and outputs the product-sum claim of the same witness and oracle. -/
theorem head_perfectCompleteness [DecidableEq L] (B : ComputableBasis K L κ) (I : OracleBundle)
    (nPack : ℕ) (z : Fin m → L) (surplus : Fin s → L)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (headProtocolSpec κ L)))
    (bind : I.Data → (Cube m → L) → Prop := fun _ _ => True) :
    (head B I (m := m) (s := s)).completeness oracle
      { p | p.1.1.nPack = nPack ∧ p.1.1.z = z ∧ p.1.1.surplus = surplus ∧
          bind p.1.2 p.2 ∧
          p.1.1.value = sourceEvaluation B p.1.1.nPack p.1.1.zLow p.1.1.z p.1.1.surplus p.2 }
      { p | bind p.1.2 p.2 ∧
          p.1.1.1 = ∑ y, p.2 y * multiplierTable B nPack z surplus p.1.1.2 y } 0 := by
  let : MeasurableSpace (HeadOutcome L κ m I) := ⊤
  rintro ⟨stmt, input⟩ packed ⟨hn, hz, hs, hBind, hValue⟩
  change 1 - 0 ≤ 𝒟[oracle.experiment ((head B I).runOutcome stmt input packed)] _
  rw [head_runOutcome B I stmt input packed hValue]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hobs
    obtain ⟨row, _, rfl⟩ := hobs
    refine OutputJudgement.ofPair_honest_iff.mpr ⟨_, rfl, rfl, hBind, ?_⟩
    subst hn; subst hz; subst hs
    exact batchColumns_honestColumns B stmt.nPack stmt.z stmt.surplus row packed

end RingSwitching.PrefixHead
