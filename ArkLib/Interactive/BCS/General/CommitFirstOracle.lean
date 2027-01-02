/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.BCS.General.RoundByRoundTransfer
public import ArkLib.Interactive.BCS.General.SequentialOpening

/-!
# Committing the first oracle message of a protocol

Many source protocols begin with one oracle message, such as the codeword of a witness, and send
every later oracle message in the clear. This file gives the commit plan that commits the first
oracle message with a given interactive commitment and keeps every other oracle message
(`CommitPlan.commitFirst`), and it specializes the round-by-round transfer theorem of the general
BCS compiler to this plan with the sequential opening phase.

## Main definitions

* `CommitPlan.keepAllEntries Entry p`: the entries of the plan that keeps every oracle message of
  `p`. The plan commits nothing, so every entry is trivial.
* `CommitPlan.commitFirst F queryEq rest`: the commit plan for `oracle X I rest` that commits the
  first oracle message with `F` and keeps every oracle message of `rest`.
* `CommitPlan.commitFirstEntries e`: the entries of `commitFirst` with the entry `e` for the
  committed message.
* `commitFirstError F queryEq rest εV εB εO`: the error of the compiled verifier for
  `commitFirst`, with the sequential opening phase.

## Main statements

* `CommitPlan.keepAll_rbrSecure`: the plan that keeps every oracle message is round-by-round
  secure for every choice of relations and errors.
* `CommitPlan.commitFirst_rbrSecure`: `commitFirst F queryEq rest` is round-by-round secure when
  `F` is.
* `commitFirst_rbrKnowledgeSoundnessUsing`: if a source oracle verifier for `oracle X I rest` is
  round-by-round knowledge sound and `F` is round-by-round secure, then the compiled verifier that
  commits the first oracle message with `F` is round-by-round knowledge sound for the same
  relations.

## Implementation notes

* The plan keeps every later oracle message, so its relations and errors are the entry of `F`
  paired with trivial entries (`commitFirstEntries`). The security of the kept messages holds by
  definition (`keepAll_rbrSecure`).
* The transfer theorem applies `compile_rbrKnowledgeSoundness` with
  `sequentialOpeningPhase_rbrSound`, so it holds at every uniform draw of the compiled protocol.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Bünz, B., Fenzi, G., Rothblum, R. D., and Wang, W., *TensorSwitch: Nearly Optimal
    Polynomial Commitments from Tensor Codes*][BFRW25], Section 4.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive.BCS.General

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

namespace CommitPlan

/-- The entries of the plan that keeps every oracle message. The plan commits nothing, so every
entry is `⟨⟩`. -/
def keepAllEntries (Entry : CommitEntry) : (p : OracleProtocolSpec) →
    (CommitPlan.keepAll (ambient := []ₒ) p).ForEachCommit Entry
  | .pure _ => ⟨⟩
  | .liftBind (.message _) next => fun x => keepAllEntries Entry (next x)
  | .liftBind (.challenge _) next => keepAllEntries Entry (next ())
  | .liftBind (.oracle _ _) next => (⟨⟩, keepAllEntries Entry (next ()))

/-- The plan that keeps every oracle message is round-by-round secure for every choice of
relations, binding errors and opening errors, because it commits nothing. -/
theorem keepAll_rbrSecure : (p : OracleProtocolSpec) →
    (R : (CommitPlan.keepAll (ambient := []ₒ) p).Relations) →
    (εB : (CommitPlan.keepAll (ambient := []ₒ) p).BindingErrors) →
    (εO : (CommitPlan.keepAll (ambient := []ₒ) p).OpeningErrors) →
    (CommitPlan.keepAll (ambient := []ₒ) p).RbrSecure R εB εO
  | .pure _, _, _, _ => trivial
  | .liftBind (.message _) next, R, εB, εO => fun x =>
    keepAll_rbrSecure (next x) (R x) (εB x) (εO x)
  | .liftBind (.challenge _) next, R, εB, εO => keepAll_rbrSecure (next ()) R εB εO
  | .liftBind (.oracle _ _) next, R, εB, εO =>
    ⟨trivial, keepAll_rbrSecure (next ()) R.2 εB.2 εO.2⟩

variable {X : Type} {I : OracleInterface X}

/-- The commit plan for `oracle X I rest` that commits the first oracle message with `F` and keeps
every oracle message of `rest`. The compiled verifier compares queries with `queryEq`. -/
def commitFirst (F : InteractiveCommitment []ₒ X I) (queryEq : DecidableEq I.Query)
    (rest : OracleProtocolSpec) : CommitPlan []ₒ (OracleProtocolSpec.oracle X I rest) :=
  (.commit F queryEq, CommitPlan.keepAll rest)

variable {F : InteractiveCommitment []ₒ X I} {queryEq : DecidableEq I.Query}
  {rest : OracleProtocolSpec}

/-- The entries of `commitFirst F queryEq rest`: the entry `e` for the committed first message and
trivial entries for the kept messages. -/
def commitFirstEntries {Entry : CommitEntry} (e : Entry F) :
    (commitFirst F queryEq rest).ForEachCommit Entry :=
  (e, keepAllEntries Entry rest)

/-- If `F` is round-by-round secure for the relation `R` with the binding error `εB` and the
opening error `εO`, then so is the plan that commits the first oracle message with `F`, with these
entries for the first message. -/
theorem commitFirst_rbrSecure {R : CommitmentRelation F.Checkpoint X}
    {εB : BindingErrorEntry F} {εO : OpeningErrorEntry F} (h : F.RbrSecure R εB εO) :
    (commitFirst F queryEq rest).RbrSecure (commitFirstEntries (Entry := RelationEntry) R)
      (commitFirstEntries (Entry := BindingErrorEntry) εB)
      (commitFirstEntries (Entry := OpeningErrorEntry) εO) :=
  ⟨h, keepAll_rbrSecure rest _ _ _⟩

end CommitPlan

open CommitPlan

variable {X : Type} {I : OracleInterface X}

/-- The error of the compiled verifier that commits the first oracle message with `F`, with the
sequential opening phase. It is `εV` at the challenges of the source protocol, the binding error
`εB` of `F` at the challenges of its commit phase, and the opening error `εO` of `F` at the
challenges of its opening protocol. -/
def commitFirstError (F : InteractiveCommitment []ₒ X I) (queryEq : DecidableEq I.Query)
    (rest : OracleProtocolSpec)
    (εV : ChallengeNode oracleRoles (OracleProtocolSpec.oracle X I rest) → ℝ≥0∞)
    (εB : BindingErrorEntry F) (εO : OpeningErrorEntry F) :
    ChallengeNode oracleRoles
      (protocolWith (commitFirst F queryEq rest)
        (sequentialOpeningPhase (commitFirst F queryEq rest))) → ℝ≥0∞ :=
  compiledRbrError (commitFirst F queryEq rest) (sequentialOpeningPhase _) εV
    (commitFirstEntries (Entry := BindingErrorEntry) εB)
    (sequentialOpeningError (commitFirst F queryEq rest)
      (commitFirstEntries (Entry := OpeningErrorEntry) εO))

/-- **Round-by-round knowledge soundness after committing the first oracle message.** Let the
source oracle verifier `V` for `oracle X I rest` be round-by-round knowledge sound from `relIn` to
`relOut` with the error `εV` at a uniform draw, and let `F` be a round-by-round secure interactive
commitment for messages of type `X` with the query interface `I`, with the binding error `εB` and
the opening error `εO`. Then the compiled verifier that commits the first oracle message with `F`,
keeps every later oracle message and opens with the sequential opening phase is round-by-round
knowledge sound from `relIn` to `relOut` at every uniform draw. Its error is `εV` at the source
challenges, `εB` at the challenges of the commit phase of `F` and `εO` at the challenges of the
opening protocol of `F` (`commitFirstError`). -/
theorem commitFirst_rbrKnowledgeSoundnessUsing {rest : OracleProtocolSpec}
    {S T WitIn WitOut : Type} {B : OracleBundle}
    (V : OracleVerifier (OracleProtocolSpec.oracle X I rest) S T B .empty)
    (F : InteractiveCommitment []ₒ X I) (queryEq : DecidableEq I.Query)
    {relIn : Set ((S × B.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    {εV : ChallengeNode oracleRoles (OracleProtocolSpec.oracle X I rest) → ℝ≥0∞}
    {dV : ChallengeDraw (OracleProtocolSpec.oracle X I rest)} (hdV : dV.IsUniform)
    (hV : V.rbrKnowledgeSoundnessUsing dV relIn relOut εV)
    {R : CommitmentRelation F.Checkpoint X} {εB : BindingErrorEntry F}
    {εO : OpeningErrorEntry F} (hF : F.RbrSecure R εB εO)
    {draw : ChallengeDraw (protocolWith (commitFirst F queryEq rest)
      (sequentialOpeningPhase (commitFirst F queryEq rest)))} (hdraw : draw.IsUniform) :
    (verifier (commitFirst F queryEq rest) (sequentialOpeningPhase _) V).toOracleVerifier
      |>.rbrKnowledgeSoundnessUsing draw relIn relOut
        (commitFirstError F queryEq rest εV εB εO) :=
  compile_rbrKnowledgeSoundness hdV hV (commitFirst_rbrSecure hF)
    (sequentialOpeningPhase_rbrSound (commitFirst_rbrSecure hF)) hdraw

end Interactive.BCS.General
