/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.BCS.General.CommitFirstOracle
import ArkLibTest.Interactive.BCS.General.RoundByRound

/-!
# Tests of the plan that commits the first oracle message

Checks of `ArkLib.Interactive.BCS.General.CommitFirstOracle` on the spot check of
`ArkLibTest.Interactive.BCS.General.RoundByRound`. The spot check sends a table as its first
oracle message and a number as its second.

* The plan `spotPlan` of that file, which commits the table in the clear and keeps the number, is
  `CommitPlan.commitFirst` for the commitment in the clear. So is the plan that commits the table
  with the identity commitment.
* `CommitPlan.commitFirst_rbrSecure` gives the security of both plans from that of the commitment.
* `commitFirst_rbrKnowledgeSoundnessUsing` gives the transfer theorem for the spot check and for
  every source verifier whose first oracle message is a table.
* The main statements depend only on the standard axioms.

Parts of this file were produced with Claude (Anthropic).
-/

namespace Interactive.BCS.General.CommitFirstOracleTests

open Interaction OracleComp OracleSpec
open Interactive.BCS.General.RoundByRoundTests
open scoped ENNReal

/-- The spec of the spot check after the table: a challenge and the number. -/
abbrev spotRest : OracleProtocolSpec :=
  OracleProtocolSpec.challenge Bool (OracleProtocolSpec.oracle ℕ numberInterface .done)

/-- The spot check starts with the table. -/
example : spotSpec = OracleProtocolSpec.oracle (Bool → Bool) tableInterface spotRest := rfl

/-- The plan of the spot check commits the table in the clear and keeps the number. -/
example :
    CommitPlan.commitFirst clearTable (inferInstanceAs (DecidableEq Bool)) spotRest = spotPlan :=
  rfl

/-- The plan that keeps every oracle message of the rest keeps the number. -/
example : CommitPlan.keepAll (ambient := []ₒ) spotRest = (.keep, ⟨⟩) := rfl

/-- The plan that commits the table in the clear is round-by-round secure with zero errors. -/
example :
    (CommitPlan.commitFirst clearTable (inferInstanceAs (DecidableEq Bool)) spotRest).RbrSecure
      (CommitPlan.commitFirstEntries (Entry := RelationEntry) InteractiveCommitment.clearRelation)
      (CommitPlan.commitFirstEntries (Entry := BindingErrorEntry) 0)
      (CommitPlan.commitFirstEntries (Entry := OpeningErrorEntry) 0) :=
  CommitPlan.commitFirst_rbrSecure InteractiveCommitment.clear_rbrSecure

/-- The plan that commits the table with the identity commitment is round-by-round secure with
zero errors. -/
example :
    (CommitPlan.commitFirst (InteractiveCommitment.id []ₒ (Bool → Bool) tableInterface)
      (inferInstanceAs (DecidableEq Bool)) spotRest).RbrSecure
      (CommitPlan.commitFirstEntries (Entry := RelationEntry) InteractiveCommitment.idRelation)
      (CommitPlan.commitFirstEntries (Entry := BindingErrorEntry) 0)
      (CommitPlan.commitFirstEntries (Entry := OpeningErrorEntry) 0) :=
  CommitPlan.commitFirst_rbrSecure InteractiveCommitment.id_rbrSecure

/-- **The transfer theorem on the spot check**, from `commitFirst_rbrKnowledgeSoundnessUsing`:
committing the table in the clear keeps the round-by-round knowledge soundness of the spot check,
with the error profile `commitFirstError`. -/
example {WitIn WitOut : Type} {relIn : Set ((Bool × OracleBundle.empty.Data) × WitIn)}
    {relOut : Set (OracleVerifier.Output ℕ .empty × WitOut)}
    {εV : ChallengeNode oracleRoles spotSpec → ℝ≥0∞} {dV : ChallengeDraw spotSpec}
    (hdV : dV.IsUniform) (hV : spotVerifier.rbrKnowledgeSoundnessUsing dV relIn relOut εV)
    {draw : ChallengeDraw (protocolWith spotPlan spotPhase)} (hdraw : draw.IsUniform) :
    (verifier spotPlan spotPhase spotVerifier).toOracleVerifier.rbrKnowledgeSoundnessUsing draw
      relIn relOut
        (commitFirstError clearTable (inferInstanceAs (DecidableEq Bool)) spotRest εV 0 0) :=
  commitFirst_rbrKnowledgeSoundnessUsing spotVerifier clearTable _ hdV hV
    InteractiveCommitment.clear_rbrSecure hdraw

/-- The transfer theorem for every source verifier whose first oracle message is a table, with
the table committed by the identity commitment. -/
example {rest : OracleProtocolSpec} {S T WitIn WitOut : Type} {B : OracleBundle}
    (V : OracleVerifier (OracleProtocolSpec.oracle (Bool → Bool) tableInterface rest) S T B .empty)
    {relIn : Set ((S × B.Data) × WitIn)} {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    {εV : ChallengeNode oracleRoles (OracleProtocolSpec.oracle (Bool → Bool) tableInterface rest) →
      ℝ≥0∞}
    {dV : ChallengeDraw (OracleProtocolSpec.oracle (Bool → Bool) tableInterface rest)}
    (hdV : dV.IsUniform) (hV : V.rbrKnowledgeSoundnessUsing dV relIn relOut εV)
    {draw : ChallengeDraw (protocolWith
      (CommitPlan.commitFirst (InteractiveCommitment.id []ₒ (Bool → Bool) tableInterface)
        (inferInstanceAs (DecidableEq Bool)) rest)
      (sequentialOpeningPhase (CommitPlan.commitFirst
        (InteractiveCommitment.id []ₒ (Bool → Bool) tableInterface)
        (inferInstanceAs (DecidableEq Bool)) rest)))}
    (hdraw : draw.IsUniform) :
    (verifier (CommitPlan.commitFirst (InteractiveCommitment.id []ₒ (Bool → Bool) tableInterface)
        (inferInstanceAs (DecidableEq Bool)) rest) (sequentialOpeningPhase _) V).toOracleVerifier
      |>.rbrKnowledgeSoundnessUsing draw relIn relOut
        (commitFirstError (InteractiveCommitment.id []ₒ (Bool → Bool) tableInterface)
          (inferInstanceAs (DecidableEq Bool)) rest εV 0 0) :=
  commitFirst_rbrKnowledgeSoundnessUsing V _ _ hdV hV InteractiveCommitment.id_rbrSecure hdraw

/-! ### Axioms -/

/--
info: 'Interactive.BCS.General.CommitPlan.commitFirst_rbrSecure' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CommitPlan.commitFirst_rbrSecure

/--
info: 'Interactive.BCS.General.commitFirst_rbrKnowledgeSoundnessUsing' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms commitFirst_rbrKnowledgeSoundnessUsing

end Interactive.BCS.General.CommitFirstOracleTests
