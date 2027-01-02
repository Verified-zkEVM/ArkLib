/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Commitments.InteractiveCommitment.Whir
import ArkLibTest.ProofSystem.Whir.Protocol

/-!
# Tests of WHIR as an interactive commitment

Checks of `ArkLib.Commitments.InteractiveCommitment.Whir` on the WHIR protocols of
`ArkLibTest.ProofSystem.Whir.Protocol`, over `ZMod 17`.

* The honest commit phase and the honest opening run on the one-level protocol `whir17`, with
  the batching schedule of powers of one seed. The verifier accepts true evaluation claims, also
  an empty list of claims, and rejects a false claim.
* In deferred mode, the final check `finalClaimCheck` accepts a true claim and rejects a false
  one. In direct mode, it makes no check.
* The correctness theorem applies to `whir17`, with the completeness hypotheses
  `whir17_complete`.
* The security theorem applies to the one-point protocol `OnePoint.config` at threshold `1`, with
  its security certificate `OnePoint.secure`. Every hypothesis is discharged.
* The transfer theorem applies to every source verifier whose first oracle message is a message
  of `OnePoint.config`.
* The main statements depend only on the standard axioms.

Parts of this file were produced with Claude (Anthropic).
-/

namespace WhirCommitmentTest

open Whir Interactive Interactive.Choreo Interactive.BCS.General Interaction OracleComp OracleSpec
open WhirProtocolTest

/-- The batching schedule for `t` claims: the powers of one seed in `ZMod 17`. -/
abbrev schedules (t : ℕ) : BatchSchedule F17 F17 t := BatchSchedule.power F17 t

/-- The table of the empty ambient oracle, which has no query. -/
def noAmbient : QueryImpl []ₒ Id := ⟨fun t => PEmpty.elim t⟩

/-! ### Runs -/

/-- WHIR with one level as an interactive commitment to messages of `2 ^ 3` entries. -/
abbrev commitment :
    InteractiveCommitment []ₒ (Fin (2 ^ (1 + (1 + 1))) → F17)
      (evaluationInterface F17 (1 + (1 + 1))) :=
  whirCommitment (Cb := fun _ => F17) schedules whir17

/-- The claims that the message `m` has the values `a` at the points `qs`. -/
def claimsAt (qs : List (Fin (1 + (1 + 1)) → F17)) (a : Fin qs.length → F17) :
    BCS.Claim (evaluationInterface F17 (1 + (1 + 1))) :=
  ⟨qs, a⟩

/-- The true claims about `m` at the points `qs`. -/
def trueClaims (m : Fin (2 ^ (1 + (1 + 1))) → F17) (qs : List (Fin (1 + (1 + 1)) → F17)) :
    BCS.Claim (evaluationInterface F17 (1 + (1 + 1))) :=
  ⟨qs, (evaluationInterface F17 (1 + (1 + 1))).batch.answer m qs⟩

/-- Commit to `m` honestly, open the claims `c` honestly, and return whether the verifier
accepts. The challenges are drawn uniformly on the coins `verifierCoins17`, and the honest provers
read no coin. -/
def verdict (m : Fin (2 ^ (1 + (1 + 1))) → F17)
    (c : BCS.Claim (evaluationInterface F17 (1 + (1 + 1)))) : Bool :=
  Option.isSome <| Id.run <| simulateQ (verifierCoins17 + noAmbient)
    (commitment.commitThenOpen m c
      ⟨uniformDraw (OracleProtocolSpec.oracle (wordSlot F17 D6.carrier 1).X
        (wordSlot F17 D6.carrier 1).I .done)⟩
      fun _ _ => ⟨uniformDraw (whirClaimsSpec whir17 F17)⟩)

/-- Two evaluation points. -/
def points : List (Fin (1 + (1 + 1)) → F17) := [![2, 3, 5], ![1, 0, 7]]

-- The verifier accepts two true claims and the empty list of claims. It rejects a single false
-- claim.
/-- info: [true, true, false] -/
#guard_msgs in
#eval [verdict m8 (trueClaims m8 points), verdict m8 (trueClaims m8 []),
  verdict m8 (claimsAt [![2, 3, 5]] fun _ => cl8.value + 1)]

/-! ### The final check -/

/-- The verdicts of the final check in mode `mode` on the claim `cl` about `m8`. -/
def finalVerdicts (mode : TerminalMode) (cl : LinearClaim F17 (1 + (1 + 1))) : List Bool :=
  ((finalClaimCheck (F := F17) (B := OracleBundle.empty) (W := Unit) mode (cl, m8)).eval ()
    ⟨⟩).1.map (·.holds)

-- In deferred mode, the final check accepts the true claim `cl8` and rejects the false claim
-- `bad8`. In direct mode, it makes no check, because the last round of WHIR has checked the claim.
/-- info: [[true], [false], []] -/
#guard_msgs in
#eval [finalVerdicts .deferred cl8, finalVerdicts .deferred bad8, finalVerdicts .direct bad8]

/-! ### Correctness -/

/-- The commitment with `whir17` is correct with error zero, for every table of ambient answers. -/
example {ι : Type} {ambient : OracleSpec.{0, 0} ι} (table : QueryImpl ambient Id) :
    (whirCommitment (ambient := ambient) (Cb := fun _ => F17) schedules whir17).Correct table 0 :=
  whirCommitment_correct schedules whir17 whir17_complete table

/-! ### Security -/

/-- The commitment with the one-point protocol is round-by-round secure at threshold `1`. The
schedule of powers is zero-evading and reaches every error vector, and every word has at most one
candidate. -/
example :
    (whirCommitment (ambient := []ₒ) (Cb := fun _ => F17) schedules OnePoint.config).RbrSecure
      (whirRelation schedules OnePoint.config 1) 0
      (fun _ c => whirOpeningError schedules OnePoint.config
        (whirRbrError OnePoint.config OnePoint.bounds zeroErrors) c) :=
  whirCommitment_rbrSecure schedules OnePoint.config OnePoint.bounds zeroErrors OnePoint.secure
    (fun t => BatchSchedule.power_isZeroEvading t) (fun _ _ => trivial) (OnePoint.unique 1)

/-- Compiling with the one-point WHIR commitment keeps the round-by-round knowledge soundness of
every source verifier whose first oracle message is a message of `OnePoint.config`. -/
example {rest : OracleProtocolSpec} {S T WitIn WitOut : Type} {Bin : OracleBundle}
    (V : OracleVerifier
      (OracleProtocolSpec.oracle (Fin (2 ^ (1 + 0)) → F17) (evaluationInterface F17 (1 + 0))
        rest) S T Bin .empty)
    (queryEq : DecidableEq (Fin (1 + 0) → F17))
    {relIn : Set ((S × Bin.Data) × WitIn)} {relOut : Set (OracleVerifier.Output T .empty × WitOut)}
    {εV : ChallengeNode oracleRoles
      (OracleProtocolSpec.oracle (Fin (2 ^ (1 + 0)) → F17) (evaluationInterface F17 (1 + 0))
        rest) → ENNReal}
    {dV : ChallengeDraw (OracleProtocolSpec.oracle (Fin (2 ^ (1 + 0)) → F17) (evaluationInterface
      F17 (1 + 0)) rest)}
    (hdV : dV.IsUniform) (hV : V.rbrKnowledgeSoundnessUsing dV relIn relOut εV)
    {draw : ChallengeDraw (protocolWith
      (CommitPlan.commitFirst (whirCommitment (Cb := fun _ => F17) schedules OnePoint.config)
        queryEq rest)
      (sequentialOpeningPhase (CommitPlan.commitFirst
        (whirCommitment (Cb := fun _ => F17) schedules OnePoint.config) queryEq rest)))}
    (hdraw : draw.IsUniform) :
    (verifier (CommitPlan.commitFirst
        (whirCommitment (Cb := fun _ => F17) schedules OnePoint.config) queryEq rest)
      (sequentialOpeningPhase _) V).toOracleVerifier.rbrKnowledgeSoundnessUsing draw relIn relOut
        (commitFirstError (whirCommitment (Cb := fun _ => F17) schedules OnePoint.config)
          queryEq rest εV 0 (fun _ c => whirOpeningError schedules OnePoint.config
            (whirRbrError OnePoint.config OnePoint.bounds zeroErrors) c)) :=
  compileWithWhir_rbrKnowledgeSoundness schedules OnePoint.config OnePoint.bounds zeroErrors
    OnePoint.secure (fun t => BatchSchedule.power_isZeroEvading t) (fun _ _ => trivial)
    (OnePoint.unique 1) V queryEq hdV hV hdraw

/-! ### Axioms -/

/--
info: 'Whir.whirCommitment_rbrSecure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms whirCommitment_rbrSecure

/--
info: 'Whir.whirCommitment_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms whirCommitment_correct

/--
info: 'Whir.compileWithWhir_rbrKnowledgeSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compileWithWhir_rbrKnowledgeSoundness

/--
info: 'Whir.acfy24Commitment_rbrSecure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms acfy24Commitment_rbrSecure

end WhirCommitmentTest
