/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.Interactive.FiatShamir.MeasuredKnowledgeSoundness
import VCVio.OracleComp.QueryTracking.MeasuredProgram

/-! Execution tests for the measured Fiat–Shamir extractor program.

The protocol sends a Boolean, draws one Boolean challenge and sends a second Boolean. The reading
program reads the one challenge on the path from the verifier's log at one unit per read. The
tests run it on a log with the entry, on an empty log and on a log whose only entry is at the
challenge node of the other first message. They also run the extractor program of a free SR
program that returns the output witness. -/

namespace Interactive.Tests.SRMeasured

open PFunctor FreeM OracleSpec OracleComp

private abbrev protocolSpec : ProtocolSpec :=
  .message Bool fun _ => .challenge Bool (.message Bool fun _ => .done)

private instance : DecidableEq (ChallengeNode plainRoles protocolSpec) := by
  letI : DecidableEq (Node protocolSpec) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((m : Bool) ×
      (PUnit ⊕ ((_ : Unit) × (PUnit ⊕ ((_ : Bool) × PEmpty)))))))
  infer_instance

private abbrev worldSpec : OracleSpec Unit := fun _ => Bool

private abbrev World := worldSpec + keyedChallengeSpec Unit protocolSpec

/-- The path that sends `true`, draws the challenge and sends `false`. -/
private def path : Path protocolSpec := ⟨true, (), false, ⟨⟩⟩

/-- The challenge node after the first message `first`. -/
private def node (first : Bool) : ChallengeNode plainRoles protocolSpec :=
  ⟨.inr ⟨first, .inl ⟨⟩⟩, rfl⟩

/-- A verifier log whose one entry records the challenge `true` at the node after `first`. -/
private def logAt (first : Bool) : QueryLog World :=
  [⟨.inr ((), node first), (true : Bool)⟩]

/-- Runs a measured program with its answers and records its additive cost. -/
private def recorded {A B : Type} (program : MeasuredProgram A B Nat) (input : A) : B × Nat :=
  (simulateQ ((program.queryImpl (program.view input)).withAddCost program.cost)
    (program.program (program.view input))).runAdd.run

/-- Whether the reading program finds the view, and the number of reads it charges. -/
private def readOutcome (log : QueryLog World) : Bool × Nat :=
  let r := recorded (FiatShamir.viewProgram (ambient := worldSpec) (WitOut := fun _ => Unit)
    (1 : Nat) () path) ((), [], log)
  (r.1.isSome, r.2)

/-- info: (true, 1) -/
#guard_msgs in
#eval readOutcome (logAt true)

/-- info: (false, 1) -/
#guard_msgs in
#eval readOutcome []

/-- info: (false, 1) -/
#guard_msgs in
#eval readOutcome (logAt false)

/-- The extractor program of a free SR program that returns the output witness. -/
private def extractorProgram :
    Extractor.StraightLine.LogProgram World (ProtocolSpec.narg (Path protocolSpec)) Unit Bool
      (fun _ => Bool) Nat :=
  FiatShamir.extractorProgram (1 : Nat) fun _ _ _ => MeasuredProgram.ofFun fun x => some x.1

/-- info: (some true, 1) -/
#guard_msgs in
#eval recorded (extractorProgram () ⟨path, ()⟩) (true, [], logAt true)

/-- info: (none, 1) -/
#guard_msgs in
#eval recorded (extractorProgram () ⟨path, ()⟩) (true, [], [])

end Interactive.Tests.SRMeasured
