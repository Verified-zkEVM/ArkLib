/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.BCS.General.CommitmentCorrectness
import ArkLib.Interactive.BCS.General.Completeness
import ArkLib.Interactive.Choreo.Completeness
import ArkLib.Interactive.Choreo.Draw
import ArkLibTest.Interactive.BCS.General.Compiler

/-!
# Running the compiled prover against the compiled verifier

The source protocol sends a table of two bits, receives a challenge bit and sends a number. Its
verifier reads both positions of the table and the number, and it reads one position of the table
twice. The commit plan `markedPlan` commits to the table and keeps the number as an oracle message.

The commitment `marked` makes one ambient query when the prover commits and one when the verifier
checks an opening. The log of ambient queries of a run therefore shows that the commit phase comes
first, and that the verifier checks each position once, in the order in which the source verifier
first reads it.

The other evaluations give dishonest transcripts to the compiled verifier. If the claims do not list
exactly the reads of the source verifier, or the source verifier rejects, then the compiled verifier
rejects without an ambient query. If the claims contain a wrong answer, then the opening fails.

The last section applies the completeness theorem to the same source reduction, with uniform
challenges and a plan that sends the table in the clear and keeps the number.

## Main definitions

* `readScript`: the source protocol.
* `markedPlan`: commit to the table with `marked` and keep the number.
* `honestRun`: a run of the compiled prover against the compiled verifier, with its ambient queries.
* `verdict`: the decision of a compiled verifier on any transcript, with its ambient queries.

## Main statements

* `compile_readReduction_completeness`: the compiled reduction is complete with error zero beside a
  random oracle.

Parts of this file were produced with Claude (Anthropic).
-/

namespace Interactive.BCS.General.RunTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open Interactive.Choreo (OracleScript)
open Interactive.BCS.CompilerTests (audit echo schemes spec decision inputs honest check)
open Interactive.BCS.General.Tests (specOf runWithLog)
open Interactive.BCS.General.CompilerTests (tableInterface numberInterface planWith functionalPlan
  functionalTranscript clearPlan compiledScript oraclePlan)

section Script

open scoped Interactive.Choreo.ProtocolNotation

/-- The source protocol. The input statement is the number that the verifier expects. The verifier
reads the table at `!c`, the number, the table at `c`, and the table at `!c` again. -/
def readScript :=
  (protocol
    input expected
    prover sends oracle table : Bool → Bool using tableInterface := Bool.not
    verifier sends challenge c : Bool
    prover sends oracle number : ℕ using numberInterface := 7
    verifier queries first : Bool := table (!c)
    verifier queries n : ℕ := number ()
    verifier checks "the number is the expected one" : n = expected
    verifier queries second : Bool := table c
    verifier queries again : Bool := table (!c)
    verifier checks "the repeated read has the same answer" : again = first
    output (first, second, n) : OracleScript ℕ .empty (Bool × Bool × ℕ) .empty _)

end Script

/-- The source reduction: the honest prover and the verifier of `readScript`. -/
def readReduction :
    OracleReduction (specOf readScript) ℕ .empty Unit (Bool × Bool × ℕ) .empty Unit :=
  Choreo.oracleReduction readScript

/-- Commit to the table by sending it, with the ambient query `(false, false)`. The check of an
opening at position `i` makes the ambient query `(true, i)`. -/
def marked : FunctionalCommitment audit (Bool → Bool) tableInterface :=
  { echo true (fun _ => Bool) (fun table => table) with
    commit := fun _ table => do
      let _ ← liftM (audit.query (false, false))
      return (table, ()) }

/-- Commit to the table with `marked` and keep the number as an oracle message. -/
abbrev markedPlan : CommitPlan audit (specOf readScript) :=
  planWith (.ofFunctionalCommitment marked ())

/-- The protocol that `markedPlan` compiles `readScript` to. -/
abbrev markedSpec : OracleProtocolSpec :=
  protocolWith markedPlan (sequentialOpeningPhase markedPlan)

/-- The openings of `marked` contain no challenge. -/
def openingDraws : (queries : List Bool) →
    ChallengeDraw ((ProtocolSpec.toOracle (marked.sequentialBatch.openProtocolSpec queries)).append
      fun _ => OracleProtocolSpec.done)
  | [] => ⟨fun c => c.val.elim⟩
  | _ :: rest => ⟨fun
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, c⟩, h⟩ => openingDraws rest ⟨c, h⟩⟩

/-- Every challenge of the compiled protocol is the bit `c`. There is only one. -/
def fixedDraw (c : Bool) : ChallengeDraw markedSpec :=
  ⟨fun
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => (pure c : ProbComp Bool)
    | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inl _⟩⟩⟩, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inr ⟨claims, node⟩⟩⟩⟩, h⟩ =>
      openingDraws claims.1.1 ⟨node, h⟩⟩

/-- Run the compiled prover against the compiled verifier with the challenge `c`. The result
contains the output of the prover, the verdict and all ambient queries in order. -/
def honestRun (expected : ℕ) (c : Bool) :
    ((Bool × Bool × ℕ) × Option (Bool × Bool × ℕ)) × List (Bool × Bool) :=
  let handler : QueryImpl (unifSpec + audit) (StateM (List (Bool × Bool))) :=
    ⟨fun
      | .inl n => pure (0 : Fin (n + 1))
      | .inr q => fun calls => ((), calls ++ [q])⟩
  let run := (compile markedPlan (sequentialOpeningPhase markedPlan) readReduction).runWith
    (fixedDraw c) expected () ()
  (simulateQ handler ((fun result => (result.2.1.1.1, result.2.2.map Prod.fst)) <$> run)).run []

-- The prover commits to the table, and the verifier checks position `!c` and then position `c`.
/--
info: [(((false, true, 7), some (false, true, 7)), [(false, false), (true, true), (true, false)]),
  (((true, false, 7), some (true, false, 7)), [(false, false), (true, false), (true, true)])]
-/
#guard_msgs (whitespace := lax) in
#eval [false, true].map (honestRun 7)

-- The verifier expects another number. The source verifier rejects, and no opening is checked.
/--
info: [(((false, true, 7), none), [(false, false)]), (((true, false, 7), none), [(false, false)])]
-/
#guard_msgs (whitespace := lax) in
#eval [false, true].map (honestRun 8)

/-! ### Dishonest transcripts -/

/-- The decision of a compiled verifier on a transcript, with its ambient queries in order. -/
def verdict {p : OracleProtocolSpec} {StmtIn StmtOut : Type} {B : OracleBundle}
    {s : CommitPlan audit p} {phase : OpeningPhase s} (V : OracleVerifier p StmtIn StmtOut B .empty)
    (stmt : StmtIn) (data : B.Data) (tr : OracleTranscript (protocolWith s phase)) :
    Option StmtOut × List (Bool × Bool) :=
  runWithLog ((verifier s phase V).verifyWith stmt (toView _ tr) (data, viewMessages _ tr)).run

/-- A transcript that commits to `Bool.not`, has the challenge `true`, sends `number`, claims two
answers of `claimed` and opens them with the values of `claimed`. -/
def twoClaims (number : ℕ) (i j : Bool) (claimed : Bool → Bool) : OracleTranscript markedSpec :=
  ⟨Bool.not, true, number, CompilerTests.claimsFor [i, j] claimed, claimed i, claimed j, ⟨⟩⟩

/-- The same transcript with one claim. -/
def oneClaim (number : ℕ) (i : Bool) (claimed : Bool → Bool) : OracleTranscript markedSpec :=
  ⟨Bool.not, true, number, CompilerTests.claimsFor [i] claimed, claimed i, ⟨⟩⟩

/-- The same transcript with three claims. -/
def threeClaims (number : ℕ) (i j k : Bool) (claimed : Bool → Bool) : OracleTranscript markedSpec :=
  ⟨Bool.not, true, number, CompilerTests.claimsFor [i, j, k] claimed, claimed i, claimed j,
    claimed k, ⟨⟩⟩

-- The honest transcript, and one with false answers that the first opening detects.
/-- info: [(some (true, false, 7), [(true, false), (true, true)]), (none, [(true, false)])] -/
#guard_msgs in
#eval [twoClaims 7 false true Bool.not, twoClaims 7 false true id].map
  (verdict readReduction.verifier 7 ())

-- Claims in another order, a missing claim, a repeated claim, and a wrong number in the kept oracle
-- message. Each fails in the replay, before any ambient query.
/-- info: [(none, []), (none, []), (none, []), (none, [])] -/
#guard_msgs in
#eval [twoClaims 7 true false Bool.not, oneClaim 7 false Bool.not,
  threeClaims 7 false true false Bool.not, twoClaims 8 false true Bool.not].map
    (verdict readReduction.verifier 7 ())

/-! ### Agreement with BCS for functional commitments -/

-- The general compiled verifier and `BCS.verifier` return the same verdict and make the same
-- ambient queries on the honest transcripts of `ArkLibTest.Interactive.BCS.Compiler`. If the
-- input bit is `false`, the source verifier rejects.
/-- info: true -/
#guard_msgs in
#eval [(false, true), (true, true), (false, false)].all fun (c, enabled) =>
  (honest true c false).map (check false enabled) ==
    some (verdict (s := functionalPlan) (phase := sequentialOpeningPhase functionalPlan) decision
      false (enabled : Bool) (functionalTranscript c !c))

/-- The same agreement on every transcript. -/
example (input : Bool × inputs.Data)
    (tr : Transcript
      (protocolWith functionalPlan (sequentialOpeningPhase functionalPlan)).toPlain) :
    (verifier functionalPlan (sequentialOpeningPhase functionalPlan) decision).toPlain.verify
        input tr =
      (fun out => (out, ())) <$> (BCS.verifier schemes decision).verify input
        (cast (congrArg Transcript (toPlain_protocolWith_ofSchemes_eq_protocol schemes)) tr) :=
  verifier_ofSchemes_toPlain_verify schemes decision input tr

/-! ### Correctness -/

/-- The plan that sends the table in the clear and keeps the number is correct without error. -/
theorem clearPlan_correct (table : QueryImpl audit Id) :
    CommitPlan.Correct table clearPlan (0, 0, ⟨⟩) :=
  ⟨InteractiveCommitment.clear_correct _, trivial, trivial⟩

/-- The plan that sends the table as an oracle message is correct without error. -/
example (table : QueryImpl audit Id) :
    CommitPlan.Correct table oraclePlan (0, 0, ⟨⟩) :=
  ⟨InteractiveCommitment.id_correct _, trivial, trivial⟩

/-! ### Completeness with uniform challenges -/

/-- The input statement is the number that the honest prover sends. -/
def readInput : Set ((ℕ × OracleBundle.empty.Data) × Unit) := {z | z.1.1 = 7}

/-- The output contains two different bits, as the honest table is `Bool.not`, and the number. -/
def readOutput : Set (OracleVerifier.Output (Bool × Bool × ℕ) .empty × Unit) :=
  {z | z.1.1.2.1 = !z.1.1.1 ∧ z.1.1.2.2 = 7}

/-- Every honest run of the source script on the input `7` accepts with an output in `readOutput`,
whatever the challenge is. -/
theorem readScript_perfectlyComplete :
    Choreo.PerfectlyComplete readScript readInput readOutput := by
  rintro ⟨n, d⟩ w hrel obs hobs
  obtain rfl : n = 7 := hrel
  simp only [Choreo.jointRun, readScript, Choreo.jointRunAux_sendOracle,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, simulateQ_pure,
    simulateQ_bind, mem_support_bind_iff, mem_support_pure_iff] at hobs
  obtain ⟨_, rfl, _, ⟨c, -, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hobs
  cases c <;> exact ⟨rfl, rfl, rfl⟩

/-- The protocol compiled with `clearPlan` has one challenge, a uniform bit. -/
instance : Choreo.HasUniformChallenges
    (protocolWith clearPlan (sequentialOpeningPhase clearPlan)) :=
  inferInstanceAs (Choreo.HasUniformChallenges (specOf compiledScript))

/-- **Completeness of the compiled reduction.** With the table in the clear, the number kept as an
oracle message and a uniform challenge bit, the compiled reduction is complete with error zero
beside the lazy random oracle that starts from any cache. -/
theorem compile_readReduction_completeness (cache : audit.QueryCache) :
    (compile clearPlan (sequentialOpeningPhase clearPlan) readReduction).completeness
      (.ofHandler audit.randomOracle cache) readInput readOutput 0 := by
  have complete := compile_completeness_sequential clearPlan readReduction readInput readOutput 0
    cache (readScript_perfectlyComplete.completeness _) (0, 0, ⟨⟩)
    fun table _ => clearPlan_correct table
  have noError : ⨆ r, OracleErrors.sumAlong (p := specOf readScript) (0, 0, ⟨⟩) r = 0 :=
    ENNReal.iSup_eq_zero.mpr fun ⟨(), _, (), ⟨⟩⟩ => by
      change (0 : ENNReal) + (0 + 0) = 0
      simp
  rwa [noError, add_zero] at complete

end Interactive.BCS.General.RunTests
