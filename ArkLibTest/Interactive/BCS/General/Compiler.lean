/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.BCS.General.Legacy
import ArkLib.Interactive.Choreo.Notation
import ArkLibTest.Interactive.BCS.Compiler

/-!
# Running the protocol compiled by general BCS

The source protocol sends a table of two bits as an oracle message, receives a challenge bit and
sends a number as a second oracle message. Two commit plans commit to the table and keep the number:
`clearPlan` sends the table in the clear, and `oraclePlan` uses the identity commitment, so the
opening verifier must query the table through `route`.

`openingVerdict` takes a full transcript of a compiled protocol and does what a compiled verifier
does after replay. It parses the view, routes the oracle messages and runs the opening verifier. The
evaluations check that it accepts the right claims, rejects a wrong one, and routes the kept number
past the commitment.

The last section runs the commit plan `CommitPlan.ofSchemes` on the source and the commitments of
`ArkLibTest.Interactive.BCS.Compiler`. The opening verifier makes the same ambient queries in the
same order as the verifier of `BCS.protocol`.

## Main definitions

* `sourceScript`: the source protocol, and `compiledScript`: what `clearPlan` compiles it to.
* `openingVerdict`: parse, route and open a transcript of a compiled protocol.

Parts of this file were produced with Claude (Anthropic).
-/

namespace Interactive.BCS.General.CompilerTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open Interactive.Choreo (OracleScript)
open Interactive.BCS.CompilerTests (audit)

/-- The protocol spec of a script. -/
abbrev specOf {StmtIn StmtOut WitIn WitOut : Type} {In Out : OracleBundle}
    {spec : OracleProtocolSpec} (_ : OracleScript StmtIn In StmtOut Out spec WitIn WitOut) :
    OracleProtocolSpec := spec

/-- A table of two bits, read at one position per query. -/
abbrev tableInterface : OracleInterface (Bool → Bool) := OracleInterface.instFunction

/-- A number, read as a whole by one query. -/
abbrev numberInterface : OracleInterface ℕ := OracleInterface.instDefault

instance (q : tableInterface.Query) : DecidableEq (tableInterface.spec q) :=
  inferInstanceAs (DecidableEq Bool)

section Scripts

open scoped Interactive.Choreo.ProtocolNotation

/-- The source protocol: an oracle message, a challenge and a second oracle message. The verifier
reads the table at the challenge, and the number. -/
def sourceScript :=
  (protocol
    input _
    prover sends oracle table : Bool → Bool using tableInterface := Bool.not
    verifier sends challenge c : Bool
    prover sends oracle number : ℕ using numberInterface := 7
    verifier queries bit : Bool := table c
    verifier queries n : ℕ := number ()
    output (bit, n) : OracleScript Unit .empty (Bool × ℕ) .empty _)

/-- The protocol that `clearPlan` compiles the source protocol to. The table is now a public
message, the number is still an oracle message, and the last message contains the claims about the
table. -/
def compiledScript :=
  (protocol
    input _
    prover sends table : Bool → Bool := Bool.not
    verifier sends challenge c : Bool
    prover sends oracle number : ℕ using numberInterface := 7
    prover sends claims : BCS.Claim tableInterface × PUnit × PUnit :=
      (⟨[c], tableInterface.batch.answer Bool.not [c]⟩, ⟨⟩, ⟨⟩)
    verifier queries n : ℕ := number ()
    verifier checks "the claims list the read of the table" : (show List Bool from claims.1.1) = [c]
    output (table c, n) : OracleScript Unit .empty (Bool × ℕ) .empty _)

end Scripts

/-- The spec of the source protocol. -/
abbrev sourceSpec : OracleProtocolSpec := specOf sourceScript

/-- Commit to the table with `F` and keep the number as an oracle message. -/
abbrev planWith (F : InteractiveCommitment audit (Bool → Bool) tableInterface) :
    CommitPlan audit sourceSpec :=
  (.commit F (inferInstanceAs (DecidableEq Bool)), .keep, ⟨⟩)

/-- Send the table in the clear and keep the number. -/
abbrev clearPlan : CommitPlan audit sourceSpec :=
  planWith (.clear audit (Bool → Bool) tableInterface)

/-- Send the table as an oracle message, open it by queries, and keep the number. -/
abbrev oraclePlan : CommitPlan audit sourceSpec :=
  planWith (.id audit (Bool → Bool) tableInterface)

/-- The compiled spec is the spec of the protocol written by hand. -/
example : protocolWith clearPlan (sequentialOpeningPhase clearPlan) = specOf compiledScript := rfl

/-- Keeping both oracle messages adds only a claims message without content. -/
example : commitPhase (CommitPlan.keepAll (ambient := audit) sourceSpec) (fun _ _ => .done) =
    sourceSpec := rfl

/-- Run a computation over `audit` and record its queries in order. -/
def runWithLog {α : Type} (oa : OracleComp audit α) : α × List (Bool × Bool) :=
  let handler : QueryImpl audit (StateM (List (Bool × Bool))) := ⟨fun q calls => ((), calls ++ [q])⟩
  (simulateQ handler oa).run []

/-- Parse the view of a compiled transcript, route its oracle messages, and run the opening verifier
on the claims that the transcript contains. The result is the verdict with the ambient queries. -/
def openingVerdict {p : OracleProtocolSpec} (s : CommitPlan audit p) (phase : OpeningPhase s)
    (tr : OracleTranscript (protocolWith s phase)) : Bool × List (Bool × Bool) :=
  let compiledView := toView _ tr
  let parts := parse s _ compiledView
  let oracles := (route s _ compiledView).f (viewMessages _ tr)
  runWithLog (Option.isSome <$>
    ((phase.verifier parts.1.path parts.2.1 parts.2.2.1).verifyWith ⟨⟩ parts.2.2.2 oracles).run)

/-- The data of the oracles that stand for the source oracle messages. -/
def commitmentData {p : OracleProtocolSpec} (s : CommitPlan audit p) (phase : OpeningPhase s)
    (tr : OracleTranscript (protocolWith s phase)) :=
  ((route s _ (toView _ tr)).f (viewMessages _ tr)).1

/-- Claim that the table `claimed` answers the queries `queries`. -/
def claimsFor (queries : List Bool) (claimed : Bool → Bool) :
    BCS.Claim tableInterface × PUnit × PUnit :=
  (⟨queries, tableInterface.batch.answer claimed queries⟩, ⟨⟩, ⟨⟩)

/-- A transcript in which the prover sends the table `Bool.not` in the clear, receives `true`, sends
the number `7` and makes the given claims. -/
def clearTranscript (claims : BCS.Claim tableInterface × PUnit × PUnit) :
    OracleTranscript (protocolWith clearPlan (sequentialOpeningPhase clearPlan)) :=
  ⟨Bool.not, true, (7 : ℕ), claims, ⟨⟩⟩

/-- The same transcript with the table as an oracle message. -/
def oracleTranscript (claims : BCS.Claim tableInterface × PUnit × PUnit) :
    OracleTranscript (protocolWith oraclePlan (sequentialOpeningPhase oraclePlan)) :=
  ⟨Bool.not, true, (7 : ℕ), claims, ⟨⟩⟩

/-- Parsing recovers the source view, with the challenge, and the committed table. -/
example (claims) : (parse clearPlan _ (toView _ (clearTranscript claims))).1 =
    (⟨(), true, (), ⟨⟩⟩ : ViewTranscript sourceSpec) := rfl

/-- The table in the clear leaves no oracle, and the kept number is routed to its own place. -/
example (claims) : commitmentData clearPlan _ (clearTranscript claims) = ((), (7 : ℕ), ()) := rfl

/-- With the identity commitment the table is the oracle message of its commit phase. -/
example (claims) : commitmentData oraclePlan _ (oracleTranscript claims) =
    ((Bool.not, ()), (7 : ℕ), ()) := rfl

/-- Right claims at one position and at two positions, no claim, a wrong claim, and a wrong claim
after a right one. -/
def claimsToRun : List (BCS.Claim tableInterface × PUnit × PUnit) :=
  [claimsFor [true] Bool.not, claimsFor [true, false] Bool.not, claimsFor [] id,
    claimsFor [true] id, claimsFor [false, true] fun _ => true]

/-- info: [(true, []), (true, []), (true, []), (false, []), (false, [])] -/
#guard_msgs in
#eval claimsToRun.map fun claims => openingVerdict clearPlan _ (clearTranscript claims)

/-- info: [(true, []), (true, []), (true, []), (false, []), (false, [])] -/
#guard_msgs in
#eval claimsToRun.map fun claims => openingVerdict oraclePlan _ (oracleTranscript claims)

/-! ### Functional commitments -/

open Interactive.BCS.CompilerTests (schemes spec first second readPair)

/-- The commit plan of the schemes of `ArkLibTest.Interactive.BCS.Compiler`. -/
abbrev functionalPlan : CommitPlan audit spec := .ofSchemes schemes

/-- The general compiled protocol is the protocol of `BCS.protocol`. -/
example : (protocolWith functionalPlan (sequentialOpeningPhase functionalPlan)).toPlain =
    BCS.protocol schemes := toPlain_protocolWith_ofSchemes_eq_protocol schemes

/-- A transcript on the branch with two oracle messages and the challenge `c`. The prover commits to
`Bool.not` and `(true, 7)`, claims one answer of each, and opens both. The argument `opened` is the
value sent in the first opening. -/
def functionalTranscript (c opened : Bool) :
    OracleTranscript (protocolWith functionalPlan (sequentialOpeningPhase functionalPlan)) :=
  ⟨true, Bool.not, c, (true, 7),
    (⟨[c], first.batch.answer Bool.not [c]⟩, ⟨[true], second.batch.answer (true, 7) [true]⟩, ⟨⟩),
    opened, (7 : ℕ), ⟨⟩⟩

-- The first two runs open both messages in source order. In the last run the first opening is wrong
-- and the verifier does not check the second one.
/--
info: [(true, [(false, false), (true, true)]), (true, [(false, true), (true, true)]),
  (false, [(false, false)])]
-/
#guard_msgs (whitespace := lax) in
#eval [functionalTranscript false true, functionalTranscript true false,
  functionalTranscript false false].map (openingVerdict functionalPlan _)

end Interactive.BCS.General.CompilerTests
