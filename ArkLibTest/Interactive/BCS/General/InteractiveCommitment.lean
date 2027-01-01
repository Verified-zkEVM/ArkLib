/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.BCS.General.InteractiveCommitment
import ArkLib.Interactive.Choreo.Notation

/-!
# Running interactive commitments

`commitThenOpen` runs the honest committer, the honest opening prover and the opening verifier of an
interactive commitment whose two phases have no challenge. The evaluations run it on the identity
commitment, on the message in the clear, and on a functional commitment.

`outOfDomain` is a commitment whose commit phase has a challenge. The prover sends a line as an
oracle message, the verifier sends a point, and the prover answers with the value of the line at
that point. The opening verifier compares this answer with a query to the oracle message. It must
know the challenge, so it has to read the view of the commit phase and not only its public messages.

## Main definitions

* `commitThenOpen`: an honest run of a commitment, with arbitrary claims.
* `outOfDomain`: a commitment with an out-of-domain check.

Parts of this file were produced with Claude (Anthropic).
-/

namespace Interactive.BCS.General.InteractiveCommitmentTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open Interactive.Choreo (OracleScript)

/-- The ambient oracle records the queries of the opening verifier. -/
abbrev audit : OracleSpec ℕ := ℕ →ₒ Unit

/-- A line `a + b * t`, as the pair `(a, b)`. -/
abbrev Line : Type := ℕ × ℕ

/-- The value of a line at a point. -/
def Line.eval (line : Line) (t : ℕ) : ℕ := line.1 + line.2 * t

/-- A query to a line is a point, and the answer is the value there. -/
abbrev lineInterface : OracleInterface Line := ⟨ℕ, ℕ →ₒ ℕ, Line.eval⟩

instance (q : lineInterface.Query) : DecidableEq (lineInterface.spec q) :=
  inferInstanceAs (DecidableEq ℕ)

/-- Run a step of a prover that uses neither its coins nor the ambient oracle. -/
def step {α : Type} (oa : OracleComp (unifSpec + audit) α) : α :=
  simulateQ (r := Id) (⟨fun
    | .inl n => (0 : Fin (n + 1))
    | .inr _ => ()⟩ : QueryImpl (unifSpec + audit) Id) oa

/-- Run a prover to the end. The result is `none` if the protocol has a challenge. -/
def collect : (p : OracleProtocolSpec) → {ProverOut : OracleTranscript p → Type} →
    OracleProverStrategy (unifSpec + audit) p ProverOut →
      Option ((tr : OracleTranscript p) × ProverOut tr)
  | .pure _, _, prover => some ⟨⟨⟩, step prover⟩
  | .liftBind (.message _) next, _, prover => do
    let ⟨x, rest⟩ := step prover
    let ⟨tr, out⟩ ← collect (next x) rest
    return ⟨⟨x, tr⟩, out⟩
  | .liftBind (.oracle _ _) next, _, prover => do
    let ⟨x, rest⟩ := step prover
    let ⟨tr, out⟩ ← collect (next ()) rest
    return ⟨⟨x, tr⟩, out⟩
  | .liftBind (.challenge _) _, _, _ => none

/-- Run a verifier's computation and record its ambient queries in order. -/
def runWithLog {α : Type} (oa : OracleComp audit α) : α × List ℕ :=
  let handler : QueryImpl audit (StateM (List ℕ)) := ⟨fun q calls => ((), calls ++ [q])⟩
  (simulateQ handler oa).run []

/-- The claims that the line `line` has the values of `claimed` at the points `queries`. -/
def claimsFor (queries : List ℕ) (claimed : Line) : Claim lineInterface :=
  ⟨queries, lineInterface.batch.answer claimed queries⟩

/-- Commit to `line`, run the honest opening prover on the claims `c`, and return the verdict of the
opening verifier with its ambient queries. -/
def commitThenOpen (F : InteractiveCommitment audit Line lineInterface) (line : Line)
    (c : Claim lineInterface) : Option (Bool × List ℕ) := do
  let ⟨tr, aux⟩ ← collect _ (F.committer line)
  let ⟨opening, _⟩ ← collect _ (F.openProver line tr aux c)
  return runWithLog (Option.isSome <$>
    ((F.openVerifier (toView _ tr) c).verifyWith ⟨⟩ (toView _ opening)
      (viewMessages _ tr, viewMessages _ opening)).run)

/-- A functional commitment that commits to the line itself. To open a point, the prover sends the
value, and the verifier records the point and recomputes the value. -/
def recorded : FunctionalCommitment audit Line lineInterface where
  PP := Unit
  Cm := Line
  Aux := Unit
  setup := pure ()
  commit _ line := pure (line, ())
  openProtocolSpec _ := .message ℕ fun _ => .done
  prover t _ _ _ line _ := pure ⟨line.eval t, pure ⟨⟩⟩
  verifier t := ⟨fun stmt tr => OptionT.mk do
    let _ ← QueryImpl.id' audit (t : ℕ)
    let opened : ℕ := tr.1
    let claimed : ℕ := stmt.2.2
    return if Line.eval stmt.2.1 t = opened ∧ opened = claimed then some ⟨⟩ else none⟩

/-- Right claims, no claims, and claims of which the second is wrong. -/
def claimsToRun : List (Claim lineInterface) :=
  [claimsFor [4, 5, 4] (1, 2), claimsFor [] (0, 0), claimsFor [0, 3, 5] (1, 1)]

/-- info: [some (true, []), some (true, []), some (false, [])] -/
#guard_msgs in
#eval claimsToRun.map (commitThenOpen (.id audit Line lineInterface) (1, 2))

/-- info: [some (true, []), some (true, []), some (false, [])] -/
#guard_msgs in
#eval claimsToRun.map (commitThenOpen (.clear audit Line lineInterface) (1, 2))

-- The verifier opens the points in order, repetitions included, and stops at the first wrong one.
/-- info: [some (true, [4, 5, 4]), some (true, []), some (false, [0, 3])] -/
#guard_msgs in
#eval claimsToRun.map (commitThenOpen (.ofFunctionalCommitment recorded ()) (1, 2))

/-! ### A commit phase with a challenge -/

section Script

open scoped Interactive.Choreo.ProtocolNotation

/-- The commit phase with an out-of-domain check: the line as an oracle message, a point, and the
value of the line at the point. The script also contains the check. An interactive commitment takes
only the protocol spec from it and leaves the check to the opening verifier. -/
def outOfDomainScript :=
  (protocol
    input line
    prover sends oracle sent : Line using lineInterface := line
    verifier sends challenge point : ℕ
    prover sends value : ℕ := line.eval point
    verifier queries answer : ℕ := sent point
    verifier checks "the answer out of domain is right" : answer = value
    output () : OracleScript Line .empty Unit .empty _)

end Script

/-- The protocol spec of a script. -/
abbrev specOf {StmtIn StmtOut WitIn WitOut : Type} {In Out : OracleBundle}
    {spec : OracleProtocolSpec} (_ : OracleScript StmtIn In StmtOut Out spec WitIn WitOut) :
    OracleProtocolSpec := spec

/-- The commitment with an out-of-domain check. The opening protocol is empty. Its verifier queries
the oracle message at the challenge of the commit phase, compares the answer with the value that the
prover sent, and then checks each claim by a query. -/
def outOfDomain : InteractiveCommitment audit Line lineInterface where
  commitProtocolSpec := specOf outOfDomainScript
  Aux _ := PUnit
  committer line := pure ⟨line, pure fun point => pure ⟨line.eval point, pure ⟨⟩⟩⟩
  openProtocolSpec _ _ := .done
  openProver _ _ _ _ := pure ⟨⟩
  openVerifier v c :=
    { verify := fun _ w =>
        let point : ℕ := v.2.1
        let value : ℕ := v.2.2.1
        checkClaims (I := lineInterface)
          (fun t => liftM ((audit + (pathBundle
            (oracleMessageBundle (specOf outOfDomainScript) v.path) .done w.path).spec).query
              (.inr (.inl (.inl t)))))
          (point :: c.1) fun | ⟨0, _⟩ => value | ⟨i + 1, h⟩ => c.2 ⟨i, Nat.lt_of_succ_lt_succ h⟩
      outputMap := fun _ _ => OracleMap.toEmpty _ }

/-- Run the commit phase on the point `3` with the value `value` and open the claims `c`. -/
def openAfter (line : Line) (value : ℕ) (c : Claim lineInterface) : Bool × List ℕ :=
  let tr : OracleTranscript (specOf outOfDomainScript) := ⟨line, (3 : ℕ), value, ⟨⟩⟩
  runWithLog (Option.isSome <$>
    ((outOfDomain.openVerifier (toView _ tr) c).verifyWith ⟨⟩ ⟨⟩ (viewMessages _ tr, ())).run)

-- The line is `1 + 2 * t`, with value `7` at `3`. The right value with right claims is accepted. A
-- wrong claim is rejected, and so is a wrong value at the challenge with right claims.
/-- info: [(true, []), (false, []), (false, [])] -/
#guard_msgs in
#eval [openAfter (1, 2) 7 (claimsFor [0, 1] (1, 2)), openAfter (1, 2) 7 (claimsFor [0, 1] (1, 3)),
  openAfter (1, 2) 8 (claimsFor [0, 1] (1, 2))]

/-- The honest committer answers the challenge `3` with the value of the line. -/
def honestValue (line : Line) : ℕ :=
  let ⟨_, respond⟩ := step (outOfDomain.committer line)
  (step (step respond (3 : ℕ))).1

/-- info: 7 -/
#guard_msgs in
#eval honestValue (1, 2)

end Interactive.BCS.General.InteractiveCommitmentTests
