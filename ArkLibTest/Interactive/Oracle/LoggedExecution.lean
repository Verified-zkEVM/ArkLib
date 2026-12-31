/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.LoggedExecution
import ArkLib.Interactive.Oracle.SentOracles
import ArkLib.Interactive.Oracle.Routing
import ArkLibTest.Interactive.Oracle.DependentRouting
import VCVio.OracleComp.StatefulOracle.Basic
import ArkLibTest.Interactive.Support
import ArkLibTest.Interactive.Oracle.HiddenBitFixture

/-! Logged and runtime execution of passive oracle verifiers. The decision log records the
decision's queries to the input and message oracles, in order and with repeats, before routing. A
persistent runtime executes the logged run once as `runtime.run (V.runWithLog …)` and returns the
final state and the ordered surface trace of queries and answers. A composed verifier logs the raw
input and message queries that its routes make.

An oracle verifier's decision queries nothing but its input and message oracles, so the runtimes
below see only the prover's requests and the challenge draws. A logged run plays a prover over the
private coins `unifSpec`. The fixture provers make their tagged requests as coin queries: the
request `tag` is the query `unifSpec.query tag`, whose answer lies in `Fin (tag + 1)`, and the
fixture runtimes record the tag. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec

namespace Interactive.LoggedExecutionTests

/-- The tagged request `tag` of a fixture prover: the coin query `unifSpec.query tag`. -/
def request (tag : Nat) : OracleComp unifSpec (Fin (tag + 1)) := liftM (unifSpec.query tag)

/-- One scalar input slot. -/
@[instance_reducible] def inputs : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : Unit => Nat) fun _ => OracleInterface.instDefault

/-- One exported scalar oracle. -/
@[instance_reducible] def exported : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : Unit => Nat) fun _ => OracleInterface.instDefault

/-- The input data: the single slot holds 7. -/
def seven : ∀ _ : Unit, Nat := fun _ => 7

/-- Record each request tag and answer it with itself; answer challenges with `draw`. -/
def logger {protocol : OracleProtocolSpec}
    (draw : QueryImpl (challengeSpec oracleRoles protocol) Id) :
    QueryImpl (unifSpec + challengeSpec oracleRoles protocol) (StateM (List Nat)) where
  toFun
  | .inl n => do modify (· ++ [n]); pure (Fin.last n)
  | .inr c => pure (draw c)

/-- A runtime counting requests from `start`. The answer to the request `tag` is the updated count
modulo `tag + 1`, so it is the updated count whenever the tag is at least that count. Challenges
are answered with `draw` and leave the count alone. -/
abbrev counter {protocol : OracleProtocolSpec} (start : Nat)
    (draw : QueryImpl (challengeSpec oracleRoles protocol) Id) :
    StatefulOracle ([]ₒ : OracleSpec.{0, 0} PEmpty)
      (unifSpec + challengeSpec oracleRoles protocol) where
  State := Nat
  init := pure start
  impl := ⟨fun
    | .inl n => do
      let count ← get
      set (count + 1)
      pure ⟨(count + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    | .inr c => pure (draw c)⟩

/-- Evaluate a computation with no imports. -/
def runImport {α : Type} (program : OracleComp []ₒ α) : α :=
  simulateQ (⟨fun q => q.elim⟩ : QueryImpl []ₒ Id) program

/-! ## One pair send: the scheduling fixture

The prover makes its setup requests and request 0, then sends `(message, hidden)`. Only the first
coordinate is observable. The decision reads the sent oracle and accepts with the sent value or
rejects. The output data closes to `input + sent.1`. -/

/-- Only the first coordinate of a sent pair is observable. -/
@[reducible] def firstInterface : OracleInterface (Nat × Nat) where
  Query := Unit
  spec := fun _ => Nat
  answer m _ := match m with | (sent, _) => sent

/-- The prover sends one pair oracle. -/
@[instance_reducible] def pairSend : OracleProtocolSpec :=
  .liftBind (.oracle (Nat × Nat) firstInterface) (fun _ => .pure ⟨⟩)

/-- The decision's bundle on the only path of `pairSend`. -/
abbrev pairBundle := pathBundle inputs pairSend ⟨⟨⟩, ⟨⟩⟩

/-- Close to the input plus the observable coordinate of the sent pair. -/
def closeMap : OracleMap pairBundle exported where
  f x _ := (show Nat from x.1 ()) + (show Nat × Nat from x.2.1).1
  impl.toFun _ := do
    let a : Nat ← (OracleMap.fst inputs (oracleMessageBundle pairSend ⟨⟨⟩, ⟨⟩⟩)).impl ⟨(), ()⟩
    let b : Nat ← (OracleMap.snd inputs (oracleMessageBundle pairSend ⟨⟨⟩, ⟨⟩⟩)).impl (.inl ())
    pure (a + b)
  law _ _ := rfl

/-- The decision reads the sent oracle and accepts or rejects. -/
def pairVerifier (accept : Bool) :
    OracleVerifier pairSend Unit Nat inputs exported where
  verify _ v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp pairBundle.spec) Nat
    exact OptionT.mk do
      let sent : Nat ← pathLift inputs (protocol := pairSend) ⟨⟨⟩, ⟨⟩⟩ (.inl ())
      pure (if accept then some sent else none)
  outputMap _ v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    exact closeMap

/-- The prover makes the `setup` requests and request 0, sends `(message, hidden)` and keeps
`hidden` as private output. -/
def pairProver (setup : List Nat) (message hidden : Nat) :
    OracleProverStrategy unifSpec pairSend (fun _ => Nat) := do
  for t in setup ++ [0] do let _ ← request t
  pure ⟨(message, hidden), pure hidden⟩

/-- `pairSend` has no challenges. -/
def pairChallenges : QueryImpl (challengeSpec oracleRoles pairSend) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- Name and answer of each decision log entry on `pairSend`. -/
def describePair (path : FreeM.Path pairSend) :
    QueryLog (pathBundle inputs pairSend path).spec → List (String × Nat) := by
  rcases path with ⟨⟨⟩, ⟨⟩⟩
  exact List.map fun
    | ⟨.inl ⟨_, _⟩, a⟩ => ("input", show Nat from a)
    | ⟨.inr (.inl _), a⟩ => ("sent", show Nat from a)
    | ⟨.inr (.inr n), _⟩ => n.elim

/-- The logged run under the request logger. -/
def observed (accept : Bool) (old message hidden : Nat) (setup : List Nat) :=
  (simulateQ (logger pairChallenges)
    ((pairVerifier accept).runWithLog () (fun _ => old) (pairProver setup message hidden))).run []

/-- Private output, claim with output data, decision log and request history of a logged run. -/
def summary (accept : Bool) (old message hidden : Nat) (setup : List Nat) :
    Nat × Option (Nat × Nat) × List (String × Nat) × List Nat :=
  let z := observed accept old message hidden setup
  (z.1.1.2.1, z.1.1.2.2.map (fun r => (r.1, r.2 ())), describePair _ z.1.2, z.2)

/-! Additional passive coverage of erasure and the one-send schedule. The port table
separates these from the full public-message and challenge trace tested by `full_schedule`. -/
example (accept : Bool) (old message hidden : Nat) (setup : List Nat) :
    (observed accept old message hidden setup).2 =
      ((simulateQ (logger pairChallenges) ((pairVerifier accept).run () (fun _ => old)
        (pairProver setup message hidden))).run []).2 := by
  have h := OracleVerifier.simulateQ_runWithLog_erase (pairVerifier accept)
    (logger pairChallenges) () (fun _ => old) (pairProver setup message hidden)
  exact congrArg (fun action => (action.run []).2) h

example (hidden : Nat) : (observed true 7 11 hidden []).2 = [0] := rfl

/-! For every hidden value, the decision log contains one oracle read. Computing the
output data from this run's input and sent message adds no queries. -/
example (hidden : Nat) : summary true 7 11 hidden [] =
    (hidden, some (11, 18), [("sent", 11)], [0]) := by
  kernel_rfl

/-! A rejecting decision retains its oracle read and the answer 19. -/
example (hidden : Nat) :
    (summary false 7 19 hidden []).2 = (none, [("sent", 19)], [0]) :=
  rfl

/-! Additional passive accepting and rejecting executions with a setup request. Rejection is
never used as a substitute for failure. -/
example (hidden : Nat) : summary false 7 11 hidden [9] =
    (hidden, none, [("sent", 11)], [9, 0]) := by
  kernel_rfl

example (hidden : Nat) : summary true 7 11 hidden [9] =
    (hidden, some (11, 18), [("sent", 11)], [9, 0]) := by
  kernel_rfl

section CloseOptional

universe v

/-- For the closing map `close` of any completed transcript, `Except.ok outcome` mapped by
`Option.map close` equals `Except.ok (outcome.map close)`. This is an equation about `Except.map`
alone and mentions no actual run. An absent verdict stays a rejection and creates no failure.
The summaries above check the closed output of actual runs. -/
theorem close_optional_ok {ε : Type v} {StmtIn : Type}
    {protocol : OracleProtocolSpec} {StmtOut : Type}
    {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (data : inputOracles.Data)
    (tr : OracleTranscript protocol) (outcome : Option StmtOut) :
    let view := toView protocol tr
    let viewData : (pathBundle inputOracles protocol view.path).Data :=
      (data, viewMessages protocol tr)
    let close := fun t => (t, (V.outputMap stmt view).f viewData)
    (Except.ok outcome : Except ε (Option StmtOut)).map (Option.map close) =
      Except.ok (outcome.map close) := rfl

end CloseOptional

-- Executable samples of the rows above.
run_cmd do
  for hidden in [0, 42] do
    unless summary true 7 11 hidden [9] ==
        (hidden, some (11, 18), [("sent", 11)], [9, 0]) do
      throwError "the accepted logged run is wrong: {summary true 7 11 hidden [9]}"
    unless summary false 7 19 hidden [] ==
        (hidden, none, [("sent", 19)], [0]) do
      throwError "the rejected logged run is wrong: {summary false 7 19 hidden []}"

/-! A persistent counter starting at 7 answers the prover's one request and ends at 8. The actual
private output remains arbitrary and is retained by the logged outcome. -/
example (hidden : Nat) :
    (fun result => (result.output.1.2.1, result.state, result.trace)) <$>
      (counter 7 pairChallenges).run
        ((pairVerifier true).runWithLog () (fun _ => 7) (pairProver [] 11 hidden)) =
    pure (hidden, 8, [⟨.inl 0, (0 : Fin 1)⟩]) := by
  rw [OracleVerifier.runWithLog_eq]
  rfl

/-! ## Two scalar sends from counter answers -/

/-- The prover sends two scalar oracles. -/
@[instance_reducible] def sendTwice : OracleProtocolSpec :=
  .liftBind (.oracle Nat OracleInterface.instDefault) (fun _ =>
    .liftBind (.oracle Nat OracleInterface.instDefault) (fun _ => .pure ⟨⟩))

/-- The decision's bundle on the only path of `sendTwice`. -/
abbrev twiceBundle := pathBundle inputs sendTwice ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩

/-- Decision programs over the bundle of `sendTwice`. -/
abbrev Decision := OptionT (OracleComp twiceBundle.spec) (List Nat)

/-- Read the scalar input oracle. -/
def readInput : OracleComp twiceBundle.spec Nat :=
  liftM (twiceBundle.spec.query (.inl ⟨(), ()⟩))

/-- Read the first scalar message oracle. -/
def readFirst : OracleComp twiceBundle.spec Nat :=
  pathLift inputs (protocol := sendTwice) ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ (.inl ())

/-- Read the second scalar message oracle. -/
def readSecond : OracleComp twiceBundle.spec Nat :=
  pathLift inputs (protocol := sendTwice) ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ (.inr (.inl ()))

/-- A verifier on `sendTwice` running a fixed decision program; its outputs are its inputs. -/
def twiceVerifier (program : Decision) :
    OracleVerifier sendTwice Unit (List Nat) inputs inputs where
  verify _ v := by
    rcases v with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
    exact program
  outputMap _ v := OracleMap.fst _ _

/-- `sendTwice` has no challenges. -/
def twiceChallenges : QueryImpl (challengeSpec oracleRoles sendTwice) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- Name and answer of each decision log entry on `sendTwice`. -/
def describeTwice (path : FreeM.Path sendTwice) :
    QueryLog (pathBundle inputs sendTwice path).spec → List (String × Nat) := by
  rcases path with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  exact List.map fun
    | ⟨.inl ⟨_, _⟩, a⟩ => ("input", show Nat from a)
    | ⟨.inr (.inl _), a⟩ => ("first", show Nat from a)
    | ⟨.inr (.inr (.inl _)), a⟩ => ("second", show Nat from a)
    | ⟨.inr (.inr (.inr n)), _⟩ => n.elim

/-- The decision reads the first message, the input, then the second message twice. -/
def readAll : Decision := do
  let first ← readFirst
  let input ← readInput
  let second ← readSecond
  let again ← readSecond
  pure [first, input, second, again]

/-- A prover sending 11 and 19. -/
def constantProver : OracleProverStrategy unifSpec sendTwice (fun _ => Unit) :=
  pure ⟨(11 : Nat), pure ⟨(19 : Nat), pure ()⟩⟩

/-! The final decision queries the first send, input, and second send twice, in that order.
This does not assert a source query between the sends. -/
example : describeTwice _ ((simulateQ (logger twiceChallenges)
    ((twiceVerifier readAll).runWithLog () seven constantProver)).run []).1.2 =
    [("first", 11), ("input", 7), ("second", 19), ("second", 19)] := rfl

/-- A private output whose type depends on the first message actually sent. -/
abbrev firstOut (tr : OracleTranscript sendTwice) := Fin (Nat.succ (show Nat from tr.1))

/-- The prover makes the `setup` requests, then sends the counter's answers to requests 10 and 20.
Its private output is `0 : Fin (first + 1)`. -/
def counterProver (setup : List Nat) : OracleProverStrategy unifSpec sendTwice firstOut := do
  for t in setup do let _ ← request t
  let first ← request 10
  pure ⟨first.val, do
    let second ← request 20
    pure ⟨second.val, pure ⟨0, Nat.zero_lt_succ first.val⟩⟩⟩

/-- The decision reads both messages in order. -/
def readBoth : Decision := do
  let first ← readFirst
  let second ← readSecond
  pure [first, second]

/-- Claim, private output, decision log, final count and full trace of a counter execution. -/
def counterSummary (setup : List Nat) :=
  (fun result => (result.output.1.2.2.map (·.1), result.output.1.2.1.val,
      describeTwice _ result.output.2, result.state, result.trace)) <$>
    (counter 0 twiceChallenges).run
      ((twiceVerifier readBoth).runWithLog () seven (counterProver setup))

/-! Setup and two sends share one persistent counter. The sends are its actual answers, and
the private output type depends on the first send. Omitting setup removes exactly one request. -/
example : counterSummary [5] = pure (some [2, 3], 0, [("first", 2), ("second", 3)], 3,
    [⟨.inl 5, (1 : Fin 6)⟩, ⟨.inl 10, (2 : Fin 11)⟩, ⟨.inl 20, (3 : Fin 21)⟩]) := rfl

example : counterSummary [] = pure (some [1, 2], 0, [("first", 1), ("second", 2)], 2,
    [⟨.inl 10, (1 : Fin 11)⟩, ⟨.inl 20, (2 : Fin 21)⟩]) := rfl

-- Executable samples: the sends are the counter's answers, as the trace shows.
run_cmd do
  let (claim, out, log, state, trace) := runImport (counterSummary [5])
  unless claim == some [2, 3] && out == 0 && log == [("first", 2), ("second", 3)] && state == 3 do
    throwError "the counter execution is wrong"
  unless trace.length == 3 &&
      trace.fst.map (fun e => (e.1, e.2.val)) == [(5, 1), (10, 2), (20, 3)] do
    throwError "the counter trace is wrong"

/-! ## A public message, a challenge and an oracle send -/

/-- The prover sends a public bit, receives a challenge bit, then sends a scalar oracle. -/
@[instance_reducible] def mixed : OracleProtocolSpec :=
  .liftBind (.message Bool) (fun _ => .liftBind (.challenge Bool) (fun _ =>
    .liftBind (.oracle Nat OracleInterface.instDefault) (fun _ => .pure ⟨⟩)))

/-- The prover requests 9, 9 and 1 before the message, 4 before the challenge and 5 after it. -/
def mixedProver : OracleProverStrategy unifSpec mixed (fun _ => Nat) := do
  for t in [9, 9, 1] do let _ ← request t
  pure ⟨true, do
    let _ ← request 4
    pure fun c => do
      let _ ← request 5
      pure ⟨(if (show Bool from c) then 11 else 0 : Nat), pure 0⟩⟩

/-- The decision reads the oracle sent after the challenge. -/
def mixedVerifier :
    OracleVerifier mixed Unit (List Nat) inputs inputs where
  verify _ v := by
    rcases v with ⟨b, _, ⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp (pathBundle inputs mixed ⟨b, ⟨⟩, ⟨⟩, ⟨⟩⟩).spec) (List Nat)
    exact do
      let sent : Nat ← pathLift inputs (protocol := mixed) ⟨b, ⟨⟩, ⟨⟩, ⟨⟩⟩ (.inl ())
      pure [sent]
  outputMap _ v := OracleMap.fst _ _

/-- The challenge bit is `true`. -/
def mixedChallenges : QueryImpl (challengeSpec oracleRoles mixed) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => pure true
  | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- A runtime whose state appends the digit `tag + 1` for each request, answering with the
tag. -/
abbrev digits (draw : QueryImpl (challengeSpec oracleRoles mixed) Id) :
    StatefulOracle ([]ₒ : OracleSpec.{0, 0} PEmpty)
      (unifSpec + challengeSpec oracleRoles mixed) where
  State := Nat
  init := pure 1
  impl := ⟨fun
    | .inl n => do modify (· * 10 + n + 1); pure (Fin.last n)
    | .inr c => pure (draw c)⟩

/-! Additional passive scheduling coverage. The produced trace distinguishes the challenge
from the requests, and the state records the order of all requests. -/
run_cmd do
  let result := runImport ((digits mixedChallenges).run
    (mixedVerifier.runWithLog () seven mixedProver))
  unless result.trace.fst.map (·.1) == [9, 9, 1, 4, 5] do
    throwError "the surface trace is wrong: {result.trace.fst.map (·.1)}"
  unless result.trace.length == 6 do throwError "the challenge draw is missing from the trace"
  unless (show Nat from result.state) == 210256 do
    throwError "the runtime state is wrong: {(show Nat from result.state)}"
  unless result.output.1.2.2.map (·.1) == some [11] do
    throwError "the decision did not read the oracle sent after the challenge"

/-- The public announcement, challenge receive, oracle send and private final output all
remain present when the verifier is passive. Equal setup requests remain separate effects. -/
def moveProver : OracleProverStrategy unifSpec mixed (fun _ => Nat) := do
  let _ ← request 9
  let _ ← request 9
  let _ ← request 1
  pure ⟨true, do
    let _ ← request 4
    pure fun _ => do
      let _ ← request 5
      pure ⟨(17 : Nat), pure 23⟩⟩

/-- The decision reads the sent oracle twice and claims 31. -/
def moveVerifier :
    OracleVerifier mixed Unit Nat inputs exported where
  verify _ v := by
    rcases v with ⟨b, _, ⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp (pathBundle inputs mixed ⟨b, ⟨⟩, ⟨⟩, ⟨⟩⟩).spec) Nat
    exact do
      let _ : Nat ← pathLift inputs (protocol := mixed) ⟨b, ⟨⟩, ⟨⟩, ⟨⟩⟩ (.inl ())
      let _ : Nat ← pathLift inputs (protocol := mixed) ⟨b, ⟨⟩, ⟨⟩, ⟨⟩⟩ (.inl ())
      pure 31
  outputMap _ _ := OracleMap.fst _ _

/-- The summary reads the requests from the runtime trace, the length of the decision log, the
whole transcript, the private output and the verdict, together with the noncommutative runtime
state. No querier is passed as an argument. -/
def moveSummary :=
  (fun result =>
    let tr := result.output.1.1
    (result.trace.fst.map (·.1), result.output.2.length,
      tr.1, tr.2.1, tr.2.2.1, result.output.1.2.1,
      result.output.1.2.2.map (·.1), result.state)) <$>
    (digits mixedChallenges).run (moveVerifier.runWithLog () seven moveProver)

/-- The runtime trace keeps the multiplicity of the setup requests and all later requests, and the
decision log keeps both reads. The transcript keeps both public directions and the final oracle
message. The accumulator shows the order of the requests. -/
theorem move_summary_contract : moveSummary =
    pure ([9, 9, 1, 4, 5], 2, true, true, (17 : Nat), 23, some 31, 210256) := by
  kernel_rfl

/-- A public announcement, an oracle send, a challenge and a final oracle send. -/
@[instance_reducible] def schedule : OracleProtocolSpec :=
  .liftBind (.message Bool) (fun _ =>
    .liftBind (.oracle (Nat × Nat) firstInterface) (fun _ =>
      .liftBind (.challenge Nat) (fun _ =>
        .liftBind (.oracle (Nat × Nat) firstInterface) (fun _ => .pure ⟨⟩))))

/-- The prover preserves the concrete sends and private output across the sampled challenge. -/
def scheduleProver (hidden : Nat) :
    OracleProverStrategy unifSpec schedule (fun _ => Nat × Nat) := do
  let _ ← request 0
  pure ⟨true, do
    let _ ← request 1
    pure ⟨(11, hidden), pure fun challenge => do
      let _ ← request 4
      pure ⟨((show Nat from challenge) + 1, 99), pure (777, hidden)⟩⟩⟩

/-- The final decision reads the last message, after all sends and challenge receives. -/
def scheduleVerifier : OracleVerifier schedule Unit Nat inputs
    exported where
  verify _ view := by
    rcases view with ⟨b, ⟨⟨⟩, ⟨challenge, ⟨⟨⟩, ⟨⟩⟩⟩⟩⟩
    change OptionT (OracleComp (pathBundle inputs schedule
      ⟨b, ⟨⟨⟩, ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩⟩⟩).spec) Nat
    exact do
      let last : Nat ← pathLift inputs (protocol := schedule)
        ⟨b, ⟨⟨⟩, ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩⟩⟩ (.inr (.inl ()))
      pure (if (show Bool from b) then last + (show Nat from challenge) else 0)
  outputMap _ _ := OracleMap.fst _ _

/-- The handler records each request tag, and the challenge service records both parts of its
draw, without reading the bundle. -/
def scheduleHandler : QueryImpl (unifSpec + challengeSpec oracleRoles schedule)
    (StateM (List Nat)) where
  toFun
  | .inl tag => do modify (· ++ [tag]); pure (Fin.last tag)
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => do
    modify (· ++ [5, 2])
    pure (18 : Nat)
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inl _⟩⟩⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩⟩, _⟩ => n.elim

/-- The five-tag passive trace covers a public send, an oracle send, one challenge draw and the
receive continuation. Tags 5 and 2 both come from that one draw. The test also checks the private
output and the final answer. -/
theorem full_schedule (hidden : Nat) :
    (fun z => (z.1.1.2.1, z.1.1.2.2.map (·.1), z.2))
      ((simulateQ scheduleHandler (scheduleVerifier.runWithLog () seven
        (scheduleProver hidden))).run []) =
      ((777, hidden), some 37, [0, 1, 5, 2, 4]) := by
  kernel_rfl

/-! ## Composition -/

/-- The prover sends one scalar oracle. -/
@[instance_reducible] def single : OracleProtocolSpec :=
  .liftBind (.oracle Nat OracleInterface.instDefault) (fun _ => .pure ⟨⟩)

/-- Two consecutive scalar oracle sends. -/
abbrev pair : OracleProtocolSpec := single.append (fun _ => single)

/-- The prefix bundle on the only path of `single`. -/
abbrev prefixBundle := pathBundle inputs single ⟨⟨⟩, ⟨⟩⟩

/-- Export the input plus the prefix message. -/
def sumExport : OracleMap prefixBundle exported where
  f x _ := (show Nat from x.1 ()) + (show Nat from x.2.1)
  impl.toFun _ := do
    let a : Nat ← (OracleMap.fst inputs (oracleMessageBundle single ⟨⟨⟩, ⟨⟩⟩)).impl ⟨(), ()⟩
    let b : Nat ← (OracleMap.snd inputs (oracleMessageBundle single ⟨⟨⟩, ⟨⟩⟩)).impl (.inl ())
    pure (a + b)
  law _ _ := rfl

/-- Export the prefix message. -/
def messageExport : OracleMap prefixBundle exported :=
  { f := fun x _ => x.2.1
    impl := ⟨fun q => liftM (prefixBundle.spec.query (.inr (.inl q.2)))⟩
    law := fun _ _ => rfl }

/-- A prefix verifier with a fixed decision program and export. -/
def prefixVerifier (program : OptionT (OracleComp prefixBundle.spec) Nat)
    (exportMap : OracleMap prefixBundle exported) :
    OracleVerifier single Unit Nat inputs exported where
  verify _ v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    exact program
  outputMap _ v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    exact exportMap

/-- The prefix decision reads its message. -/
def readPrefix : OptionT (OracleComp prefixBundle.spec) Nat :=
  liftM (pathLift inputs (protocol := single) ⟨⟨⟩, ⟨⟩⟩ (.inl ()))

/-- The suffix bundle on the only path of `single`. -/
abbrev suffixBundle := pathBundle exported single ⟨⟨⟩, ⟨⟩⟩

/-- The suffix reads the export and its own message, and claims their sum plus the statement. -/
def suffixVerifier :
    OracleVerifier single Nat Nat exported exported where
  verify stmt v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp suffixBundle.spec) Nat
    exact do
      let e : Nat ← liftM (suffixBundle.spec.query (.inl ⟨(), ()⟩))
      let m : Nat ← pathLift exported (protocol := single) ⟨⟨⟩, ⟨⟩⟩ (.inl ())
      pure (stmt + e + m)
  outputMap _ v := OracleMap.fst _ _

/-- The composite output map is the suffix output map after `suffixRoute`. -/
def compatible (V : OracleVerifier single Unit Nat inputs exported) :
    OracleVerifier.OutputCompatibility V (fun _ => suffixVerifier) where
  outputMap stmt v :=
    (suffixVerifier.outputMap 0 (Generic.Transcript.split single (fun _ => single) v).2).comp
      (OracleVerifier.suffixRoute V stmt v)
  agrees _ _ _ _ _ := rfl

/-- Append the suffix verifier using its routed output map. -/
def composed (V : OracleVerifier single Unit Nat inputs exported) :=
  V.append (fun _ => suffixVerifier) (compatible V)

/-- The prover sends the counter's answers to requests 1 and 2, keeping `out` as private output. -/
def appendProver (out : Nat) : OracleProverStrategy unifSpec pair (fun _ => Nat) :=
  Generic.ProverStrategy.append (s₂ := fun _ => single)
    (do let first ← request 1; pure ⟨first.val, pure out⟩)
    (fun _ memory => pure do
      let second ← request 2
      pure ⟨second.val, pure memory⟩)

/-- `pair` has no challenges. -/
def appendChallenges : QueryImpl (challengeSpec oracleRoles pair) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- Name and answer of each composite decision log entry. -/
def describeAppend (path : FreeM.Path pair) :
    QueryLog (pathBundle inputs pair path).spec → List (String × Nat) := by
  rcases path with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  exact List.map fun
    | ⟨.inl ⟨_, _⟩, a⟩ => ("input", show Nat from a)
    | ⟨.inr (.inl _), a⟩ => ("prefix", show Nat from a)
    | ⟨.inr (.inr (.inl _)), a⟩ => ("suffix", show Nat from a)
    | ⟨.inr (.inr (.inr n)), _⟩ => n.elim

/-- Private output, claim with output data, decision log, final count and full trace. -/
def appendSummary
    (V : OracleVerifier single Unit Nat inputs exported)
    (out : Nat) :=
  (fun result => (result.output.1.2.1, result.output.1.2.2.map (fun r => (r.1, r.2 ())),
      describeAppend _ result.output.2, result.state, result.trace)) <$>
    (counter 0 appendChallenges).run
      ((composed V).runWithLog () seven (appendProver out))

/-! The composite decision reads the exported input and prefix message, followed by the
suffix message. The returned data is the export of those same bundles. -/
example (secret : Nat) : appendSummary (prefixVerifier (pure 0) sumExport) secret =
    pure (secret, some (10, 8), [("input", 7), ("prefix", 1), ("suffix", 2)], 2,
      [⟨.inl 1, (1 : Fin 2)⟩, ⟨.inl 2, (2 : Fin 3)⟩]) := by
  kernel_rfl

/-! Additional QueryBounds execution coverage: the input is a slot of an indexed bundle.
Composition is `OracleVerifier.append`. The prefix reads its message and exports it; the suffix's
export query reads the prefix message again. The log keeps the repeat:
`[prefix 1, prefix 1, suffix 2]`, the claim is `1 + 1 + 2 = 4` and the private output is 3. -/
example : appendSummary (prefixVerifier readPrefix messageExport) 3 =
    pure (3, some (4, 1), [("prefix", 1), ("prefix", 1), ("suffix", 2)], 2,
      [⟨.inl 1, (1 : Fin 2)⟩, ⟨.inl 2, (2 : Fin 3)⟩]) := rfl

-- Executable samples of the composed rows.
run_cmd do
  for secret in [0, 13] do
    let (out, claim, log, state, _) := runImport (appendSummary (prefixVerifier (pure 0) sumExport)
      secret)
    unless out == secret && claim == some (10, 8) && state == 2 &&
        log == [("input", 7), ("prefix", 1), ("suffix", 2)] do
      throwError "the composed counter execution is wrong: {log}"

/-- Data of the prefix bundle: input 7 and message 1. -/
def prefixData : prefixBundle.Data :=
  (seven, oracleMessages single ⟨(1 : Nat), ⟨⟩⟩)

/-- One query to the export, routed by the export's `impl`. -/
def exportQuery : OracleComp exported.spec Nat := liftM (exported.spec.query ⟨(), ()⟩)

/-- Answer prefix bundle queries from `prefixData`. -/
def answerPrefix : QueryImpl prefixBundle.spec Id where
  toFun q := pure (prefixBundle.answer prefixData q)

/-- Name and answer of a log entry for a prefix bundle query. -/
def nameEntry : (z : (i : prefixBundle.spec.Domain) × prefixBundle.spec.Range i) →
    String × Nat
  | ⟨.inl ⟨_, _⟩, a⟩ => ("input", show Nat from a)
  | ⟨.inr (.inl _), a⟩ => ("prefix", show Nat from a)
  | ⟨.inr (.inr n), _⟩ => n.elim

/-! Logging after substitution records both raw requests and answers of one exported query. -/
example : (fun z => (z.1, z.2.map nameEntry)) (simulateQ answerPrefix
    (simulateQ (QueryImpl.compose prefixBundle.spec.loggingOracle sumExport.impl)
      exportQuery).run) = (8, [("input", 7), ("prefix", 1)]) := by
  rw [← OracleComp.withQueryLog_simulateQ]
  rfl


/-! ## The hidden-bit runtime

The fixture is `ArkLibTest.Interactive.Oracle.HiddenBitFixture`. A logged run plays a prover over
the private coins, so the logged runs below use a prover that makes no request and a runtime that
answers coin queries with 0 and the reveal challenge with its hidden bit. The runs through the
fixture's own runtime `bitRuntime`, whose prover may request the hidden bit, are unlogged. -/

open Interactive.HiddenBitFixture

/-- `guessProver` as a prover over the private coins: it commits to `guess` and keeps `secret`. -/
def coinGuessProver (guess : Bool) (secret : Nat) :
    OracleProverStrategy unifSpec bitCombined (fun _ => Nat) :=
  Generic.ProverStrategy.append (s₂ := fun _ => bitSecond) (pure fun _ => pure secret)
    (fun _ memory => pure (pure ⟨guess, pure fun _ => pure memory⟩))

/-- The coin surface of a logged hidden-bit run. -/
abbrev coinFull := unifSpec + challengeSpec oracleRoles bitCombined

/-- Setup samples the hidden bit. Coin queries are answered with 0, and the reveal challenge
answers the hidden bit. -/
abbrev coinRuntime : StatefulOracle coinSpec coinFull where
  State := Bool
  init := liftM (coinSpec.query ())
  impl := ⟨fun
    | .inl n => fun hidden => pure (⟨0, Nat.succ_pos n⟩, hidden)
    | .inr c => fun hidden => pure (bitChallenges hidden c, hidden)⟩

/-- The `Unit` challenge query of a logged run. -/
def coinChallengeEntry : coinFull.Domain := .inr ⟨.inl ⟨⟩, rfl⟩

/-- The reveal challenge query of a logged run, after the guess `guess`. -/
def coinRevealEntry (guess : Bool) : coinFull.Domain :=
  .inr ⟨.inr ⟨(), .inr ⟨guess, .inl ⟨⟩⟩⟩, rfl⟩

/-! The logged guessing run keeps the hidden bit as the final state. The trace has the two
challenge draws, the second answered by the hidden bit, and the decision log has the prefix's
input read and the suffix's pad read. -/
example (guess : Bool) (secret : Nat) :
    (fun result => (result.state, result.trace, result.output.2.length)) <$>
      coinRuntime.run (bitVerifier.runWithLog () falseData (coinGuessProver guess secret)) =
    (fun hidden => (hidden,
      ([⟨coinChallengeEntry, ()⟩, ⟨coinRevealEntry guess, hidden⟩] : QueryLog coinFull), 2))
      <$> (coinSpec.query () : OracleComp coinSpec Bool) := by
  kernel_rfl

/-- Prover requests of the composed run, as full-surface queries. -/
def toFull : QueryImpl bitRequests (OracleComp bitFull) := (QueryImpl.id' bitFull).restrictLeft

/-- Challenge draws of the composed run, as full-surface queries. -/
def fullDraw : (c : ChallengeNode oracleRoles bitCombined) →
    OracleComp bitFull (challengeSpec oracleRoles bitCombined c) :=
  (QueryImpl.id' bitFull).restrictRight

/-- The prefix stage of `OracleVerifier.run_append`: the prefix interaction, ending after the
seam move. -/
def boundary (prover : OracleProverStrategy bitRequests bitCombined (fun _ => Nat)) :=
  Interaction.TwoParty.Lens.run bitFirst (Focal.splitPrefix (prover.simulate toFull))
    (sampler oracleRoles bitFirst (prefixDraw oracleRoles bitFirst (fun _ => bitSecond) fullDraw))

/-! The split guessing run makes no request. Its charged history is the `Unit` challenge and the
reveal challenge. -/
example (guess : Bool) (secret : Nat) :
    (fun result => (result.state, result.trace, bitCharge result.trace)) <$>
      bitRuntime.run (bitVerifier.run () falseData (guessProver guess secret)) =
    (fun hidden => ((hidden, 0),
      ([⟨challengeEntry, ()⟩, ⟨revealEntry guess, hidden⟩] : QueryLog bitFull), 3))
      <$> (coinSpec.query () : OracleComp coinSpec Bool) := by
  unfold bitVerifier
  rw [OracleVerifier.run_append]
  kernel_rfl

/-! The split informed run keeps the seam request for the hidden bit before the reveal
challenge, which then follows the guess `hidden`. -/
example (secret : Nat) :
    (fun result => (result.state, result.trace, bitCharge result.trace)) <$>
      bitRuntime.run (bitVerifier.run () falseData (informedProver secret)) =
    (fun hidden => ((hidden, 1),
      ([⟨challengeEntry, ()⟩, ⟨.inl true, hidden⟩, ⟨revealEntry hidden, hidden⟩] :
        QueryLog bitFull), 6)) <$> (coinSpec.query () : OracleComp coinSpec Bool) := by
  unfold bitVerifier
  rw [OracleVerifier.run_append]
  kernel_rfl

/-! The request sits in the seam move, which `Focal.splitPrefix` places in the prefix stage. At
the boundary the informed run has state `(hidden, 1)` and trace `[challenge, true ↦ hidden]`. The
guess run has state `(hidden, 0)` and only the challenge. -/
example (secret : Nat) :
    (fun result => (result.state, result.trace)) <$>
      bitRuntime.run (boundary (informedProver secret)) =
    (fun hidden => ((hidden, 1),
      ([⟨challengeEntry, ()⟩, ⟨.inl true, hidden⟩] : QueryLog bitFull))) <$>
      (coinSpec.query () : OracleComp coinSpec Bool) := by
  kernel_rfl

example (guess : Bool) (secret : Nat) :
    (fun result => (result.state, result.trace)) <$>
      bitRuntime.run (boundary (guessProver guess secret)) =
    (fun hidden => ((hidden, 0), ([⟨challengeEntry, ()⟩] : QueryLog bitFull))) <$>
      (coinSpec.query () : OracleComp coinSpec Bool) := by
  kernel_rfl

/-! ## Erasure under a runtime -/

/-- Erasure commutes with handlers whose lawful target monad has a larger universe. -/
example {m : Type → Type 1} [Monad m] [LawfulMonad m]
    (handler : QueryImpl coinFull m) (guess : Bool) (secret : Nat) :
    Sigma.fst <$> simulateQ handler
        (bitVerifier.runWithLog () falseData (coinGuessProver guess secret)) =
      simulateQ handler (bitVerifier.run () falseData (coinGuessProver guess secret)) :=
  OracleVerifier.simulateQ_runWithLog_erase bitVerifier handler () falseData
    (coinGuessProver guess secret)

/-- The hidden-bit coin runtime satisfies logged-run erasure for every guess and secret. -/
example (guess : Bool) (secret : Nat) :
    (fun result => (result.output.1, result.state)) <$>
        coinRuntime.run (bitVerifier.runWithLog () falseData (coinGuessProver guess secret)) =
      coinRuntime.init >>= fun state =>
        coinRuntime.impl.runState state
          (bitVerifier.run () falseData (coinGuessProver guess secret)) :=
  OracleVerifier.runtime_runWithLog_erase bitVerifier coinRuntime ()
    falseData (coinGuessProver guess secret)

/-- A prover over private coins that flips a Boolean coin before committing to `guess` and
keeping `secret`. -/
def coinFlipProver (guess : Bool) (secret : Nat) :
    OracleProverStrategy unifSpec bitCombined (fun _ => Nat) :=
  Generic.ProverStrategy.append (s₂ := fun _ => bitSecond)
    (do
      let _ ← ($ᵗ Bool : ProbComp Bool)
      pure fun _ => pure secret)
    (fun _ memory => pure (pure ⟨guess, pure fun _ => pure memory⟩))

/-- A persistent runtime whose imports are uniform coins: setup flips the hidden bit, prover
coin queries forward to the uniform import, and challenge queries use `bitChallenges`. -/
abbrev coinRuntimeUnif : StatefulOracle unifSpec coinFull where
  State := Bool
  init := ($ᵗ Bool : ProbComp Bool)
  impl := ⟨fun
    | .inl n => fun hidden => (·, hidden) <$> liftM (unifSpec.query n)
    | .inr c => fun hidden => pure (bitChallenges hidden c, hidden)⟩

/-- `runtimeRunWithLog` drops private coin draws from the surface trace while keeping the
decision log, runtime state, and public challenge trace intact. -/
example (guess : Bool) (secret : Nat) :
    (fun result => (result.2.1, result.2.2, result.1.2.length)) <$>
      bitVerifier.runtimeRunWithLog coinRuntime () falseData (coinFlipProver guess secret) =
    (fun hidden => (hidden,
      ([⟨⟨.inl ⟨⟩, rfl⟩, ()⟩,
        ⟨⟨.inr ⟨(), .inr ⟨guess, .inl ⟨⟩⟩⟩, rfl⟩, hidden⟩] :
          QueryLog (challengeSpec oracleRoles bitCombined)), 2))
      <$> (coinSpec.query () : OracleComp coinSpec Bool) := by
  kernel_rfl

/-- `runtimeRunWithLog_eq_runState` relates `runtimeRunWithLog` to `runState` on `withQueryLog`
projected with `publicQueries`. -/
example (guess : Bool) (secret : Nat) :
    bitVerifier.runtimeRunWithLog coinRuntimeUnif () falseData (coinFlipProver guess secret) =
      coinRuntimeUnif.init >>= fun state =>
        (fun p => (p.1.1, p.2, p.1.2.publicQueries)) <$>
          coinRuntimeUnif.impl.runState state
            (bitVerifier.runWithLog () falseData (coinFlipProver guess secret)).withQueryLog :=
  OracleVerifier.runtimeRunWithLog_eq_runState bitVerifier coinRuntimeUnif () falseData
    (coinFlipProver guess secret)

/-- `runtimeRunWithLog_eraseTrace` forgets the public surface trace and keeps the decision log. -/
example (guess : Bool) (secret : Nat) :
    (fun result => (result.1, result.2.1)) <$>
      bitVerifier.runtimeRunWithLog coinRuntimeUnif () falseData (coinFlipProver guess secret) =
      coinRuntimeUnif.init >>= fun state =>
        coinRuntimeUnif.impl.runState state
          (bitVerifier.runWithLog () falseData (coinFlipProver guess secret)) :=
  OracleVerifier.runtimeRunWithLog_eraseTrace bitVerifier coinRuntimeUnif () falseData
    (coinFlipProver guess secret)

/-- `runtimeRunWithLog_erase` forgets both the decision log and the public surface trace. -/
example (guess : Bool) (secret : Nat) :
    (fun result => (result.1.1, result.2.1)) <$>
      bitVerifier.runtimeRunWithLog coinRuntimeUnif () falseData (coinFlipProver guess secret) =
      coinRuntimeUnif.init >>= fun state =>
        coinRuntimeUnif.impl.runState state
          (bitVerifier.run () falseData (coinFlipProver guess secret)) :=
  OracleVerifier.runtimeRunWithLog_erase bitVerifier coinRuntimeUnif () falseData
    (coinFlipProver guess secret)

/-- Summarize each public challenge draw of `bitCombined` for executable trace comparison. -/
def describeBitChallenge :
    (e : (q : ChallengeNode oracleRoles bitCombined) ×
      challengeSpec oracleRoles bitCombined q) → Nat × Bool
  | ⟨⟨.inl ⟨⟩, _⟩, _⟩ => (0, true)
  | ⟨⟨.inr ⟨_, .inl _⟩, h⟩, _⟩ => nomatch h
  | ⟨⟨.inr ⟨_, .inr ⟨_, .inl ⟨⟩⟩⟩, _⟩, a⟩ => (1, show Bool from a)
  | ⟨⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩, _⟩ => n.elim

-- Executable samples of `runtimeRunWithLog`, including distinct private coin outcomes.
run_cmd do
  let (logged, state, publicTrace) := runImport ((twiceVerifier readBoth).runtimeRunWithLog
    (counter 0 twiceChallenges) () seven (counterProver [5]))
  unless logged.1.2.2.map (·.1) == some [2, 3] && logged.1.2.1.val == 0 &&
      describeTwice _ logged.2 == [("first", 2), ("second", 3)] &&
      (show Nat from state) == 3 && publicTrace.isEmpty do
    throwError "runtimeRunWithLog leaked prover coin queries or altered the counter output"
  let tapeHandler : QueryImpl unifSpec (StateM (List Nat)) := ⟨fun n => do
    match (← get) with
    | d :: rest =>
      set rest
      pure ⟨d % (n + 1), Nat.mod_lt d (Nat.succ_pos n)⟩
    | [] => pure ⟨0, Nat.succ_pos n⟩⟩
  for hiddenCoin in [0, 1] do
    let raw0 := (simulateQ tapeHandler
      (coinRuntimeUnif.run (bitVerifier.runWithLog () falseData (coinFlipProver true 42)))).run'
      [hiddenCoin, 0]
    let raw1 := (simulateQ tapeHandler
      (coinRuntimeUnif.run (bitVerifier.runWithLog () falseData (coinFlipProver true 42)))).run'
      [hiddenCoin, 1]
    unless raw0.trace.fst.map (fun e => (e.1, (e.2 : Fin (e.1 + 1)).val)) == [(1, 0)] &&
        raw1.trace.fst.map (fun e => (e.1, (e.2 : Fin (e.1 + 1)).val)) == [(1, 1)] do
      throwError "raw runtime.run did not record distinct private coin draws"
    let pub0 := (simulateQ tapeHandler
      (bitVerifier.runtimeRunWithLog coinRuntimeUnif () falseData (coinFlipProver true 42))).run'
      [hiddenCoin, 0]
    let pub1 := (simulateQ tapeHandler
      (bitVerifier.runtimeRunWithLog coinRuntimeUnif () falseData (coinFlipProver true 42))).run'
      [hiddenCoin, 1]
    let trace0 := pub0.2.2.map describeBitChallenge
    let trace1 := pub1.2.2.map describeBitChallenge
    unless pub0.1.1.2.1 == 42 && pub1.1.1.2.1 == 42 &&
        pub0.1.2.length == 2 && pub1.1.2.length == 2 &&
        pub0.2.1 == pub1.2.1 &&
        pub0.1.1.2.2.isSome == pub1.1.1.2.2.isSome &&
        trace0 == [(0, true), (1, pub0.2.1)] &&
        trace0 == trace1 do
      throwError "runtimeRunWithLog leaked or altered the trace across private coin outcomes"

end Interactive.LoggedExecutionTests

/-! The erasure lemmas, persistent logged runner, logging after substitution and the lemmas of
the queries by move and sent oracles use only the permitted kernel axioms. -/
run_cmd do
  for decl in [``Interactive.OracleVerifier.map_fst_runWithLog,
      ``Interactive.LoggedExecutionTests.close_optional_ok,
      ``Interactive.OracleVerifier.runtime_runWithLog_erase,
      ``Interactive.OracleVerifier.runtimeRunWithLog,
      ``Interactive.OracleVerifier.runtimeRunWithLog_eq_runState,
      ``Interactive.OracleVerifier.runtimeRunWithLog_eraseTrace,
      ``Interactive.OracleVerifier.runtimeRunWithLog_erase,
      ``Interactive.OracleVerifier.simulateQ_runWithLog_erase,
      ``Interactive.OracleVerifier.map_fst_runWithQueriesByMove,
      ``Interactive.OracleVerifier.toLog_runWithQueriesByMove,
      ``Interactive.OracleVerifier.runWithQueriesByMove_before_le,
      ``Interactive.PartialTranscript.sentOracleMessageMap_query,
      ``Interactive.PartialTranscript.availableMap_node,
      ``OracleComp.withQueryLog_simulateQ] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

namespace Interactive.DependentRoutingTests

/-- Answer every coin query with 0. The composed run has no challenges. -/
def zeroCoins : QueryImpl (unifSpec + challengeSpec oracleRoles combined) Id where
  toFun
  | .inl n => (⟨0, Nat.succ_pos n⟩ : Fin (n + 1))
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, c⟩, _⟩ => c.elim

/-- Observe the logged run with the statement and output oracle tagged by its public Boolean.
The claim is read after checking its tags against that Boolean. -/
def loggedObserved (input : Nat) : Bool × Nat × Option (Nat × Nat) :=
  let obs := (simulateQ zeroCoins
    (composite.runWithLog () (fun _ => input) (prover (spec := unifSpec) input))).1
  ((Generic.Transcript.path obs.1).1, obs.2.1,
    obs.2.2.bind (readClaim (Generic.Transcript.path obs.1)))

/-- Logging retains the unit statement and scalar realization of the zero branch. -/
example : loggedObserved 0 = (true, 13, some (0, 0)) := rfl

/-- Logging retains the natural statement and pair realization of the nonzero branch. -/
example : loggedObserved 7 = (false, 29, some (7, 7)) := rfl

/-- Erasing a logged run retains the tagged outcome for every input. -/
example (input : Nat) : loggedObserved input = observed input := by
  have h := OracleVerifier.simulateQ_runWithLog_erase composite zeroCoins ()
    (fun _ => input) (prover (spec := unifSpec) input)
  dsimp only [loggedObserved]
  rw [show (simulateQ zeroCoins (composite.runWithLog () (fun _ => input)
      (prover (spec := unifSpec) input))).1 =
    simulateQ zeroCoins (composite.run () (fun _ => input) (prover (spec := unifSpec) input))
    from h]
  cases input <;> rfl

end Interactive.DependentRoutingTests


universe v

/-- Log erasure holds in a lawful target monad with any result universe. -/
example {StmtIn : Type} {protocol : OracleProtocolSpec}
    {StmtOut : Type} {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type} {m : Type → Type v} [Monad m]
      [LawfulMonad m]
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (handler : QueryImpl (unifSpec + challengeSpec oracleRoles protocol) m)
      (stmt : StmtIn)
    (data : inputOracles.Data) (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    Sigma.fst <$> simulateQ handler (V.runWithLog stmt data prover) =
      simulateQ handler (V.run stmt data prover) :=
  OracleVerifier.simulateQ_runWithLog_erase V handler stmt data prover

namespace Interactive.LoggedExecutionTests

/-- Read the queries by move from the same stateful scheduling fixture as the aggregate test. Each
entry is summarized by the length of its partial transcript, its role and its number of
challenge draws. -/
def queriesByMoveSummary :=
  (fun result =>
    (result.output.withDecision.map (fun entry =>
      (entry.before.length, entry.role, entry.queries.length)),
      result.output.decisionQueries.length,
      result.output.outcome.2.1, result.output.outcome.2.2.map (·.1), result.state)) <$>
    (digits mixedChallenges).run (moveVerifier.runWithQueriesByMove () seven moveProver)

/-- The passive schedule keeps every move boundary and gives the decision its own entry. The
challenge draw sits in the receiver entry after the message, and the decision's two reads sit in
its query log. -/
theorem queries_by_move_contract : queriesByMoveSummary = pure
    ([(0, .sender, 0), (0, .receiver, 0), (1, .sender, 0), (1, .receiver, 1),
      (2, .sender, 0), (2, .receiver, 0), (3, .sender, 0), (3, .receiver, 0),
      (3, .receiver, 0)], 2, 23, some 31, 210256) := by
  kernel_rfl

/-- Answer each coin query with its tag and use the designated challenge interpreter. -/
def answerTags {protocol : OracleProtocolSpec}
    (draw : QueryImpl (challengeSpec oracleRoles protocol)
    Id) :
    QueryImpl (unifSpec + challengeSpec oracleRoles protocol) Id where
  toFun
  | .inl n => Fin.last n
  | .inr c => draw c

/-- The queries by move keep the public challenges that were drawn and the hidden oracle messages
that were sent. -/
def actualQueriesByMove : OracleVerifier.QueriesByMove moveVerifier (fun _ => Nat) :=
  simulateQ (answerTags mixedChallenges)
  (moveVerifier.runWithQueriesByMove () seven moveProver)

/-- The partial transcript of an entry shows the sampled bit and the concrete sent oracle
message. -/
theorem actual_partial_transcripts :
    (actualQueriesByMove.withDecision[4]'(by decide)).before =
      (some ⟨true, some ⟨true, none⟩⟩ : PartialTranscript oracleRoles mixed) ∧
    actualQueriesByMove.decision.before =
      (some ⟨true, some ⟨true, some ⟨(17 : Nat), none⟩⟩⟩ :
        PartialTranscript oracleRoles mixed) := by
  constructor <;> kernel_rfl

/-- An explicit setup keeps its own entry in front of the same sends and the final output. -/
def moveSetup : ProbComp (OracleProverStrategy unifSpec mixed (fun _ => Nat)) := do
  let _ ← request 9
  let _ ← request 9
  pure (do
    let _ ← request 1
    pure ⟨true, do
      let _ ← request 4
      pure fun _ => do
        let _ ← request 5
        pure ⟨(17 : Nat), pure 23⟩⟩)

/-- Execute the explicitly separate setup and interaction with the same coin answers. -/
def setupQueriesByMove : OracleVerifier.QueriesByMove moveVerifier (fun _ => Nat) :=
  simulateQ (answerTags mixedChallenges)
  (moveVerifier.runWithProverSetup () seven moveSetup)

/-- The setup entry and the first send entry stay separate, and both start from the empty partial
transcript. -/
theorem setup_queries_by_move_contract : setupQueriesByMove.withDecision.map (fun entry =>
    (entry.before.length, entry.role, entry.queries.length)) =
      [(0, .sender, 0), (0, .sender, 0), (0, .receiver, 0),
        (1, .sender, 0), (1, .receiver, 1), (2, .sender, 0), (2, .receiver, 0),
        (3, .sender, 0), (3, .receiver, 0), (3, .receiver, 0)] := by
  kernel_rfl

/-- A fixed public announcement followed by a final prover move. -/
@[instance_reducible] def fixedMessage : OracleProtocolSpec :=
  .liftBind (.message Unit) (fun _ => .pure ⟨⟩)

/-- Place the same request either before the message or in the final prover move. -/
def moveQuery (early : Bool) : OracleProverStrategy unifSpec fixedMessage (fun _ => Nat) := do
  if early then let _ ← request 5
  pure ⟨(), do
    if !early then let _ ← request 5
    pure 7⟩

/-- The decision makes no queries and exports the unchanged input. -/
def fixedVerifier :
    OracleVerifier fixedMessage Unit Nat inputs exported where
  verify _ _ := pure 31
  outputMap _ _ := OracleMap.fst _ _

/-- Ordinary outcomes, including the whole transcript and private output, are identical. -/
theorem moved_query_same_run :
    fixedVerifier.run () seven (moveQuery true) = fixedVerifier.run () seven (moveQuery false) := by
  kernel_rfl

/-- Aggregate logs cannot tell which move made the request. -/
theorem moved_query_same_log :
    fixedVerifier.runWithLog () seven (moveQuery true) =
      fixedVerifier.runWithLog () seven (moveQuery false) := by
  kernel_rfl

/-- Two oracle sends give a join entry and a decision entry with fixed partial transcripts. -/
@[instance_reducible] def twoOracles : OracleProtocolSpec :=
  .liftBind (.oracle Nat OracleInterface.instDefault) (fun _ =>
    .liftBind (.oracle Nat OracleInterface.instDefault) (fun _ => .pure ⟨⟩))

/-- The sent oracle messages and private result are distinct. -/
def twoOracleProver : OracleProverStrategy unifSpec twoOracles (fun _ => Nat) :=
  pure ⟨(1 : Nat), pure ⟨(2 : Nat), pure 3⟩⟩

/-- Read the old oracle message twice and then the fresh one, retaining the full decision log. -/
def twoOracleVerifier :
    OracleVerifier twoOracles Unit Nat inputs exported where
  verify _ v := by
    rcases v with ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
    change OptionT (OracleComp (pathBundle inputs twoOracles ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩).spec) Nat
    exact do
      let a : Nat ← pathLift inputs (protocol := twoOracles) ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ (.inl ())
      let b : Nat ← pathLift inputs (protocol := twoOracles) ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ (.inl ())
      let c : Nat ← pathLift inputs (protocol := twoOracles) ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩ (.inr (.inl ()))
      pure (a + b + c)
  outputMap _ _ := OracleMap.fst _ _

/-- This fixed two-send protocol has no challenge draws. -/
def twoOracleDraw : QueryImpl (challengeSpec oracleRoles twoOracles) Id where
  toFun
  | ⟨.inl _, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- Run the strategies once to obtain the queries by move and their raw source log. -/
def twoOracleQueriesByMove : OracleVerifier.QueriesByMove twoOracleVerifier (fun _ => Nat) :=
  simulateQ (answerTags twoOracleDraw)
  (twoOracleVerifier.runWithQueriesByMove () seven twoOracleProver)

/-- The first prover move of the second protocol gives the passive join entry. -/
def joinEntry : QueriesAt (challengeSpec oracleRoles twoOracles) twoOracles :=
  twoOracleQueriesByMove.withDecision[2]'(by decide)

/-- The final decision is its own entry under P1. -/
def decisionEntry : QueriesAt (challengeSpec oracleRoles twoOracles) twoOracles :=
  twoOracleQueriesByMove.decision

/-- The join entry is one of the entries of the run. -/
theorem joinEntry_mem : joinEntry ∈ twoOracleQueriesByMove.withDecision := List.getElem_mem _

/-- The decision entry is also one of the entries of the run. -/
theorem decisionEntry_mem : decisionEntry ∈ twoOracleQueriesByMove.withDecision :=
  twoOracleQueriesByMove.decision_mem_withDecision

/-- The join entry's partial transcript contains the first sent oracle message and stops before the
second. -/
theorem joinEntry_before :
    joinEntry.before = (some ⟨(1 : Nat), none⟩ : PartialTranscript oracleRoles twoOracles) := by
  kernel_rfl

/-- The decision entry's partial transcript contains both concrete oracle messages. -/
theorem decisionEntry_before : decisionEntry.before =
    (some ⟨(1 : Nat), some ⟨(2 : Nat), none⟩⟩ : PartialTranscript oracleRoles twoOracles) := by
  kernel_rfl

/-- The join entry's querier is the prover, and the decision entry's querier is the verifier's
decision. -/
theorem entry_intrinsic_queriers :
    joinEntry.querier = .prover ∧ decisionEntry.querier = .decision := by
  constructor <;> kernel_rfl

/-- The join entry's partial transcript is below the decision entry's. -/
def joinToDecisionLe : PartialTranscript.Le (protocol := twoOracles)
    joinEntry.before decisionEntry.before := by
  rw [joinEntry_before, decisionEntry_before]
  exact PartialTranscript.Le.cons (a := .oracle Nat OracleInterface.instDefault)
    (next := fun _ => .liftBind (.oracle Nat OracleInterface.instDefault) (fun _ => .pure ⟨⟩))
    (1 : Nat) (.empty _)

/-- The sent oracle message keeps its node name under the inclusion from the join entry to the
decision entry. -/
theorem joinEntry_node : PartialTranscript.SentOracleMessageIndex.node decisionEntry.before
    (PartialTranscript.SentOracleMessageIndex.lift joinToDecisionLe (.inl ⟨⟩)) =
      PartialTranscript.SentOracleMessageIndex.node joinEntry.before (.inl ⟨⟩) :=
  PartialTranscript.SentOracleMessageIndex.node_lift _ _

/-- The first oracle is already sent at the join entry, and the second oracle is not yet sent. -/
theorem joinEntry_isSent :
    joinEntry.before.IsSent (.inl ⟨⟩) ∧
      ¬ joinEntry.before.IsSent (.inr ⟨⟨⟩, .inl ⟨⟩⟩) := by
  constructor
  · exact ⟨.inl ⟨⟩, rfl⟩
  · rintro ⟨i, hi⟩
    rcases i with _ | impossible
    · cases hi
    · exact impossible.elim

/-- At the decision entry the newly sent oracle is sent too, under a different node name. -/
theorem decisionEntry_isSent :
    decisionEntry.before.IsSent (.inr ⟨⟨⟩, .inl ⟨⟩⟩) ∧
      PartialTranscript.SentOracleMessageIndex.node decisionEntry.before (.inl ⟨⟩) ≠
        PartialTranscript.SentOracleMessageIndex.node decisionEntry.before (.inr (.inl ⟨⟩)) := by
  constructor
  · exact ⟨.inr (.inl ⟨⟩), rfl⟩
  · intro equal
    cases equal

/-- The queries by move keep the exact old/old/fresh decision log, the private result and the closed
verdict. -/
theorem queries_by_move_source_log_contract :
    twoOracleQueriesByMove.decisionQueries =
      [⟨.inr (.inl ()), (1 : Nat)⟩, ⟨.inr (.inl ()), (1 : Nat)⟩,
        ⟨.inr (.inr (.inl ())), (2 : Nat)⟩] ∧
    twoOracleQueriesByMove.outcome.2.1 = 3 ∧
      twoOracleQueriesByMove.outcome.2.2.map (·.1) = some 4 := by
  constructor
  · kernel_rfl
  · constructor <;> kernel_rfl

/-- Forgetting the move boundaries gives the existing logged execution, including its raw source
queries. -/
example : OracleVerifier.QueriesByMove.toLog <$>
    twoOracleVerifier.runWithQueriesByMove () seven twoOracleProver =
    twoOracleVerifier.runWithLog () seven twoOracleProver :=
  twoOracleVerifier.toLog_runWithQueriesByMove () seven twoOracleProver

end Interactive.LoggedExecutionTests

/-- Forgetting the queries by move recovers the verifier's run. -/
example {StmtIn : Type} {protocol : OracleProtocolSpec} {StmtOut : Type}
    {inputOracles : OracleBundle}
    {outputOracles : OracleBundle}
    {ProverOut : OracleTranscript protocol → Type}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles) (stmt : StmtIn)
      (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    OracleVerifier.QueriesByMove.outcome <$> V.runWithQueriesByMove stmt data prover =
      V.run stmt data prover := V.map_fst_runWithQueriesByMove stmt data prover
