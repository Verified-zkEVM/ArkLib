/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.StageChain
import ArkLibTest.Interactive.Oracle.HeterogeneousAppend

/-!
# Passive composition of heterogeneous oracle stages

The first two stages are the prefix and suffix verifiers of the `HeterogeneousAppend` tests. The
first stage reads the input oracle, decides its parity and exports the input plus 11. The second
stage takes the `Bool` statement, receives a `Nat` or a `Bool` message chosen by the prover, and
exports the parity of what it read. The third stage takes the `Nat` statement and the `Bool`
oracle and draws a challenge with a tagged request. It checks the prover's response and exports
the negation of the `Bool` oracle. The statement type changes at every stage: `Unit`,
then `Bool`, then `Nat`, then `Bool × Nat`. The oracle data changes from `Nat` to `Bool` at the
second stage. The prover's private output changes from `Nat` to a pair at the second stage and to
a triple at the third.

The provers and the challenge draw run over `unifSpec` and tag each request. A stateful logger
records the tags, so it detects reordered, duplicated or skipped requests. The composition runs
every interaction before any decision, and the decisions make no requests. The history is the
prover's requests 0, 2 and 4 and the draw's request 5. The decision log of `runWithLog` records the
decisions' reads: a rejecting first decision skips the later decisions, but none of the later
interactions.

The chains above have output maps that do not read their input statements, which
`StageChain.StatementFree` records. A later section composes stages whose output maps read the
input statement, with the general compatibility certificates. Another composes stages whose oracle
families have distinct query interfaces at `Type`. Another derives a property of a three-stage
decision from one hypothesis per stage boundary. The section on message selection composes two
stages in which a message of the first selects the second. The last section splits the three
stages after the second stage.
-/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp Interactive.HeterogeneousAppendTests
open Interactive.LoggedExecutionTests (request inputs)
open Interactive.DependentRoutingTests (done)

namespace Interactive.StageChainTests


/-- The second stage has only message nodes. -/
theorem branchProtocolSpec_noChallenge : ChallengeNode oracleRoles branchProtocolSpec → False := by
  rintro ⟨n, h⟩
  rcases n with _ | ⟨b, n⟩
  · exact nomatch h
  · cases b <;> rcases n with _ | ⟨_, n⟩
    all_goals exact nomatch h

/-- A challenge, then the prover's response. -/
def responseProtocolSpec : OracleProtocolSpec :=
  .liftBind (.challenge Nat) (fun _ => .liftBind (.message Nat) (fun _ => .pure ⟨⟩))

/-- The challenge draw requests 5 and answers 9. -/
def responseDraw : (c : ChallengeNode oracleRoles responseProtocolSpec) →
    ProbComp (challengeSpec oracleRoles responseProtocolSpec c)
  | ⟨.inl _, _⟩ => do
    let _ ← request 5
    pure (9 : Nat)
  | ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- The decision bundle on a path of `responseProtocolSpec`. -/
abbrev responseBundle (path : Path responseProtocolSpec) :=
  pathBundle booleans responseProtocolSpec path

/-- Export the negation of the `Bool` input oracle. -/
def negate (path : Path responseProtocolSpec) : OracleMap (responseBundle path) booleans where
  f x _ := !(show Bool from x.1 ())
  impl.toFun _ := do
    let b : Bool ← liftM ((responseBundle path).spec.query (.inl ⟨(), ()⟩))
    pure !b
  law _ _ := by
    simp only [simulateQ_bind]
    rfl

/-- The decision reads the input oracle, and accepts the oracle answer with the statement plus
the response if the response is the challenge plus 1. -/
def responseVerifier : OracleVerifier responseProtocolSpec Nat (Bool × Nat) booleans booleans where
  verify stmt v := OptionT.mk do
    let b : Bool ← liftM ((responseBundle v.path).spec.query (.inl ⟨(), ()⟩))
    let challenge : Nat := v.1
    let response : Nat := v.2.1
    pure (if response = challenge + 1 then some (b, stmt + response) else none)
  outputMap _ v := negate v.path

/-- The prover requests 4, answers the challenge with its successor, and adds the challenge to
its private memory. -/
def responseProver (memory : Nat × Nat) :
    OracleProverStrategy unifSpec responseProtocolSpec (fun _ => Nat × Nat × Nat) := do
  let _ ← request 4
  pure fun (challenge : Nat) => pure ⟨challenge + 1, pure (memory.1, memory.2, challenge)⟩

/-- A prover of `protocol` followed by the empty chain's protocol, which returns the prover's
output. -/
def close {protocol : OracleProtocolSpec} {Out : Type}
    (prover : OracleProverStrategy unifSpec protocol
    (fun _ => Out)) :
    OracleProverStrategy unifSpec (protocol.append fun _ => (.pure ⟨⟩ : OracleProtocolSpec))
      (fun _ => Out) :=
  Generic.ProverStrategy.append prover fun _ out => pure (pure out)

/-! ## Three heterogeneous stages -/

/-- The third stage alone, closed by the empty chain. -/
def thirdStages : StageChain Nat booleans (Bool × Nat) booleans :=
  .cons responseProtocolSpec responseVerifier responseDraw fun _ => .nil booleans

/-- The third stage's output map does not read its input statement. -/
def thirdMaps : thirdStages.StatementFree :=
  ⟨responseVerifier.outputMap 0, fun _ => rfl, fun _ => ⟨⟩⟩

/-- The second and third stages. -/
def lastStages : StageChain Bool inputs (Bool × Nat) booleans :=
  .cons branchProtocolSpec secondVerifier (fun c => (branchProtocolSpec_noChallenge c).elim)
    fun _ => thirdStages

/-- The output maps of the second and third stages do not read their input statements. -/
def lastMaps : lastStages.StatementFree :=
  ⟨secondVerifier.outputMap false, fun _ => rfl, fun _ => thirdMaps⟩

/-- The three stages. The first decision accepts if `accept` holds. -/
def stages (accept : Bool) : StageChain Unit inputs (Bool × Nat) booleans :=
  .cons done (firstVerifier accept) (fun c => c.val.elim) fun _ => lastStages

/-- No output map of the three stages reads its input statement. -/
def stagesMaps (accept : Bool) : (stages accept).StatementFree :=
  ⟨(firstVerifier accept).outputMap (), fun _ => rfl, fun _ => lastMaps⟩

/-- The composed protocol of the three stages, written out. -/
abbrev threeProtocolSpec : OracleProtocolSpec :=
  done.append fun _ => branchProtocolSpec.append fun _ =>
    responseProtocolSpec.append fun _ => (.pure ⟨⟩ : OracleProtocolSpec)

/-- The composed protocol of the stages is the written-out protocol. -/
example (accept : Bool) : (stages accept).protocolSpec = threeProtocolSpec := rfl

/-- The composed verifier of the stages is the binary append of the first verifier and the
composed verifier of the other two. -/
example (accept : Bool) :
    (stages accept).verifier (stagesMaps accept).compatibility =
      (firstVerifier accept).append (fun _ => lastStages.verifier lastMaps.compatibility)
        (OracleVerifier.OutputCompatibility.ofStatementFree (firstVerifier accept) _ _
          (fun _ => rfl) (fun _ => StageChain.StatementFree.map lastStages lastMaps)
          fun _ => lastMaps.outputMap_eq) :=
  rfl

/-- The honest prover. The first prover requests 0 and passes on `hidden + 1` with the parity of
the input. The seam requests 2 and starts the second prover on the chosen branch. The third prover
requests 4 and answers the challenge. -/
def prover (answer hidden : Nat) : OracleProverStrategy unifSpec threeProtocolSpec
    (fun _ => Nat × Nat × Nat) :=
  Generic.ProverStrategy.append (firstProver (answer % 2 == 0) hidden) fun _ mid => do
    let _ ← request 2
    pure (Generic.ProverStrategy.append (secondProver mid.2 mid.1) fun _ memory =>
      pure (close (responseProver memory)))

/-- Record each request tag and answer it with itself. -/
def logger : QueryImpl unifSpec (StateM (List Nat)) where
  toFun tag := do modify (· ++ [tag]); pure (Fin.last tag)

/-- The composed run of the three stages under the logger. -/
def observed (accept : Bool) (answer hidden : Nat) :=
  (simulateQ logger ((stages accept).run (stagesMaps accept).compatibility () (fun _ => answer)
    (prover answer hidden))).run []

/-- The final statement, the final oracle's answer, the private output, and the history. -/
def summary (accept : Bool) (answer hidden : Nat) :
    Option ((Bool × Nat) × Bool) × (Nat × Nat × Nat) × List Nat :=
  let z := observed accept answer hidden
  (z.1.2.2.map fun r => (r.1, r.2 ()), z.1.2.1, z.2)

/-- The number of reads in the composed decision log of a run of the three stages, with the
challenge drawn by the stages' draws. -/
def decisionReads (accept : Bool) (answer hidden : Nat) : Nat :=
  ((simulateQ logger (simulateQ (stages accept).challengeImpl
    (((stages accept).verifier (stagesMaps accept).compatibility).runWithLog () (fun _ => answer)
      (prover answer hidden)))).run []).1.2.length

-- The run of the three stages is the run of the binary append of the first stage and the other
-- two. The combined draws answer the challenges.
example (accept : Bool) (answer hidden : Nat) :=
  StageChain.run_cons done (firstVerifier accept) (fun c => c.val.elim) (fun _ => lastStages)
    (stagesMaps accept).compatibility.1 (stagesMaps accept).compatibility.2 () (fun _ => answer)
    (prover answer hidden)

-- Every request runs once: the prover's requests 0, 2 and 4, then the draw's request 5. On the
-- odd input the second statement is 100 plus the exported 18, and the third stage adds the
-- response 10. The final oracle negates the parity of 18.
example : summary true 7 40 = (some ((true, 128), false), (41, 42, 9), [0, 2, 4, 5]) :=
  rfl

-- On the even input the second statement is the hidden value 41 plus the exported 31.
example : summary true 20 40 = (some ((false, 82), true), (41, 42, 9), [0, 2, 4, 5]) :=
  rfl

-- A rejecting first decision yields no claim. The interactions of the second and third stages
-- still run: the seam request 2, the prover request 4 and the draw request 5.
example : summary false 7 40 = (none, (41, 42, 9), [0, 2, 4, 5]) := rfl

-- The accepted run's decision log has one read by each of the three decisions.
example : decisionReads true 7 40 = 3 := by kernel_rfl

-- A rejecting first decision skips the second and third decisions, so the decision log has only
-- the first decision's read.
example : decisionReads false 7 40 = 1 := by kernel_rfl

run_cmd do
  for hidden in [0, 40] do
    unless summary true 7 hidden ==
        (some ((true, 100 + 18 + 10), false), (hidden + 1, hidden + 2, 9),
          [0, 2, 4, 5]) do
      throwError "the accepted odd-input run is wrong: {summary true 7 hidden}"
    unless summary true 20 hidden ==
        (some ((false, hidden + 1 + 31 + 10), true), (hidden + 1, hidden + 2, 9),
          [0, 2, 4, 5]) do
      throwError "the accepted even-input run is wrong: {summary true 20 hidden}"
    unless summary false 7 hidden == (none, (hidden + 1, hidden + 2, 9), [0, 2, 4, 5]) do
      throwError "the rejected run is wrong: {summary false 7 hidden}"

/-! ## The old-layer two-stage family

The old-layer ordered execution of the first two stages, ported to their passive composition. -/

/-- The second stage alone, closed by the empty chain. -/
def secondStages : StageChain Bool inputs Nat booleans :=
  .cons branchProtocolSpec secondVerifier (fun c => (branchProtocolSpec_noChallenge c).elim)
    fun _ => .nil booleans

/-- The second stage's output map does not read its input statement. -/
def secondMaps : secondStages.StatementFree :=
  ⟨secondVerifier.outputMap false, fun _ => rfl, fun _ => ⟨⟩⟩

/-- The first two stages. -/
def twoStages (accept : Bool) : StageChain Unit inputs Nat booleans :=
  .cons done (firstVerifier accept) (fun c => c.val.elim) fun _ => secondStages

/-- No output map of the two stages reads its input statement. -/
def twoMaps (accept : Bool) : (twoStages accept).StatementFree :=
  ⟨(firstVerifier accept).outputMap (), fun _ => rfl, fun _ => secondMaps⟩

/-- The composed protocol of the two stages, written out. -/
abbrev twoProtocolSpec : OracleProtocolSpec :=
  done.append fun _ => branchProtocolSpec.append fun _ => (.pure ⟨⟩ : OracleProtocolSpec)

/-- The prover of the two stages with an explicit branch choice. -/
def twoProverWith (choice : Bool) (hidden : Nat) :
    OracleProverStrategy unifSpec twoProtocolSpec (fun _ => Nat × Nat) :=
  Generic.ProverStrategy.append (firstProver choice hidden) fun _ mid => do
    let _ ← request 2
    pure (close (secondProver mid.2 mid.1))

/-- The honest prover knows the input and chooses the branch by its parity. -/
def twoProver (answer hidden : Nat) := twoProverWith (answer % 2 == 0) hidden

/-- The final statement with the final oracle's answer, the private output, and the history. -/
def summaryTwoWith (choice accept : Bool) (answer hidden : Nat) :
    Option (Nat × Bool) × (Nat × Nat) × List Nat :=
  let z := (simulateQ logger
    ((twoStages accept).run (twoMaps accept).compatibility () (fun _ => answer)
      (twoProverWith choice hidden))).run []
  (z.1.2.2.map fun r => (r.1, r.2 ()), z.1.2.1, z.2)

/-- The summary of the honest prover's run. -/
def summaryTwo (accept : Bool) (answer hidden : Nat) :=
  summaryTwoWith (answer % 2 == 0) accept answer hidden

/-- The number of reads in the composed decision log of the honest prover's run of the two
stages. -/
def decisionReadsTwo (accept : Bool) (answer hidden : Nat) : Nat :=
  ((simulateQ logger (simulateQ (twoStages accept).challengeImpl
    (((twoStages accept).verifier (twoMaps accept).compatibility).runWithLog () (fun _ => answer)
      (twoProver answer hidden)))).run []).1.2.length

-- CompositionExample 3 to 5, restated: the chain lists its two stages in order. Its run is the
-- run of the binary append of the first stage and the composed second stage.
-- `OracleVerifier.run_append` splits that run into both interactions, then the first decision
-- and, after its acceptance only, the second decision.
example (accept : Bool) (answer hidden : Nat) :=
  StageChain.run_cons done (firstVerifier accept) (fun c => c.val.elim) (fun _ => secondStages)
    (twoMaps accept).compatibility.1 (twoMaps accept).compatibility.2 () (fun _ => answer)
    (twoProver answer hidden)

-- CompositionExample 6, restated: the normal form of the accepted run, for every branch choice,
-- input and hidden value. Both interactions run before either decision.
/-- The accepted run of the two stages for every branch choice, input and hidden value. -/
theorem summaryTwoWith_true (choice : Bool) (answer hidden : Nat) :
    summaryTwoWith choice true answer hidden =
      (some ((if choice then hidden + 1 else 100) + (answer + 11), (answer + 11) % 2 == 0),
        (hidden + 1, hidden + 1 + 1), [0, 2]) := by
  have h : (twoStages true).run (twoMaps true).compatibility () (fun _ => answer)
      (twoProverWith choice hidden) = _ :=
    (StageChain.run_cons done (firstVerifier true) (fun c => c.val.elim) (fun _ => secondStages)
      (twoMaps true).compatibility.1 (twoMaps true).compatibility.2 () (fun _ => answer)
      (twoProverWith choice hidden)).trans
      (congrArg _ (OracleVerifier.run_append (firstVerifier true)
        (fun path => secondStages.verifier ((twoMaps true).compatibility.1 path))
        (twoMaps true).compatibility.2 () (fun _ => answer) (twoProverWith choice hidden)))
  unfold summaryTwoWith
  rw [h]
  cases choice <;> rfl

/-- The accepted run of the honest prover, for every input and hidden value. -/
theorem summaryTwo_true (answer hidden : Nat) :
    summaryTwo true answer hidden =
      (some ((if answer % 2 == 0 then hidden + 1 else 100) + (answer + 11),
          (answer + 11) % 2 == 0),
        (hidden + 1, hidden + 1 + 1), [0, 2]) :=
  summaryTwoWith_true _ _ _

-- CompositionExample 7, restated: every request runs exactly once, in the order `[0, 2]`.
example : (summaryTwo true 7 40).2.2 = [0, 2] := by rw [summaryTwo_true]

-- CompositionExample 8: the odd input selects the `Bool` branch; the statement is 100 plus the
-- exported 7 + 11.
example : (summaryTwo true 7 40).1.map Prod.fst = some 118 := by
  rw [summaryTwo_true]
  rfl

-- CompositionExample 9: the even input selects the `Nat` branch; the statement is the hidden
-- value 41 plus the exported 20 + 11.
example : (summaryTwo true 20 40).1.map Prod.fst = some 72 := by
  rw [summaryTwo_true]
  rfl

-- CompositionExample 10: the exported Boolean oracle is the parity of the exported 18.
example : (summaryTwo true 7 40).1.map Prod.snd = some true := by
  rw [summaryTwo_true]
  rfl

-- CompositionExample 11: changing the input changes the final oracle.
example : (summaryTwo true 20 40).1.map Prod.snd = some false := by
  rw [summaryTwo_true]
  rfl

-- CompositionExample 12: the private outputs cross the seam through the prover, distinct from the
-- public statements.
example : (summaryTwo true 7 40).2.1 = (41, 42) := by rw [summaryTwo_true]

-- CompositionExample 13, restated: a rejecting first decision yields no claim. The second stage's
-- interaction and its seam request 2 still run. Stated for every branch choice, input and hidden
-- value.
example (choice : Bool) (answer hidden : Nat) :
    summaryTwoWith choice false answer hidden =
      (none, (hidden + 1, hidden + 1 + 1), [0, 2]) := by
  have h : (twoStages false).run (twoMaps false).compatibility () (fun _ => answer)
      (twoProverWith choice hidden) = _ :=
    (StageChain.run_cons done (firstVerifier false) (fun c => c.val.elim) (fun _ => secondStages)
      (twoMaps false).compatibility.1 (twoMaps false).compatibility.2 () (fun _ => answer)
      (twoProverWith choice hidden)).trans
      (congrArg _ (OracleVerifier.run_append (firstVerifier false)
        (fun path => secondStages.verifier ((twoMaps false).compatibility.1 path))
        (twoMaps false).compatibility.2 () (fun _ => answer) (twoProverWith choice hidden)))
  unfold summaryTwoWith
  rw [h]
  cases choice <;> rfl

example : summaryTwo false 7 40 = (none, (41, 42), [0, 2]) := rfl

-- Companion to CompositionExample 13: the rejecting first decision skips the second decision, so
-- the decision log has only the first decision's read. The accepted run has both reads.
example : decisionReadsTwo false 7 40 = 1 := by kernel_rfl
example : decisionReadsTwo true 7 40 = 2 := by kernel_rfl

/-! ## A later stage selected by an earlier prover message

The first stage receives a `Bool` from the prover and accepts its input statement. That message
selects the second stage. On `true` it is the third stage above, which draws a challenge. On
`false` it receives one `Nat` and has no challenge. -/

/-- The prover sends one `Bool`. -/
def pick : OracleProtocolSpec :=
  .liftBind (.message Bool) fun _ => .pure ⟨⟩

/-- The first decision accepts its input statement. It forwards the input oracle. -/
def pickVerifier :
    OracleVerifier pick Nat Nat booleans booleans where
  verify stmt _ := pure stmt
  outputMap _ _ := OracleMap.fst _ _

/-- The prover sends one `Nat`. -/
def reply : OracleProtocolSpec :=
  .liftBind (.message Nat) fun _ => .pure ⟨⟩

/-- The decision reads the input oracle, and accepts its answer with the statement plus the
message. It forwards the input oracle. -/
def replyVerifier :
    OracleVerifier reply Nat (Bool × Nat) booleans booleans where
  verify stmt v := OptionT.mk do
    let b : Bool ← liftM ((pathBundle booleans reply v.path).spec.query (.inl ⟨(), ()⟩))
    pure (some (b, stmt + (show Nat from v.1)))
  outputMap _ _ := OracleMap.fst _ _

/-- A single message has no challenges. -/
theorem reply_noChallenge : ChallengeNode oracleRoles reply → False := by
  rintro ⟨_ | ⟨_, n⟩, h⟩
  · exact nomatch h
  · exact n.elim

/-- The second stage, selected by the first stage's message. -/
def selected : (path : Path pick) → StageChain Nat booleans (Bool × Nat) booleans
  | ⟨true, _⟩ => thirdStages
  | ⟨false, _⟩ =>
      .cons reply replyVerifier (fun c => (reply_noChallenge c).elim) fun _ => .nil booleans

/-- A single `Bool` message has no challenges. -/
theorem pick_noChallenge : ChallengeNode oracleRoles pick → False := by
  rintro ⟨_ | ⟨_, n⟩, h⟩
  · exact nomatch h
  · exact n.elim

/-- The first stage, then the stage its message selects. -/
def shapeStages : StageChain Nat booleans (Bool × Nat) booleans :=
  .cons pick pickVerifier (fun c => (pick_noChallenge c).elim) selected

/-- No output map of the selected stages reads its input statement. -/
def selectedMaps : (path : Path pick) → (selected path).StatementFree
  | ⟨true, _⟩ => thirdMaps
  | ⟨false, _⟩ => ⟨replyVerifier.outputMap 0, fun _ => rfl, fun _ => ⟨⟩⟩

/-- No output map of the message-selected chain reads its input statement. -/
def shapeMaps : shapeStages.StatementFree :=
  ⟨pickVerifier.outputMap 0, fun _ => rfl, selectedMaps⟩

/-- The prover on the selected branch: on `true` it answers the challenge, on `false` it requests
33 and sends 5. -/
def selectedProver : (b : Bool) → (memory : Nat × Nat) →
    OracleProverStrategy unifSpec (selected ⟨b, ⟨⟩⟩).protocolSpec (fun _ => Nat × Nat × Nat)
  | true, memory => close (responseProver memory)
  | false, memory => close (do
      let _ ← request 33
      pure ⟨(5 : Nat), pure (memory.1, memory.2, 0)⟩ :
        OracleProverStrategy unifSpec reply (fun _ => Nat × Nat × Nat))

/-- The prover requests 30, sends `choice`, and continues on the branch it selected. -/
def shapeProver (choice : Bool) (memory : Nat × Nat) :
    OracleProverStrategy unifSpec shapeStages.protocolSpec (fun _ => Nat × Nat × Nat) := do
  let _ ← request 30
  pure ⟨choice, selectedProver choice memory⟩

/-- The composed run under the logger, on the statement 7 and the `true` input oracle. -/
def shapeObserved (choice : Bool) :=
  (simulateQ logger (shapeStages.run shapeMaps.compatibility 7 (fun _ => true)
    (shapeProver choice (1, 2)))).run []

/-- The path's message, the final statement, the private output, and the history. Both branches
end at the same final statement type. -/
def shapeSummary (choice : Bool) :=
  let z := shapeObserved choice
  ((Generic.Transcript.path z.1.1).1, z.1.2.2.map (·.1), z.1.2.1, z.2)

-- The prover's `true` selects the stage with a challenge. The prover request 4 and the draw
-- request 5 run, the response is 10, and the second decision accepts the statement 7 plus 10.
example : shapeSummary true = (true, some (true, 17), (1, 2, 9), [30, 4, 5]) := rfl

-- The prover's `false` selects the stage without a challenge. No draw runs, the prover requests 33
-- and sends 5, and the second decision accepts the statement 7 plus 5.
example : shapeSummary false = (false, some (true, 12), (1, 2, 0), [30, 33]) := rfl

/-! ## Output maps that read the input statement

An interaction-free stage accepts its `Nat` statement and exports a scalar oracle whose data is
that statement and whose query answers it. Its output map reads the input statement, so no
statement-free map exists for it, even in a chain of one stage. The general certificate
`OutputCompatibility.ofStatement` composes it, because the accepted statement is the public input
statement. -/

/-- The scalar oracle with data `n`, whose one query answers `n`, from any bundle. -/
def statementOracle (n : Nat) (R : OracleBundle) : OracleMap R inputs where
  f _ _ := n
  impl.toFun _ := pure n
  law _ _ := rfl

/-- Accept the input statement and export it as a scalar oracle. -/
def echoVerifier : OracleVerifier done Nat Nat inputs inputs where
  verify stmt _ := pure stmt
  outputMap stmt v := statementOracle stmt (pathBundle inputs done v.path)

/-- The echo decision accepts its input statement. -/
theorem echo_verifyWith (stmt : Nat) (v : ViewTranscript done)
    (data : (pathBundle inputs done v.path).Data) :
    echoVerifier.verifyWith stmt v data = some stmt :=
  rfl

/-- The only statement the echo decision can accept is its input statement. -/
theorem echo_accepted (stmt t : Nat) (v : ViewTranscript done)
    (data : (pathBundle inputs done v.path).Data)
    (h : echoVerifier.verifyWith stmt v data = some t) : t = stmt := by
  rw [echo_verifyWith] at h
  exact (Option.some.inj h).symm

/-- The echo stage alone, closed by the empty chain. -/
def echoStages : StageChain Nat inputs Nat inputs :=
  .cons done echoVerifier (fun c => c.val.elim) fun _ => .nil inputs

/-- The echo stage composed with the empty chain: the intermediate statement is the input. -/
def echoEvidence : echoStages.Compatibility :=
  ⟨fun _ => ⟨⟩, OracleVerifier.OutputCompatibility.ofStatement echoVerifier _
    (fun stmt _ => stmt) fun stmt v data t h =>
      echo_accepted stmt t _ ((OracleVerifier.prefixRoute v).f data) h⟩

/-- The input data of a run of the echo stage: the input oracle holds 3. -/
def echoData : (pathBundle inputs echoStages.protocolSpec ⟨⟩).Data :=
  (fun _ => 3, ())

-- The composed output data is the input statement, whatever the input oracle holds.
example :
    ((echoStages.verifier echoEvidence).outputMap 5 ⟨⟩).f echoData () = (5 : Nat) :=
  rfl
example :
    ((echoStages.verifier echoEvidence).outputMap 6 ⟨⟩).f echoData () = (6 : Nat) :=
  rfl

/-- No statement-free output map describes the echo stage: inputs 0 and 1 export different
data. -/
theorem echoStages_not_statementFree : echoStages.StatementFree → False := fun m => by
  have h := congrArg (fun map => (map ⟨⟩).f (fun _ => 3, ()) ())
    ((m.2.1 0).trans (m.2.1 1).symm)
  exact Nat.zero_ne_one (h : (0 : Nat) = 1)

/-- Read the input oracle, accept the input statement if the oracle answers it, and export twice
the input statement. -/
def checkVerifier : OracleVerifier done Nat Nat inputs inputs where
  verify stmt v := OptionT.mk do
    let value : Nat ← liftM ((pathBundle inputs done v.path).spec.query (.inl ⟨(), ()⟩))
    pure (if value = stmt then some stmt else none)
  outputMap stmt v := statementOracle (2 * stmt) (pathBundle inputs done v.path)

/-- The check stage alone, closed by the empty chain. -/
def checkStages : StageChain Nat inputs Nat inputs :=
  .cons done checkVerifier (fun c => c.val.elim) fun _ => .nil inputs

/-- The check stage composed with the empty chain, whose output map ignores the statement. -/
def checkEvidence : checkStages.Compatibility :=
  ⟨fun _ => ⟨⟩,
    { outputMap := fun stmt v =>
        (OracleMap.fst _ _).comp (OracleVerifier.suffixRoute checkVerifier stmt v)
      agrees := fun _ _ _ _ _ => rfl }⟩

/-- The echo stage, then the check stage, which reads the echoed statement. -/
def echoCheck : StageChain Nat inputs Nat inputs :=
  .cons done echoVerifier (fun c => c.val.elim) fun _ => checkStages

/-- The echo stage passes its input statement to the check stage. -/
def echoCheckEvidence : echoCheck.Compatibility :=
  ⟨fun _ => checkEvidence, OracleVerifier.OutputCompatibility.ofStatement echoVerifier _
    (fun stmt _ => stmt) fun stmt v data t h =>
      echo_accepted stmt t _ ((OracleVerifier.prefixRoute v).f data) h⟩

/-- The prover of the interaction-free stages returns nothing. -/
def echoCheckProver :
    OracleProverStrategy unifSpec echoCheck.protocolSpec (fun _ => Unit) := pure ()

/-- The verdict of the two stages on the input statement, with the final oracle's answer. -/
def echoCheckSummary (stmt : Nat) : Option (Nat × Nat) :=
  let z := (simulateQ logger (echoCheck.run echoCheckEvidence stmt (fun _ => 3)
    echoCheckProver)).run []
  z.1.2.2.map fun r => (r.1, r.2 ())

-- The check stage reads the echoed statement and accepts it; the final oracle answers twice the
-- statement. The input oracle's 3 is not read.
example : echoCheckSummary 5 = some (5, 10) := rfl
example : echoCheckSummary 6 = some (6, 12) := rfl

/-! ## Distinct oracle families at the chain boundaries

The stages export parity and then read it through a distinct Boolean interface.
All query and data carriers are in `Type`. -/

/-- A Boolean answers its one query, which lies in `Type`, with itself. -/
@[reducible]
def wideInterface : OracleInterface Bool where
  Query := Unit
  spec := Unit →ₒ Bool
  answer m _ := m

/-- One Boolean oracle whose query lies in `Type`. -/
def wideBooleans : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : Unit => Bool) fun _ => wideInterface

/-- Export the parity of the scalar input as a wide oracle. -/
def wideParity (messages : OracleBundle) :
    OracleMap (OracleBundle.sum inputs messages) wideBooleans where
  f x _ := (show Nat from x.1 ()) % 2 == 0
  impl.toFun _ := do
    let value : Nat ← liftM ((OracleBundle.sum inputs messages).spec.query (.inl ⟨(), ()⟩))
    pure (value % 2 == 0)
  law _ _ := by
    simp only [simulateQ_bind]
    rfl

/-- Read the small input oracle, accept its parity, and export it as a wide oracle. Both query
carriers lie in `Type`. -/
def wideVerifier :
    OracleVerifier done Unit Bool inputs wideBooleans where
  verify _ v := OptionT.mk do
    let value : Nat ← liftM ((pathBundle inputs done v.path).spec.query (.inl ⟨(), ()⟩))
    pure (some (value % 2 == 0))
  outputMap _ v := wideParity (oracleMessageBundle done v.path)

/-- Read the wide oracle, accept its answer with the statement, and export the answer as a small
oracle. -/
def narrowVerifier :
    OracleVerifier done Bool Bool wideBooleans booleans where
  verify stmt v := OptionT.mk do
    let b : Bool ← liftM ((pathBundle wideBooleans done v.path).spec.query (.inl ⟨(), ()⟩))
    pure (some (b && stmt))
  outputMap _ v :=
    { f := fun x _ => x.1 ()
      impl := ⟨fun _ => liftM ((pathBundle wideBooleans done v.path).spec.query (.inl ⟨(), ()⟩))⟩
      law := fun _ _ => rfl }

/-- The first stage alone: natural-number inputs and Boolean outputs. -/
def wideStages : StageChain Unit inputs Bool wideBooleans :=
  .cons done wideVerifier (fun c => c.val.elim) fun _ => .nil wideBooleans

/-- The first stage's output map does not read its input statement. -/
def wideMaps : wideStages.StatementFree :=
  ⟨wideVerifier.outputMap (), fun _ => rfl, fun _ => ⟨⟩⟩

/-- The one-stage chain decides as the original first stage on the original input data. -/
example (v : ViewTranscript wideStages.protocolSpec)
    (data : (pathBundle inputs wideStages.protocolSpec v.path).Data) :
    (wideStages.verifier wideMaps.compatibility).verifyWith () v data =
      wideVerifier.verifyWith () (Generic.Transcript.split done _ v).1
        ((OracleVerifier.prefixRoute (inputOracles := inputs) v).f data) :=
  StageChain.verifyWith_one done _ _ _ _ () v data

/-- Both stages: the input query lies in `Type`, the middle query in `Type`, and the output
query in `Type`. -/
def wideNarrow : StageChain Unit inputs Bool booleans :=
  .cons done wideVerifier (fun c => c.val.elim) fun _ =>
    .cons done narrowVerifier (fun c => c.val.elim) fun _ =>
      .nil booleans

/-- No output map of the two stages reads its input statement. -/
def wideNarrowMaps : wideNarrow.StatementFree :=
  ⟨wideVerifier.outputMap (), fun _ => rfl, fun _ =>
    ⟨narrowVerifier.outputMap false, fun _ => rfl, fun _ => ⟨⟩⟩⟩

/-- The composed verifier, exporting the original small family. -/
def wideNarrowVerifier :
    OracleVerifier wideNarrow.protocolSpec Unit Bool inputs booleans :=
  wideNarrow.verifier wideNarrowMaps.compatibility

/-- The composed verifier keeps the decision. -/
example : wideNarrowVerifier.verifyWith =
    (wideNarrow.verifier wideNarrowMaps.compatibility).verifyWith := rfl

/-- The prover of the interaction-free stages returns nothing. -/
def wideNarrowProver :
    OracleProverStrategy unifSpec wideNarrow.protocolSpec (fun _ => Unit) := pure ()

/-- The verdict and the final oracle's answer on the input data `answer`. -/
def wideNarrowSummary (answer : Nat) : Option (Bool × Bool) :=
  let z := (simulateQ logger (wideNarrow.run wideNarrowMaps.compatibility () (fun _ => answer)
    wideNarrowProver)).run []
  z.1.2.2.map fun r => (r.1, r.2 ())

-- The first stage accepts the parity of the input; the second reads it through the wide oracle
-- and exports it as the small oracle.
example : wideNarrowSummary 4 = some (true, true) := rfl
example : wideNarrowSummary 7 = some (false, false) := rfl

/-! ## A chain lemma from one hypothesis per boundary

Three stages: the first adds its message to a `Nat` statement, the second pairs the statement with
its message, and the third, without interaction, adds the pair. The predicate at each boundary
depends on the messages of the stages up to it. One hypothesis per stage gives the property of the
composed decision. -/

/-- Accept the statement plus the message. -/
def addVerifier : OracleVerifier reply Nat Nat inputs inputs where
  verify stmt v := pure (stmt + (show Nat from v.path.1))
  outputMap _ _ := OracleMap.fst _ _

/-- Accept the statement paired with the message. -/
def pairVerifier :
    OracleVerifier reply Nat (Nat × Nat) inputs inputs where
  verify stmt v := pure (stmt, (show Nat from v.path.1))
  outputMap _ _ := OracleMap.fst _ _

/-- Accept the sum of the pair. -/
def sumVerifier :
    OracleVerifier done (Nat × Nat) Nat inputs inputs where
  verify r _ := pure (r.1 + r.2)
  outputMap _ _ := OracleMap.fst _ _

/-- The three stages. -/
def sumStages : StageChain Nat inputs Nat inputs :=
  .cons reply addVerifier (fun c => (reply_noChallenge c).elim) fun _ =>
    .cons reply pairVerifier (fun c => (reply_noChallenge c).elim) fun _ =>
      .cons done sumVerifier (fun c => c.val.elim) fun _ => .nil inputs

/-- No output map of the three stages reads its input statement. -/
def sumMaps : sumStages.StatementFree :=
  ⟨fun _ => OracleMap.fst _ _, fun _ => rfl, fun _ =>
    ⟨fun _ => OracleMap.fst _ _, fun _ => rfl, fun _ =>
      ⟨fun _ => OracleMap.fst _ _, fun _ => rfl, fun _ => ⟨⟩⟩⟩⟩

/-- The predicates after each stage, for a first message `a` and a second message `b`. After the
first stage the statement is at least `1 + a`. After the second it is a pair whose first entry is
at least `1 + a` and whose second entry is `b`. After the third it is at least `1 + a + b`. -/
def sumBounds : sumStages.Boundaries (· → Prop) :=
  ⟨fun pa n => 1 + (show Nat from pa.1) ≤ n, fun pa =>
    ⟨fun pb r => 1 + (show Nat from pa.1) ≤ r.1 ∧ r.2 = (show Nat from pb.1), fun pb =>
      ⟨fun _ n => 1 + (show Nat from pa.1) + (show Nat from pb.1) ≤ n, fun _ => ⟨⟩⟩⟩⟩

/-- Each stage, separately, accepts deterministically a statement satisfying its predicate from a
statement satisfying the predicate before it. -/
theorem sumSteps : sumStages.AcceptsDeterministically (1 ≤ ·) sumBounds :=
  ⟨fun stmt h pa _ => ⟨stmt + (show Nat from pa.path.1), rfl, by
      change 1 + _ ≤ _
      omega⟩,
    fun pa => ⟨fun stmt h pb _ => ⟨(stmt, (show Nat from pb.path.1)), rfl, h, rfl⟩,
      fun pb => ⟨fun r h _ _ => ⟨r.1 + r.2, rfl, by
          obtain ⟨h₁, h₂⟩ := h
          change 1 + _ + _ ≤ _
          omega⟩,
        fun _ => trivial⟩⟩⟩

/-- The composed decision folds the three decisions after all interactions. From every statement
at least 1, it deterministically accepts a statement at least `1 + a + b`, where `a` and `b` are
the first two messages. -/
theorem sumStages_accepts (stmt : Nat) (h : 1 ≤ stmt) (v : ViewTranscript sumStages.protocolSpec)
    (data : (pathBundle inputs sumStages.protocolSpec v.path).Data) :
    ∃ out, (sumStages.verifier sumMaps.compatibility).verifyWith stmt v data = some out ∧
      1 + (show Nat from v.path.1) + (show Nat from v.path.2.1) ≤ out := by
  rcases v with ⟨a, b, ⟨⟩⟩
  exact StageChain.verifyWith_accepts_of_deterministic sumStages _ _ sumBounds sumSteps stmt h _
    data

/-! ## A split after the second stage

The three stages are the concatenation of the first two stages with the third stage at every leaf.
`StageChain.verifyOn_then` and `StageChain.outputOn_then` split the composed verifier of the
three stages after the second stage, not after the first. On one run, the composed verifier of
the three stages and the append of the composed verifiers of the two parts give the same decision
and the same output data, and both are evaluated below. -/

/-- The third stage at every leaf of the first two stages. -/
def thirdAfterTwo (accept : Bool) : (twoStages accept).Suffix (Bool × Nat) booleans :=
  fun _ _ => thirdStages

/-- Concatenating the third stage after the first two gives the three stages. -/
theorem twoStages_then (accept : Bool) :
    (twoStages accept).then (thirdAfterTwo accept) = stages accept := rfl

/-- The certificate for appending the composed third stage to the composed first two stages. -/
def splitCompatible (accept : Bool) :
    OracleVerifier.OutputCompatibility ((twoStages accept).verifier (twoMaps accept).compatibility)
      fun path => ((twoStages accept).suffixAt (thirdAfterTwo accept) path).verifier
        thirdMaps.compatibility :=
  OracleVerifier.OutputCompatibility.ofStatementFree _ _ _ (twoMaps accept).outputMap_eq
    (fun _ => StageChain.StatementFree.map thirdStages thirdMaps)
    fun _ => thirdMaps.outputMap_eq

/-- The append of the composed verifier of the first two stages and that of the third stage. -/
abbrev splitVerifier (accept : Bool) :=
  ((twoStages accept).verifier (twoMaps accept).compatibility).append
    (fun path => ((twoStages accept).suffixAt (thirdAfterTwo accept) path).verifier
      thirdMaps.compatibility)
    (splitCompatible accept)

/-- A run of the first two stages: the Boolean choice `true`, then the number `m`. -/
def twoRun (m : Nat) : OracleTranscript (twoStages true).protocolSpec := ⟨true, m, ⟨⟩⟩

/-- A run of the third stage: the challenge 9, then the response `r`. -/
def thirdRun (r : Nat) : OracleTranscript thirdStages.protocolSpec := ⟨(9 : Nat), r, ⟨⟩⟩

/-- The same run of the three stages. -/
def threeRun (m r : Nat) : OracleTranscript (stages true).protocolSpec :=
  ⟨true, m, (9 : Nat), r, ⟨⟩⟩

/-- The run of the three stages is the append of the runs of the two parts, transported along
`StageChain.protocolSpec_then`. -/
theorem threeRun_heq (m r : Nat) :
    HEq (threeRun m r) (Generic.Transcript.append (twoStages true).protocolSpec
      (fun path => ((twoStages true).suffixAt (thirdAfterTwo true) path).protocolSpec) (twoRun m)
      (thirdRun r)) :=
  (Generic.Transcript.append_append_heq (roles := oracleRoles) branchProtocolSpec
    (fun _ => (.pure ⟨⟩ : OracleProtocolSpec)) (fun _ _ => thirdStages.protocolSpec)
    ⟨true, m, ⟨⟩⟩ ⟨⟩
    (thirdRun r) (thirdRun r) HEq.rfl).symm

-- The split after the second stage: the decision of the three stages on the run.
example := StageChain.verifyOn_then (twoStages true) (thirdAfterTwo true)
  (stagesMaps true).compatibility (twoMaps true).compatibility (fun _ => thirdMaps.compatibility)
  (splitCompatible true) () (fun _ => 7) (twoRun 7) (thirdRun 10) (threeRun 7 10)
  (threeRun_heq 7 10)

-- The split after the second stage: the output data of the three stages on an accepted run.
example (hacc : ∃ out,
    ((stages true).verifier (stagesMaps true).compatibility).verifyOn () (fun _ => 7)
      (threeRun 7 10) = some out) :=
  StageChain.outputOn_then (twoStages true) (thirdAfterTwo true) (stagesMaps true).compatibility
    (twoMaps true).compatibility (fun _ => thirdMaps.compatibility) (splitCompatible true) ()
    (fun _ => 7) (twoRun 7) (thirdRun 10) (threeRun 7 10) (threeRun_heq 7 10) hacc

-- Both sides accept the run with the response 10. The first decision reads the input 7, the
-- second adds the message 7 to the exported 18, and the third adds the response 10 and reads the
-- parity of 18.
example : ((stages true).verifier (stagesMaps true).compatibility).verifyOn ()
    (fun _ => 7) (threeRun 7 10) = some (true, 35) := rfl

example : (splitVerifier true).verifyOn () (fun _ => 7)
    (Generic.Transcript.append _ _ (twoRun 7) (thirdRun 10)) = some (true, 35) :=
  rfl

-- Both sides export the negated parity oracle, `false`.
example : ((stages true).verifier (stagesMaps true).compatibility).outputOn () (fun _ => 7)
    (threeRun 7 10) () = false := rfl

example : (splitVerifier true).outputOn () (fun _ => 7)
    (Generic.Transcript.append _ _ (twoRun 7) (thirdRun 10)) () = false := rfl

-- Both sides reject the response 11, which is not the challenge plus 1.
example : ((stages true).verifier (stagesMaps true).compatibility).verifyOn ()
    (fun _ => 7) (threeRun 7 11) = none := rfl

example : (splitVerifier true).verifyOn () (fun _ => 7)
    (Generic.Transcript.append _ _ (twoRun 7) (thirdRun 11)) = none := rfl

/-! The concatenation, the split lemmas and the reassociation lemmas use only the permitted kernel
axioms. -/
run_cmd do
  for decl in [``Interactive.StageChain.then,
      ``Interactive.StageChain.protocolSpec_then,
      ``Interactive.StageChain.suffixAt_ofFun,
      ``Interactive.StageChain.verifyOn_then,
      ``Interactive.StageChain.outputOn_then,
      ``Interactive.OracleVerifier.append_verifyOn,
      ``Interactive.OracleVerifier.append_outputOn,
      ``Interactive.OracleVerifier.append_append_verifyOn,
      ``Interactive.OracleVerifier.append_append_outputOn,
      ``Interactive.StageChainTests.threeRun_heq] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

#print axioms StageChain.verifyOn_then
#print axioms StageChain.outputOn_then
#print axioms OracleVerifier.append_append_verifyOn
#print axioms OracleVerifier.append_append_outputOn

end Interactive.StageChainTests
