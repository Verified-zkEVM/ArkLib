/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.Routing
import ArkLibTest.Interactive.Oracle.OutputClosing

/-!
# Heterogeneous composed oracle execution

The intermediate statement is `Bool`, the final statement is `Nat`, and the final oracle answers
`Bool` rather than `Nat`. The prefix has no interaction nodes; its decision reads the input
oracle, and its output map exports the input plus 11. The suffix starts with a prover `Bool`
message that selects a `Nat` or a `Bool` second message. The suffix decision reads the exported
oracle; the final output map exports its parity. The provers run over `unifSpec` and tag each
request. A stateful logger records the tags, so it detects reordered, duplicated or skipped
requests. The decisions make no requests; the decision log of `runWithLog` records their reads.
-/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp
open Interactive.LoggedExecutionTests (request inputs)
open Interactive.DependentRoutingTests (done)


namespace Interactive.HeterogeneousAppendTests

/-- A distinct scalar Boolean oracle. -/
def booleans : OracleBundle :=
  OracleBundle.ofIndexed (fun _ : Unit => Bool) fun _ => OracleInterface.instDefault

/-- Export the scalar input plus 11, next to any message bundle. -/
def addEleven (messages : OracleBundle) :
    OracleMap (OracleBundle.sum inputs messages) inputs where
  f x _ := (show Nat from x.1 ()) + 11
  impl.toFun _ := do
    let old : Nat ← liftM ((OracleBundle.sum inputs messages).spec.query (.inl ⟨(), ()⟩))
    pure (old + 11)
  law _ _ := by
    simp only [simulateQ_bind]
    rfl

/-- Export the parity of the scalar input, next to any message bundle. -/
def isEven (messages : OracleBundle) :
    OracleMap (OracleBundle.sum inputs messages) booleans where
  f x _ := (show Nat from x.1 ()) % 2 == 0
  impl.toFun _ := do
    let value : Nat ← liftM ((OracleBundle.sum inputs messages).spec.query (.inl ⟨(), ()⟩))
    pure (value % 2 == 0)
  law _ _ := by
    simp only [simulateQ_bind]
    rfl

/-- The prefix decision reads the input and decides its parity, or rejects. -/
def firstVerifier (accept : Bool) :
    OracleVerifier done Unit Bool inputs inputs where
  verify _ v := OptionT.mk do
    let old : Nat ← liftM ((pathBundle inputs done v.path).spec.query (.inl ⟨(), ()⟩))
    pure (if accept then some (old % 2 == 0) else none)
  outputMap _ v := addEleven (oracleMessageBundle done v.path)

/-- The second message type depends on the first message. -/
def branchNext : Bool → OracleProtocolSpec
  | true => .liftBind (.message Nat) (fun _ => .pure ⟨⟩)
  | false => .liftBind (.message Bool) (fun _ => .pure ⟨⟩)

/-- A true choice sends a natural number; a false choice sends a Boolean. -/
def branchProtocolSpec : OracleProtocolSpec :=
  .liftBind (.message Bool) branchNext

/-- The numeric value of the second message on either branch. -/
def messageValue : Path branchProtocolSpec → Nat
  | ⟨true, m, ⟨⟩⟩ => show Nat from m
  | ⟨false, b, ⟨⟩⟩ => if show Bool from b then 100 else 200

/-- The suffix decision reads the exported oracle and adds the message value. -/
def secondVerifier :
    OracleVerifier branchProtocolSpec Bool Nat inputs booleans where
  verify _ v := do
    let value : Nat ← liftM ((pathBundle inputs branchProtocolSpec v.path).spec.query
      (.inl ⟨(), ()⟩))
    pure (messageValue v.path + value)
  outputMap _ v := isEven (oracleMessageBundle branchProtocolSpec v.path)

/-- The interaction-free prefix followed by the branching suffix. -/
abbrev composedProtocolSpec : OracleProtocolSpec := done.append (fun _ => branchProtocolSpec)

/-- The suffix output map ignores the intermediate statement. -/
def compatible (accept : Bool) :
    OracleVerifier.OutputCompatibility (firstVerifier accept) (fun _ => secondVerifier) where
  outputMap stmt v :=
    (secondVerifier.outputMap false
      (Generic.Transcript.split done (fun _ => branchProtocolSpec) v).2).comp
      (OracleVerifier.suffixRoute (firstVerifier accept) stmt v)
  agrees _ _ _ _ _ := rfl

/-- The composed oracle verifier. -/
def composed (accept : Bool) :=
  (firstVerifier accept).append (fun _ => secondVerifier) (compatible accept)

/-- The prefix prover requests 0, and passes on `hidden + 1` and its branch choice. -/
def firstProver (choice : Bool) (hidden : Nat) :
    OracleProverStrategy unifSpec done (fun _ => Nat × Bool) := do
  let _ ← request 0
  pure (hidden + 1, choice)

/-- The suffix prover sends its choice, then a message of the chosen type. It carries its hidden
input through either branch, as private output distinct from the verifier's statement. -/
def secondProver : (choice : Bool) → (hidden : Nat) →
    OracleProverStrategy unifSpec branchProtocolSpec (fun _ => Nat × Nat)
  | true, memory => pure ⟨true, (pure ⟨memory, pure (memory, memory + 1)⟩ :
      OracleProverStrategy unifSpec (branchNext true) (fun _ => Nat × Nat))⟩
  | false, memory => pure ⟨false, (pure ⟨decide (memory > 0), pure (memory, memory + 1)⟩ :
      OracleProverStrategy unifSpec (branchNext false) (fun _ => Nat × Nat))⟩

/-- The seam requests 2, then hands over the suffix prover. -/
def seam (mid : Nat × Bool) :
    OracleComp unifSpec (OracleProverStrategy unifSpec branchProtocolSpec (fun _ => Nat × Nat)) :=
      do
  let _ ← request 2
  pure (secondProver mid.2 mid.1)

/-- The whole prover with an explicit branch choice. -/
def proverWith (choice : Bool) (hidden : Nat) :
    OracleProverStrategy unifSpec composedProtocolSpec (fun _ => Nat × Nat) :=
  Generic.ProverStrategy.append (firstProver choice hidden) (fun _ mid => seam mid)

/-- The honest prover knows the input and chooses the branch by its parity. -/
def prover (answer hidden : Nat) := proverWith (answer % 2 == 0) hidden

/-- The composed protocol has only message nodes. -/
theorem noChallenge : ChallengeNode oracleRoles composedProtocolSpec → False := by
  rintro ⟨n, h⟩
  rcases n with _ | ⟨b, n⟩
  · exact nomatch h
  · cases b <;> rcases n with _ | ⟨_, n⟩
    all_goals exact nomatch h

/-- Record each request tag and answer it with itself. -/
def logger :
    QueryImpl (unifSpec + challengeSpec oracleRoles composedProtocolSpec) (StateM (List Nat)) where
  toFun
  | .inl tag => do modify (· ++ [tag]); pure (Fin.last tag)
  | .inr c => (noChallenge c).elim

/-- The final statement with the final oracle's answer, the private output, and the history. -/
def summaryWith (choice accept : Bool) (answer hidden : Nat) :
    Option (Nat × Bool) × (Nat × Nat) × List Nat :=
  let z := (simulateQ logger ((composed accept).run () (fun _ => answer)
    (proverWith choice hidden))).run []
  (z.1.2.2.map (fun r => (r.1, r.2 ())), z.1.2.1, z.2)

/-- The summary of the honest prover's run. -/
def summary (accept : Bool) (answer hidden : Nat) :=
  summaryWith (answer % 2 == 0) accept answer hidden

/-- The number of reads in the composed decision log of a logged run. -/
def decisionReads (choice accept : Bool) (answer hidden : Nat) : Nat :=
  ((simulateQ logger ((composed accept).runWithLog () (fun _ => answer)
    (proverWith choice hidden))).run []).1.2.length

-- CompositionExample 1, the first stage on its own. The prefix verifier's run against the prefix
-- prover is the prover's request 0; the decision makes no request. The statement is the input's
-- parity, and the output data is the input plus 11. Stated for every verdict, input, choice and
-- hidden value.
example (accept choice : Bool) (answer hidden : Nat) :
    (firstVerifier accept).run () (fun _ => answer) (firstProver choice hidden) = (do
      let _ ← liftM ((unifSpec + challengeSpec oracleRoles done).query (.inl 0))
      pure ⟨⟨⟩, (hidden + 1, choice),
        if accept then some (answer % 2 == 0, fun _ => answer + 11) else none⟩) := by
  cases accept <;> rfl

-- CompositionExample 2, the second stage on its own, on both message types. The old-layer stage's
-- setup event 2 is the seam action, here the suffix prover's first request. The prover's `Bool`
-- message chooses the branch. The decision makes no request. Stated for every input statement,
-- exported value and hidden value.
example (mid : Bool) (value hidden : Nat) :
    secondVerifier.run mid (fun _ => value) (Strategy.joinSlot (seam (hidden, true))) = (do
      let _ ← liftM ((unifSpec + challengeSpec oracleRoles branchProtocolSpec).query (.inl 2))
      pure ⟨⟨true, hidden, ⟨⟩⟩, (hidden, hidden + 1),
        some (hidden + value, fun _ => value % 2 == 0)⟩) := rfl

example (mid : Bool) (value hidden : Nat) :
    secondVerifier.run mid (fun _ => value) (Strategy.joinSlot (seam (hidden, false))) = (do
      let _ ← liftM ((unifSpec + challengeSpec oracleRoles branchProtocolSpec).query (.inl 2))
      pure ⟨⟨false, decide (hidden > 0), ⟨⟩⟩, (hidden, hidden + 1),
        some ((if decide (hidden > 0) then 100 else 200) + value, fun _ => value % 2 == 0)⟩) :=
  rfl

-- CompositionExample 3 to 5: the same two stages as a chain are `StageChainTests.twoStages`,
-- whose run is this binary composition (`StageChain.run_cons`). Both run both interactions, then
-- the prefix decision, then the suffix decision only after prefix acceptance. This is
-- `OracleVerifier.run_append` at this fixture and the ordinary whole prover.
example (accept : Bool) (answer hidden : Nat) :=
  OracleVerifier.run_append (firstVerifier accept) (fun _ => secondVerifier) (compatible accept) ()
    (fun _ => answer) (prover answer hidden)

-- CompositionExample 6 to 13 are also ported for the stage chain in `StageChainTests`, with a third
-- stage. Here, the same rows for the binary composition. CompositionExample 6: the normal form of
-- the accepted run, for every branch choice, input and hidden value. The history is `[0, 2]`: the
-- prover's requests. Both decisions are passive and make no request.
/-- The accepted run for every branch choice, input and hidden value. -/
theorem summaryWith_true (choice : Bool) (answer hidden : Nat) :
    summaryWith choice true answer hidden =
      (some ((if choice then hidden + 1 else 100) +
          (answer + 11), (answer + 11) % 2 == 0),
        (hidden + 1, hidden + 1 + 1), [0, 2]) := by
  unfold summaryWith composed
  rw [OracleVerifier.run_append]
  cases choice <;> rfl

/-- The accepted run of the honest prover, for every input and hidden value. -/
theorem summary_true (answer hidden : Nat) :
    summary true answer hidden =
      (some ((if answer % 2 == 0 then hidden + 1 else 100) + (answer + 11),
          (answer + 11) % 2 == 0),
        (hidden + 1, hidden + 1 + 1), [0, 2]) :=
  summaryWith_true _ answer hidden

-- CompositionExample 7, restated: every request runs exactly once, in the order `[0, 2]`.
example : (summary true 7 40).2.2 = [0, 2] := by rw [summary_true]

-- Companion to CompositionExample 7: the accepted run's decision log has two reads, one by each
-- decision. Stated for every branch choice, input and hidden value.
example (choice : Bool) (answer hidden : Nat) : decisionReads choice true answer hidden = 2 := by
  unfold decisionReads composed
  cases choice <;> rfl

-- CompositionExample 8: the odd input selects the `Bool` branch; the exported oracle answers
-- 7 + 11.
example : (summary true 7 40).1.map Prod.fst = some 118 := by
  rw [summary_true]
  rfl

-- CompositionExample 9: the even input selects the `Nat` branch; the exported oracle answers
-- 20 + 11.
example : (summary true 20 40).1.map Prod.fst = some 72 := by
  rw [summary_true]
  rfl

-- CompositionExample 10, restated: the final Boolean oracle is the parity of the exported
-- behavior, materialized by the composite output map from the same run.
example : (summary true 7 40).1.map Prod.snd = some true := by
  rw [summary_true]
  rfl

-- CompositionExample 11: changing the input changes the final oracle.
example : (summary true 20 40).1.map Prod.snd = some false := by
  rw [summary_true]
  rfl

-- CompositionExample 12, restated: the private outputs cross the handoff through the prover's
-- leaf memory, distinct from the public statements.
example : (summary true 7 40).2.1 = (41, 42) := by
  rw [summary_true]

-- CompositionExample 13, restated for the binary composition: a rejecting prefix decision yields
-- no claim. The suffix interaction and its seam request 2 still run, because the composition
-- decides after the whole interaction. Stated for every branch choice, input and hidden value.
example (choice : Bool) (answer hidden : Nat) :
    summaryWith choice false answer hidden = (none, (hidden + 1, hidden + 1 + 1), [0, 2]) := by
  unfold summaryWith composed
  rw [OracleVerifier.run_append]
  cases choice <;> rfl

-- Companion to CompositionExample 13: the rejecting prefix decision skips the suffix decision, so
-- the decision log has only the prefix decision's read.
example (choice : Bool) (answer hidden : Nat) :
    decisionReads choice false answer hidden = 1 := by
  unfold decisionReads composed
  cases choice <;> rfl

-- CompositionExample 14, restated: the old-layer lower adapter keeps the oracle output and the
-- hidden prover output of an oracle message. Here the oracle verifier's run of the one-send
-- fixture keeps both: output data 18 and private output `hidden`, for every hidden value.
example (hidden : Nat) :
    ((OutputClosingTests.observed true [] 11 hidden).1.2.2.map (fun r => r.2 ()),
      (OutputClosingTests.observed true [] 11 hidden).1.2.1) = (some 18, hidden) := rfl

run_cmd do
  for hidden in [0, 40] do
    unless summary true 7 hidden ==
        (some (100 + 18, true), (hidden + 1, hidden + 2), [0, 2]) do
      throwError "the accepted odd-input run is wrong: {summary true 7 hidden}"
    unless summary true 20 hidden ==
        (some (hidden + 1 + 31, false), (hidden + 1, hidden + 2), [0, 2]) do
      throwError "the accepted even-input run is wrong: {summary true 20 hidden}"
    unless summary false 7 hidden == (none, (hidden + 1, hidden + 2), [0, 2]) do
      throwError "the rejected run is wrong: {summary false 7 hidden}"

end Interactive.HeterogeneousAppendTests
