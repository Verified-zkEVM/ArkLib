/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLibTest.Interactive.Oracle.LoggedExecution

/-!
# Oracle execution with a passive verifier

The prover announces a `Bool`, sends a pair oracle, receives a sampled challenge, and sends a
second pair oracle. Only the first coordinate of each pair is observable. The passive decision
reads the input, both sent oracles and the challenge, after every prover effect. The prover makes
its tagged requests as coin queries: the request `tag` is the query `unifSpec.query tag`. A
stateful logger records the requests and distinguishes the exact schedule from reordered or
duplicated execution. The decision makes no request: its reads appear in the decision log of the
logged run.

The composition section checks verdicts, seam effects and rejection of appended oracle verifiers.
It also checks the typing facts that keep oracle messages and later oracles out of a decision's
reach.
-/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec
open Interactive.LoggedExecutionTests (request inputs seven firstInterface pairSend)


namespace Interactive.PassiveExecutionTests

/-- No output oracles. -/
def noOutputs : OracleBundle :=
  OracleBundle.ofIndexed (fun i : PEmpty => i.elim) fun i => i.elim

/-- The output map from any bundle into no oracles. -/
def noOutputMap (In : OracleBundle) : OracleMap In noOutputs where
  f _ i := i.elim
  impl.toFun q := q.1.elim
  law _ q := q.1.elim

/-- A public `Bool`, a pair oracle, a challenge, and a final pair oracle. -/
def protocolSpec : OracleProtocolSpec :=
  .liftBind (.message Bool) (fun _ =>
    .liftBind (.oracle (Nat × Nat) firstInterface) (fun _ =>
      .liftBind (.challenge Nat) (fun _ => pairSend)))

/-- The decision bundle on a path of `protocolSpec`. -/
abbrev pathData (announced : Bool) :=
  pathBundle inputs protocolSpec ⟨announced, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩

/-- The decision reads the first sent oracle, the input and the final sent oracle. It accepts the
latest answer plus the challenge if the challenge is the input plus the first answer and the prover
announced `true`, and decides 0 on `false`. -/
def verifier : OracleVerifier protocolSpec Unit Nat inputs noOutputs where
  verify _ v := by
    rcases v with ⟨announced, ⟨⟩, challenge, ⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp (pathData announced).spec) Nat
    exact OptionT.mk do
      let sent : Nat ← liftM ((pathData announced).spec.query (.inr (.inl ())))
      let old : Nat ← liftM ((pathData announced).spec.query (.inl ⟨(), ()⟩))
      let latest : Nat ← liftM ((pathData announced).spec.query (.inr (.inr (.inl ()))))
      let challenge : Nat := challenge
      pure (if challenge = old + sent then
        some (if show Bool from announced then latest + challenge else 0) else none)
  outputMap _ v := noOutputMap (pathBundle inputs protocolSpec v.path)

/-- The prover announces `true`, requests 1, sends `(11, hidden)`, receives the challenge,
requests 4, sends `(challenge + 1, 99)`, and keeps `(777, hidden)` as private output. -/
def prover (hidden : Nat) : OracleProverStrategy unifSpec protocolSpec (fun _ => Nat × Nat) :=
  pure ⟨true, do
    let _ ← request 1
    pure ⟨(11, hidden), pure fun (challenge : Nat) => do
      let _ ← request 4
      pure ⟨(challenge + 1, 99), pure (777, hidden)⟩⟩⟩

/-- Record each request tag and answer it with itself; answer the only challenge with `draw`. -/
def logger (draw : Nat) : QueryImpl (unifSpec + challengeSpec oracleRoles protocolSpec)
    (StateM (List Nat)) where
  toFun
  | .inl tag => do modify (· ++ [tag]); pure (Fin.last tag)
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inl _⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => pure (draw : Nat)
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inl _⟩⟩⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩⟩, _⟩ => n.elim

/-- Name and answer of each decision log entry on a path of `protocolSpec`. -/
def describe (path : Path protocolSpec) :
    QueryLog (pathBundle inputs protocolSpec path).spec → List (String × Nat) := by
  rcases path with ⟨announced, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
  exact List.map fun
    | ⟨.inl ⟨_, _⟩, a⟩ => ("input", show Nat from a)
    | ⟨.inr (.inl _), a⟩ => ("first", show Nat from a)
    | ⟨.inr (.inr (.inl _)), a⟩ => ("latest", show Nat from a)
    | ⟨.inr (.inr (.inr n)), _⟩ => n.elim

/-- The run under the logger, with the challenge drawn as 18. -/
def observed (hidden : Nat) :=
  (simulateQ (logger 18) (verifier.run () seven (prover hidden))).run []

/-- The verifier's view of the run's transcript, with the verdict. -/
def publicResult (hidden : Nat) : ViewTranscript protocolSpec × Option Nat :=
  (toView protocolSpec (observed hidden).1.1, (observed hidden).1.2.2.map Prod.fst)

-- ExecutionExample 1, restated: the old-layer verifier computes its challenge 7 + 11 by querying.
-- Challenges are sampled, and the sampler draws 18. The decision checks it against the queried
-- input and first message and returns the final message 19 plus 18. For every hidden value.
example (hidden : Nat) : (observed hidden).1.2.2.map Prod.fst = some 37 := rfl

-- ExecutionExample 2, restated: the old-layer schedule interleaves verifier effects between the
-- prover's. The verifier is passive: the history is the prover's requests 1 and 4, each once, for
-- every hidden value. The decision makes no request.
example (hidden : Nat) : (observed hidden).2 = [1, 4] := rfl

-- Companion to ExecutionExample 2: the logged run records the decision's reads after the
-- interaction, in program order: the first sent oracle, the input and the final sent oracle.
example (hidden : Nat) :
    (fun z => describe _ z.1.2) ((simulateQ (logger 18)
      (verifier.runWithLog () seven (prover hidden))).run []) =
      [("first", 11), ("input", 7), ("latest", 19)] := rfl

-- ExecutionExample 3: the private output survives unchanged and differs from the verdict.
example (hidden : Nat) : (observed hidden).1.2.1 = (777, hidden) := rfl

-- ExecutionExample 4, restated: the verifier's view keeps the announced choice and the
-- challenge, and erases both oracle messages.
example (hidden : Nat) : (publicResult hidden).1 = ⟨true, ⟨⟩, (18 : Nat), ⟨⟩, ⟨⟩⟩ := rfl

-- ExecutionExample 5, restated: the same view with the verdict 37.
/-- The view and verdict of the run, for every hidden value. -/
theorem publicResult_eq (hidden : Nat) :
    publicResult hidden = (⟨true, ⟨⟩, (18 : Nat), ⟨⟩, ⟨⟩⟩, some 37) := rfl

-- ExecutionExample 6, restated: the hidden coordinates do not change the view or the verdict.
example (hidden₁ hidden₂ : Nat) : publicResult hidden₁ = publicResult hidden₂ := by
  rw [publicResult_eq, publicResult_eq]

-- ExecutionExample 7, restated: the decision of an oracle node receives a view, whose oracle move
-- is `PUnit`. A decision reading the hidden coordinate of the oracle message does not elaborate.
example : True := by
  fail_if_success
    have _ : OracleVerifier pairSend Unit Nat inputs noOutputs :=
      { verify := fun _ v => by
          rcases v with ⟨message, ⟨⟩⟩
          exact pure (show Nat × Nat from message).2
        outputMap := fun _ v => noOutputMap (pathBundle inputs pairSend v.path) }
  trivial

-- ExecutionExample 8, restated: its positive counterpart reaches the oracle message only through
-- the query interface, which answers the observable coordinate.
example : OracleVerifier pairSend Unit Nat inputs noOutputs where
  verify _ v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp (pathBundle inputs pairSend ⟨⟨⟩, ⟨⟩⟩).spec) Nat
    exact liftM ((pathBundle inputs pairSend ⟨⟨⟩, ⟨⟩⟩).spec.query (.inr (.inl ())))
  outputMap _ v := noOutputMap (pathBundle inputs pairSend v.path)

-- ExecutionExample 10, restated: the old-layer row erases the oracle executor to an ordinary
-- paired run through tree conversions, which are removed. By definition, the oracle verifier's run
-- of these strategies is the paired run against the sampler, followed by the decision. The
-- decision's bundle queries are answered from the input and this run's oracle messages.
example (hidden : Nat) :
    verifier.run () seven (prover hidden) = (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run protocolSpec
        ((prover hidden).simulate
          ⟨fun q => liftM ((unifSpec + challengeSpec oracleRoles protocolSpec).query (.inl q))⟩)
        (sampler oracleRoles protocolSpec (fun c =>
          liftM ((unifSpec + challengeSpec oracleRoles protocolSpec).query (.inr c))))
      let view := toView protocolSpec tr
      let verdict : Option Nat := simulateQ
        ((pathBundle inputs protocolSpec view.path).answer (seven, viewMessages protocolSpec tr))
        (verifier.verify () view).run
      pure ⟨tr, out, verdict.map fun t => (t,
        (verifier.outputMap () view).f (seven, viewMessages protocolSpec tr))⟩) :=
  rfl

run_cmd do
  for hidden in [0, 1000] do
    unless (observed hidden).2 == [1, 4] do
      throwError "the effect schedule is wrong: {(observed hidden).2}"
    unless (observed hidden).1.2.2.map Prod.fst == some 37 do
      throwError "the verdict is wrong"

end Interactive.PassiveExecutionTests

namespace Interactive.PassiveExecutionTests.Append

open Interactive.PassiveExecutionTests

/-! ## Appended oracle verifiers

The prefix sends one pair oracle and samples a challenge; the suffix always sends a second pair
oracle. The challenge preserves the protocol spec and changes the suffix verdict. -/

/-- One pair oracle, then a challenge. -/
def firstProtocolSpec : OracleProtocolSpec :=
  .liftBind (.oracle (Nat × Nat) firstInterface) (fun _ =>
    .liftBind (.challenge Nat) (fun _ => .pure ⟨⟩))

/-- The prefix followed by one more pair oracle. -/
abbrev combined : OracleProtocolSpec := firstProtocolSpec.append (fun _ => pairSend)

/-- The prefix bundle on its only path. -/
abbrev prefixBundle := pathBundle inputs firstProtocolSpec ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩

/-- The suffix bundle on its only path. -/
abbrev suffixBundle := pathBundle inputs pairSend ⟨⟨⟩, ⟨⟩⟩

/-- The prefix decision reads its sent oracle and the input. It passes the sent answer on, or
rejects. Its output map forwards the input. -/
def firstVerifier (proceed : Bool) :
    OracleVerifier firstProtocolSpec Unit Nat inputs inputs where
  verify _ v := by
    rcases v with ⟨⟨⟩, _, ⟨⟩⟩
    change OptionT (OracleComp prefixBundle.spec) Nat
    exact OptionT.mk do
      let sent : Nat ← liftM (prefixBundle.spec.query (.inr (.inl ())))
      let _ ← liftM (prefixBundle.spec.query (.inl ⟨(), ()⟩))
      pure (if proceed then some sent else none)
  outputMap _ _ := OracleMap.fst _ _

/-- The suffix decision reads its sent oracle and adds the prefix value. -/
def secondVerifier :
    OracleVerifier pairSend Nat Nat inputs noOutputs where
  verify mid v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp suffixBundle.spec) Nat
    exact do
      let latest : Nat ← liftM (suffixBundle.spec.query (.inr (.inl ())))
      pure (latest + mid)
  outputMap _ v := noOutputMap (pathBundle inputs pairSend v.path)

/-- The composite output map is the suffix output map after `suffixRoute`. -/
def compatible (proceed : Bool) :
    OracleVerifier.OutputCompatibility (firstVerifier proceed) (fun _ => secondVerifier) where
  outputMap stmt v :=
    (secondVerifier.outputMap 0
      (Generic.Transcript.split firstProtocolSpec (fun _ => pairSend) v).2).comp
      (OracleVerifier.suffixRoute (firstVerifier proceed) stmt v)
  agrees _ _ _ _ _ := rfl

/-- The composed oracle verifier. -/
def verifier (proceed : Bool) :=
  (firstVerifier proceed).append (fun _ => secondVerifier) (compatible proceed)

/-- The prefix prover requests 10, sends `(11, hidden)`, receives the challenge, requests 14, and
passes on the challenge and `hidden` plus the answer. -/
def firstProver (hidden : Nat) :
    OracleProverStrategy unifSpec firstProtocolSpec (fun _ => Nat × Nat) := do
  let _ ← request 10
  pure ⟨(11, hidden), pure fun (challenge : Nat) => do
    let response ← request 14
    pure (challenge, hidden + response.val)⟩

/-- The suffix prover requests 15 and sends `(challenge + 1, memory)`, keeping `memory`. -/
def secondProver (mid : Nat × Nat) : OracleProverStrategy unifSpec pairSend (fun _ => Nat) := do
  let _ ← request 15
  pure ⟨(mid.1 + 1, mid.2), pure mid.2⟩

/-- The whole prover, built by `Generic.ProverStrategy.append`. -/
def prover (hidden : Nat) : OracleProverStrategy unifSpec combined (fun _ => Nat) :=
  Generic.ProverStrategy.append (firstProver hidden) (fun _ mid => pure (secondProver mid))

/-- Record each request tag and answer it with itself; answer the only challenge with `draw`. -/
def logger (draw : Nat) : QueryImpl (unifSpec + challengeSpec oracleRoles combined)
    (StateM (List Nat)) where
  toFun
  | .inl tag => do modify (· ++ [tag]); pure (Fin.last tag)
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inl _⟩, _⟩ => pure (draw : Nat)
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- The composed run under the logger, with the challenge drawn as `draw`. -/
def observed (proceed : Bool) (draw hidden : Nat) :=
  (simulateQ (logger draw) ((verifier proceed).run () seven (prover hidden))).run []

/-- The path, the verdict, the private output and the history of one run. -/
def summary (proceed : Bool) (draw hidden : Nat) :
    Path combined × Option Nat × Nat × List Nat :=
  let z := observed proceed draw hidden
  (Generic.Transcript.path z.1.1, z.1.2.2.map Prod.fst, z.1.2.1, z.2)

/-- Name and answer of each entry of the composed decision log. -/
def describe (path : Path combined) :
    QueryLog (pathBundle inputs combined path).spec → List (String × Nat) := by
  rcases path with ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩
  exact List.map fun
    | ⟨.inl ⟨_, _⟩, a⟩ => ("input", show Nat from a)
    | ⟨.inr (.inl _), a⟩ => ("sent", show Nat from a)
    | ⟨.inr (.inr (.inl _)), a⟩ => ("latest", show Nat from a)
    | ⟨.inr (.inr (.inr n)), _⟩ => n.elim

/-- The composed decision log of the logged run, with the challenge drawn as `draw`. -/
def decisionLog (proceed : Bool) (draw hidden : Nat) : List (String × Nat) :=
  (fun z => describe _ z.1.2) ((simulateQ (logger draw)
    ((verifier proceed).runWithLog () seven (prover hidden))).run [])

-- ExecutionExample 19, restated: the old-layer prefix ends with an `Option Nat` challenge that
-- selects the suffix protocol spec. Here the prefix challenge preserves the protocol spec, and the
-- suffix always sends its oracle. The suffix decision returns its latest answer plus the prefix
-- value 11. With the challenge drawn as 18, the verdict is `19 + 11 = 30` for every hidden value.
-- The history is the prover's requests; the decisions make none. The private output keeps the
-- answer 14 to the request made after the challenge.
example (hidden : Nat) :
    summary true 18 hidden =
      (⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, some 30, hidden + 14, [10, 14, 15]) := by
  unfold summary observed verifier
  rw [OracleVerifier.run_append]
  rfl

-- Companion to ExecutionExample 19: for every challenge the path is the same. The verdict,
-- carried by the prover's second message, changes with the challenge.
example (draw hidden : Nat) :
    summary true draw hidden =
      (⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, some (draw + 1 + 11), hidden + 14, [10, 14, 15]) := by
  unfold summary observed verifier
  rw [OracleVerifier.run_append]
  rfl

-- Companion to ExecutionExample 19: the composed decision log has the prefix decision's reads of
-- its sent oracle and the input, then the suffix decision's read of its own sent oracle.
example (draw hidden : Nat) :
    decisionLog true draw hidden = [("sent", 11), ("input", 7), ("latest", draw + 1)] := by
  kernel_rfl

-- ExecutionExample 22 to 24, restated: the old-layer abort comes from an `Option` challenge that
-- selects a branch without a second send. Here the prefix decision rejects at the end with verdict
-- `none`. Because the protocol spec is fixed, the suffix interaction still runs (request 15).
-- Because decisions are passive, they make no request. The rejecting prefix decision keeps its two
-- reads in the decision log, and the skipped suffix decision adds none. The private output keeps
-- the answer 14. Stated for every draw and hidden value.
example (draw hidden : Nat) :
    summary false draw hidden =
      (⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, none, hidden + 14, [10, 14, 15]) := by
  unfold summary observed verifier
  rw [OracleVerifier.run_append]
  rfl

example (draw hidden : Nat) :
    decisionLog false draw hidden = [("sent", 11), ("input", 7)] := by
  kernel_rfl

-- ExecutionExample 9, restated: the old-layer row checks that a verifier node before the second
-- send cannot query the second oracle. A decision's own path fixes its bundle. The composed
-- decision can name the second sent oracle, and the prefix decision cannot.
example : OracleComp (pathBundle inputs combined ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩).spec Nat :=
  liftM ((pathBundle inputs combined ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩).spec.query (.inr (.inr (.inl ()))))

example : True := by
  fail_if_success
    have _ : OracleComp prefixBundle.spec Nat :=
      liftM (prefixBundle.spec.query (.inr (.inr (.inl ()))))
  trivial

/-! ### A sampled first suffix move follows the prefix and precedes the prover response -/

/-- The prefix sends a public `Unit`. -/
def firstPublic : OracleProtocolSpec :=
  .liftBind (.message Unit) (fun _ => .pure ⟨⟩)

/-- The suffix samples one challenge. -/
def secondPublic : OracleProtocolSpec :=
  .liftBind (.challenge Nat) (fun _ => .pure ⟨⟩)

/-- The public prefix followed by the sampled suffix. -/
abbrev combinedPublic : OracleProtocolSpec := firstPublic.append (fun _ => secondPublic)

/-- The prefix decision decides 9. -/
def firstPublicVerifier :
    OracleVerifier firstPublic Unit Nat inputs inputs where
  verify _ _ := pure 9
  outputMap _ _ := OracleMap.fst _ _

/-- The suffix decision reads the forwarded input and accepts the sampled challenge if it is that
input plus the prefix value. -/
def secondPublicVerifier :
    OracleVerifier secondPublic Nat Nat inputs noOutputs where
  verify mid v := OptionT.mk do
    let answer : Nat ← liftM ((pathBundle inputs secondPublic v.path).spec.query
      (.inl ⟨(), ()⟩))
    let challenge : Nat := v.1
    pure (if challenge = answer + mid then some challenge else none)
  outputMap _ v := noOutputMap (pathBundle inputs secondPublic v.path)

/-- The composite output map is the suffix output map after `suffixRoute`. -/
def publicCompatible :
    OracleVerifier.OutputCompatibility firstPublicVerifier (fun _ => secondPublicVerifier) where
  outputMap stmt v :=
    (secondPublicVerifier.outputMap 0
      (Generic.Transcript.split firstPublic (fun _ => secondPublic) v).2).comp
      (OracleVerifier.suffixRoute firstPublicVerifier stmt v)
  agrees _ _ _ _ _ := rfl

/-- The composed oracle verifier. -/
def publicVerifier :=
  firstPublicVerifier.append (fun _ => secondPublicVerifier) publicCompatible

/-- The prefix prover requests 48, sends `()` and keeps `hidden`. -/
def firstPublicProver (hidden : Nat) :
    OracleProverStrategy unifSpec firstPublic (fun _ => Nat) := do
  let _ ← request 48
  pure ⟨(), pure hidden⟩

/-- After the challenge the suffix prover requests 51 and keeps `memory + challenge + response`. -/
def secondPublicProver (memory : Nat) :
    OracleProverStrategy unifSpec secondPublic (fun _ => Nat) :=
  pure fun (challenge : Nat) => do
    let response ← request 51
    pure (memory + challenge + response.val)

/-- The whole prover, built by `Generic.ProverStrategy.append`. -/
def publicProver (hidden : Nat) : OracleProverStrategy unifSpec combinedPublic (fun _ => Nat) :=
  Generic.ProverStrategy.append (firstPublicProver hidden)
    (fun _ memory => pure (secondPublicProver memory))

/-- Record each request tag; record the challenge draw as its value. -/
def publicLogger (draw : Nat) : QueryImpl (unifSpec + challengeSpec oracleRoles combinedPublic)
    (StateM (List Nat)) where
  toFun
  | .inl tag => do modify (· ++ [tag]); pure (Fin.last tag)
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inl _⟩, _⟩ => do modify (· ++ [draw]); pure (draw : Nat)
  | .inr ⟨.inr ⟨_, .inr ⟨_, n⟩⟩, _⟩ => n.elim

/-- The input data: the single slot holds 50. -/
def fifty : ∀ _ : Unit, Nat := fun _ => 50

/-- The composed run on the input 50 under the logger, with the challenge drawn as 59. -/
def observedPublic (hidden : Nat) :=
  (simulateQ (publicLogger 59) (publicVerifier.run () fifty (publicProver hidden))).run []

-- ExecutionExample 28, restated: the old-layer suffix verifier computes its challenge from an
-- oracle answer at the seam. Here the challenge is sampled. The draw, logged as its value 59,
-- follows the prover's request 48 and precedes its request 51. The decisions make no request, for
-- every hidden value.
example (hidden : Nat) : (observedPublic hidden).2 = [48, 59, 51] := by
  unfold observedPublic publicVerifier
  rw [OracleVerifier.run_append]
  rfl

-- ExecutionExample 29, restated: the prover's response sees the sampled challenge 59.
example (hidden : Nat) : (observedPublic hidden).1.2.1 = hidden + 59 + 51 := by
  unfold observedPublic publicVerifier
  rw [OracleVerifier.run_append]
  rfl

-- ExecutionExample 30, restated: the suffix decision reads the challenge from its view and checks
-- it against the forwarded input 50 plus the prefix value 9.
example (hidden : Nat) : (observedPublic hidden).1.2.2.map Prod.fst = some 59 := by
  unfold observedPublic publicVerifier
  rw [OracleVerifier.run_append]
  rfl

end Interactive.PassiveExecutionTests.Append

-- ExecutionExample 16 and 18: the oracle execution and composition lemmas stay axiom-clean.
run_cmd do
  for decl in [``Interactive.OracleVerifier.run, ``Interactive.Reduction.run,
      ``Interactive.OracleVerifier.run_append, ``Interactive.run_splitSampler,
      ``Interactive.run_appendSampler] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
