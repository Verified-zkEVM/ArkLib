/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLibTest.Interactive.Oracle.LoggedExecution

/-!
# Closing the verifier's output with the same run's data

The prover sends one pair oracle whose interface exposes only the first coordinate, and keeps the
second coordinate as private output. The passive decision reads the sent oracle by query. The
output data is the input plus the sent coordinate, materialized from the input and the oracle
messages of the same run. A stateful logger exposes the exact order of the prover's requests,
which it makes as coin queries: the request `tag` is the query `unifSpec.query tag`.
-/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp
open Interactive.LoggedExecutionTests (inputs exported seven pairSend pairBundle closeMap)

namespace Interactive.OutputClosingTests

/-- The decision reads the sent oracle and accepts with it or rejects. -/
def verifier (accept : Bool) : OracleVerifier pairSend Unit Nat inputs exported where
  verify _ v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp pairBundle.spec) Nat
    exact OptionT.mk do
      let sent : Nat ← liftM (pairBundle.spec.query (.inr (.inl ())))
      pure (if accept then some sent else none)
  outputMap _ v := by
    rcases v with ⟨⟨⟩, ⟨⟩⟩
    exact closeMap

/-- The prover makes the `setup` requests and request 0, sends `(message, hidden)`, and keeps
`hidden` as private output. -/
def prover (setup : List Nat) (message hidden : Nat) :
    OracleProverStrategy unifSpec pairSend (fun _ => Nat) := do
  for t in setup ++ [0] do let _ ← liftM (unifSpec.query t)
  pure ⟨(message, hidden), pure hidden⟩

/-- Log each request tag without assuming effect commutativity; `pairSend` has no challenges. -/
def logger : QueryImpl (unifSpec + challengeSpec oracleRoles pairSend) (StateM (List Nat)) where
  toFun
  | .inl tag => do modify (· ++ [tag]); pure (Fin.last tag)
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, n⟩, _⟩ => n.elim

/-- The run under the logger. -/
def observed (accept : Bool) (setup : List Nat) (message hidden : Nat) :=
  (simulateQ logger ((verifier accept).run () seven (prover setup message hidden))).run []

/-- Private output, the claim with its output data, and the request history of one run. -/
def summary (accept : Bool) (setup : List Nat) (message hidden : Nat) :
    Nat × Option (Nat × Nat) × List Nat :=
  let z := observed accept setup message hidden
  (z.1.2.1, z.1.2.2.map (fun r => (r.1, r.2 ())), z.2)

-- CoreRunExample 1, restated: the decision only reads its oracles, so it makes no request. For
-- every hidden value the history is the prover's request `[0]`, once.
example (hidden : Nat) : (summary true [] 11 hidden).2.2 = [0] := rfl

-- CoreRunExample 2: the hidden coordinate is the private prover output, for every hidden value.
example (hidden : Nat) : (summary true [] 11 hidden).1 = hidden := rfl

-- CoreRunExample 3, restated: the accepted statement is the queried first coordinate 11.
example (hidden : Nat) : (summary true [] 11 hidden).2.1.map Prod.fst = some 11 := rfl

-- CoreRunExample 4, restated: the output data is the input 7 plus the sent 11, materialized from
-- this run's input and oracle messages.
example (hidden : Nat) : (summary true [] 11 hidden).2.1.map Prod.snd = some 18 := rfl

-- CoreRunExample 5, restated: a different run closes with its own message 19.
example (hidden : Nat) : (summary true [] 19 hidden).2.1.map Prod.snd = some 26 := rfl

-- The complete summary of the accepted run, for every message and hidden value.
example (message hidden : Nat) :
    summary true [] message hidden = (hidden, some (message, 7 + message), [0]) := rfl

-- CoreRunExample 6: a rejecting decision yields no claim, for every message and hidden value.
example (message hidden : Nat) : (observed false [] message hidden).1.2.2 = none := rfl

-- CoreRunExample 7, restated: the old-layer setup runs before the strategies. Here it is the
-- prover's first effect. Setup request 3 runs once, before the same request and send, and the
-- outcome is the same as without setup.
example (accept : Bool) (message hidden : Nat) :
    observed accept [3] message hidden =
      ((observed accept [] message hidden).1, [3, 0]) := by
  cases accept <;> rfl

run_cmd do
  for hidden in [0, 5] do
    unless summary true [3] 11 hidden == (hidden, some (11, 18), [3, 0]) do
      throwError "the accepted run with setup is wrong: {summary true [3] 11 hidden}"
    unless summary false [] 19 hidden == (hidden, none, [0]) do
      throwError "the rejected run is wrong: {summary false [] 19 hidden}"

end Interactive.OutputClosingTests
