/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Oracle.Verifier
import ArkLibTest.Interactive.Oracle.LoggedExecution

/-! One run of a public message, a challenge and a hidden oracle send. The full transcript of the
run keeps the hidden oracle message. The oracle message family returns it, and the verifier view
erases it. A rejecting decision returns an explicit `none` that keeps the transcript, the private
output and the history of the prover's requests. The prover makes its tagged requests as coin
queries: the request `tag` is the query `unifSpec.query tag`. -/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp

namespace Interactive.HiddenSendRunTests

/-- No input oracles. -/
def noInputs : OracleBundle :=
  OracleBundle.ofIndexed (fun i : PEmpty => PEmpty.elim i) fun i => i.elim

/-- The empty input data. -/
def noData : ∀ i : PEmpty, PEmpty.elim i := fun i => i.elim

/-- The prover sends a public bit, receives a challenge bit, then sends a hidden scalar. -/
def phased : OracleProtocolSpec :=
  .liftBind (.message Bool) (fun _ => .liftBind (.challenge Bool) (fun _ =>
    .liftBind (.oracle Nat OracleInterface.instDefault) (fun _ => .pure ⟨⟩)))

/-- The prover requests 9, 9 and 1, sends `true`, requests 4, receives the challenge, requests 5,
then sends `payload` and keeps `hidden` as private output. -/
def prover (payload hidden : Nat) : OracleProverStrategy unifSpec phased (fun _ => Nat) := do
  for t in [9, 9, 1] do let _ ← liftM (unifSpec.query t)
  pure ⟨true, do
    let _ ← liftM (unifSpec.query 4)
    pure fun _ => do
      let _ ← liftM (unifSpec.query 5)
      pure ⟨payload, pure hidden⟩⟩

/-- The decision reads the sent oracle, then accepts with the sent value or rejects. -/
def verifier (accept : Bool) :
    OracleVerifier phased Unit Nat noInputs noInputs where
  verify _ v := by
    rcases v with ⟨b, _, ⟨⟩, ⟨⟩⟩
    change OptionT (OracleComp (pathBundle noInputs phased ⟨b, ⟨⟩, ⟨⟩, ⟨⟩⟩).spec) Nat
    exact OptionT.mk do
      let sent : Nat ← pathLift noInputs (protocol := phased) ⟨b, ⟨⟩, ⟨⟩, ⟨⟩⟩ (.inl ())
      pure (if accept then some sent else none)
  outputMap _ _ :=
    { f := fun _ i => i.elim
      impl := ⟨fun q => q.1.elim⟩
      law := fun _ q => q.1.elim }

/-- Record each request tag, answer it with itself, and answer the challenge with `bit`. -/
def logger (bit : Bool) :
    QueryImpl (unifSpec + challengeSpec oracleRoles phased) (StateM (List Nat)) where
  toFun
  | .inl n => do modify (· ++ [n]); pure (Fin.last n)
  | .inr ⟨.inl _, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inl _⟩, _⟩ => pure bit
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, h⟩ => nomatch h
  | .inr ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩ => n.elim

/-- Full transcript, private output, verdict and request history of one run. All indices and data
lie in `Type`. -/
def summary (accept : Bool) (payload hidden : Nat) (bit : Bool) :
    OracleTranscript phased × Nat × Option Nat × List Nat :=
  let z := (simulateQ (logger bit) ((verifier accept).run () noData
    (prover payload hidden))).run []
  (z.1.1, z.1.2.1, z.1.2.2.map Prod.fst, z.2)

-- PhasedRun 4: for every oracle message `payload`, private output and challenge, the run's full
-- transcript is `⟨true, bit, payload⟩`. Its `oracleMessages` returns `payload`, and its
-- verifier view erases it. The decision reads the oracle message and accepts with it.
example (payload hidden : Nat) (bit : Bool) : summary true payload hidden bit =
    (⟨true, bit, payload, ⟨⟩⟩, hidden, some payload, [9, 9, 1, 4, 5]) := rfl

example (payload : Nat) (bit : Bool) :
    (oracleMessages phased ⟨true, bit, payload, ⟨⟩⟩).1 = payload := rfl

example (payload : Nat) (bit : Bool) :
    toView phased ⟨true, bit, payload, ⟨⟩⟩ = ⟨true, bit, ⟨⟩, ⟨⟩⟩ := rfl

-- PhasedRun 6: the passive decision returns `none`, the final rejection. For every oracle
-- message, private output and challenge, the run keeps the transcript, the private output and the
-- full request history.
example (payload hidden : Nat) (bit : Bool) : summary false payload hidden bit =
    (⟨true, bit, payload, ⟨⟩⟩, hidden, none, [9, 9, 1, 4, 5]) := rfl

end Interactive.HiddenSendRunTests
