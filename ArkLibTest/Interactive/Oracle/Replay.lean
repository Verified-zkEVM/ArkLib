/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Quang Dao
-/

import ArkLib.Interactive.Oracle.Replay
import ArkLib.Interactive.Security.Adaptive
import ArkLib.Interactive.Security.Implications.RandomInput
import ArkLibTest.Interactive.LiftContext
import ArkLibTest.Interactive.Security

/-!
# Adaptive replay on two oracle messages

The verifier reads the first word at the challenge, reads the second at the resulting bit and
repeats the first read. The examples distinguish an incomplete replay from a rejection and test
the check on surplus answers from [ChiesaYogev2024, §24]. Runtime checks use the counter
and function oracles from the security tests to track the prover state across a challenge
and across input selection. We also specialize bounded adaptive soundness to the even-number
verifier.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

namespace Interactive.ReplayTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped ENNReal

/-- A Boolean challenge separates two words indexed by bits. -/
abbrev protocol : OracleProtocolSpec :=
  .oracle (Bool → Bool) OracleInterface.instFunction
    (.challenge Bool (.oracle (Bool → Bool) OracleInterface.instFunction .done))

/-- Read the first word twice and require the bit selected in the second word to be set.
Returning the first bit makes the selected branch visible. -/
def verifier : OracleVerifier protocol Unit Bool .empty .empty where
  verify _ view := match view with
    | ⟨(), ⟨challenge, ⟨(), ⟨⟩⟩⟩⟩ =>
      let spec := (pathBundle .empty protocol ⟨(), ⟨(), ⟨(), ⟨⟩⟩⟩⟩).spec
      OptionT.mk do
        let first ← (liftM (spec.query (.inr (.inl challenge))) : OracleComp spec Bool)
        let second ← (liftM (spec.query (.inr (.inr (.inl first)))) : OracleComp spec Bool)
        let again ← (liftM (spec.query (.inr (.inl challenge))) : OracleComp spec Bool)
        return if first == again && second then some first else none
  outputMap _ _ := OracleMap.toEmpty _

/-- Fix the challenge to isolate the dependence on the answer to the first read. -/
abbrev view : ViewTranscript protocol := ⟨(), ⟨false, ⟨(), ⟨⟩⟩⟩⟩

/-- Supply the first bit and independently choose which entries of the second word to open. -/
def answers (first : Bool) (left right : Option Bool) :
    QueryImpl (oracleMessageBundle protocol view.path).spec Option :=
  ⟨fun
    | .inl index => if (index : Bool) then none else some first
    | .inr (.inl index) => if (index : Bool) then right else left
    | .inr (.inr impossible) => impossible.elim⟩

/-- The verifier needs the second word at the selected index. -/
example : verifier.replay () view () (answers false none (some true)) = none := by decide

/-- A supplied zero bit gives an actual rejection. -/
example : verifier.replay () view () (answers false (some false) none) = some none := by decide

/-- Supplying the two requested positions suffices for acceptance. -/
example : verifier.replay () view () (answers false (some true) none) =
    some (some false) := by decide

/-- Flipping only the first answer redirects the second read to a missing position. -/
example : verifier.replay () view () (answers true (some true) none) = none := by decide

/-- The redirected read succeeds when the other position is opened. -/
example : verifier.replay () view () (answers true none (some true)) =
    some (some true) := by decide

/-- Check the ordered reads, including the repeat, and require exactly the selected entry
of the second word. The first word always opens just the challenge position. -/
def check (left right : Option Bool) :
    List (oracleMessageBundle protocol view.path).Query → Bool
  | [.inl false, .inr (.inl false), .inl false] => left.isSome && right.isNone
  | [.inl false, .inr (.inl true), .inl false] => right.isSome && left.isNone
  | _ => false

/-- Use the same submitted entries for answering and checking the domain. -/
def checked (first : Bool) (left right : Option Bool) : Option Bool :=
  verifier.checkedReplay () view () (answers first left right) (check left right)

/-- The repeated read needs no extra answer. -/
example : checked false (some true) none = some false := by decide

/-- An unused extra answer invalidates a submission that would otherwise be accepted. -/
example : checked false (some true) (some true) = none := by decide

/-- Honest partial answers recover the decision on the two full words. -/
example : verifier.replay () view () (answers true none (some true)) =
    some (verifier.verifyWith () view ((), (fun _ => true), (fun bit => bit), ())) := rfl

run_cmd do
  unless checked true none (some true) == some true do
    throwError "checked replay lost the redirected read"
  let logged := verifier.verifyWithLog () view ((), (fun _ => true), (fun bit => bit), ())
  unless logged.1 == some true && check none (some true) (OracleVerifier.messageReads logged.2) do
    throwError "the full decision lost a repeated read or changed its order"

open SecurityTests in
run_cmd do
  let interaction := Interaction.TwoParty.Lens.run coin
    (countingProver.withCoins.simulateWithState proverLogImpl [])
    (sampler plainRoles coin QueryImpl.challengeWithCoins)
  let (result, trace, _) := (simulateQ (traceHandler true) interaction).run ([], 0)
  let answers := result.2.1.2.map fun entry => (entry.2 : Nat)
  unless trace == ["ambient", "challenge", "ambient"] && answers == [0, 1] do
    throwError "the prover log must span the challenge and omit the challenge draw"
  let adv : AdaptiveProver counter Nat coin (fun _ => Nat) :=
    { State := Unit
      choose := do
        let first ← liftM (counter.query ())
        pure (first, ())
      prover := fun _ _ => countingProver.withCoins }
  let ((stmt, play), calls, _) := (simulateQ (traceHandler true) adv.program).run ([], 7)
  unless stmt == 7 && play.2 == 9 && calls == ["ambient", "ambient", "challenge", "ambient"] do
    throwError "the adaptive program lost the chooser query or reset the counter"

open OracleTests SecurityTests in
run_cmd do
  let chooser : ProbComp ((Unit × emptyFamily.Data) × Nat) := pure (((), fun i => i.elim), 8)
  let play : Unit × emptyFamily.Data → Nat → OracleProverStrategy unifSpec tree (fun _ => Nat) :=
    fun _ shift => pure ⟨fun index => index + shift, pure shift⟩
  let game := OracleVerifier.withRandomInput chooser play
    (fun input => queryDecision.run input.1 input.2)
  let (_, obs) := simulateQ oracleHandler game
  unless obs.2.1 == 8 && obs.2.2.map Prod.fst == some 11 do
    throwError "the chosen state must reach the prover and the verifier's read at index 3"

open LiftContextTests

local instance (query : ChallengeNode plainRoles zero) :
    SampleableType (challengeSpec plainRoles zero query) := query.val.elim

/-- Specialize the unrestricted-to-bounded implication at the existing zero-round verifier. -/
example (world : StatefulOracle unifSpec emptySpec)
    (h : evenVerifier.soundness world evenLanguage evenLanguage 0) :
    evenVerifier.boundedSoundness world (fun _ => True) evenLanguage evenLanguage 0 0 :=
  evenVerifier.boundedSoundness_of_soundness (fun _ => True) 0 h

end Interactive.ReplayTests

run_cmd do
  for decl in [``Interactive.OracleVerifier.fst_verifyWithLog,
      ``OracleComp.mem_support_of_simulateQ_eq_some, ``OracleComp.checkedReplay_eq_some_iff,
      ``Interactive.OracleVerifier.checkedReplay_eq_verifyWith,
      ``Interactive.OracleVerifier.verifyWith_eq_of_checkedReplay_eq_some,
      ``Interactive.Generic.ProverStrategy.mapOutput_simulateWithState_liftTarget,
      ``Interactive.Verifier.runWithLog_proverLog_eq, ``Interactive.Verifier.adaptiveRun_eq_program,
      ``Interactive.Verifier.boundedSoundness.mono,
      ``Interactive.Verifier.boundedKnowledgeSoundness.mono,
      ``Interactive.OracleVerifier.soundness_of_randomInput,
      ``Interactive.OracleVerifier.knowledgeSoundness_of_randomInput] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
