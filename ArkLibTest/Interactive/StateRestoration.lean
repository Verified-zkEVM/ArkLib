/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.Security.StateRestoration.Notions

/-! Acceptance examples for query budgets and deterministic extraction. -/

namespace Interactive.Tests.PlainSR

open PFunctor FreeM OracleSpec OracleComp

private def twoChallenges : Protocol :=
  .challenge Bool (.challenge Bool .done)

private def first : ChallengeNode plainSig twoChallenges := ⟨.inl ⟨⟩, rfl⟩

private abbrev Full := unifSpec + (emptySpec + keyedChallengeSpec Bool twoChallenges)

/-- Query the first node twice before submitting the path for completion. -/
private def restoreTwice : SRProver emptySpec Bool twoChallenges (fun _ _ => Unit) := do
  let _ ← liftM (Full.query (.inl 1))
  let _ ← liftM (Full.query (.inr (.inr (true, first))))
  let _ ← liftM (Full.query (.inr (.inr (true, first))))
  return ⟨true, ⟨(), (), ()⟩, ()⟩

private def counts : Full.Domain → Prop
  | .inr (.inr _) => True
  | _ => False

private instance : DecidablePred counts
  | .inl _ | .inr (.inl _) => isFalse id
  | .inr (.inr _) => isTrue trivial

example : IsQueryBoundP restoreTwice counts 2 := by
  simp [restoreTwice, counts]

example : ¬ IsQueryBoundP restoreTwice counts 1 := by
  simpa [restoreTwice, counts] using
    (show Nonempty (keyedChallengeSpec Bool twoChallenges (true, first)) from ⟨false⟩)

/-- The extractor reads the input bit and whether the prover made any public queries. -/
private def extractBit :
    SRExtractor emptySpec Bool twoChallenges (fun _ => Bool) (fun _ _ => Unit) :=
  .ofDeterministic fun stmt _ log => some (stmt && log.isEmpty)

example (view : PlainView twoChallenges ⟨(), (), ()⟩) :
    (extractBit.extract true _ view () [] []).run = pure (some true) := rfl

private def answers : QueryImpl Full Id where
  toFun
  | .inl n => (0 : Fin (n + 1))
  | .inr (.inl q) => nomatch q
  | .inr (.inr (_, ⟨.inl _, _⟩)) => true
  | .inr (.inr (_, ⟨.inr ⟨_, .inl _⟩, _⟩)) => false
  | .inr (.inr (_, ⟨.inr ⟨_, .inr ⟨_, q⟩⟩, _⟩)) => nomatch q

private def verifier : Verifier emptySpec twoChallenges Bool (fun _ => Bool) where
  decide _ _ view := pure (view.1.1 && !view.1.2.1)

run_cmd do
  let obs := simulateQ answers (srGame verifier restoreTwice)
  unless obs.verdict == some true && obs.adversaryLog.length == 2 && obs.verifierLog.isEmpty do
    throwError "expected both challenge values in the view and just the two prover reads in the log"
  let witness : Option Bool := simulateQ answers
    (extractBit.extract obs.stmt obs.path obs.view obs.proverOut
      obs.adversaryLog obs.verifierLog).run
  unless witness == some false do
    throwError "the deterministic extractor should see the prover's nonempty log"

/-- Changing the first message lets the prover try distinct keys at the first challenge. -/
private def branching : Protocol := .message Bool fun _ => twoChallenges

private def firstAfter (msg : Bool) : ChallengeNode plainSig branching :=
  ⟨.inr ⟨msg, first.val⟩, rfl⟩

private abbrev BranchSpec := unifSpec + (emptySpec + keyedChallengeSpec Unit branching)

/-- Try both messages and select a true first challenge whenever one trial succeeds. -/
private def choosePath : SRProver emptySpec Unit branching (fun _ _ => Bool) := do
  let left ← liftM (BranchSpec.query (.inr (.inr ((), firstAfter false))))
  let right ← liftM (BranchSpec.query (.inr (.inr ((), firstAfter true))))
  return ⟨(), ⟨!left, (), (), ()⟩, left || right⟩

example : IsQueryBoundP choosePath (fun q => q.isRight) 2 := by
  simp [choosePath]

end Interactive.Tests.PlainSR
