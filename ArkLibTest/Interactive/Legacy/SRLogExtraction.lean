/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.Legacy.SRPlainExtractor
import ArkLibTest.Interactive.Legacy.SRReplay

/-! Executable checks for reconstruction and extraction from the relabelled move log. -/

namespace Interactive.Legacy.LogExtractionTests

open OracleComp OracleSpec ProtocolSpec PFunctor.FreeM
open ReplayTests (replaySpec replayChallenge replayVerifier)

private abbrev saltedTree := saltedProtocol Unit replaySpec

private abbrev LegacySpec := srVerifierMessageOracle (Bool × Unit) replaySpec
private abbrev NativeSpec := keyedChallengeSpec Bool saltedTree
private abbrev ProverProgram := SRProver []ₒ Bool saltedTree (fun _ _ => Unit)

private theorem challengeAtZero (round : replaySpec.ChallengeIdx) : round.val = 0 := by
  have h : round.val = 0 ∨ round.val = 1 := by omega
  rcases h with h | h
  · exact h
  · have hd := round.property
    rw [h] at hd
    exact nomatch hd

private theorem challengeBool (round : replaySpec.ChallengeIdx) :
    replaySpec.Challenge round = Bool := by
  rw [ProtocolSpec.Challenge, challengeAtZero round]
  rfl

private def fixedTable (bit : Bool) : QueryImpl LegacySpec Id :=
  ⟨fun q => cast (challengeBool q.1).symm (if q.2.1.1 then !bit else bit)⟩

private def responsePath (response : Bool) : Path saltedTree :=
  ⟨(), ⟨(), ⟨response, ⟨⟩⟩⟩⟩

private def logProver : ProverProgram := do
  let _ ← liftM ((unifSpec + ([]ₒ + NativeSpec)).query (.inl 1))
  let _ ← liftM ((unifSpec + ([]ₒ + NativeSpec)).query (.inr (.inr (true, replayChallenge))))
  let bit ← liftM ((unifSpec + ([]ₒ + NativeSpec)).query (.inr (.inr (false, replayChallenge))))
  pure ⟨false, responsePath bit, ()⟩

private def logExtractor :
    _root_.Extractor.StateRestoration []ₒ Bool Bool Unit replaySpec (Salt := Unit) :=
  fun stmt _ _ tr log _ => OptionT.mk (pure (do
    let [⟨first, x⟩, ⟨second, y⟩] := log.snd | none
    let response := cast (challengeBool second.1) y
    if first.2.1.1 && second.2.1.1 == stmt && response == tr 0 && response == tr 1
    then some (cast (challengeBool first.1) x)
    else none))

private def runNative (bit : Bool) (prover : ProverProgram) :
    Bool × Bool × Option Bool × Option Bool :=
  let table := srTransportTable (srKeyEquiv Bool Unit replaySpec)
    (srAnswerEquiv Bool Unit replaySpec) (fixedTable bit)
  let program := srExtractionGame (embedSaltedVerifier Unit replayVerifier)
    (outputRelation := (legacyRel IP.acceptRelation).const _)
    (fun _ _ _ _ _ => some ()) (fun _ _ _ => id)
    (embedSRExtractor (plainSRExtractor logExtractor)) prover
  let result := (simulateQ (srFixedTableImpl table) program).defaultResult
  let tr := decode replaySpec result.2.1.view.val.2
  (tr 0, tr 1, result.2.1.verdict, result.2.2)

private def runLegacy (bit : Bool) (prover : ProverProgram) : Option Bool × Option Bool :=
  let result := (_root_.Verifier.StateRestoration.knowledgeSoundnessExperiment
    (pure (fixedTable bit)) IP.emptyImpl logExtractor replayVerifier
    (lowerSRProver prover).toReduction).defaultResult
  (result.2.2.1, result.2.1)

/- The selected statement's answer appears in the transcript. The witness comes from the
query at the other statement, whose challenge answer differs. -/

/-- info: ((false, false, some true, some true), some true, some true) -/
#guard_msgs in
#eval (runNative false logProver, runLegacy false logProver)

/-- info: ((true, true, some true, some false), some true, some false) -/
#guard_msgs in
#eval (runNative true logProver, runLegacy true logProver)

/-- info: (false, false, some true, some true) -/
#guard_msgs in
#eval runNative false (raiseSRProver (lowerSRProver logProver))

/- The verifier still accepts an equal response without moves. The extractor needs the log. -/

/-- info: ((true, true, some true, none), some true, none) -/
#guard_msgs in
#eval
  let prover : ProverProgram := pure ⟨false, responsePath true, ()⟩
  (runNative true prover, runLegacy true prover)

end Interactive.Legacy.LogExtractionTests
