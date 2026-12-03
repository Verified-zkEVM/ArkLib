/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Interactive.FiatShamir.KnowledgeSoundness
import VCVio.OracleComp.FinRatPMF

/-! Execution tests for a protocol in which the prover's second message echoes the challenge
when its first world query returns `false`. -/

namespace Interactive.Tests.FiatShamir

open PFunctor FreeM OracleSpec OracleComp

private abbrev protocol : Protocol :=
  .message Bool fun _ => .challenge Bool (.message Bool fun _ => .done)

private instance : DecidableEq (ChallengeNode plainRoles protocol) := by
  letI : DecidableEq (Node protocol) := inferInstanceAs
    (DecidableEq (PUnit ⊕ ((m : Bool) ×
      (PUnit ⊕ ((_ : Unit) × (PUnit ⊕ ((_ : Bool) × PEmpty)))))))
  infer_instance

private instance (q : ChallengeNode plainRoles protocol) :
    SampleableType (challengeSpec plainRoles protocol q) := by
  obtain ⟨(_ | ⟨_, _ | ⟨_, _ | ⟨_, impossible⟩⟩⟩), h⟩ := q
  · contradiction
  · exact (inferInstance : SampleableType Bool)
  · contradiction
  · nomatch impossible

private abbrev worldSpec : OracleSpec Unit := fun _ => Bool

-- The prover sees false on its first query. The verifier sees true on its next query.
private def world : StatefulOracle unifSpec worldSpec where
  State := Bool
  init := pure false
  impl := ⟨fun _ => fun seen => pure (seen, true)⟩

private def reduction : Proof worldSpec protocol Unit (fun _ => Unit) where
  prover _ _ := do
    let coin : Fin 2 ← liftM ((unifSpec + worldSpec).query (.inl 1))
    let seen : Bool ← liftM ((unifSpec + worldSpec).query (.inr ()))
    return ⟨coin == 1, pure fun c => pure ⟨if seen then !c else c, pure ()⟩⟩
  verifier.decide _ _ view := do
    let seen : Bool ← liftM (worldSpec.query ())
    if seen && ((show Bool from view.1.2.1) == view.1.2.2.1) then pure () else failure

run_cmd do
  let verdicts := (fun obs => obs.2.2) <$>
    (world.prod (.fresh _)).experiment (reduction.runOutcome () ())
  unless (simulateQ FinRatPMF.finRatImpl verdicts).prob (some ()) == 1 do
    throwError "the source verifier should accept every honest transcript"

private def keyedWorld := world.prod (.cached (keyedChallengeSpec Unit protocol))

-- Both first messages occur with probability one half, and the verifier accepts both.
run_cmd do
  let outcomes := (keyedWorld.prod (.fresh _)).experiment (reduction.fiatShamir.runOutcome () ())
  let observed := (fun obs => ((show Bool from obs.1.1.1), obs.2.2)) <$> outcomes
  let dist := simulateQ FinRatPMF.finRatImpl observed
  unless dist.prob (false, some ()) == 1 / 2 && dist.prob (true, some ()) == 1 / 2 do
    throwError "the compiler should preserve the fair first message and accept both branches"

private def rejecting : Proof worldSpec protocol Unit (fun _ => Unit) :=
  { reduction with verifier := ⟨fun _ _ _ => failure⟩ }

run_cmd do
  let verdicts := (fun obs => obs.2.2) <$> (keyedWorld.prod (.cached _)).experiment
    (rejecting.fiatShamir.runOutcome () ())
  unless (simulateQ FinRatPMF.finRatImpl verdicts).prob none == 1 do
    throwError "the compiler should retain rejection as an outcome"

example :
    (keyedWorld.prod (.cached _)).experiment (reduction.fiatShamir.runOutcome () ()) =
      (keyedWorld.prod (.fresh _)).experiment (reduction.fiatShamir.runOutcome () ()) :=
  Protocol.narg.experiment_cached_eq_fresh (ProofType := Path protocol) keyedWorld
    (reduction.fiatShamir.runOutcome () ())

-- The adversary makes one public query in each of statement choice, proof and payload generation.
private abbrev publicBit : OracleComp (unifSpec + worldSpec) Bool :=
  liftM ((unifSpec + worldSpec).query (.inr ()))

private def adversary : AdaptiveProver worldSpec Bool (Protocol.narg Bool) (fun _ => Bool) where
  State := Unit
  choose := do return (← publicBit, ())
  prover _ _ := do return ⟨← publicBit, publicBit⟩

example : IsQueryBoundP adversary.nargProgram (fun q => q.isRight) 3 := by
  simp [AdaptiveProver.nargProgram, adversary, publicBit]

example : ¬ IsQueryBoundP adversary.nargProgram (fun q => q.isRight) 2 := by
  simp [AdaptiveProver.nargProgram, adversary, publicBit]

-- The SR prover sets the world bit. The verifier must read the updated bit in every game.
private def srAdversary : SRProver worldSpec Unit protocol (fun _ _ => Unit) := do
  let spec := unifSpec + (worldSpec + keyedChallengeSpec Unit protocol)
  let bit ← liftM (spec.query (.inr (.inl ())))
  return ⟨(), ⟨bit, (), true, ()⟩, ()⟩

run_cmd do
  let original := (fun obs => obs.verdict) <$> keyedWorld.experiment
    (srGame reduction.verifier srAdversary)
  let compiled := (fun z => z.2.2.2) <$> (keyedWorld.prod (.fresh _)).experiment
    (reduction.verifier.fiatShamir.adaptiveRun
      (srAdversary.toNARG (ProverOut := fun _ => Unit) (fun _ _ => id)))
  let roundTrip := (fun obs => obs.verdict) <$> keyedWorld.experiment
    (srGame reduction.verifier (srAdversary.toNARG (ProverOut := fun _ => Unit)
      (fun _ _ => id)).toSR)
  for game in [original, compiled, roundTrip] do
    let dist := simulateQ FinRatPMF.finRatImpl game
    unless dist.prob (some ()) == 1 / 2 && dist.prob none == 1 / 2 do
      throwError "the translated verifier should accept exactly when the challenge is true"

private abbrev keyedSpec := worldSpec + keyedChallengeSpec Unit protocol

private def chooserNode : ChallengeNode plainRoles protocol := ⟨.inr ⟨true, .inl ()⟩, rfl⟩

-- The chooser sets the world bit and queries the challenge on the true branch.
-- The proof starts on the false branch, where completion queries a different challenge key.
private def keyedAdversary :
    AdaptiveProver keyedSpec Unit (Protocol.narg (Path protocol)) (fun _ => Unit) where
  State := Bool
  choose := do
    let spec := unifSpec + keyedSpec
    let _ ← liftM (spec.query (.inr (.inl ())))
    let _ ← liftM (spec.query (.inr (.inr ((), chooserNode))))
    let coin : Fin 2 ← liftM (spec.query (.inl 1))
    return ((), coin == 1)
  prover _ last := pure ⟨⟨false, (), last, ()⟩, pure ()⟩

private def extraction :
    SRExtractor worldSpec Unit protocol (fun _ => Bool × Bool) (fun _ _ => Unit) where
  extract _ _ view _ proverLog decisionLog := do
    let some b := proverLog.snd.lookup? ((), chooserNode) | failure
    let some true := decisionLog.lookup? () | failure
    return (b, view.1.2.1)

private def compiledExtractor :
    Extractor.StraightLine (StmtIn := Unit) keyedSpec (Protocol.narg (Path protocol))
      (fun _ => Bool × Bool) (fun _ => Unit) :=
  extraction.toNARG

private def decoder :
    Extractor.OutputDecoder (protocol := Protocol.narg (Path protocol)) (roles := plainRoles)
      (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit)
      (NARG.Verifier.proofOutput (Path protocol) ∘ Protocol.narg.pathEquiv) where
  claim _ _ := some ()
  witness _ _ _ := some ()
  convert _ _ _ := ()

run_cmd do
  let V := reduction.verifier
  let adv := keyedAdversary.toSR
  let original := keyedWorld.experiment
    (srExtractionGame V (FiatShamir.srWitness (fun _ => decoder))
      (FiatShamir.srReadOut (fun _ => decoder)) extraction adv)
  let compiled := (keyedWorld.prod (.fresh _)).experiment
    (V.fiatShamir.adaptiveExtractionGame (fun _ => decoder.reader)
      compiledExtractor keyedAdversary)
  let roundTrip := keyedWorld.experiment
    (srExtractionGame V (outputRelation := NARG.Verifier.proofOutput (Path protocol))
      (fun _ _ _ _ _ => some ()) (fun _ _ _ _ => ()) compiledExtractor.toSR
        (adv.toNARG (ProverOut := fun _ => Unit) (fun _ _ => id)).toSR)
  let observe (path : Path protocol) (verdict : Option Unit) (w : Option (Bool × Bool)) :
      Bool × Bool × Option Unit × Option (Bool × Bool) :=
    (path.1, path.2.2.1, verdict, w)
  let originalOutcomes := (fun z => observe z.2.1.path z.2.1.verdict z.2.2) <$> original
  let compiledOutcomes := (fun z => observe z.2.1.1.1 z.2.1.2.2 z.2.2) <$> compiled
  let roundTripOutcomes := (fun z => observe z.2.1.path z.2.1.verdict z.2.2) <$> roundTrip
  for game in [originalOutcomes, compiledOutcomes, roundTripOutcomes] do
    let dist := simulateQ FinRatPMF.finRatImpl game
    for last in [false, true] do
      unless dist.prob (false, last, none, none) == 1 / 4 do
        throwError "rejection should preserve the proof path and return no witness"
      for choice in [false, true] do
        unless dist.prob (false, last, some (), some (choice, last)) == 1 / 8 do
          throwError "extraction should recover the chooser's keyed answer and completion bit"

end Interactive.Tests.FiatShamir
