/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Commitments.FunctionalCommitment.JointBinding
import VCVio.OracleComp.RunIO

/-!
# Joint function binding checks

The examples check that the empty chain runs the prover's terminal action and that the adversary
wins exactly when the data type is empty. A two-claim adversary uses the first opening's challenge
as the answer in its second claim. We run the experiment with each Boolean challenge.
-/

open OracleComp OracleSpec Interactive Interaction FunctionalCommitment PFunctor FreeM

namespace FunctionalCommitmentJointTest

section EmptyChain

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {Data : Type} {I : OracleInterface Data}
variable (FC : FunctionalCommitment ambient Data I) (chal : FC.ChallengeSampler)

/-- The empty chain runs the terminal action and returns an empty list of claims with
acceptance flag `true`. -/
private theorem game_zero (A : FC.JointAdversary 0) :
    FC.functionBindingGame chal 0 A = (do
      let pp ← FC.setup
      let (_, terminal) ← A pp
      let _ ← terminal
      return ⟨Fin.elim0, true⟩) := by
  simp only [functionBindingGame, JointBinding.collect, JointBinding.checkOpenings,
    chainProtocolSpec, sampler, samplerEnd, TwoParty.Lens.PureEnd.toStrategy,
    bind_map_left, LawfulMonad.pure_bind, Fin.mOfFn_zero]
  refine bind_congr fun pp => bind_congr fun ⟨cm, terminal⟩ => ?_
  erw [TwoParty.Lens.run_pure]
  have emptyClaims : (fun i : Fin 0 => (i.elim0 : JointBinding.Opening FC).1) =
      (Fin.elim0 : Fin 0 → (q : I.Query) × I.spec q) :=
    funext fun i => i.elim0
  simp [TwoParty.Lens.PureEnd.mapOutput, JointBinding.openings, emptyClaims]

/-- With a pure terminal action, only setup and the commitment computation run. -/
example (A : FC.PP → OracleComp (unifSpec + ambient) FC.Cm) :
    FC.functionBindingGame chal 0 (fun pp => (fun cm => (cm, pure ⟨⟩)) <$> A pp) = (do
      let pp ← FC.setup
      let _ ← A pp
      return ⟨Fin.elim0, true⟩) := by
  rw [game_zero]
  simp only [bind_map_left, LawfulMonad.pure_bind]

/-- We compare the distributions on all sets of outcomes. -/
local instance : MeasurableSpace (BindingOutcome I 0) := ⊤

/-- The empty chain returns the same outcome even when the terminal action has effects. -/
example {σ : Type} (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (A : FC.JointAdversary 0) :
    evalDist (FC.functionBindingExperiment init impl chal 0 A) =
      evalDist (pure ⟨Fin.elim0, true⟩ : ProbComp (BindingOutcome I 0)) := by
  let actions : OracleComp (unifSpec + ambient) PUnit := do
    let pp ← FC.setup
    let (_, terminal) ← A pp
    terminal
  have game : FC.functionBindingGame chal 0 A =
      (actions >>= fun _ => pure ⟨Fin.elim0, true⟩) := by
    rw [game_zero]
    simp only [actions, bind_assoc]
    refine bind_congr fun pp => ?_
    erw [bind_assoc]
  simp only [functionBindingExperiment, game, runGame_eq, run'_simulateQ_bind, simulateQ_pure,
    StateT.run'_pure']
  rw [← bind_assoc, OracleComp.evalDist_bind_const]

/-- The adversary wins on an empty chain exactly when the data type is empty. -/
example : (⟨Fin.elim0, true⟩ : BindingOutcome I 0).Wins ↔ IsEmpty Data := by
  simp [BindingOutcome.Wins, ConsistentData]

end EmptyChain

/-- Every query asks for the data bit. -/
private abbrev boolInterface : OracleInterface Bool where
  Query := Unit
  spec _ := Bool
  answer d _ := d

/-- The opening protocol spec has a single Boolean challenge. -/
private abbrev challengeOpeningProtocolSpec : ProtocolSpec :=
  ProtocolSpec.challenge Bool ProtocolSpec.done

/-- The verifier accepts every opening of the trivial commitment. -/
private def scheme : FunctionalCommitment emptySpec0 Bool boolInterface where
  PP := Unit
  Cm := Unit
  Aux := Unit
  setup := pure ()
  commit _ _ := pure ((), ())
  openProtocolSpec _ := challengeOpeningProtocolSpec
  prover _ _ _ _ _ _ := pure fun _ => pure ⟨⟩
  verifier _ := ⟨fun _ _ => pure ⟨⟩⟩

/-- The adversary claims `false` first and uses the first challenge as the second claimed answer. -/
private def adaptiveAdversary : scheme.JointAdversary 2 := fun _ =>
  pure ⟨(), pure ⟨⟨(), false⟩, pure fun firstChallenge =>
    pure ⟨⟨(), firstChallenge⟩, pure fun _ => pure ⟨⟩⟩⟩⟩

/-- The joint game computes both claims and the verdict for any challenge sampler. -/
example (chal : scheme.ChallengeSampler) :
    OracleComp (unifSpec + emptySpec0) (BindingOutcome boolInterface 2) :=
  scheme.functionBindingGame chal 2 adaptiveAdversary

/-- Run the experiment with a sampler that always returns `b`. -/
private def adaptiveRun (b : Bool) : ProbComp (BindingOutcome boolInterface 2) :=
  scheme.functionBindingExperiment (pure ()) ⟨fun t => PEmpty.elim t⟩
    (fun _ => ⟨fun | ⟨.inl _, _⟩ => (pure b : ProbComp Bool)⟩) 2 adaptiveAdversary

/-- The prover claims `false` first and copies the challenge into its second claim.
The verifier accepts both openings. -/
example (b : Bool) :
    (fun o => ((o.claims 0).2, (o.claims 1).2, o.accepted)) <$> adaptiveRun b =
      pure (false, b, true) := by
  rfl

-- The two runs differ only in the second answer.
/-- info: [(false, false, true), (false, true, true)] -/
#guard_msgs in
#eval do
  [false, true].mapM fun b => do
    let o ← OracleComp.runIO (adaptiveRun b)
    return ((o.claims 0).2, (o.claims 1).2, o.accepted)

end FunctionalCommitmentJointTest
