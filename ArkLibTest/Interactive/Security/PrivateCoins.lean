/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import ArkLib.Interactive.Security.Extractor
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Private coins in a one-message game

The prover flips a private coin and sends the result. The verifier reads a Boolean service
through its embedding into the world. The game routes coins, world queries and challenges in
that order.
-/

open PFunctor PFunctor.FreeM Interactive Interaction OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Interactive.PrivateCoinTests

/-- The protocol that sends one Boolean message and terminates. -/
abbrev tree : Protocol := .liftBind (.message Bool) fun _ => .pure ⟨⟩
/-- The verifier's service, with one query and a Boolean response. -/
abbrev service : OracleSpec Unit := Unit →ₒ Bool
/-- The world bundles the Boolean service with a natural-number oracle. -/
abbrev world : OracleSpec (Unit ⊕ Nat) := service + (Nat →ₒ Nat)

/-- The prover sends a uniform private Boolean and returns unit. -/
def prover : Prover plainRoles (unifSpec + world) tree (fun _ => Unit) := do
  let b ← samplePrivateUniform Bool
  pure ⟨b, pure ()⟩

/-- The verifier accepts when the service is enabled and the prover sends true. -/
def verifier : Verifier service tree Unit (fun _ => Unit) where
  decide _ path _ := do
    let enabled ← liftM (service.query ())
    guard (enabled && path.1)
    pure ()

/-- The stateless world enables the service and echoes natural-number queries. -/
def oracle : StatefulOracle unifSpec (world + challengeSpec plainRoles tree) :=
  .ofStateless ⟨fun
    | .inl (.inl _) => pure true
    | .inl (.inr n) => pure n
    | .inr c => nomatch c⟩

/-- The verifier accepts exactly when the prover sends heads. -/
private theorem accept_half : Pr{let obs ← oracle.experiment (verifier.runWithCoins () prover)}[
    obs.2.2.isSome] = 1 / 2 := by
  have map_isSome_eq : (fun obs => obs.2.2.isSome) <$> oracle.experiment (verifier.runWithCoins ()
    prover) =
      ($ᵗ Bool : ProbComp Bool) := by
    apply congrArg (OracleComp.queryBind (spec := unifSpec) (α := Bool) 1)
    funext answer
    change Fin 2 at answer
    fin_cases answer <;> rfl
  suffices Pr{let b ← ($ᵗ Bool : ProbComp Bool)}[b = true] = 1 / 2 by
    rwa [← map_isSome_eq, prEvent_map] at this
  rw [prEvent_eq_evalDist_of_discrete]
  change 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2
  rw [SampleableType.evalDist_uniformSample_singleton, one_div]
  simp

section

local instance : MeasurableSpace (Outcome plainRoles tree (fun _ => Unit) (fun _ => Unit)) := ⊤

/-- The tagged outcome distribution gives acceptance probability one half when the verifier uses
the left inclusion of the Boolean service into the world. -/
example : (verifier.classicalModel oracle (inferInstance : service ⊂ₒ world)).outcome ⟨(), prover⟩
    {z | z.2.2.2.isSome} = 1 / 2 := by
  simp only [Verifier.classicalModel, AdversaryModel.ofFamily]
  refine (Measure.map_apply measurable_prodMk_left ?_).trans ?_
  · exact measurable_snd (t := {obs : Outcome plainRoles tree (fun _ => Unit) (fun _ => Unit) |
      obs.2.2.isSome}) MeasurableSpace.measurableSet_top
  · exact (prEvent_eq_evalDist _ _ measurable_from_top).symm.trans accept_half

end

/-- The verifier's service query appears in the world log. The prover's private draw leaves
its own log empty. -/
example : (fun z => (z.2.1, z.2.2)) <$>
    oracle.experiment ((verifier.liftWorld (ambient := world)).runWithLog () prover) =
      (fun _ : Bool => (([], [⟨Sum.inl (), true⟩]) : QueryLog world × QueryLog world)) <$>
        ($ᵗ Bool : ProbComp Bool) := by
  apply congrArg (OracleComp.queryBind (spec := unifSpec) 1)
  funext answer
  change Fin 2 at answer
  fin_cases answer <;> rfl

/-- A stateful world that counts calls to the Boolean service and echoes natural-number queries. -/
abbrev countingWorld : StatefulOracle unifSpec world where
  State := Nat
  init := pure 0
  impl := ⟨fun
    | .inl () => fun count => pure (true, count + 1)
    | .inr n => fun count => pure (n, count)⟩

/-- A stateless challenge handler for `tree`, which has no challenge moves. -/
def emptyChallenges : QueryImpl (challengeSpec plainRoles tree) ProbComp where
  toFun c := nomatch c

/-- A coin-enabled verifier run eliminates the dummy unit state of a stateless challenge factor
while keeping the stateful world counter and uniform coin handler. -/
example :
    (countingWorld.prod (.ofStateless emptyChallenges)).experiment
        (verifier.runWithCoins () prover) =
      countingWorld.runGame (simulateQ (unifSpec.passthrough +
        (countingWorld.impl.addLift emptyChallenges :
          QueryImpl _ (StateT countingWorld.State ProbComp)))
        (verifier.runWithCoins () prover)) :=
  Interactive.experiment_prod_ofStateless countingWorld emptyChallenges _

/-- A coin-enabled program that draws a private coin, updates the stateful world, and draws a
stateless challenge runs in the world's state alone. -/
def coinWorldChallengeProgram :
    OracleComp (unifSpec + (world + (Unit →ₒ Bool))) (Bool × Bool × Bool) := do
  let coin ← samplePrivateUniform Bool
  let enabled ← liftM ((unifSpec + (world + (Unit →ₒ Bool))).query (.inr (.inl (.inl ()))))
  let challenge ← liftM ((unifSpec + (world + (Unit →ₒ Bool))).query (.inr (.inr ())))
  pure (coin, enabled, challenge)

/-- Uniform stateless Boolean challenge handler. -/
def boolChallenge : QueryImpl (Unit →ₒ Bool) ProbComp where
  toFun _ := $ᵗ Bool

/-- State projection eliminates the unit state on a coin-enabled program while keeping the world
state. -/
example (n : Nat) :
    (simulateQ (countingWorld.prod (.ofStateless boolChallenge)).withImports.impl
        coinWorldChallengeProgram).run (n, PUnit.unit) =
      (fun z => (z.1, z.2, PUnit.unit)) <$>
        (simulateQ (unifSpec.passthrough +
          (countingWorld.impl.addLift boolChallenge :
            QueryImpl _ (StateT countingWorld.State ProbComp)))
          coinWorldChallengeProgram).run n :=
  Interactive.run_simulateQ_withImports_prod_ofStateless countingWorld boolChallenge _ n PUnit.unit

/-- Evaluating the coin-enabled product experiment via `experiment_prod_ofStateless` yields the
exact joint coin-and-challenge distribution. -/
example :
    (countingWorld.prod (.ofStateless boolChallenge)).experiment coinWorldChallengeProgram =
      (($ᵗ Bool : ProbComp Bool) >>= fun coin =>
        ($ᵗ Bool : ProbComp Bool) >>= fun challenge =>
          pure (coin, true, challenge)) := by
  rw [Interactive.experiment_prod_ofStateless]
  rfl

/-- Running the coin-enabled program from count `0` increments the world counter to `1` and keeps
the stateless factor's unit state unchanged. -/
example :
    (simulateQ (countingWorld.prod (.ofStateless boolChallenge)).withImports.impl
        coinWorldChallengeProgram).run (0, PUnit.unit) =
      (($ᵗ Bool : ProbComp Bool) >>= fun coin =>
        ($ᵗ Bool : ProbComp Bool) >>= fun challenge =>
          pure ((coin, true, challenge), (1, PUnit.unit))) := by
  rw [Interactive.run_simulateQ_withImports_prod_ofStateless]
  rfl

end Interactive.PrivateCoinTests

/-! The coin-enabled product-oracle projection lemmas use only the permitted kernel axioms. -/
run_cmd do
  for decl in [``Interactive.run_simulateQ_withImports_prod_ofStateless,
      ``Interactive.experiment_prod_ofStateless] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
