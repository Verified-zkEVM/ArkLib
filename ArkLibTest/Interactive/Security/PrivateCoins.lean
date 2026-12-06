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
def prover : Generic.Prover plainRoles (unifSpec + world) tree (fun _ => Unit) := do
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

end Interactive.PrivateCoinTests
