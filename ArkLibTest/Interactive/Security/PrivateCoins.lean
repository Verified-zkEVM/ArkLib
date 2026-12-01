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

abbrev tree : Protocol := .liftBind (.message Bool) fun _ => .pure ⟨⟩
abbrev service : OracleSpec Unit := Unit →ₒ Bool
abbrev world : OracleSpec (Unit ⊕ Nat) := service + (Nat →ₒ Nat)

def prover : Prover plainSig (unifSpec + world) tree (fun _ => Unit) := do
  let b ← samplePrivateUniform Bool
  pure ⟨b, pure ()⟩

def verifier : Verifier service tree Unit (fun _ => Unit) where
  decide _ p _ := do
    let enabled ← liftM (service.query ())
    guard (enabled && p.1)
    pure ()

def oracle : StatefulOracle (world + challengeSpec plainSig tree) :=
  .ofStateless ⟨fun
    | .inl (.inl _) => pure true
    | .inl (.inr n) => pure n
    | .inr c => nomatch c⟩

/-- The verifier accepts exactly when the prover sends heads. -/
example : Pr{let obs ← experiment oracle (verifier.runWithCoins () prover)}[
    obs.2.2.isSome] = 1 / 2 := by
  have law : (fun obs => obs.2.2.isSome) <$> experiment oracle (verifier.runWithCoins () prover) =
      ($ᵗ Bool : ProbComp Bool) := by
    apply congrArg (OracleComp.queryBind (spec := unifSpec) (α := Bool) 1)
    funext answer
    change Fin 2 at answer
    fin_cases answer <;> rfl
  suffices Pr{let b ← ($ᵗ Bool : ProbComp Bool)}[b = true] = 1 / 2 by
    rwa [← law, prEvent_map] at this
  rw [prEvent_eq_evalDist_of_discrete]
  change 𝒟[($ᵗ Bool : ProbComp Bool)] {true} = 1 / 2
  rw [SampleableType.evalDist_uniformSample_singleton, one_div]
  simp

/-- The verifier's service query appears in the world log. The prover's private draw leaves
its own log empty. -/
example : (fun z => (z.2.1, z.2.2)) <$>
    experiment oracle ((verifier.liftWorld (ambient := world)).runWithLog () prover) =
      (fun _ : Bool => (([], [⟨Sum.inl (), true⟩]) : QueryLog world × QueryLog world)) <$>
        ($ᵗ Bool : ProbComp Bool) := by
  apply congrArg (OracleComp.queryBind (spec := unifSpec) 1)
  funext answer
  change Fin 2 at answer
  fin_cases answer <;> rfl

end Interactive.PrivateCoinTests
