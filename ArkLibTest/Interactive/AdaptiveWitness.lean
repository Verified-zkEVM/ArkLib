/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.Security.StateRestoration.Adaptive

/-!
# Shared witness decoding in fresh knowledge soundness

The verifier always accepts. The output relation validates the Boolean payload `false`, and
the extractor succeeds only on `true`. Both the adaptive and tagged games have bad-event mass one.
-/

namespace Interactive.AdaptiveWitnessTests

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec MeasureTheory

local notation "empty" => ([]ₒ : OracleSpec PEmpty)
local notation "zero" => Protocol.done
local notation "RunOutcome" => Outcome plainRoles zero (fun _ => Bool) (fun _ => Unit)

local instance : MeasurableSpace Unit := ⊤
local instance : MeasurableSpace RunOutcome := ⊤

local instance (q : ChallengeNode plainRoles zero) : SampleableType (challengeSpec plainRoles zero
    q) :=
  q.val.elim

private def world : StatefulOracle unifSpec empty :=
  .ofStateless ⟨fun q => q.elim⟩

private def verifier : Verifier empty zero Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

private def input : Relation Unit where
  Witness _ := Unit
  rel _ _ := True

local instance (stmt : Unit) : MeasurableSpace (input.Witness stmt) := ⊤
local instance (stmt : Unit) : DiscreteMeasurableSpace (input.Witness stmt) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private def output : Relation.Family (Path zero) (fun _ => Unit) :=
  fun _ => { Witness := fun _ => Bool, rel := fun _ b => b = false }

private def decoder : Extractor.OutputDecoder (roles := plainRoles)
    (ProverOut := fun _ => Bool) (WitOut := fun _ => Bool) output where
  claim _ _ := some ()
  witness obs _ _ := some obs.2.1
  convert _ _ := id

private def tagged : Σ _ : Unit, ProverStrategy (unifSpec + empty) zero (fun _ => Bool) :=
  ⟨(), pure false⟩

private def extractor : Extractor.StraightLine empty zero input.Witness (fun _ => Bool) :=
  fun _ _ b _ _ => OptionT.mk (pure (if b then some () else none))

private def observed : RunOutcome := ⟨⟨⟩, false, some ()⟩

private def oracle := world.prod (.fresh (challengeSpec plainRoles zero))

private theorem valid_observed : decoder.judgement.valid observed :=
  ⟨(), rfl, false, rfl, rfl⟩

private theorem extract_adaptive :
    oracle.experiment (verifier.adaptiveExtractionGame (fun _ => decoder.reader) extractor
      (AdaptiveProver.ofProverStrategy tagged)) = pure ⟨(), observed, none⟩ :=
  rfl

private def bad : Set (Σ stmt, RunOutcome × Option (input.Witness stmt)) :=
  {z | decoder.judgement.valid z.2.1 ∧
    ∀ w ∈ z.2.2, ¬ input.rel z.1 w}

private theorem adaptive_bad_mass :
    𝒟[oracle.experiment
      (verifier.adaptiveExtractionGame (fun _ => decoder.reader) extractor
        (AdaptiveProver.ofProverStrategy tagged))]
      bad = 1 := by
  rw [extract_adaptive, evalDist_pure]
  exact Measure.dirac_apply_of_mem ⟨valid_observed, by simp⟩

/-- The fixed extractor fails zero-error adaptive knowledge soundness on the valid payload. -/
example :
    ¬ verifier.adaptiveKnowledgeSoundnessWith world id input output (fun _ => decoder)
      extractor 0 := by
  intro h
  have hbad := (h (AdaptiveProver.ofProverStrategy tagged)).2.2
  change 𝒟[oracle.experiment
    (verifier.adaptiveExtractionGame (fun _ => decoder.reader) extractor
        (AdaptiveProver.ofProverStrategy tagged))]
    bad ≤ 0 at hbad
  simp only [adaptive_bad_mass, nonpos_iff_eq_zero, one_ne_zero] at hbad

/-- The fixed extractor also fails zero-error classical knowledge soundness on the valid
payload of the tagged prover. -/
example :
    ¬ verifier.classicalKnowledgeSoundnessWith oracle input output decoder extractor 0 := by
  intro h
  have hbad := (h tagged).2.2
  change (𝒟[oracle.experiment
    (extractionGame verifier decoder.reader extractor tagged.1 tagged.2)]).map (Sigma.mk tagged.1)
    bad ≤ 0 at hbad
  have experiment_eq := verifier.adaptiveStraightLineOn_ofProverStrategy_experiment world
    (fun _ => decoder.reader)
    extractor tagged (SubSpec.identity empty)
  change 𝒟[oracle.experiment
    (verifier.adaptiveExtractionGame (fun _ => decoder.reader) extractor
        (AdaptiveProver.ofProverStrategy tagged))] =
    (𝒟[oracle.experiment
      (extractionGame verifier decoder.reader extractor tagged.1 tagged.2)]).map
      (Sigma.mk tagged.1) at experiment_eq
  simp only [← experiment_eq, adaptive_bad_mass, nonpos_iff_eq_zero, one_ne_zero] at hbad

end Interactive.AdaptiveWitnessTests
