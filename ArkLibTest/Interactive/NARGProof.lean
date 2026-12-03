/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/

import ArkLib.Interactive.NonInteractive.Security

/-! A zero-query prover breaks knowledge soundness of a proof that accepts a false statement. -/

namespace Interactive.Tests.NARGProof

open PFunctor FreeM Oracle OracleSpec OracleComp MeasureTheory
open scoped ENNReal

private def input : PromiseRelation Unit :=
  .ofRel (fun (_ _ : Unit) => False)

private def world : StatefulOracle unifSpec emptySpec := .ofStateless ⟨fun q => nomatch q⟩

private def verifier : NARG.Verifier emptySpec Unit Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

private abbrev counts (_ : ℕ ⊕ PEmpty) : Prop := True

private def adversary : AdaptiveProver emptySpec Unit (Protocol.narg Unit) (fun _ => Unit) where
  State := Unit
  choose := pure ((), ())
  prover _ _ := pure ⟨(), pure ()⟩

private def bounded : NARG.BoundedProver emptySpec Unit Unit (fun _ => Unit) counts 0 :=
  ⟨adversary, by simp [AdaptiveProver.nargProgram, adversary]⟩

private abbrev Obs := Outcome plainSig (Protocol.narg Unit) (fun _ => Unit) (fun _ => Unit)

private def accepted : Unit × Obs := ((), ⟨⟨(), ()⟩, (), some ()⟩)

private theorem adaptive_run :
    (world.prod (.fresh _)).experiment (verifier.adaptiveRun adversary) = pure accepted := by
  rw [Interactive.Verifier.adaptiveRun_of_choose_eq_pure verifier adversary () () rfl
    (SubSpec.identity _)]
  unfold adversary
  rw [NARG.Verifier.runWithCoins_eq]
  rfl

example : ¬ NARG.Verifier.proofKnowledgeSoundness verifier world counts input (fun _ => 0) := by
  rintro ⟨E, hE⟩
  have h := hE 0
  unfold NARG.Verifier.proofKnowledgeSoundnessWith NARG.Verifier.knowledgeSoundnessWith
    Interactive.Verifier.adaptiveKnowledgeSoundnessWith AdversaryModel.knowledgeSoundnessWith at h
  obtain ⟨hmarginal, -, hbad⟩ := h bounded
  let _ : MeasurableSpace Unit := ⊤
  let _ : MeasurableSpace Obs := ⊤
  let _ : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  have hsingle : MeasurableSet ({accepted} : Set (Unit × Obs)) :=
    MeasurableSet.singleton _
  have hm := congrArg (fun m : Measure (Unit × Obs) => m {accepted}) hmarginal
  rw [Measure.map_apply ExtractionInterface.measurable_observation hsingle] at hm
  have hone : 𝒟[(world.prod (.fresh _)).experiment (verifier.adaptiveRun adversary)]
      ({accepted} : Set (Unit × Obs)) = 1 := by
    rw [adaptive_run, evalDist_pure, Measure.dirac_apply' _ hsingle]
    simp
  change _ = 𝒟[(world.prod (.fresh _)).experiment (verifier.adaptiveRun adversary)]
    ({accepted} : Set (Unit × Obs)) at hm
  rw [hone] at hm
  have hle : (1 : ℝ≥0∞) ≤ 0 := calc
    1 = _ := hm.symm
    _ ≤ _ := measure_mono ?_
    _ ≤ 0 := hbad
  · exact one_ne_zero (le_antisymm hle zero_le)
  · intro z hz
    have heq : ExtractionInterface.observation z = accepted := hz
    have hverdict : z.2.1.2.2 = some () := congrArg (fun o => o.2.2.2) heq
    exact ⟨trivial, ⟨(), hverdict, (), rfl, trivial⟩, fun _ _ => id⟩

end Interactive.Tests.NARGProof
