/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Security

/-! # The honest, valid and language events -/

@[expose] public section

namespace Interactive.WitnessContext.Examples.Events

open Oracle OracleSpec OracleComp MeasureTheory PFunctor FreeM
open scoped ENNReal

/-- The empty plain protocol. -/
abbrev s := Protocol.done
/-- The empty oracle protocol. -/
abbrev so := OracleProtocol.done

/-- Every unit output is valid. -/
abbrev unitOutput : IndexedRelation (Path s) (fun _ => Unit) := ⟨fun _ => Unit, fun _ _ _ => True⟩

/-- Every materialized output is valid. -/
abbrev oracleOutput :
    IndexedRelation (Path so)
      (OracleVerifier.Output (fun _ => Unit) (fun _ => OracleBundle.empty)) :=
  ⟨fun _ => Unit, fun _ _ _ => True⟩

example (claim : Option Unit) (t : Unit) :
    honest (roles := plainRoles) unitOutput ⟨(), (claim, ()), some t⟩ ↔ claim = some t :=
  (honest_some unitOutput () _ t).trans (by simp)

example (t : Unit) : valid (roles := plainRoles) unitOutput ⟨(), (), some t⟩ :=
  (valid_some unitOutput () () t).2 trivial

example : ¬ valid (roles := plainRoles) unitOutput ⟨(), (), none⟩ ∧
    ¬ honest (roles := plainRoles) unitOutput ⟨(), (none, ()), none⟩ :=
  ⟨valid_none unitOutput () (), honest_none unitOutput () _⟩

example (t : Unit × OracleBundle.empty.Data) (claim : Option (Unit × OracleBundle.empty.Data)) :
    honest (roles := oracleRoles) oracleOutput ⟨(), (claim, ()), some t⟩ ↔ claim = some t :=
  (honest_some oracleOutput () _ t).trans (by simp)

example (t : Unit × OracleBundle.empty.Data) :
    valid (roles := oracleRoles) oracleOutput ⟨(), (), some t⟩ :=
  (valid_some oracleOutput () () t).2 trivial

example : ¬ valid (roles := oracleRoles) oracleOutput ⟨(), (), none⟩ ∧
    ¬ honest (roles := oracleRoles) oracleOutput ⟨(), (none, ()), none⟩ :=
  ⟨valid_none oracleOutput () (), honest_none oracleOutput () _⟩

/-- Neither the ambient oracle nor the protocol can receive a query. -/
abbrev world : StatefulOracle unifSpec (emptySpec.{0, 0} + challengeSpec plainRoles s) :=
  .ofStateless ⟨fun q => match q with
    | .inl q => nomatch q
    | .inr q => nomatch q.val⟩

/-- The verifier always accepts. -/
def accept : Verifier emptySpec s Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

/-- The prover submits the unique witness. -/
def submit : Prover plainRoles (unifSpec + emptySpec) s (Submitted unitOutput) := pure ()
/-- The input relation contains no valid pairs. -/
abbrev emptyInput (_ _ : Unit) := False

private theorem accept_run : world.experiment (accept.runWithCoins () submit) =
    pure ⟨(), (), some ()⟩ := by
  simp [world, accept, submit, Verifier.runWithCoins, Prover.simulate,
    Interaction.TwoParty.Lens.run, Interaction.TwoParty.Lens.runWith_pure,
    Interaction.TwoParty.Lens.Schedule.seq, sampler, samplerEnd, StatefulOracle.experiment,
    StatefulOracle.runGame, StatefulOracle.ofStateless,
    Interaction.TwoParty.Lens.PureEnd.toStrategy, Interaction.TwoParty.Lens.PureEnd.mapOutput,
    simulateQ_pure]

/-- The always-accepting verifier fails soundness on its false input. -/
theorem not_sound (ε : ℝ≥0∞) (hε : ε < 1) :
    ¬ accept.soundness world ∅ unitOutput.language ε := by
  intro h
  let : MeasurableSpace (Outcome plainRoles s (Submitted unitOutput) (fun _ => Unit)) := ⊤
  have hb := (Verifier.soundness_iff ..).mp h (Submitted unitOutput) () (by simp) submit
  rw [accept_run, evalDist_pure, Measure.dirac_apply_of_mem] at hb
  · exact hε.not_ge hb
  · exact ⟨(), rfl, (), trivial⟩

/-- The always-accepting verifier fails knowledge soundness on its false input. -/
theorem not_knowledgeSound (ε : ℝ≥0∞) (hε : ε < 1) :
    ¬ Plain.classicalKnowledgeSoundness emptyInput accept world unitOutput ε := by
  rintro ⟨E, hE⟩
  let Obs := Outcome plainRoles s (Submitted unitOutput) (fun _ => Unit)
  let : MeasurableSpace Unit := ⊤
  let : MeasurableSpace Obs := ⊤
  let accepted : Unit × Obs := ((), ⟨(), (), some ()⟩)
  obtain ⟨hm, _, hb⟩ := hE ⟨(), submit⟩
  have hm' := congrArg (fun m : Measure (Unit × Obs) => m {accepted}) hm
  rw [Measure.map_apply ExtractionInterface.measurable_observation (MeasurableSet.singleton _)]
    at hm'
  have hone : ((accept.classicalModel (ProverOut := Submitted unitOutput) world).outcome
      ⟨(), submit⟩) {accepted} = 1 := by
    change (𝒟[world.experiment (accept.runWithCoins () submit)]).map
      (Prod.mk ()) {accepted} = 1
    rw [accept_run, evalDist_pure, Measure.map_dirac _]
    simp [accepted]
  change _ = (accept.classicalModel world).outcome ⟨(), submit⟩ {accepted} at hm'
  rw [hone] at hm'
  apply hε.not_ge
  refine hm'.symm.trans_le ((measure_mono ?_).trans hb)
  intro z hz
  have hv := congrArg (fun o : Unit × Obs => o.2.2.2)
    (Set.mem_singleton_iff.mp hz : ExtractionInterface.observation z = accepted)
  exact ⟨⟨(), hv, trivial⟩, fun _ _ => id⟩

/-- The prover claims false and the verifier accepts true. -/
def disagree : Reduction emptySpec s Unit (fun _ => Unit) (fun _ => Bool)
    (HonestOut
      (⟨fun _ => Unit, fun _ _ _ => True⟩ : IndexedRelation (Path s) (fun _ => Bool))) where
  prover _ _ := pure (some false, ())
  verifier := ⟨fun _ _ _ => pure true⟩

/-- A wrong honest claim fails completeness even when the witness satisfies the relation. -/
theorem wrong_claim_not_complete :
    ¬ Plain.completeness (fun (_ _ : Unit) => True) _ disagree world 0 := by
  intro h
  have hb := h () () trivial
  have hrun : world.experiment (disagree.runOutcome () ()) =
      pure ⟨(), (some false, ()), some true⟩ := by
    simp [disagree, Reduction.runOutcome, Verifier.runWithCoins, Prover.simulate,
      Interaction.TwoParty.Lens.run, Interaction.TwoParty.Lens.runWith_pure,
      Interaction.TwoParty.Lens.Schedule.seq, sampler, samplerEnd, world,
      StatefulOracle.experiment, StatefulOracle.runGame, StatefulOracle.ofStateless,
      Interaction.TwoParty.Lens.PureEnd.toStrategy, Interaction.TwoParty.Lens.PureEnd.mapOutput,
      simulateQ_pure]
  let : MeasurableSpace (Outcome plainRoles s (fun _ => Option Bool × Unit) (fun _ => Bool)) := ⊤
  rw [hrun, evalDist_pure] at hb
  simp [Measure.dirac_apply', honest] at hb

end Interactive.WitnessContext.Examples.Events
