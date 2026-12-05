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
  apply hε.not_ge
  refine le_trans (le_of_eq ?_) ((prEvent_mono _ (fun z => z.1.2.2 = some ()) _ ?_).trans
    (hE () submit))
  · refine Eq.trans ?_ (prEvent_map _ Prod.fst
      (fun outcome : Outcome plainRoles s (Submitted unitOutput) (fun _ => Unit) =>
        outcome.2.2 = some ()))
    rw [(Plain.extractionExperiment_marginal accept E () submit (SubSpec.identity _)
      world).prEvent_eq, Verifier.liftWorld_self, accept_run, prEvent_pure]
    simp
  · rintro ⟨⟨transcript, witOut, verdict⟩, extracted⟩ hverdict
    exact ⟨⟨(), hverdict, trivial⟩, fun _ _ => id⟩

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
  rw [hrun] at hb
  simp at hb

end Interactive.WitnessContext.Examples.Events
