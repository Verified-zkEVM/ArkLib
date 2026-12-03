/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.NonInteractive.Security

/-! The same accepted proof decodes to a valid output witness only on the true input. -/

namespace Interactive.Tests.NARGDecoder

open PFunctor FreeM OracleComp OracleSpec Oracle

private abbrev protocol := Protocol.narg Unit

private abbrev input : PromiseRelation Bool := .ofRel fun stmt (_ : Unit) => stmt = true

private abbrev output (_ : Path protocol) : PromiseRelation Unit := .ofRel fun _ (_ : Unit) => True

private def decoder (stmt : Bool) :
    Extractor.OutputDecoder (roles := plainRoles) (ProverOut := fun _ => Unit) (WitOut := fun _ =>
      Unit)
      output where
  claim _ _ := some ()
  witness _ _ _ := if stmt then some () else none
  convert _ _ := id

private def verifier : NARG.Verifier emptySpec Bool Unit (fun _ => Unit) where
  decide _ _ _ := pure ()

private def adversary (stmt : Bool) :
    AdaptiveProver emptySpec Bool protocol (fun _ => Unit) :=
  .ofProver ⟨stmt, pure ⟨(), pure ()⟩⟩

example (stmt : Bool) : IsQueryBoundP (adversary stmt).nargProgram (fun _ => True) 0 :=
  isQueryBoundP_pure ..

private def observed : Outcome plainRoles protocol (fun _ => Unit) (fun _ => Unit) :=
  ⟨⟨(), ()⟩, (), some ()⟩

private theorem valid_iff (stmt : Bool) :
    (decoder stmt).judgement.valid observed ↔ stmt = true := by
  cases stmt
  · constructor
    · rintro ⟨t, ht, w, hw, _⟩
      contradiction
    · intro h; cases h
  · exact iff_of_true ⟨(), rfl, (), rfl, trivial⟩ rfl

private def world : StatefulOracle unifSpec emptySpec := .ofStateless ⟨fun q => nomatch q⟩

private def failExtract : Extractor.StraightLine emptySpec protocol input.Witness (fun _ => Unit) :=
  fun _ _ _ _ _ => failure

/-- The zero-query prover on the true input forces an extraction failure of probability one. -/
example : ¬ NARG.Verifier.knowledgeSoundnessWith verifier world (fun _ => True) input
    (fun _ => .ofRel fun (_ _ : Unit) => True) 0 decoder failExtract 0 := by
  intro h
  have bound := (h ⟨adversary true, isQueryBoundP_pure ..⟩).2.2
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace (Outcome plainRoles protocol (fun _ => Unit) (fun _ => Unit)) := ⊤
  let _ : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  let game := (world.prod (.fresh _)).experiment
    (verifier.adaptiveExtractionGame (fun x => (decoder x).reader) failExtract (adversary true))
  change 𝒟[game] {z | input.admissible z.1 ∧ (decoder z.1).judgement.valid z.2.1 ∧
    ∀ w ∈ z.2.2, ¬ input.rel z.1 w} ≤ 0 at bound
  have hgame : game = pure ⟨true, observed, none⟩ := rfl
  rw [hgame, evalDist_pure, MeasureTheory.Measure.dirac_apply_of_mem] at bound
  · exact one_ne_zero (le_antisymm bound zero_le)
  · exact ⟨trivial, (valid_iff true).2 rfl, by simp⟩

private def extract : Extractor.StraightLine emptySpec protocol input.Witness (fun _ => Unit) :=
  fun _ _ _ _ _ => pure ()

/-- Both statements give the same proof, payload and accepting verdict. The extraction game
returns a witness exactly when the chooser supplies the true statement. -/
example (stmt : Bool) :
    (world.prod (.fresh _)).experiment
      (verifier.adaptiveExtractionGame (fun x => (decoder x).reader) extract (adversary stmt)) =
      pure ⟨stmt, observed, if stmt then some () else none⟩ := by
  cases stmt <;> rfl

private abbrev RunOutcome := Outcome plainRoles protocol (fun _ => Unit) (fun _ => Unit)

private theorem observation_adaptiveExtractionGame
    (adv : AdaptiveProver emptySpec Bool protocol (fun _ => Unit)) :
    ExtractionInterface.observation <$>
      verifier.adaptiveExtractionGame (fun stmt => (decoder stmt).reader) extract adv =
      verifier.adaptiveRun adv := by
  unfold Verifier.adaptiveExtractionGame Verifier.adaptiveRun
  rw [_root_.map_bind]
  conv_rhs =>
    arg 1
    rw [← OracleComp.fst_map_withWorldQueryLog (simulateQ QueryImpl.proverWithCoins adv.choose)]
  rw [bind_map_left]
  refine bind_congr fun ⟨⟨stmt, state⟩, _⟩ => ?_
  simp only [Functor.map_map, extractionGame, Verifier.liftWorld_self, _root_.map_bind]
  rw [← verifier.runWithLog_fst, Functor.map_map, map_eq_bind_pure_comp]
  refine bind_congr fun ⟨obs, _, _⟩ => ?_
  rcases obs with ⟨tr, out, verdict⟩
  cases stmt <;> cases verdict <;> rfl

/-- The fixed extractor gives zero knowledge-soundness error at every query budget. The decoder
supplies no valid output witness on the false statement. -/
example (budget : ℕ) : NARG.Verifier.knowledgeSoundnessWith verifier world (fun _ => True) input
    (fun _ => .ofRel fun (_ _ : Unit) => True) budget decoder extract 0 := by
  rintro ⟨adv, _⟩
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace RunOutcome := ⊤
  let _ : DiscreteMeasurableSpace RunOutcome := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let _ : Countable RunOutcome :=
    inferInstanceAs (Countable ((_ : (_ : Unit) × Unit) × Unit × Option Unit))
  let _ : ∀ stmt, MeasurableSpace (input.Witness stmt) := fun _ => ⊤
  let _ : DiscreteMeasurableSpace (Σ stmt, RunOutcome × Option (input.Witness stmt)) := ⟨fun s => by
    rw [Sigma.instMeasurableSpace, MeasurableSpace.measurableSet_iInf]
    intro stmt
    let _ : Countable (input.Witness stmt) := inferInstanceAs (Countable Unit)
    let _ : MeasurableSingletonClass (input.Witness stmt) :=
      ⟨fun _ => MeasurableSpace.measurableSet_top⟩
    exact MeasurableSet.of_discrete (s := Sigma.mk stmt ⁻¹' s)⟩
  let oracle := world.prod (.fresh (challengeSpec plainRoles protocol))
  let program := verifier.adaptiveExtractionGame (fun stmt => (decoder stmt).reader) extract adv
  change (𝒟[oracle.experiment program]).map ExtractionInterface.observation =
      𝒟[oracle.experiment (verifier.adaptiveRun adv)] ∧
    (0 : ENNReal) ≤ 0 ∧
    𝒟[oracle.experiment program] {z | input.admissible z.1 ∧ (decoder z.1).judgement.valid z.2.1 ∧
      ∀ wit ∈ z.2.2, ¬ input.rel z.1 wit} ≤ 0
  refine ⟨?_, le_rfl, ?_⟩
  · rw [← evalDist_map _ ExtractionInterface.measurable_observation,
      ← StatefulOracle.experiment_map, observation_adaptiveExtractionGame]
  · apply le_of_eq
    refine evalDist.apply_eq_zero_of_disjoint_support (oracle.experiment program)
      MeasurableSet.of_discrete ?_
    intro z hz
    have hprogram := oracle.support_experiment_subset program hz
    unfold program Verifier.adaptiveExtractionGame at hprogram
    obtain ⟨⟨⟨stmt, state⟩, log⟩, -, htagged⟩ := mem_support_bind_peel _ _ hprogram
    obtain ⟨result, hresult, rfl⟩ := mem_support_map_peel (Sigma.mk stmt) _ htagged
    rintro ⟨_, ⟨t, ht, wit, hwit, _⟩, hfail⟩
    cases stmt
    · contradiction
    · have h := mem_support_extractionGame verifier (decoder true).reader
          (fun x tr out proveLog verifyLog => extract x tr out (log ++ proveLog) verifyLog)
          true (adv.prover true state) (h := hresult)
      obtain ⟨_, _, hw⟩ := h
      obtain ⟨_, _, hpure⟩ := (hw t ht).2 () rfl
      have hwitness : result.2 = some () := eq_of_mem_support_pure _ hpure
      exact hfail () (hwitness ▸ by simp) rfl

end Interactive.Tests.NARGDecoder
