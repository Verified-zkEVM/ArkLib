/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Interactive.NonInteractive.Security

/-! The same accepted proof decodes to a valid output witness only on the true input. -/

namespace Interactive.Tests.NARGDecoder

open PFunctor FreeM OracleComp OracleSpec

private abbrev protocol := Protocol.narg Unit

private abbrev input : Set (Bool × Unit) := {x | x.1 = true}

private abbrev output : Set (Unit × Unit) := Set.univ

private def decoder (stmt : Bool) :
    Extractor.OutputDecoder (roles := plainRoles) (protocol := protocol)
      (ProverOut := fun _ => Unit) (WitOut := fun _ => Unit) Unit Unit where
  claim _ _ := some ()
  witness _ _ _ := if stmt then some () else none
  convert _ _ := id

private def verifier : NARG.Verifier emptySpec Bool Unit Unit where
  verify _ _ := pure ()

private def adversary (stmt : Bool) :
    AdaptiveProver emptySpec Bool protocol (fun _ => Unit) :=
  .ofProverStrategy ⟨stmt, pure ⟨(), pure ()⟩⟩

example (stmt : Bool) : IsQueryBoundP (adversary stmt).nargProgram (fun _ => True) 0 :=
  isQueryBoundP_pure ..

private def observed : Outcome plainRoles protocol (fun _ => Unit) Unit :=
  ⟨⟨(), ()⟩, (), some ()⟩

private theorem valid_iff (stmt : Bool) :
    (decoder stmt).judgement.valid output observed ↔ stmt = true := by
  cases stmt
  · constructor
    · rintro ⟨t, ht, w, hw, _⟩
      contradiction
    · intro h; cases h
  · exact iff_of_true ⟨(), rfl, (), rfl, Set.mem_univ _⟩ rfl

private def world : StatefulOracle unifSpec emptySpec := .ofStateless ⟨fun q => nomatch q⟩

private def failExtract : Extractor.StraightLine emptySpec protocol Bool Unit (fun _ => Unit) :=
  fun _ _ _ _ _ => failure

/-- The zero-query prover on the true input forces an extraction failure of probability one. -/
example : ¬ NARG.Verifier.knowledgeSoundnessWith verifier world (fun _ => True) input
    output 0 decoder failExtract 0 := by
  intro h
  have bound := (h ⟨adversary true, isQueryBoundP_pure ..⟩).2.2
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace (Outcome plainRoles protocol (fun _ => Unit) Unit) := ⊤
  let game := (world.prod (.fresh _)).experiment
    (verifier.adaptiveExtractionGame (fun x => (decoder x).reader) failExtract (adversary true))
  change 𝒟[game] {z | (decoder z.1).judgement.valid output z.2.1 ∧
    ∀ w ∈ z.2.2, (z.1, w) ∉ input} ≤ 0 at bound
  have hgame : game = pure (true, observed, none) := rfl
  rw [hgame, evalDist_pure, MeasureTheory.Measure.dirac_apply_of_mem] at bound
  · exact one_ne_zero (le_antisymm bound zero_le)
  · exact ⟨(valid_iff true).2 rfl, by simp⟩

private def extract : Extractor.StraightLine emptySpec protocol Bool Unit (fun _ => Unit) :=
  fun _ _ _ _ _ => pure ()

/-- Both statements give the same proof, payload and accepting verdict. The extraction game
returns a witness exactly when the chooser supplies the true statement. -/
example (stmt : Bool) :
    (world.prod (.fresh _)).experiment
      (verifier.adaptiveExtractionGame (fun x => (decoder x).reader) extract (adversary stmt)) =
      pure (stmt, observed, if stmt then some () else none) := by
  cases stmt <;> rfl

private abbrev RunOutcome := Outcome plainRoles protocol (fun _ => Unit) Unit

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
    output budget decoder extract 0 := by
  rintro ⟨adv, _⟩
  let _ : MeasurableSpace Bool := ⊤
  let _ : MeasurableSpace RunOutcome := ⊤
  let _ : DiscreteMeasurableSpace RunOutcome := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let _ : Countable RunOutcome :=
    inferInstanceAs (Countable ((_ : (_ : Unit) × Unit) × Unit × Option Unit))
  let oracle := world.prod (.fresh (challengeSpec plainRoles protocol))
  let program := verifier.adaptiveExtractionGame (fun stmt => (decoder stmt).reader) extract adv
  change (𝒟[oracle.experiment program]).map ExtractionInterface.observation =
      𝒟[oracle.experiment (verifier.adaptiveRun adv)] ∧
    (0 : ENNReal) ≤ 0 ∧
    𝒟[oracle.experiment program] {z | (decoder z.1).judgement.valid output z.2.1 ∧
      ∀ wit ∈ z.2.2, (z.1, wit) ∉ input} ≤ 0
  refine ⟨?_, le_rfl, ?_⟩
  · rw [← evalDist_map _ ExtractionInterface.measurable_observation,
      ← StatefulOracle.experiment_map, observation_adaptiveExtractionGame]
  · apply le_of_eq
    rw [OracleComp.evalDist_apply_eq_top_apply_of_finite]
    let _ : MeasurableSpace (Bool × RunOutcome × Option Unit) := ⊤
    refine evalDist.apply_eq_zero_of_disjoint_support (oracle.experiment program)
      MeasurableSpace.measurableSet_top ?_
    intro z hz
    have hprogram := oracle.support_experiment_subset program hz
    unfold program Verifier.adaptiveExtractionGame at hprogram
    obtain ⟨⟨⟨stmt, state⟩, log⟩, -, htagged⟩ := mem_support_bind_peel _ _ hprogram
    obtain ⟨result, hresult, rfl⟩ := mem_support_map_peel (Prod.mk stmt) _ htagged
    rintro ⟨⟨t, ht, wit, hwit, _⟩, hfail⟩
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
