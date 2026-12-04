/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.NonInteractive.Logged

/-!
# Marginal and bad event of the one-message extraction game

For any world, verifier, output reader, extractor and adaptive prover of a one-message protocol:

* `NARG.Verifier.experiment_adaptiveExtractionGame_marginal`: discarding the extracted witness of
  the adaptive extraction game gives the law of the adaptive run, which is the marginal condition
  of `NARG.Verifier.knowledgeSoundnessWith`;
* `NARG.Verifier.experiment_adaptiveExtractionGame_bad_eq`: the mass of the extraction failure
  event `NARG.extractionFailure` in the extraction game equals its probability in the world
  experiment of `NARG.extractionProgram`.
-/

@[expose] public section

namespace Interactive

open PFunctor FreeM OracleSpec OracleComp Oracle MeasureTheory Interaction.TwoParty.Lens
open scoped ENNReal

variable {ι StmtIn ProofType : Type} {ambient : OracleSpec ι}
  {StmtOut : ProofType → Type}
  {ProverOut WitOut : Transcript plainRoles (Protocol.narg ProofType) → Type}
  {WitIn : StmtIn → Type}

/-- The extraction failure event: admissible input, valid decoded output and no valid
extracted input witness. -/
def NARG.extractionFailure {O : Type} (inputRelation : PromiseRelation StmtIn)
    (valid : StmtIn → O → Prop)
    (z : (stmt : StmtIn) × O × Option (inputRelation.Witness stmt)) : Prop :=
  inputRelation.admissible z.1 ∧ valid z.1 z.2.1 ∧ ∀ w ∈ z.2.2, ¬ inputRelation.rel z.1 w

/-- With discrete measurable spaces, the extraction failure event is measurable. -/
private theorem NARG.measurableSet_extractionFailure {O : Type} [MeasurableSpace O]
    [DiscreteMeasurableSpace O] (inputRelation : PromiseRelation StmtIn)
    [∀ stmt, MeasurableSpace (inputRelation.Witness stmt)]
    [∀ stmt, DiscreteMeasurableSpace (inputRelation.Witness stmt)] (valid : StmtIn → O → Prop) :
    MeasurableSet {z | NARG.extractionFailure inputRelation valid z} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro stmt
  change MeasurableSet {z : O × Option (inputRelation.Witness stmt) |
      inputRelation.admissible stmt ∧ valid stmt z.1 ∧ ∀ w ∈ z.2, ¬ inputRelation.rel stmt w}
  by_cases ha : inputRelation.admissible stmt
  · simp only [ha, true_and]
    exact (measurable_fst (MeasurableSet.of_discrete (s := {o | valid stmt o}))).inter
      (measurable_snd (MeasurableSet.of_discrete (s := {o | ∀ w ∈ o, ¬ inputRelation.rel stmt w})))
  · simp [ha]

local notation "RunOutcome" => Outcome plainRoles (Protocol.narg ProofType) ProverOut
  (fun path => StmtOut (Protocol.narg.pathEquiv path))

/-- The logged run of the one-message prover and of the verifier's decision: the statement, the
outcome, the prover's log and the decision log. -/
private def loggedRun (V : NARG.Verifier ambient StmtIn ProofType StmtOut)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg ProofType) ProverOut) :
    OracleComp (unifSpec + ambient)
      ((_ : StmtIn) × RunOutcome × (QueryLog (unifSpec + ambient) × QueryLog ambient)) := do
  let (z, log) ← adv.nargProgram.withQueryLog
  let tr : Transcript plainRoles (Protocol.narg ProofType) := ⟨z.2.1, ()⟩
  let (verdict, decision) ← liftComp (V.decide z.1 tr.path (toPlainView _ tr)).run.withQueryLog
    (unifSpec + ambient)
  pure ⟨z.1, ⟨tr, z.2.2, verdict⟩, (log, decision)⟩

/-- The extraction step after the logged run. -/
private def extractAfter
    (reader : StmtIn → Extractor.OutputReader
      (protocol := Protocol.narg ProofType) (ProverOut := ProverOut) (WitOut := WitOut)
      (StmtOut := fun path => StmtOut (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine ambient (Protocol.narg ProofType) WitIn WitOut)
    (a : (_ : StmtIn) × RunOutcome × (QueryLog (unifSpec + ambient) × QueryLog ambient)) :
    OracleComp (unifSpec + ambient) (Option (WitIn a.1)) :=
  match h : a.2.1.2.2 with
  | none => pure none
  | some t => (reader a.1 a.2.1 t h).elim (pure none) fun out =>
      (E a.1 a.2.1.1 out a.2.2.1.publicQueries a.2.2.2).run

/-- Without the witness, the extraction program is the logged run followed by a discarded
extraction step. -/
private theorem observation_map_extractionProgram
    (V : NARG.Verifier ambient StmtIn ProofType StmtOut)
    (reader : StmtIn → Extractor.OutputReader
      (protocol := Protocol.narg ProofType) (ProverOut := ProverOut) (WitOut := WitOut)
      (StmtOut := fun path => StmtOut (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine ambient (Protocol.narg ProofType) WitIn WitOut)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg ProofType) ProverOut) :
    ExtractionInterface.observation <$> NARG.extractionProgram V reader E adv =
      loggedRun V adv >>= fun a =>
        (fun _ => (a.1, a.2.1)) <$> extractAfter reader E a := by
  simp only [NARG.extractionProgram, loggedRun, _root_.map_bind, bind_assoc,
    LawfulMonad.pure_bind]
  refine bind_congr fun x => bind_congr fun d => ?_
  rcases d with ⟨_ | t, decision⟩
  · simp [extractAfter, ExtractionInterface.observation]
  · simp only [extractAfter, map_eq_bind_pure_comp, bind_assoc, LawfulMonad.pure_bind]
    rfl

/-- Dropping the query log recovers the program. -/
private theorem fst_map_withQueryLog_run {κ α : Type} {spec : OracleSpec κ}
    (p : OracleComp spec α) : Prod.fst <$> p.withQueryLog = p :=
  loggingOracle.fst_map_run_simulateQ p

/-- Without its logs, the logged run is the program of the adaptive run. -/
private theorem observation_map_loggedRun (V : NARG.Verifier ambient StmtIn ProofType StmtOut)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg ProofType) ProverOut) :
    (fun a => (a.1, a.2.1)) <$> loggedRun V adv = (do
      let (stmt, ⟨p, out⟩) ← adv.nargProgram
      let tr : Transcript plainRoles (Protocol.narg ProofType) := ⟨p, ()⟩
      let v ← liftComp (V.decide stmt tr.path (toPlainView _ tr)).run (unifSpec + ambient)
      pure (stmt, (⟨tr, out, v⟩ : RunOutcome))) := by
  conv_rhs => rw [← fst_map_withQueryLog_run adv.nargProgram, bind_map_left]
  simp only [loggedRun, _root_.map_bind, LawfulApplicative.map_pure]
  refine bind_congr fun x => ?_
  conv_rhs => rw [← fst_map_withQueryLog_run (OptionT.run _), liftComp_map, bind_map_left]

/-- The marginal condition of `NARG.Verifier.knowledgeSoundnessWith` holds for every world,
output reader, extractor and adaptive prover: discarding the extracted witness of the adaptive
extraction game gives the law of the adaptive run. -/
theorem NARG.Verifier.experiment_adaptiveExtractionGame_marginal
    (V : NARG.Verifier ambient StmtIn ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (reader : StmtIn → Extractor.OutputReader
      (protocol := Protocol.narg ProofType) (ProverOut := ProverOut) (WitOut := WitOut)
      (StmtOut := fun path => StmtOut (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine ambient (Protocol.narg ProofType) WitIn WitOut)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg ProofType) ProverOut) :
    letI : MeasurableSpace StmtIn := ⊤
    letI : MeasurableSpace RunOutcome := ⊤
    letI : ∀ stmt, MeasurableSpace (WitIn stmt) := fun _ => ⊤
    𝒟[(world.prod (.fresh _)).experiment (V.adaptiveExtractionGame reader E adv)].map
        ExtractionInterface.observation =
      𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun adv)] := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  let : ∀ stmt, MeasurableSpace (WitIn stmt) := fun _ => ⊤
  rw [← evalDist_map _ ExtractionInterface.measurable_observation,
    NARG.adaptiveExtractionGame_eq, NARG.adaptiveRun_eq,
    Protocol.narg.experiment_prod _ (.fresh _) PUnit.unit rfl,
    Protocol.narg.experiment_prod _ (.fresh _) PUnit.unit rfl, ← StatefulOracle.experiment_map,
    observation_map_extractionProgram, ← observation_map_loggedRun]
  refine EvalDistEq.evalDist_eq ?_
  simp only [StatefulOracle.experiment, StatefulOracle.runGame]
  refine EvalDistEq.bind_right (m := ProbComp) _ fun st => ?_
  exact run'_bind_map_const _ _ _ _ st

/-- The mass of the extraction failure event in the adaptive extraction game is its probability
in the world experiment of `NARG.extractionProgram`. -/
theorem NARG.Verifier.experiment_adaptiveExtractionGame_bad_eq
    (V : NARG.Verifier ambient StmtIn ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (inputRelation : PromiseRelation StmtIn)
    (reader : StmtIn → Extractor.OutputReader
      (protocol := Protocol.narg ProofType) (ProverOut := ProverOut) (WitOut := WitOut)
      (StmtOut := fun path => StmtOut (Protocol.narg.pathEquiv path)))
    (E : Extractor.StraightLine ambient (Protocol.narg ProofType) inputRelation.Witness WitOut)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg ProofType) ProverOut)
    (valid : StmtIn → RunOutcome → Prop) :
    letI : MeasurableSpace StmtIn := ⊤
    letI : MeasurableSpace RunOutcome := ⊤
    letI : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt) := fun _ => ⊤
    𝒟[(world.prod (.fresh _)).experiment (V.adaptiveExtractionGame reader E adv)]
        {z | NARG.extractionFailure inputRelation valid z} =
      Pr{let z ← world.experiment (NARG.extractionProgram V reader E adv)}[
        NARG.extractionFailure inputRelation valid z] := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace RunOutcome := ⊤
  let : ∀ stmt, MeasurableSpace (inputRelation.Witness stmt) := fun _ => ⊤
  rw [← prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp
      (NARG.measurableSet_extractionFailure inputRelation valid)),
    NARG.adaptiveExtractionGame_eq, Protocol.narg.experiment_prod _ (.fresh _) PUnit.unit rfl]

end Interactive
