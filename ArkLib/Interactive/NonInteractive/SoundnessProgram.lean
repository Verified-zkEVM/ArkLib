/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.NonInteractive.Security

/-!
# The projected soundness experiment of a non-interactive reduction

`Interactive.NARG.Verifier.soundnessProgram` runs the adaptive soundness experiment of
`Interactive.NARG.Verifier.soundness` and keeps only the chosen statement and the accepted output
statement. `Interactive.NARG.Verifier.soundnessProgram_failureMass` identifies the soundness event
with the event `Interactive.NARG.soundnessFailure` of this projection, so a hybrid argument can
compare projected runs of verifiers with different proof types and oracle interfaces.
-/

@[expose] public section

namespace Interactive

/-- A conjunction of discrete events on two factors is measurable in their product space. -/
theorem measurable_productEvent {A B : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] [DiscreteMeasurableSpace B] (p : A → Prop) (q : B → Prop) :
    MeasurableSet {z : A × B | p z.1 ∧ q z.2} :=
  (measurable_fst (MeasurableSet.of_discrete (s := {a | p a}))).inter
    (measurable_snd (MeasurableSet.of_discrete (s := {b | q b})))

end Interactive

namespace Interactive.NARG

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
open scoped ENNReal

variable {ι StmtIn ProofType StmtOut : Type} {ambient : OracleSpec ι}
  {ProverOut : Transcript plainRoles (Protocol.narg ProofType) → Type}

/-- Forget the transcript and the prover-local result of a one-message run. -/
def soundnessOutcome
    (z : StmtIn × Outcome plainRoles (Protocol.narg ProofType) ProverOut (fun _ => StmtOut)) :
    Option (StmtIn × StmtOut) :=
  z.2.2.2.map (z.1, ·)

/-- False acceptance: an admissible statement outside the language with an accepted output statement
in the output language. -/
def soundnessFailure (inputRelation : PromiseRelation StmtIn)
    (outputRelation : PromiseRelation StmtOut) : Option (StmtIn × StmtOut) → Prop
  | none => False
  | some (stmt, out) => inputRelation.admissible stmt ∧
      ¬ inputRelation.language stmt ∧ outputRelation.language out

/-- The projected failure event agrees with the soundness event of the full run. -/
private theorem soundnessFailure_soundnessOutcome (inputRelation : PromiseRelation StmtIn)
    (outputRelation : PromiseRelation StmtOut)
    (z : StmtIn × Outcome plainRoles (Protocol.narg ProofType) ProverOut (fun _ => StmtOut)) :
    soundnessFailure inputRelation outputRelation (soundnessOutcome z) ↔
      inputRelation.admissible z.1 ∧ ¬ inputRelation.language z.1 ∧
        ∃ t, z.2.2.2 = some t ∧ outputRelation.language t := by
  cases h : z.2.2.2 with
  | none => simp [soundnessOutcome, soundnessFailure, h]
  | some t => simp [soundnessOutcome, soundnessFailure, h]

/-- The one-message soundness experiment, keeping only the chosen statement and the accepted
output statement. -/
def Verifier.soundnessProgram (V : Verifier ambient StmtIn ProofType (fun _ => StmtOut))
    (world : StatefulOracle unifSpec ambient)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg ProofType) ProverOut) :
    ProbComp (Option (StmtIn × StmtOut)) :=
  soundnessOutcome <$> (world.prod (.fresh _)).experiment (V.adaptiveRun adv)

/-- An event of the projected run is the same event of the full run outcome. -/
private theorem Verifier.prEvent_soundnessProgram
    (V : Verifier ambient StmtIn ProofType (fun _ => StmtOut))
    (world : StatefulOracle unifSpec ambient)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg ProofType) ProverOut)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← V.soundnessProgram world adv}[event z] =
      Pr{let z ← (world.prod (.fresh _)).experiment (V.adaptiveRun adv)}[
        event (soundnessOutcome z)] := by
  exact prEvent_map _ soundnessOutcome event

/-- The mass of the soundness event of `Verifier.soundness` is the probability of
`soundnessFailure` in the projected run. -/
theorem Verifier.soundnessProgram_failureMass
    (V : Verifier ambient StmtIn ProofType (fun _ => StmtOut))
    (world : StatefulOracle unifSpec ambient)
    (adv : AdaptiveProver ambient StmtIn (Protocol.narg ProofType) ProverOut)
    (inputRelation : PromiseRelation StmtIn) (outputRelation : PromiseRelation StmtOut) :
    letI : MeasurableSpace StmtIn := ⊤
    letI : MeasurableSpace (Outcome plainRoles (Protocol.narg ProofType) ProverOut
      (fun _ => StmtOut)) := ⊤
    𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun adv)]
      {z | inputRelation.admissible z.1 ∧ ¬ inputRelation.language z.1 ∧
        ∃ t, z.2.2.2 = some t ∧ outputRelation.language t} =
      Pr{let z ← V.soundnessProgram world adv}[
        soundnessFailure inputRelation outputRelation z] := by
  let : MeasurableSpace StmtIn := ⊤
  let : MeasurableSpace (Outcome plainRoles (Protocol.narg ProofType) ProverOut
    (fun _ => StmtOut)) := ⊤
  have hm : MeasurableSet {z : StmtIn × Outcome plainRoles (Protocol.narg ProofType)
      ProverOut (fun _ => StmtOut) |
        inputRelation.admissible z.1 ∧ ¬ inputRelation.language z.1 ∧
          ∃ t, z.2.2.2 = some t ∧ outputRelation.language t} := by
    simpa only [and_assoc] using measurable_productEvent
      (fun s : StmtIn => inputRelation.admissible s ∧ ¬ inputRelation.language s)
      (fun o : Outcome plainRoles (Protocol.narg ProofType) ProverOut
        (fun _ => StmtOut) => ∃ t, o.2.2 = some t ∧ outputRelation.language t)
  rw [← prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp hm)]
  rw [V.prEvent_soundnessProgram world adv]
  have he : (fun z : StmtIn × Outcome plainRoles (Protocol.narg ProofType)
      ProverOut (fun _ => StmtOut) =>
        inputRelation.admissible z.1 ∧ ¬ inputRelation.language z.1 ∧
          ∃ t, z.2.2.2 = some t ∧ outputRelation.language t) =
      (fun z => soundnessFailure inputRelation outputRelation (soundnessOutcome z)) := by
    funext z
    exact propext (soundnessFailure_soundnessOutcome inputRelation outputRelation z).symm
  rw [he]

end Interactive.NARG
