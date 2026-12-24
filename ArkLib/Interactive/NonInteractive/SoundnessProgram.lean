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

namespace Interactive.NARG

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

variable {ι StmtIn ProofType StmtOut : Type} {ambient : OracleSpec ι}
  {ProverOut : Transcript (ProtocolSpec.narg ProofType) → Type}

/-- Forget the transcript and the prover-local result of a one-message run. -/
def soundnessOutcome
    (z : StmtIn × Outcome plainRoles (ProtocolSpec.narg ProofType) ProverOut StmtOut) :
    Option (StmtIn × StmtOut) :=
  z.2.2.2.map (z.1, ·)

/-- False acceptance: a statement outside the input language with an accepted output statement
in the output language. -/
def soundnessFailure (inputLanguage : Set StmtIn)
    (outputLanguage : Set StmtOut) : Option (StmtIn × StmtOut) → Prop
  | none => False
  | some (stmt, out) => stmt ∉ inputLanguage ∧ out ∈ outputLanguage

/-- The projected failure event agrees with the soundness event of the full run. -/
private theorem soundnessFailure_soundnessOutcome (inputLanguage : Set StmtIn)
    (outputLanguage : Set StmtOut)
    (z : StmtIn × Outcome plainRoles (ProtocolSpec.narg ProofType) ProverOut StmtOut) :
    soundnessFailure inputLanguage outputLanguage (soundnessOutcome z) ↔
      z.1 ∉ inputLanguage ∧
        ∃ t, z.2.2.2 = some t ∧ t ∈ outputLanguage := by
  cases h : z.2.2.2 with
  | none => simp [soundnessOutcome, soundnessFailure, h]
  | some t => simp [soundnessOutcome, soundnessFailure, h]

/-- The one-message soundness experiment, keeping only the chosen statement and the accepted
output statement. -/
def Verifier.soundnessProgram (V : Verifier ambient StmtIn ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (adv : AdaptiveProver ambient StmtIn (ProtocolSpec.narg ProofType) ProverOut) :
    ProbComp (Option (StmtIn × StmtOut)) :=
  soundnessOutcome <$> (world.prod (.fresh _)).experiment (V.adaptiveRun adv)

/-- An event of the projected run is the same event of the full run outcome. -/
private theorem Verifier.prEvent_soundnessProgram
    (V : Verifier ambient StmtIn ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (adv : AdaptiveProver ambient StmtIn (ProtocolSpec.narg ProofType) ProverOut)
    (event : Option (StmtIn × StmtOut) → Prop) :
    Pr{let z ← V.soundnessProgram world adv}[event z] =
      Pr{let z ← (world.prod (.fresh _)).experiment (V.adaptiveRun adv)}[
        event (soundnessOutcome z)] := by
  exact prEvent_map _ soundnessOutcome event

/-- The mass of the soundness event of `Verifier.soundness` is the probability of
`soundnessFailure` in the projected run. -/
theorem Verifier.soundnessProgram_failureMass
    (V : Verifier ambient StmtIn ProofType StmtOut)
    (world : StatefulOracle unifSpec ambient)
    (adv : AdaptiveProver ambient StmtIn (ProtocolSpec.narg ProofType) ProverOut)
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut) :
    letI : MeasurableSpace (StmtIn × Outcome plainRoles (ProtocolSpec.narg ProofType) ProverOut
      StmtOut) := ⊤
    𝒟[(world.prod (.fresh _)).experiment (V.adaptiveRun adv)]
      {z | z.1 ∉ inputLanguage ∧ ∃ t, z.2.2.2 = some t ∧ t ∈ outputLanguage} =
      Pr{let z ← V.soundnessProgram world adv}[
        soundnessFailure inputLanguage outputLanguage z] := by
  let : MeasurableSpace (StmtIn × Outcome plainRoles (ProtocolSpec.narg ProofType) ProverOut
    StmtOut) := ⊤
  rw [← prEvent_eq_evalDist_of_discrete, V.prEvent_soundnessProgram world adv]
  have h : (fun z : StmtIn × Outcome plainRoles (ProtocolSpec.narg ProofType) ProverOut StmtOut =>
      z.1 ∉ inputLanguage ∧ ∃ t, z.2.2.2 = some t ∧ t ∈ outputLanguage) =
      (fun z => soundnessFailure inputLanguage outputLanguage (soundnessOutcome z)) := by
    funext z
    exact propext (soundnessFailure_soundnessOutcome inputLanguage outputLanguage z).symm
  rw [h]

end Interactive.NARG
