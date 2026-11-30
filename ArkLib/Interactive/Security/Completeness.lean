/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Model
public import ArkLib.Interactive.Reduction
public import ArkLib.Interactive.Oracle.Reduction

/-!
# Completeness

Completeness is a property of a reduction: of the honest prover and the verifier together. On
every input in the relation, the honest prover's run is accepted with probability at least
`1 - ε`, the two parties agree on the output statement, and the output witness is valid.

`completeness` states this once over an adversary model and an honest choice of its adversaries.
`Reduction.completeness` and `OracleReduction.completeness` specialize it to the classical model
with the reduction's honest prover.
-/

@[expose] public section

universe uA w

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle MeasureTheory
open scoped ENNReal

/-- Completeness is defined once over a model and an honest choice of its adversaries. -/
def completeness {S Obs Ctx : Type} {T : ClaimFamily Ctx} [MeasurableSpace Obs]
    (M : AdversaryModel S Obs) (input : StatementProblem S) (output : Problem T)
    (J : OutputJudgement Obs output)
    (honest : ∀ stmt, input.Witness () stmt → M.Adv stmt) (ε : ℝ≥0∞) : Prop :=
  MeasurableSet {obs | J.honest obs} ∧
  ∀ stmt wit, input.rel () stmt wit →
    1 - ε ≤ M.outcome stmt (honest stmt wit) {obs | J.honest obs}

/-- The ordinary reduction specializes model completeness without changing its experiment. The
output problem's claims are indexed by the shape path. -/
abbrev Reduction.completeness {ι σ : Type} {S : Type} {W : Type} {ambient : OracleSpec ι}
    {s : Protocol} {T : Path s → Type} {Out : Transcript plainSig s → Type}
    (R : Reduction ambient s S W T Out) (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec plainSig s) ProbComp)
    (input : StatementProblem S) (output : PathProblem s T)
    (readStatement : ∀ tr, Out tr → T tr.path)
    (readWitness : ∀ obs : Outcome plainSig s Out T, ∀ t,
      obs.2.2 = some t → output.Witness (Transcript.path obs.1) t)
    (witness : ∀ stmt, input.Witness () stmt → W) (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome plainSig s Out T) := ⊤
  Interactive.completeness (R.verifier.classicalModel init impl challenges) input output
    (OutputJudgement.ofOutcome output readStatement readWitness)
    (fun stmt w => R.prover stmt (witness stmt w)) ε

/-- The oracle reduction specializes model completeness without changing its experiment. The
honest prover receives the input oracle data with the statement. The output problem's claims, an
output statement together with output oracle data, are indexed by the shape path. -/
abbrev OracleReduction.completeness {ι σ : Type} {S : Type} {W : Type} {ambient : OracleSpec ι}
    {s : OracleProtocol} {T : Path s → Type} {inputs : OracleBundle}
    {outputs : Path s → OracleBundle} {Out : Transcript oracleSig s → Type}
    (R : OracleReduction ambient s S inputs W T outputs Out) (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (challenges : QueryImpl (challengeSpec oracleSig s) ProbComp)
    (input : StatementProblem (S × inputs.Data))
    (output : PathProblem s (OracleVerifier.Output T outputs))
    (readStatement : ∀ tr, Out tr → OracleVerifier.Output T outputs tr.path)
    (readWitness : ∀ obs : Outcome oracleSig s Out (OracleVerifier.Output T outputs), ∀ t,
      obs.2.2 = some t → output.Witness (Transcript.path obs.1) t)
    (witness : ∀ stmt, input.Witness () stmt → W) (ε : ℝ≥0∞) : Prop :=
  letI : MeasurableSpace (Outcome oracleSig s Out (OracleVerifier.Output T outputs)) := ⊤
  Interactive.completeness (R.verifier.classicalModel init impl challenges) input output
    (OutputJudgement.ofOutcome output readStatement readWitness)
    (fun stmt w => R.prover stmt.1 stmt.2 (witness stmt w)) ε

end Interactive
