/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.FiatShamir.Compiler
public import ArkLib.Interactive.Security.Completeness

/-!
# Completeness of Fiat–Shamir

The honest compiled prover retains its interactive transcript and output as a local payload.
The output relation and its readers transfer along the path sent as the proof. The compiled
reduction with cached statement-keyed challenges has the same completeness error as the
interactive reduction with fresh challenges.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle OracleSpec
open MeasureTheory
open scoped ENNReal

namespace FiatShamir

variable {protocol : Protocol} {StmtOut : Path protocol → Type} {ProverOut : Transcript plainRoles
    protocol → Type}

/-- Read the prover's optional claim from its retained transcript and payload. Transport the
result to the proof path. -/
def readStatement (read : ∀ tr, ProverOut tr → Option (StmtOut tr.path)) {path : Path protocol}
    (out : (view : PlainView protocol path) × ProverOut view.1) : Option (StmtOut path) :=
  out.1.2 ▸ read out.1.1 out.2

/-- Decode an optional witness for the accepted statement by reading the retained transcript,
payload and verdict as an interactive outcome. -/
def readWitness {outputRelation : PromiseRelation.Family (Path protocol) StmtOut}
    (read : ∀ obs : Outcome plainRoles protocol ProverOut StmtOut, ∀ t,
      obs.2.2 = some t → Option ((outputRelation (Transcript.path obs.1)).Witness t))
    {path : Path protocol} (out : (view : PlainView protocol path) × ProverOut view.1)
    (verdict : Option (StmtOut path))
    (t : StmtOut path) (h : verdict = some t) : Option ((outputRelation path).Witness t) :=
  match path, out with
  | _, ⟨⟨tr, rfl⟩, payload⟩ => read ⟨tr, payload, verdict⟩ t h

end FiatShamir

/-- Fiat–Shamir preserves the completeness error. The source draws fresh challenges, and the
compiled run starts with an empty statement-keyed cache. The output relation is the source
relation at the path supplied as the proof. The one-message protocol has no challenge nodes
of its own. -/
theorem Reduction.fiatShamir_completeness
    {ι : Type} {ambient : OracleSpec ι} {protocol : Protocol} {StmtIn : Type} {WitIn : StmtIn →
      Type}
    {StmtOut : Path protocol → Type} {ProverOut : Transcript plainRoles protocol → Type}
    [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    (R : Reduction ambient protocol StmtIn WitIn StmtOut ProverOut) (world : StatefulOracle
      unifSpec ambient)
    {inputRelation : PromiseRelation StmtIn} {outputRelation : PromiseRelation.Family
      (Path protocol) StmtOut}
    {readStatement : ∀ tr, ProverOut tr → Option (StmtOut tr.path)}
    {readWitness : ∀ obs : Outcome plainRoles protocol ProverOut StmtOut, ∀ t,
      obs.2.2 = some t → Option ((outputRelation (Transcript.path obs.1)).Witness t)}
    {witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt} {ε : ℝ≥0∞}
    (h : R.completeness (world.prod (.fresh _)) inputRelation outputRelation readStatement
      readWitness witness ε) :
    R.fiatShamir.completeness ((world.prod (.cached _)).prod (.fresh _))
      inputRelation (fun path => outputRelation (Protocol.narg.pathEquiv path))
      (fun _ out => FiatShamir.readStatement readStatement out)
      (fun obs => FiatShamir.readWitness readWitness obs.2.1 obs.2.2) witness ε := by
  refine ⟨MeasurableSpace.measurableSet_top, ?_⟩
  intro stmt wit hrel
  have hbound := h.2 stmt wit hrel
  dsimp only at hbound ⊢
  let _ : MeasurableSpace (Outcome plainRoles protocol ProverOut StmtOut) := ⊤
  let _ : MeasurableSpace (Outcome plainRoles (Protocol.narg (Path protocol))
      (fun tr => FiatShamir.ProverOutput ProverOut tr.path) (fun path => StmtOut
        (Protocol.narg.pathEquiv path))) := ⊤
  have hf : @Measurable _ _ ⊤ ⊤ (FiatShamir.ofOutcome (ProverOut := ProverOut)
    (StmtOut := StmtOut)) :=
    Measurable.of_discrete
  rw [R.experiment_fiatShamir world stmt (witness stmt wit),
    evalDist_map _ hf, Measure.map_apply hf MeasurableSpace.measurableSet_top]
  exact hbound

end Interactive
