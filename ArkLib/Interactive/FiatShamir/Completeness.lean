/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.Compiler
public import ArkLib.Interactive.Security.Completeness

/-!
# Completeness of Fiat–Shamir

The honest compiled prover outputs the statement and witness of the interactive prover, so the
input and output relations are the interactive ones. The compiled reduction with cached
statement-keyed challenges has the same completeness error as the interactive reduction with
fresh challenges.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open MeasureTheory
open scoped ENNReal

/-- Fiat–Shamir preserves the completeness error. The source draws fresh challenges, and the
compiled run starts with an empty statement-keyed cache. The output relation is the source
output relation. The one-message protocol has no challenge nodes
of its own. -/
theorem Reduction.fiatShamir_completeness
    {ι : Type} {ambient : OracleSpec ι} {protocol : ProtocolSpec}
    {StmtIn WitIn StmtOut WitOut : Type}
    [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    (R : Reduction ambient protocol StmtIn WitIn StmtOut WitOut) (world : StatefulOracle
      unifSpec ambient)
    {inputRelation : Set (StmtIn × WitIn)} {outputRelation : Set (StmtOut × WitOut)}
    {ε : ℝ≥0∞}
    (h : R.completeness world inputRelation outputRelation ε) :
    R.fiatShamir.completeness (world.prod (.cached _))
      inputRelation outputRelation ε := by
  intro stmt wit hrel
  have hbound := h stmt wit hrel
  dsimp only at hbound ⊢
  let _ : MeasurableSpace (Outcome plainRoles protocol (fun _ => StmtOut × WitOut) StmtOut) := ⊤
  let _ : MeasurableSpace (Outcome plainRoles (ProtocolSpec.narg (Path protocol))
      (fun _ => StmtOut × WitOut) StmtOut) := ⊤
  have hf : @Measurable _ _ ⊤ ⊤ (FiatShamir.ofOutcome (protocol := protocol)
    (Out := StmtOut × WitOut) (StmtOut := StmtOut)) :=
    Measurable.of_discrete
  change 1 - ε ≤ 𝒟[((world.prod (.cached _)).prod (.fresh _)).experiment
    (R.fiatShamir.runOutcome stmt wit)] _
  rw [R.experiment_fiatShamir world stmt wit,
    evalDist_map _ hf, Measure.map_apply hf MeasurableSpace.measurableSet_top]
  exact hbound

end Interactive
