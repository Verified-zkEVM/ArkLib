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

variable {s : Protocol} {T : Path s → Type} {Out : Transcript plainSig s → Type}

/-- Read the prover's claim from its interactive transcript and payload. -/
def readStatement (read : ∀ tr, Out tr → T tr.path) {path : Path s}
    (out : (view : PlainView s path) × Out view.1) : T path :=
  out.1.2 ▸ read out.1.1 out.2

/-- Read the prover's witness for the accepted statement using the original outcome reader. -/
def readWitness {output : PromiseRelation.Family (Path s) T}
    (read : ∀ obs : Outcome plainSig s Out T, ∀ t,
      obs.2.2 = some t → Option ((output (Transcript.path obs.1)).Witness t))
    {path : Path s} (out : (view : PlainView s path) × Out view.1)
    (verdict : Option (T path))
    (t : T path) (h : verdict = some t) : Option ((output path).Witness t) :=
  match path, out with
  | _, ⟨⟨tr, rfl⟩, payload⟩ => read ⟨tr, payload, verdict⟩ t h

end FiatShamir

/-- Fiat–Shamir preserves the completeness error. The source draws fresh challenges, and the
compiled run starts with an empty statement-keyed cache. The output relation is the source
relation at the path supplied as the proof. The one-message protocol has no challenge nodes
of its own. -/
theorem Reduction.fiatShamir_completeness
    {ι : Type} {ambient : OracleSpec ι} {s : Protocol} {S : Type} {W : S → Type}
    {T : Path s → Type} {Out : Transcript plainSig s → Type}
    [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
    [∀ q, SampleableType (challengeSpec plainSig s q)]
    (R : Reduction ambient s S W T Out) (world : StatefulOracle ambient)
    {input : PromiseRelation S} {output : PromiseRelation.Family (Path s) T}
    {readStatement : ∀ tr, Out tr → T tr.path}
    {readWitness : ∀ obs : Outcome plainSig s Out T, ∀ t,
      obs.2.2 = some t → Option ((output (Transcript.path obs.1)).Witness t)}
    {witness : ∀ stmt, input.Witness stmt → W stmt} {ε : ℝ≥0∞}
    (h : R.completeness (world.prod (.fresh _)) input output readStatement readWitness witness ε) :
    R.fiatShamir.completeness ((world.prod (.cached _)).prod (.fresh _))
      input (fun path => output (Protocol.narg.pathEquiv path))
      (fun _ out => FiatShamir.readStatement readStatement out)
      (fun obs => FiatShamir.readWitness readWitness obs.2.1 obs.2.2) witness ε := by
  refine ⟨MeasurableSpace.measurableSet_top, ?_⟩
  intro stmt wit hrel
  have hbound := h.2 stmt wit hrel
  dsimp only at hbound ⊢
  let _ : MeasurableSpace (Outcome plainSig s Out T) := ⊤
  let _ : MeasurableSpace (Outcome plainSig (Protocol.narg (Path s))
      (fun tr => FiatShamir.ProverOutput Out tr.path) (fun p => T (Protocol.narg.pathEquiv p))) := ⊤
  have hf : @Measurable _ _ ⊤ ⊤ (FiatShamir.ofOutcome (Out := Out) (T := T)) :=
    Measurable.of_discrete
  rw [R.experiment_fiatShamir_cached world stmt (witness stmt wit),
    evalDist_map _ hf, Measure.map_apply hf MeasurableSpace.measurableSet_top]
  have hcache := R.verifier.evalDist_experiment_cached_eq_fresh world stmt
    (R.prover stmt (witness stmt wit))
  rw [Reduction.runOutcome, hcache]
  exact hbound

end Interactive
