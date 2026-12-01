/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.Completeness
public import VCVio.EvalDist.DiscreteTVDist

/-!
# Statistical honest-verifier zero knowledge

The simulator receives the input statement and samples the path and public transcript of one
honest interaction. Both distributions include all runs up to the verifier's decision.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle
open scoped ENNReal ProbabilityTheory

/-- A simulator for [CO25, Definition 7.3] samples the public view from the statement alone.
The simulator has no computational bound. -/
abbrev HonestVerifierSimulator (S : Type) (s : Protocol) :=
  S → ProbComp ((p : Path s) × PlainView s p)

namespace Reduction

variable {ι : Type} {ambient : OracleSpec ι} {s : Protocol}
  {S : Type} {W : S → Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}
  (R : Reduction ambient s S W T Out)

/-- Run the interaction and retain the path and public view before the verifier decides. -/
def viewProgram (stmt : S) (wit : W stmt) :
    OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) ((p : Path s) × PlainView s p) :=
  (fun r => ⟨Transcript.path r.1, toPlainView s r.1⟩) <$>
    Interaction.TwoParty.Lens.run s ((R.prover stmt wit).simulate QueryImpl.proverWithCoins)
      (sampler plainSig s QueryImpl.challengeWithCoins)

/-- Running the decision after the view gives the path and verdict of the full run. The bind
preserves the oracle state between the interaction and the decision. -/
theorem viewProgram_bind_decide (stmt : S) (wit : W stmt) :
    (do
      let ⟨p, view⟩ ← R.viewProgram stmt wit
      let verdict ← simulateQ QueryImpl.verifierWithCoins (R.verifier.decide stmt p view).run
      pure (⟨p, verdict⟩ : (p : Path s) × Option (T p))) =
    (fun r => ⟨Transcript.path r.1, r.2.2⟩) <$> R.runOutcome stmt wit := by
  simp only [viewProgram, runOutcome, Verifier.runWithCoins, Verifier.liftWorld_self,
    bind_map_left, _root_.map_bind, LawfulApplicative.map_pure]

variable [∀ c, SampleableType (challengeSpec plainSig s c)] (world : StatefulOracle ambient)

/-- The honest verifier's view in [CO25, Definition 7.2]. Fresh challenges and private prover
coins are uniform. The view excludes the prover's output and the verifier's decision. -/
def honestVerifierView (stmt : S) (wit : W stmt) : ProbComp ((p : Path s) × PlainView s p) :=
  experiment (world.prod (.fresh _)) (R.viewProgram stmt wit)

/-- Statistical honest-verifier zero knowledge with a supplied simulator
[CO25, Definition 7.3], [ChiesaYogev2024, Definition 13.1.7]. Each statement starts with a
freshly initialized world. For provers with shared oracle access the bound is per statement.
A joint bound conditional on an earlier observer's history requires a separate definition. -/
def hvzkWith (input : PromiseRelation S) (witness : ∀ stmt, input.Witness stmt → W stmt)
    (simulator : HonestVerifierSimulator S s) (error : S → ℝ≥0∞) : Prop :=
  ∀ stmt w, input.rel stmt w →
    ENNReal.ofReal (discreteTVDist (R.honestVerifierView world stmt (witness stmt w))
      (simulator stmt)) ≤ error stmt

/-- A reduction is statistically honest-verifier zero knowledge if a simulator achieves the
stated error on every related input. -/
def hvzk (input : PromiseRelation S) (witness : ∀ stmt, input.Witness stmt → W stmt)
    (error : S → ℝ≥0∞) : Prop :=
  ∃ simulator, R.hvzkWith world input witness simulator error

variable {R world} {input : PromiseRelation S} {witness : ∀ stmt, input.Witness stmt → W stmt}

/-- A simulator that achieves one error bound also achieves any larger pointwise bound. -/
theorem hvzkWith_mono {simulator : HonestVerifierSimulator S s} {ε δ : S → ℝ≥0∞}
    (h : R.hvzkWith world input witness simulator ε) (hle : ε ≤ δ) :
    R.hvzkWith world input witness simulator δ :=
  fun stmt w hw => (h stmt w hw).trans (hle stmt)

/-- If all related witnesses give the same view law, classical choice supplies a perfect
simulator. An arbitrary prover witness suffices outside the language. -/
theorem hvzk_of_witness_independent [∀ stmt, Nonempty (W stmt)]
    (h : ∀ stmt u v, input.rel stmt u → input.rel stmt v →
      R.honestVerifierView world stmt (witness stmt u) =ᵈ
        R.honestVerifierView world stmt (witness stmt v)) :
    R.hvzk world input witness (fun _ => 0) := by
  classical
  let choose (stmt : S) := if hs : ∃ w, input.rel stmt w then witness stmt hs.choose
    else Classical.choice (inferInstance : Nonempty (W stmt))
  refine ⟨fun stmt => R.honestVerifierView world stmt (choose stmt), ?_⟩
  intro stmt w hw
  have hs : ∃ v, input.rel stmt v := ⟨w, hw⟩
  have heq := h stmt w hs.choose hw hs.choose_spec
  simpa only [choose, dite_eq_left hs, discreteTVDist.eq_zero_of_evalDistEq heq,
    ENNReal.ofReal_zero]
    using (le_refl (0 : ℝ≥0∞))

/-- If each true statement has a unique related witness, every reduction admits a classical
simulator with zero error. -/
theorem hvzk_of_uniqueWitness [∀ stmt, Nonempty (W stmt)]
    (h : ∀ stmt u v, input.rel stmt u → input.rel stmt v → u = v) :
    R.hvzk world input witness (fun _ => 0) := by
  apply hvzk_of_witness_independent
  intro stmt u v hu hv
  rw [h stmt u v hu hv]

/-- The largest stated error over related statements of size at most `n`, or zero if
there are no such statements. The supremum is noncomputable. -/
noncomputable def honestVerifierErrorEnvelope (input : PromiseRelation S) (size : S → ℕ)
    (error : S → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (stmt : S) (_ : input.language stmt) (_ : size stmt ≤ n), error stmt

/-- A size envelope bounds the simulator's error on each related input within the size limit. -/
theorem hvzkWith_le_envelope {simulator : HonestVerifierSimulator S s} {ε : S → ℝ≥0∞}
    (h : R.hvzkWith world input witness simulator ε) (size : S → ℕ) {n : ℕ}
    {stmt : S} {w : input.Witness stmt} (hw : input.rel stmt w) (hs : size stmt ≤ n) :
    ENNReal.ofReal (discreteTVDist (R.honestVerifierView world stmt (witness stmt w))
      (simulator stmt)) ≤ honestVerifierErrorEnvelope input size ε n :=
  (h stmt w hw).trans (le_iSup_of_le stmt (le_iSup_of_le ⟨w, hw⟩ (le_iSup_of_le hs le_rfl)))

end Reduction

end Interactive
