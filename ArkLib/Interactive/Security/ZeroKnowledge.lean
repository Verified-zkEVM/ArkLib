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

The honest experiment returns the path and public transcript before the verifier decides.
The verifier's decision can also depend on the world state left by the prover.
The simulator samples a view from the input statement alone.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp Oracle
open scoped ENNReal ProbabilityTheory

/-- The shape path and public transcript of an interaction on a fixed statement. -/
abbrev HonestVerifierView (s : Protocol) := (p : Path s) × PlainView s p

/-- A simulator samples an honest-verifier view from the input statement alone. Its type
places no running-time bound on the probabilistic computation. -/
abbrev HonestVerifierSimulator (S : Type) (s : Protocol) := S → ProbComp (HonestVerifierView s)

namespace Reduction

variable {ι : Type} {ambient : OracleSpec ι} {s : Protocol}
  {S : Type} {W : S → Type} {T : Path s → Type} {Out : Transcript plainRoles s → Type}
  (R : Reduction ambient s S W T Out)

/-- Run the interaction and retain the path and public view before the verifier decides.
The prover's terminal output computation runs with all its effects before its value is discarded. -/
def viewProgram (stmt : S) (wit : W stmt) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles s)) (HonestVerifierView s) :=
  (fun r => ⟨Transcript.path r.1, toPlainView s r.1⟩) <$>
    Interaction.TwoParty.Lens.run s ((R.prover stmt wit).simulate QueryImpl.proverWithCoins)
      (sampler plainRoles s QueryImpl.challengeWithCoins)

/-- Running the verifier's decision after `viewProgram` is the same oracle program as running
the full reduction and keeping its path and verdict. Both execute the prover's terminal
computation before running the decision in the resulting world state. -/
theorem viewProgram_bind_decide (stmt : S) (wit : W stmt) :
    (do
      let ⟨p, view⟩ ← R.viewProgram stmt wit
      let verdict ← simulateQ QueryImpl.verifierWithCoins (R.verifier.decide stmt p view).run
      pure (⟨p, verdict⟩ : (p : Path s) × Option (T p))) =
    (fun r => ⟨Transcript.path r.1, r.2.2⟩) <$> R.runOutcome stmt wit := by
  simp only [viewProgram, runOutcome, Verifier.runWithCoins, Verifier.liftWorld_self,
    bind_map_left, _root_.map_bind, LawfulApplicative.map_pure]

variable [∀ c, SampleableType (challengeSpec plainRoles s c)]
  (world : StatefulOracle unifSpec ambient)

/-- Sample the honest verifier's path and public transcript before its decision, as in
[CO25, Definition 7.2]. The experiment initializes `world`, draws fresh uniform challenges and
private coins, and executes the prover's terminal computation before returning the view. -/
def honestVerifierView (stmt : S) (wit : W stmt) : ProbComp (HonestVerifierView s) :=
  (world.prod (.fresh _)).experiment (R.viewProgram stmt wit)

/-- For each related statement `stmt` and witness `w`, the total variation distance between
the honest verifier's view and `simulator stmt` is at most `error stmt`. Each honest experiment
starts with a freshly initialized world. The distance condition of [CO25, §7.1, Definition 7.3]
and [ChiesaYogev2024, Definitions 13.1.6–13.1.7] applies here to an unrestricted simulator. -/
def hvzkWith (input : PromiseRelation S) (witness : ∀ stmt, input.Witness stmt → W stmt)
    (simulator : HonestVerifierSimulator S s) (error : S → ℝ≥0∞) : Prop :=
  ∀ stmt w, input.rel stmt w →
    ENNReal.ofReal (discreteTVDist (R.honestVerifierView world stmt (witness stmt w))
      (simulator stmt)) ≤ error stmt

/-- Statistical honest-verifier zero knowledge means one unrestricted simulator achieves
the stated error on every related statement and witness. The simulator receives only the
statement. -/
def hvzk (input : PromiseRelation S) (witness : ∀ stmt, input.Witness stmt → W stmt)
    (error : S → ℝ≥0∞) : Prop :=
  ∃ simulator, R.hvzkWith world input witness simulator error

variable {R world} {input : PromiseRelation S} {witness : ∀ stmt, input.Witness stmt → W stmt}

/-- A simulator that achieves one error bound also achieves any larger pointwise bound. -/
theorem hvzkWith_mono {simulator : HonestVerifierSimulator S s} {ε δ : S → ℝ≥0∞}
    (h : R.hvzkWith world input witness simulator ε) (hle : ε ≤ δ) :
    R.hvzkWith world input witness simulator δ :=
  fun stmt w hw => (h stmt w hw).trans (hle stmt)

/-- If each statement has the same view law for all of its related witnesses, there exists a
simulator with zero error. The simulator may use `fallback` for statements outside the language. -/
theorem hvzk_of_witness_independent (fallback : HonestVerifierSimulator S s)
    (h : ∀ stmt u v, input.rel stmt u → input.rel stmt v →
      R.honestVerifierView world stmt (witness stmt u) =ᵈ
        R.honestVerifierView world stmt (witness stmt v)) :
    R.hvzk world input witness (fun _ => 0) := by
  classical
  refine ⟨fun stmt => if hs : ∃ w, input.rel stmt w then
    R.honestVerifierView world stmt (witness stmt hs.choose) else fallback stmt, ?_⟩
  intro stmt w hw
  have hs : ∃ v, input.rel stmt v := ⟨w, hw⟩
  have heq := h stmt w hs.choose hw hs.choose_spec
  simpa only [dite_eq_left hs, discreteTVDist.eq_zero_of_evalDistEq heq,
    ENNReal.ofReal_zero]
    using (le_refl (0 : ℝ≥0∞))

/-- If each statement has at most one related witness, the reduction admits a simulator with
zero error. -/
theorem hvzk_of_uniqueWitness (fallback : HonestVerifierSimulator S s)
    (h : ∀ stmt u v, input.rel stmt u → input.rel stmt v → u = v) :
    R.hvzk world input witness (fun _ => 0) := by
  apply hvzk_of_witness_independent fallback
  intro stmt u v hu hv
  rw [h stmt u v hu hv]

/-- The supremum of `error stmt` over statements in `input.language` with size at most `n`,
equal to zero when there are no such statements. The supremum is noncomputable. -/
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
