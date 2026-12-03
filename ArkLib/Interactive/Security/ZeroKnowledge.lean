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
abbrev HonestVerifierView (protocol : Protocol) := (path : Path protocol) × PlainView protocol path

/-- A simulator samples an honest-verifier view from the input statement alone. Its type
places no running-time bound on the probabilistic computation. -/
abbrev HonestVerifierSimulator (StmtIn : Type) (protocol : Protocol) := StmtIn → ProbComp
    (HonestVerifierView protocol)

namespace Reduction

variable {ι : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {StmtIn : Type} {WitIn : StmtIn → Type} {StmtOut : Path protocol → Type} {ProverOut : Transcript
    plainRoles protocol → Type}
  (R : Reduction ambient protocol StmtIn WitIn StmtOut ProverOut)

/-- Run the interaction and retain the path and public view before the verifier decides.
The prover's terminal output computation runs with all its effects before its value is discarded. -/
def viewProgram (stmt : StmtIn) (wit : WitIn stmt) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol)) (HonestVerifierView
      protocol) :=
  (fun r => ⟨Transcript.path r.1, toPlainView protocol r.1⟩) <$>
    Interaction.TwoParty.Lens.run protocol ((R.prover stmt wit).simulate QueryImpl.proverWithCoins)
      (sampler plainRoles protocol QueryImpl.challengeWithCoins)

/-- Running the verifier's decision after `viewProgram` is the same oracle program as running
the full reduction and keeping its path and verdict. Both execute the prover's terminal
computation before running the decision in the resulting world state. -/
theorem viewProgram_bind_decide (stmt : StmtIn) (wit : WitIn stmt) :
    (do
      let ⟨path, view⟩ ← R.viewProgram stmt wit
      let verdict ← simulateQ QueryImpl.verifierWithCoins (R.verifier.decide stmt path view).run
      pure (⟨path, verdict⟩ : (path : Path protocol) × Option (StmtOut path))) =
    (fun r => ⟨Transcript.path r.1, r.2.2⟩) <$> R.runOutcome stmt wit := by
  simp only [viewProgram, runOutcome, Verifier.runWithCoins, Verifier.liftWorld_self,
    bind_map_left, _root_.map_bind, LawfulApplicative.map_pure]

variable [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
  (world : StatefulOracle unifSpec ambient)

/-- Sample the honest verifier's path and public transcript before its decision, as in
[CO25, Definition 7.2]. The experiment initializes `world`, draws fresh uniform challenges and
private coins, and executes the prover's terminal computation before returning the view. -/
def honestVerifierView (stmt : StmtIn) (wit : WitIn stmt) : ProbComp (HonestVerifierView
    protocol) :=
  (world.prod (.fresh _)).experiment (R.viewProgram stmt wit)

/-- For each related statement `stmt` and witness `w`, the total variation distance between
the honest verifier's view and `simulator stmt` is at most `error stmt`. Each honest experiment
starts with a freshly initialized world. The distance condition of [CO25, §7.1, Definition 7.3]
and [ChiesaYogev2024, Definitions 13.1.6–13.1.7] applies here to an unrestricted simulator. -/
def hvzkWith (inputRelation : PromiseRelation StmtIn) (witness : ∀ stmt, inputRelation.Witness stmt
    → WitIn stmt)
    (simulator : HonestVerifierSimulator StmtIn protocol) (error : StmtIn → ℝ≥0∞) : Prop :=
  ∀ stmt w, inputRelation.rel stmt w →
    ENNReal.ofReal (discreteTVDist (R.honestVerifierView world stmt (witness stmt w))
      (simulator stmt)) ≤ error stmt

/-- Statistical honest-verifier zero knowledge means one unrestricted simulator achieves
the stated error on every related statement and witness. The simulator receives only the
statement. -/
def hvzk (inputRelation : PromiseRelation StmtIn) (witness : ∀ stmt, inputRelation.Witness stmt →
    WitIn stmt)
    (error : StmtIn → ℝ≥0∞) : Prop :=
  ∃ simulator, R.hvzkWith world inputRelation witness simulator error

variable {R world} {inputRelation : PromiseRelation StmtIn} {witness : ∀ stmt,
    inputRelation.Witness stmt → WitIn stmt}

/-- A simulator that achieves one error bound also achieves any larger pointwise bound. -/
theorem hvzkWith_mono {simulator : HonestVerifierSimulator StmtIn protocol} {ε δ : StmtIn → ℝ≥0∞}
    (h : R.hvzkWith world inputRelation witness simulator ε) (hle : ε ≤ δ) :
    R.hvzkWith world inputRelation witness simulator δ :=
  fun stmt w hw => (h stmt w hw).trans (hle stmt)

/-- If each statement has the same view distribution for all of its related witnesses, there exists
a simulator with zero error. The simulator may use `fallback` for statements outside the language.
-/
theorem hvzk_of_witness_independent (fallback : HonestVerifierSimulator StmtIn protocol)
    (h : ∀ stmt u v, inputRelation.rel stmt u → inputRelation.rel stmt v →
      R.honestVerifierView world stmt (witness stmt u) =ᵈ
        R.honestVerifierView world stmt (witness stmt v)) :
    R.hvzk world inputRelation witness (fun _ => 0) := by
  classical
  refine ⟨fun stmt => if hs : ∃ w, inputRelation.rel stmt w then
    R.honestVerifierView world stmt (witness stmt hs.choose) else fallback stmt, ?_⟩
  intro stmt w hw
  have hs : ∃ v, inputRelation.rel stmt v := ⟨w, hw⟩
  have heq := h stmt w hs.choose hw hs.choose_spec
  simpa only [dite_eq_left hs, discreteTVDist.eq_zero_of_evalDistEq heq,
    ENNReal.ofReal_zero]
    using (le_refl (0 : ℝ≥0∞))

/-- If each statement has at most one related witness, the reduction admits a simulator with
zero error. -/
theorem hvzk_of_uniqueWitness (fallback : HonestVerifierSimulator StmtIn protocol)
    (h : ∀ stmt u v, inputRelation.rel stmt u → inputRelation.rel stmt v → u = v) :
    R.hvzk world inputRelation witness (fun _ => 0) := by
  apply hvzk_of_witness_independent fallback
  intro stmt u v hu hv
  rw [h stmt u v hu hv]

/-- The supremum of `error stmt` over statements in `inputRelation.language` with size at most `n`,
equal to zero when there are no such statements. The supremum is noncomputable. -/
noncomputable def honestVerifierErrorEnvelope (inputRelation : PromiseRelation StmtIn)
    (size : StmtIn → ℕ)
    (error : StmtIn → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (stmt : StmtIn) (_ : inputRelation.language stmt) (_ : size stmt ≤ n), error stmt

/-- A size envelope bounds the simulator's error on each related input within the size limit. -/
theorem hvzkWith_le_envelope {simulator : HonestVerifierSimulator StmtIn protocol} {ε : StmtIn →
    ℝ≥0∞}
    (h : R.hvzkWith world inputRelation witness simulator ε) (size : StmtIn → ℕ) {n : ℕ}
    {stmt : StmtIn} {w : inputRelation.Witness stmt} (hw : inputRelation.rel stmt w)
      (hs : size stmt ≤ n) :
    ENNReal.ofReal (discreteTVDist (R.honestVerifierView world stmt (witness stmt w))
      (simulator stmt)) ≤ honestVerifierErrorEnvelope inputRelation size ε n :=
  (h stmt w hw).trans (le_iSup_of_le stmt (le_iSup_of_le ⟨w, hw⟩ (le_iSup_of_le hs le_rfl)))

end Reduction

end Interactive
