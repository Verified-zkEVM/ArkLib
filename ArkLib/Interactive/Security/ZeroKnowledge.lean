/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Security.Completeness
public import ArkLib.Interactive.Security.Extractor
public import VCVio.EvalDist.DiscreteTVDist

/-!
# Statistical honest-verifier zero knowledge

The honest verifier's view is the shape path, the public transcript and the log of the world
queries that the verifier makes while it decides, with their answers. The verifier has no private
coins, so these determine everything it computes. The log matters because the verifier can read
world state that the prover wrote: a view without it can hide what the verifier learns.

The simulator samples a view from the input statement alone, or fails. A simulator that fails on
a related statement is charged for it, since the honest view never fails. Failure lets a
simulator exist when the view type is empty and no statement is related.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
open scoped ENNReal ProbabilityTheory

/-- The honest verifier's view of an interaction on a fixed statement: the shape path, the
public transcript, and the log of the world queries the verifier makes while it decides. -/
abbrev HonestVerifierView {ι : Type} (ambient : OracleSpec ι) (protocol : Protocol) :=
  (path : Path protocol) × PlainView protocol path × QueryLog ambient

/-- A simulator samples an honest-verifier view from the input statement alone, or returns
`none`. Its type places no running-time bound on the probabilistic computation. -/
abbrev HonestVerifierSimulator {ι : Type} (ambient : OracleSpec ι) (StmtIn : Type)
    (protocol : Protocol) :=
  StmtIn → ProbComp (Option (HonestVerifierView ambient protocol))

namespace Reduction

variable {ι : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {StmtIn : Type} {WitIn : StmtIn → Type} {StmtOut : Path protocol → Type} {ProverOut :
      Generic.Transcript
    plainRoles protocol → Type}
  (R : Reduction ambient protocol StmtIn WitIn StmtOut ProverOut)

/-- Run the honest prover against the verifier and keep the verifier's view: the path, the
public transcript, and the log of the verifier's world queries. The prover's terminal output
computation runs with all its effects before the verifier decides. The prover's private coins and
world queries are not part of the view. -/
def viewProgram (stmt : StmtIn) (wit : WitIn stmt) :
    OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
      (HonestVerifierView ambient protocol) := do
  let ⟨⟨tr, _, _⟩, _, verifierLog⟩ ← R.verifier.runWithLog stmt (R.prover stmt wit)
  pure ⟨Generic.Transcript.path tr, toPlainView protocol tr, verifierLog⟩

/-- The view program runs the prover, then logs the verifier's decision on its transcript.
The prover's query log does not affect the view. -/
theorem viewProgram_eq_bind (stmt : StmtIn) (wit : WitIn stmt) :
    R.viewProgram stmt wit = (do
      let result ← Interaction.TwoParty.Lens.run protocol
        ((R.prover stmt wit).simulate QueryImpl.proverWithCoins)
        (sampler plainRoles protocol QueryImpl.challengeWithCoins)
      let tr : Generic.Transcript plainRoles protocol := result.1
      let view := toPlainView protocol tr
      let (_, log) ←
        (simulateQ QueryImpl.verifierWithCoins.withLogging
          (R.verifier.decide stmt tr.path view).run).run
      pure ⟨tr.path, view, log⟩) := by
  let finish (result : (tr : Generic.Transcript plainRoles protocol) × ProverOut tr × Unit) :
      OracleComp (unifSpec + (ambient + challengeSpec plainRoles protocol))
        (HonestVerifierView ambient protocol) := do
    let tr := result.1
    let view := toPlainView protocol tr
    let (_, log) ← (simulateQ QueryImpl.verifierWithCoins.withLogging
      (R.verifier.decide stmt tr.path view).run).run
    pure (⟨tr.path, view, log⟩ : HonestVerifierView ambient protocol)
  unfold viewProgram Verifier.runWithLog
  simp only [bind_assoc, LawfulMonad.pure_bind]
  exact (bind_map_left Prod.fst _ finish).symm.trans
    (congrArg (fun program => program >>= finish) (fst_map_withWorldQueryLog _))

variable [∀ c, SampleableType (challengeSpec plainRoles protocol c)]
  (world : StatefulOracle unifSpec ambient)

/-- Sample the honest verifier's view, as in [CO25, Definition 7.2], with the verifier's world
queries added. The experiment initializes `world`, draws fresh uniform challenges and private
coins, runs the prover and its terminal computation, and then runs the verifier's decision. -/
def honestVerifierView (stmt : StmtIn) (wit : WitIn stmt) : ProbComp (HonestVerifierView
    ambient protocol) :=
  (world.prod (.fresh _)).experiment (R.viewProgram stmt wit)

/-- For each related statement `stmt` and witness `w`, the total variation distance between
the honest verifier's view and `simulator stmt` is at most `error stmt`. The honest view is
tagged with `some`, so simulator failure counts towards the distance. Each honest experiment
starts with a freshly initialized world. The distance condition of [CO25, §7.1, Definition 7.3]
and [ChiesaYogev2024, Definitions 13.1.6–13.1.7] applies here to an unrestricted simulator. -/
def hvzkWith (inputRelation : Relation StmtIn) (witness : ∀ stmt, inputRelation.Witness stmt
    → WitIn stmt)
    (simulator : HonestVerifierSimulator ambient StmtIn protocol) (error : StmtIn → ℝ≥0∞) :
    Prop :=
  ∀ stmt w, inputRelation.rel stmt w →
    ENNReal.ofReal (discreteTVDist (some <$> R.honestVerifierView world stmt (witness stmt w))
      (simulator stmt)) ≤ error stmt

/-- Statistical honest-verifier zero knowledge means one unrestricted simulator achieves
the stated error on every related statement and witness. The simulator receives only the
statement. -/
def hvzk (inputRelation : Relation StmtIn) (witness : ∀ stmt, inputRelation.Witness stmt →
    WitIn stmt)
    (error : StmtIn → ℝ≥0∞) : Prop :=
  ∃ simulator, R.hvzkWith world inputRelation witness simulator error

variable {R world} {inputRelation : Relation StmtIn} {witness : ∀ stmt,
    inputRelation.Witness stmt → WitIn stmt}

/-- A simulator that achieves one error bound also achieves any larger pointwise bound. -/
theorem hvzkWith_mono {simulator : HonestVerifierSimulator ambient StmtIn protocol}
    {ε δ : StmtIn → ℝ≥0∞}
    (h : R.hvzkWith world inputRelation witness simulator ε) (hle : ε ≤ δ) :
    R.hvzkWith world inputRelation witness simulator δ :=
  fun stmt w hw => (h stmt w hw).trans (hle stmt)

/-- If each statement has the same view distribution for all of its related witnesses, there exists
a simulator with zero error. The simulator may use `fallback` for statements outside the language.
-/
theorem hvzk_of_witness_independent (fallback : HonestVerifierSimulator ambient StmtIn protocol)
    (h : ∀ stmt u v, inputRelation.rel stmt u → inputRelation.rel stmt v →
      R.honestVerifierView world stmt (witness stmt u) =ᵈ
        R.honestVerifierView world stmt (witness stmt v)) :
    R.hvzk world inputRelation witness (fun _ => 0) := by
  classical
  refine ⟨fun stmt => if hs : ∃ w, inputRelation.rel stmt w then
    some <$> R.honestVerifierView world stmt (witness stmt hs.choose) else fallback stmt, ?_⟩
  intro stmt w hw
  have hs : ∃ v, inputRelation.rel stmt v := ⟨w, hw⟩
  have heq := (h stmt w hs.choose hw hs.choose_spec).map some
  simpa only [dite_eq_left hs, discreteTVDist.eq_zero_of_evalDistEq heq,
    ENNReal.ofReal_zero]
    using (le_refl (0 : ℝ≥0∞))

/-- If each statement has at most one related witness, the reduction admits a simulator with
zero error. -/
theorem hvzk_of_uniqueWitness (fallback : HonestVerifierSimulator ambient StmtIn protocol)
    (h : ∀ stmt u v, inputRelation.rel stmt u → inputRelation.rel stmt v → u = v) :
    R.hvzk world inputRelation witness (fun _ => 0) := by
  apply hvzk_of_witness_independent fallback
  intro stmt u v hu hv
  rw [h stmt u v hu hv]

/-- The supremum of `error stmt` over statements in `inputRelation.language` with size at most `n`,
equal to zero when there are no such statements. The supremum is noncomputable. -/
noncomputable def honestVerifierErrorEnvelope (inputRelation : Relation StmtIn)
    (size : StmtIn → ℕ)
    (error : StmtIn → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (stmt ∈ inputRelation.language) (_ : size stmt ≤ n), error stmt

/-- A size envelope bounds the simulator's error on each related input within the size limit. -/
theorem hvzkWith_le_envelope {simulator : HonestVerifierSimulator ambient StmtIn protocol}
    {ε : StmtIn → ℝ≥0∞}
    (h : R.hvzkWith world inputRelation witness simulator ε) (size : StmtIn → ℕ) {n : ℕ}
    {stmt : StmtIn} {w : inputRelation.Witness stmt} (hw : inputRelation.rel stmt w)
      (hs : size stmt ≤ n) :
    ENNReal.ofReal (discreteTVDist (some <$> R.honestVerifierView world stmt (witness stmt w))
      (simulator stmt)) ≤ honestVerifierErrorEnvelope inputRelation size ε n :=
  (h stmt w hw).trans (le_iSup_of_le stmt (le_iSup_of_le ⟨w, hw⟩ (le_iSup_of_le hs le_rfl)))

end Reduction

end Interactive
