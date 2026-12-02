/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
import ArkLib.ProofSystem.Sumcheck.LegacySoundness
import ArkLibTest.ProofSystem.Sumcheck.Soundness
import ArkLib.ProofSystem.Sumcheck.RoundByRound
import ArkLib.ProofSystem.Sumcheck.Knowledge
import ArkLib.ProofSystem.Sumcheck.LegacyCompleteness
import ArkLibTest.Interactive.Support

/-!
# Round-by-round and knowledge soundness of Sumcheck in the interaction layer

Consumers of the transferred security theorems: the round-by-round soundness of the verifier
bounds every prover's success on a false claim by `n * deg / |F|`; the knowledge soundness and the
completeness of the embedded legacy prover hold at concrete parameters.
-/

namespace Sumcheck.RoundByRoundTest

open Polynomial PFunctor Interactive Interaction Interaction.TwoParty.Lens Interactive.Oracle
  OracleComp OracleSpec ProtocolSpec MeasureTheory Interactive.Legacy
  Sumcheck.SoundnessTest
open scoped ENNReal NNReal
open Interactive.TestFixtures

noncomputable section

section Universal

variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F] (n deg : ℕ)
  {d : ℕ} (D : Fin d ↪ F) {ι : Type} (amb : OracleSpec ι)
  {σ : Type} (init : ProbComp σ) (impl : QueryImpl amb (StateT σ ProbComp))

-- Migration row: Sumcheck Interactive/RoundByRound #1.

/-- The verifier is round-by-round sound with error `deg / |F|` at every challenge. -/
example : (verifier F deg n D amb).rbrSoundness impl
    (legacyLang (Spec.relationRound F n deg D 0).language)
    ((legacyLang (Spec.relationRound F n deg D (Fin.last n)).language).const _)
    (@challengeQueryImpl _ oracleSig (protocol F deg n) (challengeSampleable F deg n))
    (fun _ => (((deg : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) :=
  verifier_rbrSoundness F deg n D amb init impl

/-- Every prover, with any output, makes a false claim reach the final language with probability
at most `n * deg / |F|`. -/
theorem false_claim_bound {Out : Transcript oracleSig (protocol F deg n) → Type}
    (P : Prover oracleSig amb (protocol F deg n) Out)
    (stmt : Spec.StatementRound F n 0) (oStmt : ∀ i, Spec.OracleStatement F n deg i)
    (hfalse : (stmt, oStmt) ∉ (Spec.relationRound F n deg D 0).language) :
    letI : MeasurableSpace (Outcome oracleSig (protocol F deg n) Out
      (fun _ => Spec.StatementRound F n (Fin.last n) × (∀ i, Spec.OracleStatement F n deg i))) := ⊤
    𝒟[((StatefulOracle.mk _ init impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable F deg n))).experiment
        (liftComp ((verifier F deg n D amb).run stmt oStmt P) _)] (accepted D) ≤
      (n : ℝ≥0∞) * deg / Fintype.card F := by
  let : MeasurableSpace (Outcome oracleSig (protocol F deg n) Out
      (fun _ => Spec.StatementRound F n (Fin.last n) × (∀ i, Spec.OracleStatement F n deg i))) := ⊤
  let : MeasurableSpace (Spec.StatementRound F n 0 × ∀ i, Spec.OracleStatement F n deg i) := ⊤
  have hs := verifier_soundness_rounds_of_legacy F deg n D amb ⟨_, init, impl⟩ Out
  rw [Interactive.OracleVerifier.classicalModel, AdversaryModel.soundness_ofFamily_iff] at hs
  have h := hs (stmt, oStmt) trivial (by simpa only [legacyLang_language] using hfalse)
    (liftFixtureProver P)
  simp only [liftFixtureProver, Interactive.OracleVerifier.runWithCoins_liftProver] at h
  erw [soundnessEvent_eq] at h
  refine h.trans (le_of_eq ?_)
  rw [ENNReal.coe_mul, ENNReal.coe_div (by simp), mul_div_assoc]
  simp

end Universal

/-! ## Knowledge soundness and legacy completeness at concrete parameters -/

section Concrete

open Sumcheck.CompletenessTest Sumcheck.SingleRoundTest

/-- Five is prime. -/
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {σ : Type} (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))

/-- Two rounds of degree one over `ZMod 5` are knowledge sound with error `2/5`. -/
example :
    letI : MeasurableSpace (Outcome oracleSig (protocol F 1 2)
      (fun _ => (Spec.StatementRound F 2 (Fin.last 2) × (∀ i, Spec.OracleStatement F 2 1 i)) ×
        Unit) (fun _ => Spec.StatementRound F 2 (Fin.last 2) × (∀ i, Spec.OracleStatement F 2 1
          i))) := ⊤
    letI : MeasurableSpace Unit := ⊤
    letI : MeasurableSpace (Spec.StatementRound F 2 0 × ∀ i, Spec.OracleStatement F 2 1 i) := ⊤
    let oracle := (StatefulOracle.mk _ init impl).prod
      (@StatefulOracle.fresh _ _ (challengeSampleable F 1 2))
    let interface := (verifier F 1 2 D₂ ambient).classicalStraightLine
      (Out := fun _ => (Spec.StatementRound F 2 (Fin.last 2) ×
        (∀ i, Spec.OracleStatement F 2 1 i)) × Unit) (Wout := fun _ => Unit)
      (fun _ => Unit) oracle (fun _ o => o.2)
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _) Function.injective_id
    ((verifier F 1 2 D₂ ambient).classicalModel
      (Out := fun _ => (Spec.StatementRound F 2 (Fin.last 2) ×
      (∀ i, Spec.OracleStatement F 2 1 i)) × Unit) oracle
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _)
      Function.injective_id).knowledgeSoundness
      (legacyRel (Spec.relationRound F 2 1 D₂ 0))
      ((legacyRel (Spec.relationRound F 2 1 D₂ (Fin.last 2))).const _)
      (knowledgeJudgementOn (protocol F 1 2) (Spec.relationRound F 2 1 D₂ (Fin.last 2)))
      interface
      (2 / 5) := by
  have h := verifier_knowledgeSoundness F 1 2 D₂ ambient ⟨_, init, impl⟩
  rw [Finset.sum_const, Finset.card_univ, card_challengeIdx, ZMod.card] at h
  have herr : ((2 • (1 / 5) : ℝ≥0) : ℝ≥0∞) = 2 / 5 := by
    norm_num [ENNReal.coe_div]
  dsimp only at h ⊢
  simp only [Nat.cast_one, Nat.cast_ofNat, herr] at h
  exact h

/-- The embedded legacy prover is perfectly complete for three rounds of degree two. -/
example :
    letI : MeasurableSpace (Outcome oracleSig (protocol F 2 3)
      (fun _ => (Spec.StatementRound F 3 (Fin.last 3) × (∀ i, Spec.OracleStatement F 3 2 i)) ×
        Unit) (fun _ => Spec.StatementRound F 3 (Fin.last 3) × (∀ i, Spec.OracleStatement F 3 2
          i))) := ⊤
    Interactive.completeness (legacyRel (Spec.relationRound F 3 2 D₂ 0))
      ((legacyRel (Spec.relationRound F 3 2 D₂ (Fin.last 3))).const _)
      (knowledgeJudgementOn (protocol F 2 3) (Spec.relationRound F 3 2 D₂ (Fin.last 3)))
      (fun x w => 𝒟[((StatefulOracle.mk _ init impl).prod
        (@StatefulOracle.fresh _ _ (challengeSampleable F 2 3))).experiment
        (liftComp ((verifier F 2 3 D₂ ambient).run x.1 x.2
          (legacyProver F 2 3 D₂ ambient x w)) _)]) 0 := by
  have hc := legacyProver_perfectCompleteness F 2 3 D₂ ambient ⟨_, init, impl⟩
  simp only [OracleVerifier.runWithCoins_liftProver] at hc
  exact hc

end Concrete

end

end Sumcheck.RoundByRoundTest

-- Migration row: Sumcheck Interactive/RoundByRound #1 (audit).
run_cmd do
  for decl in [``Sumcheck.RoundByRoundTest.false_claim_bound,
      ``Sumcheck.verifier_rbrSoundness, ``Sumcheck.verifier_rbrKnowledgeSoundness,
      ``Sumcheck.verifier_knowledgeSoundness,
      ``Sumcheck.legacyProver_perfectCompleteness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
