/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Prototype.WitnessContext.Security
public import ArkLib.Interactive.Legacy.Security
public import ArkLib.ProofSystem.Sumcheck.Knowledge

/-! # Compatibility with legacy output pairs and Sumcheck -/

@[expose] public section

namespace Interactive.WitnessContext.Compat

open PFunctor FreeM Oracle OracleComp OracleSpec MeasureTheory
open scoped ENNReal NNReal

variable {P : PFunctor.{1, 0}} {roles : PFunctor.Lens P rolePoly0}
  {s : FreeM P PUnit} {T : Path s → Type} (O : CtxRelation (Path s) T)

/-- A legacy prover carries an auxiliary claim alongside the submitted witness. -/
abbrev PairOut (tr : Transcript roles s) := T tr.path × Submitted O tr

/-- Keep the transcript and verdict and discard the prover's auxiliary claim. -/
def project (obs : Outcome roles s (PairOut O) T) : Outcome roles s (Submitted O) T :=
  ⟨obs.1, obs.2.1.2, obs.2.2⟩

/-- The fixed product projection reads the same witness for extraction and validity. -/
def pairDecoder :
    Extractor.OutputDecoder (roles := roles) (ProverOut := PairOut O) (WitOut := Submitted O)
      O.toFamily :=
  ⟨fun _ out => some out.1, fun obs _ _ => some obs.2.1.2, fun _ _ w => w⟩

private theorem pairDecoder_valid (obs : Outcome roles s (PairOut O) T) :
    (pairDecoder O).judgement.valid obs ↔ valid O (project O obs) := by
  simp [pairDecoder, project, Extractor.OutputDecoder.judgement, OutputJudgement.ofOutcome,
    OutputJudgement.valid, valid]

section Plain

variable {ι X A : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {U : Path protocol → Type} (output : CtxRelation (Path protocol) U)

/-- Classical knowledge soundness with the legacy auxiliary claim in the prover's output. -/
abbrev plainKnowledgeSoundnessWith (rin : X → A → Prop) (V : Verifier ambient protocol X U)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec plainRoles protocol))
    (E : Extractor.StraightLine ambient protocol (fun _ : X => A) (Submitted output))
    (ε : ℝ≥0∞) : Prop :=
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (Outcome plainRoles protocol (PairOut output) U) := ⊤
  V.classicalKnowledgeSoundnessWith (ProverOut := PairOut (roles := plainRoles) output)
    (WitOut := Submitted (roles := plainRoles) output) oracle (Relation.ofRel rin) output.toFamily
    (pairDecoder (roles := plainRoles) output) E ε

end Plain

section Oracle

variable {ι X A : Type} {ambient : OracleSpec ι} {protocol : OracleProtocol}
  {U : Path protocol → Type} {B : OracleBundle} {D : Path protocol → OracleBundle}
  (output : CtxRelation (Path protocol) (OracleVerifier.Output U D))

/-- Oracle knowledge soundness with the legacy auxiliary claim in the prover's output. -/
abbrev oracleKnowledgeSoundnessWith (rin : X × B.Data → A → Prop)
    (V : OracleVerifier ambient protocol X U B D)
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleRoles protocol))
    (E : Extractor.OracleStraightLine ambient protocol (fun _ : X × B.Data => A) (Submitted output))
    (ε : ℝ≥0∞) : Prop :=
  let : MeasurableSpace (X × B.Data) := ⊤
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace (Outcome oracleRoles protocol (PairOut output)
    (OracleVerifier.Output U D)) := ⊤
  V.classicalKnowledgeSoundnessWith (ProverOut := PairOut (roles := oracleRoles) output)
    (WitOut := Submitted (roles := oracleRoles) output) oracle (Relation.ofRel rin) output.toFamily
    (pairDecoder (roles := oracleRoles) output) E ε

end Oracle

open Legacy

variable {ι X A Y B : Type} {oSpec : OracleSpec ι} {rounds : ℕ} {pSpec : ProtocolSpec rounds}
  [∀ i, SampleableType (pSpec.Challenge i)]

/-- A constant witness carrier represents a legacy relation at every path. -/
abbrev ofSet {C T W : Type} (R : Set (T × W)) : CtxRelation C (fun _ => T) :=
  ⟨fun _ => W, fun _ t w => (t, w) ∈ R⟩

/-- The direct witness event agrees with legacy knowledge soundness and its coin and log routing. -/
theorem legacy_knowledgeSoundnessWith_iff (world : StatefulOracle unifSpec oSpec)
    (V : _root_.Verifier oSpec X Y pSpec) (rin : Set (X × A)) (rout : Set (Y × B))
    (E : _root_.Extractor.StraightlineWithCoins oSpec X A B pSpec) (ε : ℝ≥0) :
    plainKnowledgeSoundnessWith (ofSet rout) (legacyRel rin).rel (embedVerifier V)
      (world.prod (.ofStateless (plainChallengeImpl
        (ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))) (liftExtractor E) ε ↔
    (V.liftOracles (targetSpec := unifSpec + oSpec)).knowledgeSoundnessWith
      world.init world.withImports.impl rin rout (combinedExtractor E) ε :=
  Legacy.knowledgeSoundnessWith_iff world V rin rout E ε

variable {J K : Type} {I : J → Type} {O' : K → Type}
  [∀ i, OracleInterface (pSpec.Message i)] [∀ j, OracleInterface (I j)]
  [∀ k, OracleInterface (O' k)] [∀ t, Inhabited (oSpec.Range t)]

/-- The direct materialized output event agrees with legacy oracle knowledge soundness. -/
theorem legacy_oracleKnowledgeSoundnessWith_iff (world : StatefulOracle unifSpec oSpec)
    (V : _root_.OracleVerifier oSpec X I Y O' pSpec)
    (rin : Set ((X × ∀ i, I i) × A)) (rout : Set ((Y × ∀ i, O' i) × B))
    (E : _root_.Extractor.StraightlineWithCoins oSpec (X × ∀ i, I i) A B pSpec) (ε : ℝ≥0) :
    oracleKnowledgeSoundnessWith (ofSet rout) (legacyRel rin).rel (embedOracleVerifier V)
      (world.prod (.ofStateless (oracleChallengeImpl ProtocolSpec.challengeQueryImpl)))
      (liftOracleExtractor E) ε ↔
    (V.toVerifier.liftOracles (targetSpec := unifSpec + oSpec)).knowledgeSoundnessWith
      world.init world.withImports.impl rin rout (combinedExtractor E) ε :=
  Legacy.oracleKnowledgeSoundnessWith_iff world V rin rout E ε

namespace Sumcheck

open _root_.Sumcheck
open scoped BigOperators

variable (R : Type) [CommSemiring R] [DecidableEq R] [SampleableType R] (deg n : ℕ)
  {d : ℕ} (D : Fin d ↪ R) {ι : Type} (ambient : OracleSpec ι)
  (world : StatefulOracle unifSpec ambient)

/-- Sumcheck has the legacy error sum with the unit witness read from the prover's output pair. -/
theorem verifier_knowledgeSoundness [Fintype R] [IsDomain R] :
    ∃ E, oracleKnowledgeSoundnessWith (ofSet (Spec.relationRound R n deg D (Fin.last n)))
      (legacyRel (Spec.relationRound R n deg D 0)).rel (verifier R deg n D ambient)
      (world.prod (.ofStateless (challengeQueryImpl oracleRoles (protocol R deg n)))) E
      ((∑ _ : (Spec.pSpec R deg n).ChallengeIdx, (deg : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨E, h⟩ := _root_.Sumcheck.verifier_knowledgeSoundness R deg n D ambient world
  exact ⟨E, h⟩

end Sumcheck
end Interactive.WitnessContext.Compat
