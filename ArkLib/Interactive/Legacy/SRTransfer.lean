/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Legacy.SRBridge
public import ArkLib.Interactive.Legacy.Security

/-!
# Security transfers for the legacy single-salt game

The plain protocol tree records earlier prover messages and the salt in each challenge node.
Earlier challenge answers appear in the transcript. The correspondence of keys preserves the
prover's move budget and the failure probability. Each transfer assumes a finite challenge key
type and a legacy initializer with the uniform table law.
-/

@[expose] public section

namespace Interactive.Legacy

open OracleComp OracleSpec ProtocolSpec MeasureTheory PFunctor.FreeM
open Interactive.Oracle
open scoped ENNReal

/-- Sample the challenge at a node from the corresponding legacy round. -/
@[reducible]
def srChallengeSampleable {n : ℕ} (Salt : Type) (pSpec : ProtocolSpec n)
    [sample : ∀ i, SampleableType (pSpec.Challenge i)]
    (node : ChallengeNode plainRoles (saltedProtocol Salt pSpec)) :
    SampleableType (challengeSpec plainRoles (saltedProtocol Salt pSpec) node) :=
  let key := ((), node)
  let round := (srKeyEquiv Unit Salt pSpec key).1
  letI : SampleableType
      ((srVerifierMessageOracle (Unit × Salt) pSpec).Range (srKeyEquiv Unit Salt pSpec key)) :=
    sample round
  SampleableType.ofEquiv (srAnswerEquiv Unit Salt pSpec key).symm

section Native

variable {S T W : Type} {s : Protocol} {Out : S → Path s → Type}
  [DecidableEq S] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)]
  (V : Interactive.Verifier []ₒ s S (fun _ => T))
  (counts : ℕ ⊕ (PEmpty ⊕ (S × ChallengeNode plainRoles s)) → Prop) [DecidablePred counts]
  (Q : ℕ) (ε : ENNReal)

/-- Empty-world keyed soundness at `Q` is equivalent to bounding the soundness failure
probability by `ε` for every prover output family and every prover within `Q`. -/
theorem srSoundness_iff_program (langIn : Set S) (langOut : Set T) :
    V.srSoundness srEmptyWorld counts (legacyLang langIn) ((legacyLang langOut).const _) Q ε ↔
      ∀ (Out : S → Path s → Type) (adv : SRProver []ₒ S s Out), IsQueryBoundP adv counts Q →
        Pr{let obs ← (srEmptyWorld.prod (.cached _)).experiment (srGame V adv)}[
          _root_.Verifier.StateRestoration.soundnessFailureEvent langIn langOut
            (obs.stmt, obs.verdict)] ≤ ε := by
  let : MeasurableSpace S := ⊤
  let : ∀ (Out : S → Path s → Type), MeasurableSpace (SROutcome []ₒ S s Out (fun _ => T)) :=
    fun _ => ⊤
  have same (Out : S → Path s → Type) (adv : SRProver []ₒ S s Out) :
      let p := (srEmptyWorld.prod (.cached _)).experiment
        ((fun (obs : SROutcome []ₒ S s Out (fun _ => T)) => (obs.stmt, obs)) <$> srGame V adv)
      𝒟[p] {z | (legacyLang langIn).admissible z.1 ∧ ¬ (legacyLang langIn).language z.1 ∧
          ∃ t, z.2.verdict = some t ∧ (legacyLang langOut).language t} =
        Pr{let obs ← (srEmptyWorld.prod (.cached _)).experiment (srGame V adv)}[
          _root_.Verifier.StateRestoration.soundnessFailureEvent langIn langOut
            (obs.stmt, obs.verdict)] := by
    let event (z : S × SROutcome []ₒ S s Out (fun _ => T)) :=
      (legacyLang langIn).admissible z.1 ∧ ¬ (legacyLang langIn).language z.1 ∧
        ∃ t, z.2.verdict = some t ∧ (legacyLang langOut).language t
    have hm : MeasurableSet {z | event z} :=
      (measurable_fst (MeasurableSet.of_discrete
        (s := {x | (legacyLang langIn).admissible x}))).inter
        ((measurable_fst (MeasurableSet.of_discrete
          (s := {x | ¬ (legacyLang langIn).language x}))).inter
            (measurable_snd (MeasurableSet.of_discrete
              (s := {x : SROutcome []ₒ S s Out (fun _ => T) |
                ∃ t, x.verdict = some t ∧ (legacyLang langOut).language t}))))
    dsimp only
    rw [← prEvent_eq_evalDist _ event (measurableSet_setOfPred.mp hm),
      StatefulOracle.experiment_map, prEvent_map]
    apply prEvent_congr
    rintro ⟨stmt, path, view, out, verdict, ap, vp⟩
    cases verdict <;>
      simp [event, _root_.Verifier.StateRestoration.soundnessFailureEvent, and_comm]
  constructor
  · intro h Out adv hAdv
    rw [← same Out adv]
    exact h Out ⟨adv, hAdv⟩
  · intro h Out adv
    exact (same Out adv.val).le.trans (h Out adv.val adv.property)

end Native

section Knowledge

variable {S W : Type} {s : Protocol} {Out : S → Path s → Type}
  [DecidableEq S] [DecidableEq (ChallengeNode plainRoles s)]
  [∀ q, SampleableType (challengeSpec plainRoles s q)]
  (V : Interactive.Verifier []ₒ s S (fun _ => Bool))
  (counts : ℕ ⊕ (PEmpty ⊕ (S × ChallengeNode plainRoles s)) → Prop) [DecidablePred counts]
  (Q : ℕ) (ε : ENNReal)

local notation "Obs" => SROutcome []ₒ S s Out (fun _ => Bool)
local notation "AcceptRelation" => PromiseRelation.const (legacyRel IP.acceptRelation) (Path s)
local notation "witness" => (fun _ _ _ _ _ => some ())
local notation "readOut" => (fun _ _ _ => id)

/-- For an empty-world Boolean verifier with unit output witness, keyed knowledge soundness
with `E` at `Q` is equivalent to bounding the extraction failure probability by `ε` for
every prover within `Q`. -/
theorem srKnowledgeSoundnessWith_iff_program
    (relation : Set (S × W)) (E : SRExtractor []ₒ S s (fun _ => W) (fun _ _ => Unit)) :
    V.srKnowledgeSoundnessWith (Out := Out) srEmptyWorld counts (legacyRel relation)
      AcceptRelation SROutcome.verdict witness readOut E Q ε ↔
      ∀ adv : SRProver []ₒ S s Out, IsQueryBoundP adv counts Q →
        Pr{let z ← ((srEmptyWorld.prod (.cached _)).experiment
          (srExtractionGame V (output := AcceptRelation) witness readOut E adv))}[
            relationKSFailEvent relation IP.acceptRelation (z.1, z.2.2, z.2.1.verdict, ())]
            ≤ ε := by
  let : MeasurableSpace S := ⊤
  let : MeasurableSpace Obs := ⊤
  let : MeasurableSpace W := ⊤
  have same (adv : SRProver []ₒ S s Out) :
      let J : OutputJudgement Obs AcceptRelation :=
        SROutcome.outputJudgement AcceptRelation SROutcome.verdict witness
      let p := (srEmptyWorld.prod (.cached _)).experiment
        (srExtractionGame V (output := AcceptRelation) witness readOut E adv)
      𝒟[p] {z | (legacyRel relation).admissible z.1 ∧ J.valid z.2.1 ∧
          ∀ wit ∈ z.2.2, ¬ (legacyRel relation).rel z.1 wit} =
        Pr{let z ← p}[
          relationKSFailEvent relation IP.acceptRelation (z.1, z.2.2, z.2.1.verdict, ())] := by
    let J : OutputJudgement Obs AcceptRelation :=
        SROutcome.outputJudgement AcceptRelation SROutcome.verdict witness
    let event (z : Σ _ : S, Obs × Option W) :=
      (legacyRel relation).admissible z.1 ∧ J.valid z.2.1 ∧
        ∀ wit ∈ z.2.2, ¬ (legacyRel relation).rel z.1 wit
    have hm : MeasurableSet {z | event z} := by
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro stmt
      change MeasurableSet {z : Obs × Option W |
        True ∧ J.valid z.1 ∧ ∀ wit ∈ z.2, (stmt, wit) ∉ relation}
      simp only [true_and]
      exact (measurable_fst (MeasurableSet.of_discrete (s := {x | J.valid x}))).inter
        (measurable_snd (MeasurableSet.of_discrete
          (s := {x | ∀ wit ∈ x, (stmt, wit) ∉ relation})))
    dsimp only
    rw [← prEvent_eq_evalDist _ event (measurableSet_setOfPred.mp hm)]
    apply prEvent_congr
    rintro ⟨stmt, obs, out⟩
    rw [relationKSFailEvent_iff]
    have hv :
        (SROutcome.outputJudgement (Out := Out) AcceptRelation SROutcome.verdict
          witness).valid obs ↔ ∃ y ∈ obs.verdict, (y, ()) ∈ IP.acceptRelation := by
      simp [OutputJudgement.valid, SROutcome.outputJudgement, IP.acceptRelation]
    simp [event, J, hv, and_comm]
  constructor
  · intro h adv hAdv
    rw [← same adv]
    exact (h ⟨adv, hAdv⟩).2.2
  · intro h adv
    refine ⟨V.srExtractionInterface_marginal srEmptyWorld counts Q (output := AcceptRelation)
      witness readOut E adv,
      le_rfl, ?_⟩
    exact (same adv.val).le.trans (h adv.val adv.property)

end Knowledge

section Uniform

variable {S T W Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {Out : S → Path (saltedProtocol Salt pSpec) → Type}

local notation "LegacyTableSpec" => srVerifierMessageOracle (S × Salt) pSpec

variable [Finite (srVerifierMessageOracle (S × Salt) pSpec).Domain]
  [DecidableEq S] [DecidableEq (ChallengeNode plainRoles (saltedProtocol Salt pSpec))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol Salt pSpec) q)]

local notation "Tree" => saltedProtocol Salt pSpec
local notation "legacyCounts" => _root_.Verifier.StateRestoration.isSrChallengeMove
  (StmtIn := S) (Salt := Salt) (pSpec := pSpec) (oSpec := []ₒ)
local notation "AcceptRelation" => PromiseRelation.const (legacyRel IP.acceptRelation) (Path Tree)

/-- Single-salt legacy SR soundness with uniform table sampling gives keyed SR soundness.
Each keyed query costs one legacy move, and both games have the same error. -/
theorem srSoundness_of_legacy
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : _root_.Verifier []ₒ S T pSpec)
    (langIn : Set S) (langOut : Set T) (Q : ℕ) (ε : ENNReal)
    (h : _root_.Verifier.StateRestoration.soundnessQueryBounded
      init IP.emptyImpl langIn langOut V legacyCounts Q ε) :
    (embedSaltedVerifier Salt V).srSoundness srEmptyWorld (srCounts S Salt pSpec)
      (legacyLang langIn) ((legacyLang langOut).const _) Q ε := by
  apply (srSoundness_iff_program _ _ _ _ langIn langOut).mpr
  intro Out adv hAdv
  rw [srSoundnessFailure_eq_legacy init hInit]
  exact h (lowerSRProver adv) (lowerSRProver_bound adv hAdv)

/-- An unbounded legacy SR soundness bound applies at every keyed query budget. -/
theorem srSoundness_of_legacy_unbounded
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : _root_.Verifier []ₒ S T pSpec)
    (langIn : Set S) (langOut : Set T) (ε : ENNReal)
    (h : _root_.Verifier.StateRestoration.soundness
      init IP.emptyImpl langIn langOut V ε) (Q : ℕ) :
    (embedSaltedVerifier Salt V).srSoundness srEmptyWorld (srCounts S Salt pSpec)
      (legacyLang langIn) ((legacyLang langOut).const _) Q ε :=
  srSoundness_of_legacy init hInit V langIn langOut Q ε (fun P _ => h P)

/-- Under uniform challenge sampling, a fixed legacy IP extractor with error at most `ε` for
provers within budget `Q` gives a fixed keyed extractor with the same guarantee. The output
decoder always returns the unit witness. The embedded extractor reads the statement, salt,
completed transcript and move log. -/
theorem srKnowledgeSoundnessWith_of_legacy
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : IP.Verifier S pSpec)
    (relation : Set (S × W)) (E : IP.SRExtractor S W pSpec (Salt := Salt)) (Q : ℕ) (ε : ENNReal)
    (h : ∀ P : IP.SRProver S pSpec (Salt := Salt),
      P.IsQueryBoundP (publicQuerySelector legacyCounts) Q →
        IP.srKnowledgeSoundnessFailureProb init relation V E P ≤ ε) :
    (embedSaltedVerifier Salt V).srKnowledgeSoundnessWith (Out := Out)
      srEmptyWorld (srCounts S Salt pSpec) (legacyRel relation) AcceptRelation
      SROutcome.verdict (fun _ _ _ _ _ => some ()) (fun _ _ _ => id) (embedSRExtractor E) Q ε := by
  apply (srKnowledgeSoundnessWith_iff_program _ _ _ _ relation (embedSRExtractor E)).mpr
  intro adv hAdv
  rw [srKnowledgeFailure_eq_legacy init hInit]
  exact h (lowerSRProver adv) (lowerSRProver_bound adv hAdv)

/-- A legacy reduction bound for the IP acceptance relation and the reduction form of `E`
implies keyed knowledge soundness with the embedded `E` at the same budget and error under
uniform challenge sampling. -/
theorem srKnowledgeSoundnessWith_of_legacyReduction
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : IP.Verifier S pSpec)
    (relation : Set (S × W)) (E : IP.SRExtractor S W pSpec (Salt := Salt)) (Q : ℕ) (ε : ENNReal)
    (h : _root_.Verifier.StateRestoration.knowledgeSoundnessQueryBoundedWithExtractor
      init IP.emptyImpl relation IP.acceptRelation V E.toReduction legacyCounts Q ε) :
    (embedSaltedVerifier Salt V).srKnowledgeSoundnessWith (Out := Out)
      srEmptyWorld (srCounts S Salt pSpec) (legacyRel relation) AcceptRelation
      SROutcome.verdict (fun _ _ _ _ _ => some ()) (fun _ _ _ => id) (embedSRExtractor E) Q ε := by
  apply srKnowledgeSoundnessWith_of_legacy init hInit V relation E Q ε
  intro P hP
  apply h P.toReduction
  simpa only [IP.SRProver.toReduction, isQueryBoundP_map_iff] using hP

/-- A legacy IP knowledge guarantee gives keyed SR knowledge soundness at the same budget
and error. The extractor translation is independent of the prover and budget. -/
theorem srKnowledgeSoundness_of_legacy
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : IP.Verifier S pSpec)
    (relation : Set (S × W)) (Q : ℕ) (ε : ENNReal)
    (h : ∃ E : IP.SRExtractor S W pSpec (Salt := Salt),
      ∀ P : IP.SRProver S pSpec (Salt := Salt),
        P.IsQueryBoundP (publicQuerySelector legacyCounts) Q →
          IP.srKnowledgeSoundnessFailureProb init relation V E P ≤ ε) :
    (embedSaltedVerifier Salt V).srKnowledgeSoundness (Out := Out)
      srEmptyWorld (srCounts S Salt pSpec) (legacyRel relation) AcceptRelation
      SROutcome.verdict (fun _ _ _ _ _ => some ()) (fun _ _ _ => id) Q ε := by
  obtain ⟨E, hE⟩ := h
  exact ⟨embedSRExtractor E, srKnowledgeSoundnessWith_of_legacy init hInit V relation E Q ε hE⟩

/-- If one legacy IP extractor achieves `error Q` at every budget `Q`, one keyed extractor
achieves those bounds under uniform challenge sampling. -/
theorem srKnowledgeSoundness_uniform_of_legacy
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : IP.Verifier S pSpec)
    (relation : Set (S × W)) (error : ℕ → ENNReal)
    (h : ∃ E : IP.SRExtractor S W pSpec (Salt := Salt),
      ∀ Q (P : IP.SRProver S pSpec (Salt := Salt)),
        P.IsQueryBoundP (publicQuerySelector legacyCounts) Q →
          IP.srKnowledgeSoundnessFailureProb init relation V E P ≤ error Q) :
    ∃ E : SRExtractor []ₒ S Tree (fun _ => W) (fun _ _ => Unit), ∀ Q,
      (embedSaltedVerifier Salt V).srKnowledgeSoundnessWith (Out := Out)
        srEmptyWorld (srCounts S Salt pSpec) (legacyRel relation) AcceptRelation
        SROutcome.verdict (fun _ _ _ _ _ => some ()) (fun _ _ _ => id) E Q (error Q) := by
  obtain ⟨E, hE⟩ := h
  exact ⟨embedSRExtractor E, fun Q =>
    srKnowledgeSoundnessWith_of_legacy init hInit V relation E Q _ (hE Q)⟩

end Uniform

end Interactive.Legacy
