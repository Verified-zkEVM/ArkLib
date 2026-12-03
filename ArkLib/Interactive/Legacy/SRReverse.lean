/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Legacy.SRBridge
public import ArkLib.Interactive.Legacy.SRInverse
public import ArkLib.Interactive.Legacy.SRTransfer

/-!
# Security from the keyed game to the legacy game

Raising a prover preserves its budget. Lowering it back to the legacy interface recovers the
original oracle program. The reverse transfers use the same failure probabilities and error.
-/

@[expose] public section

namespace Interactive.Legacy

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec ProtocolSpec
open Interactive.Oracle
open scoped ENNReal

variable {StmtIn Salt T W : Type} {n : ℕ} {pSpec : ProtocolSpec n}

/-- Lowering a raised legacy prover recovers its original program. -/
theorem lowerSRProver_raiseSRProver (P : IP.SRProver StmtIn pSpec (Salt := Salt)) :
    lowerSRProver (raiseSRProver P) = P := by
  unfold lowerSRProver raiseSRProver
  rw [simulateQ_map, simulateQ_srLegacyRoute_srNativeRoute, Functor.map_map]
  have same : (fun z : (StmtIn × Salt) × pSpec.Messages =>
      srLegacyOutput (Out := fun _ _ => Unit)
        ⟨z.1.1, ⟨z.1.2, srMessagesPath pSpec z.2⟩, ()⟩) = id := by
    funext z
    rcases z with ⟨⟨stmt, salt⟩, messages⟩
    change ((stmt, salt), srPathMessages pSpec (srMessagesPath pSpec messages)) = _
    simp only [srPathMessages_messagesPath, id_eq]
  change (fun z : (StmtIn × Salt) × pSpec.Messages =>
    srLegacyOutput (Out := fun _ _ => Unit)
      ⟨z.1.1, ⟨z.1.2, srMessagesPath pSpec z.2⟩, ()⟩) <$> P = _
  rw [same, LawfulFunctor.id_map]

private theorem srExtraction_verdict_marginal {protocol : Protocol}
    [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
    [∀ q, SampleableType (challengeSpec plainRoles protocol q)]
    (V : Interactive.Verifier []ₒ protocol StmtIn (fun _ => Bool))
    (E : SRExtractor []ₒ StmtIn protocol (fun _ => W) (fun _ _ => Unit))
    (adv : SRProver []ₒ StmtIn protocol (fun _ _ => Unit)) :
    let world := srEmptyWorld.prod (StatefulOracle.cached (keyedChallengeSpec StmtIn protocol))
    (fun z => (z.1, z.2.1.verdict)) <$> world.experiment
        (srExtractionGame V
          (outputRelation := (legacyRel IP.acceptRelation).const _) (fun _ _ _ _ _ => some ())
          (fun _ _ _ => id) E adv) =ᵈ
      (fun obs => (obs.stmt, obs.verdict)) <$> world.experiment (srGame V adv) := by
  exact srExtractionGame_marginal V _ (outputRelation := (legacyRel IP.acceptRelation).const _)
    (fun _ _ _ _ _ => some ()) (fun _ _ _ => id) E adv (fun stmt obs => (stmt, obs.verdict))

section Uniform

local notation "LegacyTableSpec" => srVerifierMessageOracle (StmtIn × Salt) pSpec

variable [Finite (srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain]
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (saltedProtocol Salt pSpec))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol Salt pSpec) q)]

local notation "Tree" => saltedProtocol Salt pSpec
local notation "legacyCounts" => _root_.Verifier.StateRestoration.isSrChallengeMove
  (StmtIn := StmtIn) (Salt := Salt) (pSpec := pSpec) (oSpec := []ₒ)
local notation "AcceptRelation" => PromiseRelation.const (legacyRel IP.acceptRelation) (Path Tree)

/-- Keyed SR soundness implies legacy single-salt SR soundness at the same budget and error. -/
theorem srSoundness_to_legacy
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : _root_.Verifier []ₒ StmtIn T pSpec)
    (langIn : Set StmtIn) (langOut : Set T) (Q : ℕ) (ε : ENNReal)
    (h : (embedSaltedVerifier Salt V).srSoundness srEmptyWorld (srCounts StmtIn Salt pSpec)
      (legacyLang langIn) ((legacyLang langOut).const _) Q ε) :
    _root_.Verifier.StateRestoration.soundnessQueryBounded
      init IP.emptyImpl langIn langOut V legacyCounts Q ε := by
  intro P hP
  have hbound := (srSoundness_iff_program _ _ _ _ langIn langOut).mp h
    (fun _ _ => Unit) (raiseSRProver P) (raiseSRProver_bound P hP)
  rwa [srSoundnessFailure_eq_legacy init hInit, lowerSRProver_raiseSRProver] at hbound

/-- The keyed bound for a translated extractor gives the legacy bound for the original extractor.
Both games have the same budget and error. -/
theorem srKnowledgeSoundnessWith_to_legacy
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : IP.Verifier StmtIn pSpec)
    (relation : Set (StmtIn × W)) (E : IP.SRExtractor StmtIn W pSpec (Salt := Salt)) (Q : ℕ)
      (ε : ENNReal)
    (h : (embedSaltedVerifier Salt V).srKnowledgeSoundnessWith (Out := fun _ _ => Unit)
      srEmptyWorld (srCounts StmtIn Salt pSpec) (legacyRel relation) AcceptRelation
      SROutcome.verdict (fun _ _ _ _ _ => some ()) (fun _ _ _ => id) (embedSRExtractor E) Q ε) :
    ∀ P : IP.SRProver StmtIn pSpec (Salt := Salt),
      P.IsQueryBoundP (publicQuerySelector legacyCounts) Q →
        IP.srKnowledgeSoundnessFailureProb init relation V E P ≤ ε := by
  intro P hP
  have hbound := (srKnowledgeSoundnessWith_iff_program _ _ _ _ relation (embedSRExtractor E)).mp h
    (raiseSRProver P) (raiseSRProver_bound P hP)
  rwa [srKnowledgeFailure_eq_legacy init hInit, lowerSRProver_raiseSRProver] at hbound

local notation "Payload" => fun (_ : StmtIn) (_ : Path Tree) => Unit
local notation "witness" => fun _ _ _ _ _ => some ()
local notation "readWitness" => fun _ _ _ => id

private noncomputable def srChooseExtractor (relation : Set (StmtIn × W)) :
    IP.SRExtractor StmtIn W pSpec (Salt := Salt) :=
  fun x _ _ _ => OptionT.mk (pure (relation.chooseWitness x))

omit [Finite (srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain]
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles Tree)]
  [∀ q, SampleableType (challengeSpec plainRoles Tree q)] in
private theorem srChooseExtractor_failure
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (V : IP.Verifier StmtIn pSpec) (relation : Set (StmtIn × W))
    (P : IP.SRProver StmtIn pSpec (Salt := Salt)) :
    IP.srKnowledgeSoundnessFailureProb init relation V (srChooseExtractor relation) P =
      _root_.Verifier.StateRestoration.soundnessFailureProb
        init IP.emptyImpl relation.language {true} V P := by
  unfold IP.srKnowledgeSoundnessFailureProb
    _root_.Verifier.StateRestoration.knowledgeSoundnessFailureProb
    _root_.Verifier.StateRestoration.soundnessFailureProb
  rw [srLegacyKnowledgeExperiment, srLegacySoundnessExperiment]
  apply prEvent_bind_congr
  intro table
  have erase : Prod.fst <$> simulateQ (srFixedTableImpl table) P.withQueryLog =
      simulateQ (srFixedTableImpl table) P := by
    rw [← simulateQ_map]
    exact congrArg (simulateQ (srFixedTableImpl table)) (loggingOracle.fst_map_run_simulateQ P)
  rw [← erase, bind_map_left]
  apply prEvent_bind_congr
  rintro ⟨⟨⟨stmt, salt⟩, messages⟩, log⟩
  classical
  simp only [srChooseExtractor, OptionT.run_mk, LawfulMonad.pure_bind, prEvent_pure]
  apply congrArg (fun e : Prop => if e then (1 : ENNReal) else 0)
  rw [relationKSFailEvent_iff, Set.forall_mem_chooseWitness_notMem_iff]
  cases (V.verify stmt (messages.transcriptOfTable (stmt, salt) table)).run.runEmpty <;>
    simp [IP.acceptRelation, _root_.Verifier.StateRestoration.soundnessFailureEvent, and_comm]

/-- A keyed knowledge guarantee yields legacy IP knowledge soundness with the same budget and
error. As both notions allow unbounded extraction, a fixed legacy extractor can select a witness
from the statement alone whenever one exists. -/
theorem srKnowledgeSoundness_to_legacy
    (init : ProbComp (QueryImpl LegacyTableSpec Id))
    (hInit : SamplesRandomFunction init)
    (V : IP.Verifier StmtIn pSpec)
    (relation : Set (StmtIn × W)) (Q : ℕ) (ε : ENNReal)
    (h : (embedSaltedVerifier Salt V).srKnowledgeSoundness (Out := Payload)
      srEmptyWorld (srCounts StmtIn Salt pSpec) (legacyRel relation) AcceptRelation
      SROutcome.verdict witness readWitness Q ε) :
    ∃ E : IP.SRExtractor StmtIn W pSpec (Salt := Salt), ∀ P : IP.SRProver StmtIn pSpec
      (Salt := Salt),
      P.IsQueryBoundP (publicQuerySelector legacyCounts) Q →
        IP.srKnowledgeSoundnessFailureProb init relation V E P ≤ ε := by
  obtain ⟨E, hE⟩ := h
  refine ⟨srChooseExtractor relation, fun P hP => ?_⟩
  let adv := raiseSRProver P
  have hbound := (srKnowledgeSoundnessWith_iff_program _ _ _ _ relation E).mp hE
    adv (raiseSRProver_bound P hP)
  let event := _root_.Verifier.StateRestoration.soundnessFailureEvent relation.language {true}
  have marginal := srExtraction_verdict_marginal (embedSaltedVerifier Salt V) E adv
  have observe := marginal.prEvent_eq event
  rw [prEvent_map, prEvent_map, srSoundnessFailure_eq_legacy init hInit,
    lowerSRProver_raiseSRProver] at observe
  rw [srChooseExtractor_failure init, ← observe]
  refine (prEvent_mono _ _ _ fun z hz => ?_).trans hbound
  obtain ⟨stmt, obs, out⟩ := z
  cases verdict : obs.verdict with
  | none =>
    change event (stmt, obs.verdict) at hz
    rw [verdict] at hz
    exact (show False from hz).elim
  | some y =>
    have hy : y ∈ ({true} : Set Bool) ∧ stmt ∉ relation.language := by
      simpa only [event, verdict, _root_.Verifier.StateRestoration.soundnessFailureEvent] using hz
    exact (relationKSFailEvent_iff _ _ _ _ _ _).mpr
      ⟨fun w _ => (Set.not_mem_language_iff _ _).1 hy.2 w, y, rfl, hy.1⟩

end Uniform

end Interactive.Legacy
