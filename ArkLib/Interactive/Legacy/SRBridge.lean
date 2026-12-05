/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Legacy.SRCompletion
public import ArkLib.Interactive.Legacy.SRLegacyRun
public import ArkLib.Interactive.Legacy.SRNativeRun
public import ArkLib.Interactive.Legacy.SRRoute
public import ArkLib.Interactive.Security.StateRestoration.Notions
public import ArkLib.OracleReduction.Security.OracleSampling

/-!
# Comparing the single-salt state-restoration games

The legacy prover queries the relabelled keys and returns the salt and prover messages on
the selected path. The input statement, challenge answers and move budget are preserved.
-/

@[expose] public section

namespace Interactive.Legacy

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec ProtocolSpec

variable {StmtIn Salt T W : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {Out : StmtIn → Path (saltedProtocol Salt pSpec) → Type}

local notation "K" => keyedChallengeSpec StmtIn (saltedProtocol Salt pSpec)
local notation "L" => srVerifierMessageOracle (StmtIn × Salt) pSpec
local notation "tableImpl" => fun table : QueryImpl L Id => srFixedTableImpl
  (srTransportTable (srKeyEquiv StmtIn Salt pSpec) (srAnswerEquiv StmtIn Salt pSpec) table)

/-- Return the input statement, the salt and the legacy prover messages encoded by the path. -/
def srLegacyOutput (a : (stmt : StmtIn) × (path : Path (saltedProtocol Salt pSpec))
    × Out stmt path) :
    (StmtIn × Salt) × pSpec.Messages :=
  ((a.1, a.2.1.1), srPathMessages pSpec a.2.1.2)

/-- Simulate a keyed prover in the single-salt legacy game. -/
def lowerSRProver (adv : SRProver []ₒ StmtIn (saltedProtocol Salt pSpec) Out) :
    IP.SRProver StmtIn pSpec (Salt := Salt) :=
  srLegacyOutput <$> simulateQ (srLegacyRoute StmtIn Salt pSpec) adv

/-- Translating a prover with budget `Q` gives a legacy prover with budget `Q`. -/
theorem lowerSRProver_bound (adv : SRProver []ₒ StmtIn (saltedProtocol Salt pSpec) Out) {Q : ℕ}
    (h : adv.IsQueryBoundP (srCounts StmtIn Salt pSpec) Q) :
    (lowerSRProver adv).IsQueryBoundP (publicQuerySelector
      (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Salt) (oSpec := []ₒ))) Q := by
  rw [lowerSRProver, isQueryBoundP_map_iff]
  exact srLegacyRoute_queryBound adv h

/-- Under a fixed challenge table, the translated prover returns the same statement, salt
and prover messages as the keyed prover run against the corresponding table. -/
theorem simulate_lowerSRProver (table : QueryImpl L Id)
    (adv : SRProver []ₒ StmtIn (saltedProtocol Salt pSpec) Out) :
    simulateQ (srFixedTableImpl table) (lowerSRProver adv) =
      srLegacyOutput <$> simulateQ (tableImpl table) adv := by
  rw [lowerSRProver, simulateQ_map, simulateQ_srLegacyRoute_fixedTable]

/-- The translated prover exposes exactly the relabelled challenge log to the IP extractor. -/
theorem simulate_lowerSRProver_log (table : QueryImpl L Id)
    (adv : SRProver []ₒ StmtIn (saltedProtocol Salt pSpec) Out) :
    (fun z => (z.1, z.2.publicQueries.snd)) <$>
        simulateQ (srFixedTableImpl table) (lowerSRProver adv).withQueryLog =
      (fun z => (srLegacyOutput z.1, srTranslateLog StmtIn Salt pSpec z.2.publicQueries.snd)) <$>
        simulateQ (tableImpl table) adv.withQueryLog := by
  have h := congrArg (simulateQ (srFixedTableImpl table)) (withQueryLog_srLegacyRoute adv)
  rw [simulateQ_map, simulateQ_srLegacyRoute_fixedTable, simulateQ_map] at h
  have hm := congrArg (Functor.map (Prod.map (srLegacyOutput (Out := Out)) id)) h
  simpa only [lowerSRProver, withQueryLog_map, simulateQ_map, Functor.map_map,
    Prod.map_apply, id_eq] using hm

private theorem srLegacyKnowledge_lower
    (init : ProbComp (QueryImpl L Id)) (V : IP.Verifier StmtIn pSpec)
    (adv : SRProver []ₒ StmtIn (saltedProtocol Salt pSpec) Out)
    (E : IP.SRExtractor StmtIn W pSpec (Salt := Salt)) :
    _root_.Verifier.StateRestoration.knowledgeSoundnessExperiment init IP.emptyImpl
      E.toReduction V (lowerSRProver adv).toReduction = (do
        let table ← init
        let ⟨⟨stmt, path, _⟩, log⟩ ← simulateQ (tableImpl table) adv.withQueryLog
        let tr := (srPathMessages pSpec path.2).transcriptOfTable (stmt, path.1) table
        let w ← (E stmt path.1 tr (srTranslateLog StmtIn Salt pSpec log.publicQueries.snd)).run
        pure (stmt, w, (V.verify stmt tr).run.runEmpty, ())) := by
  rw [srLegacyKnowledgeExperiment]
  apply bind_congr
  intro table
  let tail (a : ((StmtIn × Salt) × pSpec.Messages) × QueryLog L) := do
    let tr := a.1.2.transcriptOfTable a.1.1 table
    let w ← (E a.1.1.1 a.1.1.2 tr a.2).run
    pure (a.1.1.1, w, (V.verify a.1.1.1 tr).run.runEmpty, ())
  have h := congrArg (· >>= tail) (simulate_lowerSRProver_log table adv)
  simpa only [bind_map_left, tail, srLegacyOutput] using h

section Uniform

variable [Finite (srVerifierMessageOracle (StmtIn × Salt) pSpec).Domain]
  [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles (saltedProtocol Salt pSpec))]
  [∀ q, SampleableType (challengeSpec plainRoles (saltedProtocol Salt pSpec) q)]

/-- With finitely many challenge keys, the empty-world salted experiment with lazy challenge
sampling has the same distribution as the program run against a uniformly sampled legacy table. -/
theorem srExperiment_eq_legacyTable {α : Type}
    (init : ProbComp (QueryImpl L Id))
    (hInit : SamplesRandomFunction init)
    (p : OracleComp (unifSpec + (emptySpec.{0, 0} + K)) α) :
    (srEmptyWorld.prod (.cached K)).experiment p =ᵈ
      (init >>= fun table =>
        simulateQ (tableImpl table) p) := by
  let : Finite (K).Domain := Finite.of_equiv _ (srKeyEquiv StmtIn Salt pSpec).symm
  exact srExperiment_evalDistEq_eager init hInit (srKeyEquiv StmtIn Salt pSpec)
    (srAnswerEquiv StmtIn Salt pSpec) p

/-- With a uniform challenge table, a keyed prover and its single-salt translation have the
same probability of an input outside `langIn` and an accepted output in `langOut`. -/
theorem srSoundnessFailure_eq_legacy
    (init : ProbComp (QueryImpl L Id))
    (hInit : SamplesRandomFunction init)
    (V : _root_.Verifier []ₒ StmtIn T pSpec)
    (adv : SRProver []ₒ StmtIn (saltedProtocol Salt pSpec) Out)
    (langIn : Set StmtIn) (langOut : Set T) :
    Pr{let obs ← ((srEmptyWorld.prod (.cached K)).experiment
      (srGame (embedSaltedVerifier Salt V) adv))}[
        _root_.Verifier.StateRestoration.soundnessFailureEvent langIn langOut
          (obs.stmt, obs.verdict)] =
      _root_.Verifier.StateRestoration.soundnessFailureProb
        init IP.emptyImpl langIn langOut V (lowerSRProver adv) := by
  let project (obs : SROutcome []ₒ StmtIn (saltedProtocol Salt pSpec) Out (fun _ => T)) :=
    (obs.stmt, obs.verdict)
  let event := _root_.Verifier.StateRestoration.soundnessFailureEvent langIn langOut
  rw [← prEvent_map _ project event, ← StatefulOracle.experiment_map,
    (srExperiment_eq_legacyTable init hInit _).prEvent_eq,
    _root_.Verifier.StateRestoration.soundnessFailureProb,
    srLegacySoundnessExperiment]
  apply congrArg prEvent
  apply congrArg (Functor.map event)
  apply bind_congr
  intro table
  rw [simulate_lowerSRProver, bind_map_left]
  exact srNativeSoundnessRun V table adv

/-- Translating the fixed IP extractor and the prover preserves extraction failure probability.
With a verifier result `some _`, both extractors read the same transcript and public moves.
When verification returns `none`, the native game skips extraction. The legacy extractor still
runs, and the failure event is false in both games. -/
theorem srKnowledgeFailure_eq_legacy
    (init : ProbComp (QueryImpl L Id))
    (hInit : SamplesRandomFunction init)
    (V : IP.Verifier StmtIn pSpec)
    (adv : SRProver []ₒ StmtIn (saltedProtocol Salt pSpec) Out)
    (relation : Set (StmtIn × W)) (E : IP.SRExtractor StmtIn W pSpec (Salt := Salt)) :
    Pr{let z ← ((srEmptyWorld.prod (.cached K)).experiment
      (srExtractionGame (embedSaltedVerifier Salt V)
        (outputRelation := (legacyRel IP.acceptRelation).const _) (fun _ _ _ _ _ => some ())
        (fun _ _ _ => id) (embedSRExtractor E) adv))}[
          relationKSFailEvent relation IP.acceptRelation (z.1, z.2.2, z.2.1.verdict, ())] =
      IP.srKnowledgeSoundnessFailureProb init relation V E (lowerSRProver adv) := by
  rw [(srExperiment_eq_legacyTable init hInit _).prEvent_eq]
  unfold IP.srKnowledgeSoundnessFailureProb
    _root_.Verifier.StateRestoration.knowledgeSoundnessFailureProb
  rw [srLegacyKnowledge_lower]
  apply prEvent_bind_congr
  intro table
  exact srNativeKnowledgeRun relation V E table adv

end Uniform
end Interactive.Legacy
