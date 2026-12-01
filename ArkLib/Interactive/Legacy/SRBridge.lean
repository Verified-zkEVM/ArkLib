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

variable {S Salt T W : Type} {n : ℕ} {pSpec : ProtocolSpec n}
  {Out : S → Path (saltedProtocol Salt pSpec) → Type}

local notation "K" => keyedChallengeSpec S (saltedProtocol Salt pSpec)
local notation "L" => srVerifierMessageOracle (S × Salt) pSpec
local notation "tableImpl" => fun table : QueryImpl L Id => srFixedTableImpl
  (srTransportTable (srKeyEquiv S Salt pSpec) (srAnswerEquiv S Salt pSpec) table)

/-- Read the salt and the sequence of legacy prover messages from the selected path. -/
def srLegacyOutput (a : (stmt : S) × (path : Path (saltedProtocol Salt pSpec)) × Out stmt path) :
    (S × Salt) × pSpec.Messages :=
  ((a.1, a.2.1.1), srPathMessages pSpec a.2.1.2)

/-- Simulate a keyed prover in the single-salt legacy game. -/
def lowerSRProver (adv : SRProver []ₒ S (saltedProtocol Salt pSpec) Out) :
    IP.SRProver S pSpec (Salt := Salt) :=
  srLegacyOutput <$> simulateQ (srLegacyRoute S Salt pSpec) adv

/-- Translating a prover with budget `Q` gives a legacy prover with budget `Q`. -/
theorem lowerSRProver_bound (adv : SRProver []ₒ S (saltedProtocol Salt pSpec) Out) {Q : ℕ}
    (h : adv.IsQueryBoundP (srCounts S Salt pSpec) Q) :
    (lowerSRProver adv).IsQueryBoundP (publicQuerySelector
      (_root_.Verifier.StateRestoration.isSrChallengeMove (Salt := Salt) (oSpec := []ₒ))) Q := by
  rw [lowerSRProver, isQueryBoundP_map_iff]
  exact srLegacyRoute_queryBound adv h

/-- With a fixed challenge table, translating a prover preserves its statement and messages. -/
theorem simulate_lowerSRProver (table : QueryImpl L Id)
    (adv : SRProver []ₒ S (saltedProtocol Salt pSpec) Out) :
    simulateQ (srFixedTableImpl table) (lowerSRProver adv) =
      srLegacyOutput <$> simulateQ (tableImpl table) adv := by
  rw [lowerSRProver, simulateQ_map, simulateQ_srLegacyRoute_fixedTable]

/-- The translated prover exposes exactly the relabelled challenge log to the IP extractor. -/
theorem simulate_lowerSRProver_log (table : QueryImpl L Id)
    (adv : SRProver []ₒ S (saltedProtocol Salt pSpec) Out) :
    (fun z => (z.1, z.2.publicQueries.snd)) <$>
        simulateQ (srFixedTableImpl table) (lowerSRProver adv).withQueryLog =
      (fun z => (srLegacyOutput z.1, srTranslateLog S Salt pSpec z.2.publicQueries.snd)) <$>
        simulateQ (tableImpl table) adv.withQueryLog := by
  have h := congrArg (simulateQ (srFixedTableImpl table)) (withQueryLog_srLegacyRoute adv)
  rw [simulateQ_map, simulateQ_srLegacyRoute_fixedTable, simulateQ_map] at h
  have hm := congrArg (Functor.map (Prod.map (srLegacyOutput (Out := Out)) id)) h
  simpa only [lowerSRProver, withQueryLog_map, simulateQ_map, Functor.map_map,
    Prod.map_apply, id_eq] using hm

private theorem srLegacyKnowledge_lower
    (init : ProbComp (QueryImpl L Id)) (V : IP.Verifier S pSpec)
    (adv : SRProver []ₒ S (saltedProtocol Salt pSpec) Out)
    (E : IP.SRExtractor S W pSpec (Salt := Salt)) :
    _root_.Verifier.StateRestoration.knowledgeSoundnessExperiment init IP.emptyImpl
      E.toReduction V (lowerSRProver adv).toReduction = (do
        let table ← init
        let ⟨⟨stmt, path, _⟩, log⟩ ← simulateQ (tableImpl table) adv.withQueryLog
        let tr := (srPathMessages pSpec path.2).transcriptOfTable (stmt, path.1) table
        let w ← (E stmt path.1 tr (srTranslateLog S Salt pSpec log.publicQueries.snd)).run
        pure (stmt, w, (V.verify stmt tr).run.runEmpty, ())) := by
  rw [srLegacyKnowledgeExperiment]
  apply bind_congr
  intro table
  let tail (a : ((S × Salt) × pSpec.Messages) × QueryLog L) := do
    let tr := a.1.2.transcriptOfTable a.1.1 table
    let w ← (E a.1.1.1 a.1.1.2 tr a.2).run
    pure (a.1.1.1, w, (V.verify a.1.1.1 tr).run.runEmpty, ())
  have h := congrArg (· >>= tail) (simulate_lowerSRProver_log table adv)
  simpa only [bind_map_left, tail, srLegacyOutput] using h

section Uniform

variable [Fintype S] [Fintype Salt] [∀ i, Fintype (pSpec.Message i)]
  [∀ i, Fintype (pSpec.Challenge i)] [∀ i, Inhabited (pSpec.Challenge i)]
  [DecidableEq S] [DecidableEq (ChallengeNode plainSig (saltedProtocol Salt pSpec))]
  [∀ q, SampleableType (challengeSpec plainSig (saltedProtocol Salt pSpec) q)]

/-- The lazy salted experiment has the same law as answering queries from the uniform
legacy challenge table. -/
theorem srExperiment_eq_legacyTable {α : Type}
    (p : OracleComp (unifSpec + (emptySpec.{0, 0} + K)) α) :
    experiment (srEmptyWorld.prod (.cached K)) p =ᵈ
      (OracleReduction.sampleFiatShamirChallengeTable (S × Salt) pSpec >>= fun table =>
        simulateQ (tableImpl table) p) := by
  let : ∀ k : Fin (n + 1), Fintype (pSpec.MessagesUpTo k) := fun k => by
    let : ∀ i : pSpec.MessageIdxUpTo k, Fintype (pSpec.MessageUpTo k i) :=
      fun i => (inferInstance : Fintype (pSpec.Message ⟨i.1.castLE (by omega), i.property⟩))
    infer_instance
  let : Finite (L).Domain := by
    dsimp only [srVerifierMessageOracle, OracleInterface.toOracleSpec,
      challengeOracleInterfaceSR, OracleSpec.toPFunctor, OracleInterface.Query]
    infer_instance
  let : Finite (K).Domain := Finite.of_equiv _ (srKeyEquiv S Salt pSpec).symm
  let := OracleReduction.sampleableTypeFSChallengeOracle (Statement := S × Salt) (pSpec := pSpec)
  exact srExperiment_evalDistEq_eager (srKeyEquiv S Salt pSpec) (srAnswerEquiv S Salt pSpec) p

/-- A keyed prover and its single-salt translation have the same false acceptance probability. -/
theorem srSoundnessFailure_eq_legacy (V : _root_.Verifier []ₒ S T pSpec)
    (adv : SRProver []ₒ S (saltedProtocol Salt pSpec) Out)
    (langIn : Set S) (langOut : Set T) :
    Pr{let obs ← (experiment (srEmptyWorld.prod (.cached K))
      (srGame (embedSaltedVerifier Salt V) adv))}[
        _root_.Verifier.StateRestoration.soundnessFailureEvent langIn langOut
          (obs.stmt, obs.verdict)] =
      _root_.Verifier.StateRestoration.soundnessFailureProb
        (OracleReduction.sampleFiatShamirChallengeTable (S × Salt) pSpec)
        IP.emptyImpl langIn langOut V (lowerSRProver adv) := by
  let project (obs : SROutcome []ₒ S (saltedProtocol Salt pSpec) Out (fun _ => T)) :=
    (obs.stmt, obs.verdict)
  let event := _root_.Verifier.StateRestoration.soundnessFailureEvent langIn langOut
  rw [← prEvent_map _ project event, ← experiment_map,
    (srExperiment_eq_legacyTable _).prEvent_eq,
    _root_.Verifier.StateRestoration.soundnessFailureProb,
    srLegacySoundnessExperiment]
  apply congrArg prEvent
  apply congrArg (Functor.map event)
  apply bind_congr
  intro table
  rw [simulate_lowerSRProver, bind_map_left]
  exact srNativeSoundnessRun V table adv

/-- Translating the fixed IP extractor and the prover preserves extraction failure probability.
The extractor reads the same transcript and sequence of public moves in both games. -/
theorem srKnowledgeFailure_eq_legacy (V : IP.Verifier S pSpec)
    (adv : SRProver []ₒ S (saltedProtocol Salt pSpec) Out)
    (relation : Set (S × W)) (E : IP.SRExtractor S W pSpec (Salt := Salt)) :
    Pr{let z ← (experiment (srEmptyWorld.prod (.cached K))
      (srExtractionGame (embedSaltedVerifier Salt V)
        (output := (legacyRel IP.acceptRelation).const _) (fun _ _ _ _ => some ())
        (fun _ _ _ => id) (embedSRExtractor E) adv))}[
          relationKSFailEvent relation IP.acceptRelation (z.1, z.2.2, z.2.1.verdict, ())] =
      IP.srKnowledgeSoundnessFailureProb
        (OracleReduction.sampleFiatShamirChallengeTable (S × Salt) pSpec)
        relation V E (lowerSRProver adv) := by
  rw [(srExperiment_eq_legacyTable _).prEvent_eq]
  unfold IP.srKnowledgeSoundnessFailureProb
    _root_.Verifier.StateRestoration.knowledgeSoundnessFailureProb
  rw [srLegacyKnowledge_lower]
  apply prEvent_bind_congr
  intro table
  exact srNativeKnowledgeRun relation V E table adv

end Uniform
end Interactive.Legacy
