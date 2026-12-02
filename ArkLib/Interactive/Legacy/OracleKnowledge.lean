/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Legacy.OracleExecution
public import ArkLib.Interactive.Legacy.Security

/-!
# Straight-line knowledge soundness for embedded legacy oracle verifiers

Legacy knowledge soundness of an oracle verifier `V` is knowledge soundness of the induced plain
verifier `V.toVerifier`. This file transfers it to `embedOracleVerifier V` in the classical
straight-line oracle interface. The experiment draws challenges from the reindexed legacy
implementation `oracleChallengeImpl challengeQueryImpl`. The oracle slots are private coins,
world queries and challenges, in that order. The verifier uses the identity world embedding.
The legacy comparison gives the prover and extractor access to the same uniform coin oracle.

* The logged prover-sampler run of the oracle tree is the logged run of the transported prover on
  the plain tree (`runEq_ambientLogged_oracleProver`): the same decoded transcript, outputs,
  shared-oracle log and final shared state.
* The decision's ambient log is the legacy decision's log (`oracleExtractionGame_embed`). The
  oracle decision is logged before its input-oracle and message queries are answered; the legacy
  decision answers them by `simOracle2`, without ambient queries.
* Extractors correspond through the oracle transcript equivalence (`liftOracleExtractor`,
  `lowerOracleExtractor`). The equivalences `oracleKnowledgeSoundnessWith_iff` and
  `oracleKnowledgeSoundness_iff` compare the coin-enabled legacy predicates to their
  interaction-layer counterparts. The theorems `oracleKnowledgeSoundnessWith_of_legacy` and
  `oracleKnowledgeSoundness_of_legacy` transfer guarantees for the original legacy predicates.
  Both extractor interfaces receive world logs.
* Along an equality of oracle trees, transporting a verifier, its challenge oracle and its honest
  prover preserves knowledge soundness and completeness for legacy relations
  (`knowledgeSoundness_cast`, `completeness_cast`), with the output judgement
  `knowledgeJudgementOn` read on either tree.
-/

@[expose] public section

noncomputable section

namespace Interactive.Legacy

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec ProtocolSpec Oracle
open MeasureTheory
open scoped ENNReal NNReal

variable {n : ℕ} {pSpec : ProtocolSpec n} [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]
  {ι : Type} {oSpec : OracleSpec ι} [∀ t, Inhabited (oSpec.Range t)]
  {StmtIn WitIn StmtOut WitOut : Type}
  {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)]
  {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type} [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)]
  {σ : Type}

/-! ### Extractors -/

local notation "CoinWorld" => unifSpec + oSpec

/-- The interaction-layer view of a legacy straight-line extractor of an oracle verifier: it reads
the transcript decoded from the oracle tree, and the same two shared-oracle logs. -/
def liftOracleExtractor
    (E : _root_.Extractor.StraightlineWithCoins oSpec
      (StmtIn × ∀ i, OStmtIn i) WitIn WitOut pSpec) :
    Interactive.Extractor.OracleStraightLine oSpec (oracleProtocol pSpec)
      (fun _ : StmtIn × (∀ i, OStmtIn i) => WitIn) (fun _ => WitOut) :=
  fun stmt tr w pl vl => E stmt w (oracleDecode pSpec tr) pl vl

/-- The legacy view of an interaction-layer straight-line extractor on the oracle tree. -/
def lowerOracleExtractor
    (E : Interactive.Extractor.OracleStraightLine oSpec (oracleProtocol pSpec)
      (fun _ : StmtIn × (∀ i, OStmtIn i) => WitIn) (fun _ => WitOut)) :
    _root_.Extractor.StraightlineWithCoins oSpec (StmtIn × ∀ i, OStmtIn i) WitIn WitOut pSpec :=
  fun stmt w T pl vl => E stmt ((oracleTranscriptEquiv pSpec).symm T) w pl vl

omit [∀ t, Inhabited (oSpec.Range t)] Oₛᵢ Oₛₒ in
/-- Lifting the legacy view of an interaction-layer extractor recovers the extractor. -/
@[simp] theorem liftOracleExtractor_lowerOracleExtractor
    (E : Interactive.Extractor.OracleStraightLine oSpec (oracleProtocol pSpec)
      (fun _ : StmtIn × (∀ i, OStmtIn i) => WitIn) (fun _ => WitOut)) :
    liftOracleExtractor (lowerOracleExtractor E) = E := by
  funext stmt tr w pl vl
  simp only [liftOracleExtractor, lowerOracleExtractor, oracleDecode]
  rw [Equiv.symm_apply_apply]

/-! ### The oracle knowledge program -/

/-- **Oracle knowledge program.** The extraction game of the embedded oracle verifier with a lifted
legacy extractor, read as a legacy result, is the decoded logged prover-sampler run of the oracle
tree followed by `knowledgeTail` for the induced plain verifier `V.toVerifier`.

The decision's ambient log, recorded before its input-oracle and message queries are answered, is
the log of the legacy decision, in which `simOracle2` answers those queries without ambient
queries. -/
theorem oracleExtractionGame_embed
    (V : _root_.OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (E : _root_.Extractor.StraightlineWithCoins oSpec (StmtIn × ∀ i, OStmtIn i)
      WitIn WitOut pSpec)
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i)
    (adv : Interactive.Prover oracleSig CoinWorld (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut)) :
    (fun z => z.1.2.2.map fun t => ((stmt, oStmt), z.2, t, z.1.2.1.2)) <$>
        (embedOracleVerifier V).extractionGame (fun _ o => o.2) (liftOracleExtractor E)
          (stmt, oStmt) adv =
      simulateQ QueryImpl.reassocRight
        (((fun z => ((oracleDecode pSpec z.1.1, z.1.2.1), z.2)) <$> ambientLogged
          (Interaction.TwoParty.Lens.run (oracleProtocol pSpec)
            (adv.simulate ⟨fun q => liftM ((CoinWorld +
              challengeSpec oracleSig (oracleProtocol pSpec)).query (.inl q))⟩)
            (sampler oracleSig (oracleProtocol pSpec) (fun c => liftM ((CoinWorld +
              challengeSpec oracleSig (oracleProtocol pSpec)).query (.inr c)))))) >>=
          knowledgeTail (challengeSpec oracleSig (oracleProtocol pSpec))
            (V.toVerifier.liftOracles (targetSpec := CoinWorld)) (combinedExtractor E)
            (stmt, oStmt)) := by
  have hF : (fun z => z.1.2.2.map fun t => ((stmt, oStmt), z.2, t, z.1.2.1.2)) <$>
        (embedOracleVerifier V).extractionGame (fun _ o => o.2) (liftOracleExtractor E)
          (stmt, oStmt) adv =
      (embedOracleVerifier V).runWithAmbientLog stmt oStmt adv >>= fun y =>
        match y.1.2.2 with
        | none => pure none
        | some t => (fun ex => some ((stmt, oStmt), ex, t, y.1.2.1.2)) <$>
            liftComp (E (stmt, oStmt) y.1.2.1.2 (oracleDecode pSpec y.1.1) y.2.1 y.2.2).run
              (unifSpec + (oSpec + challengeSpec oracleSig (oracleProtocol pSpec))) := by
    rw [Interactive.OracleVerifier.extractionGame, Interactive.OracleVerifier.liftWorld_self]
    refine (_root_.map_bind _ _ _).trans (bind_congr fun x => ?_)
    rcases x with ⟨⟨tr, out, _ | v⟩, pl, vl⟩ <;> simp [liftOracleExtractor]
  rw [hF, Interactive.OracleVerifier.runWithAmbientLog_eq]
  simp only [bind_assoc, simulateQ_bind, bind_map_left]
  rw [← reassocRight_run
      ⟨fun q => liftM
        ((CoinWorld + challengeSpec oracleSig (oracleProtocol pSpec)).query (.inl q))⟩
      ⟨fun q => liftM
        ((CoinWorld + challengeSpec oracleSig (oracleProtocol pSpec)).query (.inr q))⟩
      (fun _ => rfl) (fun _ => rfl) adv, withWorldQueryLog_reassocRight]
  simp only [simulateQ_map, bind_map_left]
  refine bind_congr fun x => ?_
  rcases x with ⟨⟨tr, out, ⟨⟩⟩, pl⟩
  rw [simulateQ_reassocRight_knowledgeTail, simulateQ_embedOracleVerifier_decide,
    embedOracleVerifier_outputMap_f]
  simp only [_root_.OracleVerifier.toVerifier, OptionT.run_mk, simulateQ_map, WriterT.run_map,
    bind_map_left]
  refine bind_congr fun r => ?_
  rcases r with ⟨_ | so, vl⟩ <;> simp

omit [∀ t, Inhabited (oSpec.Range t)] in
/-- **Logged prover phase on the oracle tree.** For every starting state, the decoded logged
prover-sampler run on the oracle tree agrees in distribution with the decoded logged run of the
transported prover on the plain tree, including the transcript, prover output, shared-oracle log and
final shared state. -/
theorem runEq_ambientLogged_oracleProver (impl : QueryImpl oSpec (StateT σ ProbComp))
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp) {X : Type}
    (p : Interactive.Prover oracleSig oSpec (oracleProtocol pSpec) (fun _ => X)) :
    RunEq (expHandler impl (oracleChallengeImpl chImpl))
      (expHandler impl (plainChallengeImpl chImpl))
      ((fun z : ((_ : Transcript oracleSig (oracleProtocol pSpec)) × X × PUnit) × QueryLog oSpec =>
          ((oracleDecode pSpec z.1.1, z.1.2.1), z.2)) <$> ambientLogged
        (Interaction.TwoParty.Lens.run (oracleProtocol pSpec)
          (p.simulate ⟨fun q =>
            liftM ((oSpec + challengeSpec oracleSig (oracleProtocol pSpec)).query (.inl q))⟩)
          (sampler oracleSig (oracleProtocol pSpec) (fun c =>
            liftM ((oSpec + challengeSpec oracleSig (oracleProtocol pSpec)).query
              (.inr c))))))
      ((fun z : ((_ : Transcript plainSig (protocol pSpec)) × X × PUnit) × QueryLog oSpec =>
          ((decode pSpec z.1.1, z.1.2.1), z.2)) <$> ambientLogged
        (Interaction.TwoParty.Lens.run (protocol pSpec)
          (Interactive.Prover.simulate ⟨fun q =>
              liftM ((oSpec + challengeSpec plainSig (protocol pSpec)).query (.inl q))⟩
            (toPlainFrom .focal 0 n (Nat.zero_add n) p :
              Interactive.Prover plainSig oSpec (protocol pSpec) (fun _ => X)))
          (sampler plainSig (protocol pSpec) (fun c =>
            liftM ((oSpec + challengeSpec plainSig (protocol pSpec)).query (.inr c)))))) :=
  RunEq.of_eq fun st => by
    rw [simulateQ_map, StateT.run_map, run_ambientLogged_nil, simulateQ_map, StateT.run_map,
      run_ambientLogged_nil, Functor.map_map, Functor.map_map,
      (oracleLayout pSpec).simulateQ_expHandler_challengeReindex (logImpl impl) chImpl,
      simulateQ_expHandler_challengeReindex (logImpl impl) chImpl]
    erw [simulateQ_oracleChallengeReindex_run, simulateQ_challengeReindex_run]
    rw [runWith_oracleLegacySampler, simulateQ_map, StateT.run_map, Functor.map_map]
    simp only [oracleDecode_toOraclePath]

/-! ### Transfers -/

/-- The output judgement of a legacy relation on the oracle tree: the verifier's output statement
and output oracle data, with the prover's output witness. -/
def oracleKnowledgeJudgement (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut)) :
    OutputJudgement (Outcome oracleSig (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (fun _ => StmtOut × (∀ i, OStmtOut i)))
      ((legacyRel relOut).const (Path (oracleProtocol pSpec))) :=
  OutputJudgement.ofOutcome ((legacyRel relOut).const _) (fun _ o => o.1)
    (fun obs _ _ => obs.2.1.2)

variable [∀ i, SampleableType (pSpec.Challenge i)]

/-- The legacy knowledge event of a legacy prover, read through `OptionT`, has the
interaction-layer measure of the knowledge bad event on the extraction game of any oracle-tree
prover whose transport is the legacy prover's plain embedding. -/
theorem prEvent_legacy_oracleKnowledge [MeasurableSpace WitIn] {Aux : Type}
    (world : StatefulOracle unifSpec oSpec)
    (V : _root_.OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (E : _root_.Extractor.StraightlineWithCoins oSpec (StmtIn × ∀ i, OStmtIn i)
      WitIn WitOut pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut))
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (aux : Aux)
    (P : _root_.Prover CoinWorld (StmtIn × ∀ i, OStmtIn i) Aux
      (StmtOut × ∀ i, OStmtOut i) WitOut pSpec)
    (adv : Interactive.Prover oracleSig CoinWorld (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut))
    (hadv : toPlainFrom .focal 0 n (Nat.zero_add n) adv = embedProver P (stmt, oStmt) aux)
    (hW : ∀ s : Set WitIn, MeasurableSet s) :
    Pr{let r ← OptionT.mk ((world.withImports.prod
          (.ofStateless (ProtocolSpec.challengeQueryImpl (pSpec := pSpec)))).experiment
        (liftComp (ambientLogged (P.run (stmt, oStmt) aux) >>=
          knowledgeTail [pSpec.Challenge]ₒ (V.toVerifier.liftOracles (targetSpec := CoinWorld))
            (combinedExtractor E) (stmt, oStmt)) _))}[
        (∀ w ∈ r.2.1, (r.1, w) ∉ relIn) ∧ (r.2.2.1, r.2.2.2) ∈ relOut] =
      letI : MeasurableSpace (Outcome oracleSig (oracleProtocol pSpec)
        (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut)
        (fun _ => StmtOut × (∀ i, OStmtOut i))) := ⊤
      𝒟[(world.prod (.ofStateless (oracleChallengeImpl ProtocolSpec.challengeQueryImpl))).experiment
        ((embedOracleVerifier V).extractionGame (fun _ o => o.2) (liftOracleExtractor E)
          (stmt, oStmt) adv)]
        {z | (oracleKnowledgeJudgement relOut).valid z.1 ∧
          ∀ wit ∈ z.2, ¬ (legacyRel relIn).rel (stmt, oStmt) wit} := by
  let : MeasurableSpace (Outcome oracleSig (oracleProtocol pSpec)
    (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (fun _ => StmtOut × (∀ i, OStmtOut i))) := ⊤
  have hprover := runEq_ambientLogged_oracleProver world.withImports.impl
    ProtocolSpec.challengeQueryImpl adv
  rw [hadv] at hprover
  have hrun :
      (world.prod (.ofStateless (oracleChallengeImpl ProtocolSpec.challengeQueryImpl))).experiment
      ((fun z => z.1.2.2.map fun t => ((stmt, oStmt), z.2, t, z.1.2.1.2)) <$>
        (embedOracleVerifier V).extractionGame (fun _ o => o.2) (liftOracleExtractor E)
          (stmt, oStmt) adv) =ᵈ
      (world.withImports.prod
        (.ofStateless (ProtocolSpec.challengeQueryImpl (pSpec := pSpec)))).experiment
        (liftComp (ambientLogged (P.run (stmt, oStmt) aux) >>=
          knowledgeTail [pSpec.Challenge]ₒ (V.toVerifier.liftOracles (targetSpec := CoinWorld))
            (combinedExtractor E) (stmt, oStmt)) _) := by
    rw [oracleExtractionGame_embed, ← OracleComp.reassocRight,
      StatefulOracle.experiment_reassocRight]
    refine experiment_prod_ofStateless_evalDistEq world.withImports _ _ ?_
    exact RunEq.bind (fun st => (hprover st).trans
        (runEq_ambientLogged_prover world.withImports.impl _ P (stmt, oStmt) aux st))
      (runEq_knowledgeTail world.withImports.impl _ _
        (V.toVerifier.liftOracles (targetSpec := CoinWorld)) (combinedExtractor E) (stmt, oStmt))
  have hmeas : MeasurableSet {z : Outcome oracleSig (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (fun _ => StmtOut × (∀ i, OStmtOut i)) ×
        Option WitIn |
      (oracleKnowledgeJudgement relOut).valid z.1 ∧
        ∀ wit ∈ z.2, ¬ (legacyRel relIn).rel (stmt, oStmt) wit} :=
    show MeasurableSet (Prod.fst ⁻¹' {obs | (oracleKnowledgeJudgement relOut).valid obs} ∩
      Prod.snd ⁻¹' {o : Option WitIn | ∀ wit ∈ o, ¬ (legacyRel relIn).rel (stmt, oStmt) wit})
      from (measurable_fst MeasurableSpace.measurableSet_top).inter
        (measurable_snd (Option.measurableSet_option_iff.mpr (hW _)))
  rw [OptionT.prEvent_mk, ← hrun.prEvent_eq, StatefulOracle.experiment_map, prEvent_map]
  refine Eq.trans ?_ (prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp hmeas))
  congr 1
  congr 1
  funext ⟨⟨tr, out, v⟩, ex⟩
  cases v <;> simp [oracleKnowledgeJudgement, OutputJudgement.valid,
    OutputJudgement.ofOutcome, legacyRel, and_comm]

/-- **Knowledge-soundness transfer for oracle verifiers.** A legacy straight-line extractor
certifies knowledge soundness of the embedded oracle verifier, in the classical straight-line
oracle interface under the reindexed legacy challenge implementation, exactly when
the coin-enabled legacy knowledge-soundness predicate holds, with the same relations and error.
Use `oracleKnowledgeSoundnessWith_of_legacy` to transfer a proof for the original legacy predicate.

The extractor is lifted by decoding the oracle transcript, and reads the same two shared-oracle
logs: the prover's log without challenge entries, and the decision's log without input-oracle and
message entries. A rejected run yields no witness, and an explicit extraction failure stays in the
bad event. A legacy prover is embedded on the oracle tree. An oracle-tree prover is transported to
the plain tree and translated into a legacy prover, which keeps its outputs. -/
theorem oracleKnowledgeSoundnessWith_iff (world : StatefulOracle unifSpec oSpec)
    (V : _root_.OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut))
    (E : _root_.Extractor.StraightlineWithCoins oSpec (StmtIn × ∀ i, OStmtIn i)
      WitIn WitOut pSpec)
    (ε : ℝ≥0) :
    letI : MeasurableSpace (StmtIn × (∀ i, OStmtIn i)) := ⊤
    letI : MeasurableSpace (Outcome oracleSig (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (fun _ => StmtOut × (∀ i, OStmtOut i))) := ⊤
    letI : MeasurableSpace WitIn := ⊤
    let oracle := world.prod
      (.ofStateless (oracleChallengeImpl (ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))
    let interface := (embedOracleVerifier V).classicalStraightLine
      (Out := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (Wout := fun _ => WitOut)
      (fun _ => WitIn) oracle (fun _ o => o.2)
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _) Function.injective_id
    ((embedOracleVerifier V).classicalModel
      (Out := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) oracle
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _)
      Function.injective_id).knowledgeSoundnessWith
      (legacyRel relIn) ((legacyRel relOut).const _)
      (oracleKnowledgeJudgement relOut) interface (liftOracleExtractor E) ε ↔
      (V.toVerifier.liftOracles (targetSpec := CoinWorld)).knowledgeSoundnessWith
        world.init world.withImports.impl relIn relOut (combinedExtractor E) ε := by
  let : MeasurableSpace (StmtIn × (∀ i, OStmtIn i)) := ⊤
  let : MeasurableSpace (Outcome oracleSig (oracleProtocol pSpec)
    (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (fun _ => StmtOut × (∀ i, OStmtOut i))) := ⊤
  let : MeasurableSpace WitIn := ⊤
  have hW : ∀ s : Set WitIn, MeasurableSet s := fun _ => MeasurableSpace.measurableSet_top
  simp only [Interactive.OracleVerifier.classicalStraightLine,
    Interactive.OracleVerifier.classicalModel, AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  constructor
  · intro h Aux stmt aux P
    dsimp only
    rw [legacy_exec_run]
    have hp := prEvent_legacy_oracleKnowledge world V E relIn relOut stmt.1 stmt.2
      aux P (embedOracleProver P stmt.1 stmt.2 aux)
      (toPlainFrom_embedOracleProver P stmt.1 stmt.2 aux) hW
    rw [StatefulOracle.experiment_prod_ofStateless] at hp
    exact le_of_eq_of_le hp ((h stmt (embedOracleProver P stmt.1 stmt.2 aux)).2.2 trivial)
  · intro h stmt adv
    have hm := Interactive.OracleVerifier.classicalStraightLine_marginal
      (Out := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (Wout := fun _ => WitOut)
      (fun _ => WitIn)
      (embedOracleVerifier V)
      (world.prod (.ofStateless (oracleChallengeImpl ProtocolSpec.challengeQueryImpl)))
      (fun _ o => o.2) (liftOracleExtractor E) stmt adv
    refine ⟨hm, le_rfl, fun _ => ?_⟩
    have h' := h PUnit stmt ⟨⟩ (translate (toPlainFrom .focal 0 n (Nat.zero_add n) adv))
    dsimp only at h'
    rw [legacy_exec_run] at h'
    have hp := prEvent_legacy_oracleKnowledge world V E relIn relOut stmt.1 stmt.2 ⟨⟩
      (translate (toPlainFrom .focal 0 n (Nat.zero_add n) adv)) adv
      (embedProver_translate (toPlainFrom .focal 0 n (Nat.zero_add n) adv) (stmt.1, stmt.2)).symm hW
    rw [StatefulOracle.experiment_prod_ofStateless] at hp
    exact le_of_eq_of_le hp.symm h'

/-- **Existential knowledge-soundness transfer for oracle verifiers.** The embedded oracle
verifier has a straight-line extractor in the classical oracle interface, under the reindexed
legacy challenge implementation, exactly when the coin-enabled legacy predicate holds.
Extractors correspond through the oracle transcript equivalence (`liftOracleExtractor`,
`lowerOracleExtractor`), with the same relations and error. Use
`oracleKnowledgeSoundness_of_legacy` to transfer the original legacy predicate. -/
theorem oracleKnowledgeSoundness_iff (world : StatefulOracle unifSpec oSpec)
    (V : _root_.OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut)) (ε : ℝ≥0) :
    letI : MeasurableSpace (StmtIn × (∀ i, OStmtIn i)) := ⊤
    letI : MeasurableSpace (Outcome oracleSig (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (fun _ => StmtOut × (∀ i, OStmtOut i))) := ⊤
    letI : MeasurableSpace WitIn := ⊤
    let oracle := world.prod
      (.ofStateless (oracleChallengeImpl (ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))
    let interface := (embedOracleVerifier V).classicalStraightLine
      (Out := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (Wout := fun _ => WitOut)
      (fun _ => WitIn) oracle (fun _ o => o.2)
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _) Function.injective_id
    ((embedOracleVerifier V).classicalModel
      (Out := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) oracle
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _)
      Function.injective_id).knowledgeSoundness
      (legacyRel relIn) ((legacyRel relOut).const _)
      (oracleKnowledgeJudgement relOut) interface ε ↔
      ∃ E : _root_.Extractor.StraightlineWithCoins oSpec (StmtIn × ∀ i, OStmtIn i) WitIn WitOut
        pSpec, (V.toVerifier.liftOracles (targetSpec := CoinWorld)).knowledgeSoundnessWith
          world.init world.withImports.impl relIn relOut (combinedExtractor E) ε := by
  constructor
  · rintro ⟨E, h⟩
    refine ⟨lowerOracleExtractor E,
      (oracleKnowledgeSoundnessWith_iff world V relIn relOut _ ε).mp ?_⟩
    exact (liftOracleExtractor_lowerOracleExtractor E).symm ▸ h
  · rintro ⟨E, h⟩
    exact ⟨liftOracleExtractor E,
      (oracleKnowledgeSoundnessWith_iff world V relIn relOut E ε).mpr h⟩

/-- Transfer original legacy knowledge soundness for a fixed extractor to the embedded oracle
verifier. The lifted extractor reads the same world logs and preserves the error bound. -/
theorem oracleKnowledgeSoundnessWith_of_legacy (world : StatefulOracle unifSpec oSpec)
    (V : _root_.OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut))
    (E : _root_.Extractor.Straightline oSpec (StmtIn × ∀ i, OStmtIn i) WitIn WitOut pSpec)
    (ε : ℝ≥0)
    (h : V.knowledgeSoundnessWith world.init world.impl relIn relOut E ε) :
    letI : MeasurableSpace (StmtIn × (∀ i, OStmtIn i)) := ⊤
    letI : MeasurableSpace (Outcome oracleSig (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (fun _ => StmtOut × (∀ i, OStmtOut i))) := ⊤
    letI : MeasurableSpace WitIn := ⊤
    let oracle := world.prod
      (.ofStateless (oracleChallengeImpl (ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))
    let interface := (embedOracleVerifier V).classicalStraightLine
      (Out := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (Wout := fun _ => WitOut)
      (fun _ => WitIn) oracle (fun _ o => o.2)
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _) Function.injective_id
    ((embedOracleVerifier V).classicalModel
      (Out := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) oracle
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _)
      Function.injective_id).knowledgeSoundnessWith
      (legacyRel relIn) ((legacyRel relOut).const _)
      (oracleKnowledgeJudgement relOut) interface (liftOracleExtractor E.withCoins) ε :=
  (oracleKnowledgeSoundnessWith_iff world V relIn relOut E.withCoins ε).mpr
    (_root_.Verifier.knowledgeSoundnessWith_withCoins world.init world.impl h)

/-- Transfer original legacy knowledge soundness to the embedded oracle verifier.
One lifted extractor works for every prover with private coins at the same error. -/
theorem oracleKnowledgeSoundness_of_legacy (world : StatefulOracle unifSpec oSpec)
    (V : _root_.OracleVerifier oSpec StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut)) (ε : ℝ≥0)
    (h : V.knowledgeSoundness world.init world.impl relIn relOut ε) :
    letI : MeasurableSpace (StmtIn × (∀ i, OStmtIn i)) := ⊤
    letI : MeasurableSpace (Outcome oracleSig (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (fun _ => StmtOut × (∀ i, OStmtOut i))) := ⊤
    letI : MeasurableSpace WitIn := ⊤
    let oracle := world.prod
      (.ofStateless (oracleChallengeImpl (ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))
    let interface := (embedOracleVerifier V).classicalStraightLine
      (Out := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (Wout := fun _ => WitOut)
      (fun _ => WitIn) oracle (fun _ o => o.2)
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _) Function.injective_id
    ((embedOracleVerifier V).classicalModel
      (Out := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) oracle
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _)
      Function.injective_id).knowledgeSoundness
      (legacyRel relIn) ((legacyRel relOut).const _)
      (oracleKnowledgeJudgement relOut) interface ε := by
  obtain ⟨E, hE⟩ := h
  exact ⟨liftOracleExtractor E.withCoins,
    oracleKnowledgeSoundnessWith_of_legacy world V relIn relOut E ε hE⟩

/-! ### Transport along a tree equality -/

section TreeTransport
variable {κ J T WIn WOut : Type} {S : Type} {I : Type}
  {ambient : OracleSpec κ} {s s' : OracleProtocol} {A : I → Type} {B : J → Type}
  {Oᵢ : ∀ i, OracleInterface (A i)} {Oₒ : ∀ j, OracleInterface (B j)}

/-- The output judgement of a legacy relation on any oracle tree: the output statement and its
output witness are read from the prover's output, and the verdict from the verifier's output.
On the oracle tree of a legacy specification it is `oracleKnowledgeJudgement`. -/
abbrev knowledgeJudgementOn (s : OracleProtocol) (relOut : Set ((T × ∀ j, B j) × WOut)) :
    OutputJudgement (Outcome oracleSig s (fun _ => (T × (∀ j, B j)) × WOut)
      (fun _ => T × (∀ j, B j))) ((legacyRel relOut).const (Path s)) :=
  OutputJudgement.ofOutcome ((legacyRel relOut).const _) (fun _ o => o.1)
    (fun obs _ _ => obs.2.1.2)

/-- Transporting a verifier and its joint oracle along a tree equality preserves knowledge
soundness for legacy relations. -/
theorem knowledgeSoundness_cast (e : s' = s) (V : OracleVerifier ambient s' S (fun _ => T)
    (OracleBundle.ofIndexed A Oᵢ) (fun _ => OracleBundle.ofIndexed B Oₒ))
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleSig s'))
    (relIn : Set ((S × ∀ i, A i) × WIn)) (relOut : Set ((T × ∀ j, B j) × WOut))
    (ε : ℝ≥0∞) :
    (letI : MeasurableSpace (S × (∀ i, A i)) := ⊤
    letI : MeasurableSpace (Outcome oracleSig s (fun _ => (T × (∀ j, B j)) × WOut)
      (fun _ => T × (∀ j, B j))) := ⊤
    letI : MeasurableSpace WIn := ⊤
    let interface := (e ▸ V).classicalStraightLine
      (Out := fun _ => (T × (∀ j, B j)) × WOut) (Wout := fun _ => WOut)
      (fun _ => WIn) (e ▸ oracle) (fun _ o => o.2)
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _) Function.injective_id
    ((e ▸ V).classicalModel (Out := fun _ => (T × (∀ j, B j)) × WOut) (e ▸ oracle)
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _)
      Function.injective_id).knowledgeSoundness
      (legacyRel relIn) ((legacyRel relOut).const _) (knowledgeJudgementOn s relOut)
      interface
      ε) ↔
    (letI : MeasurableSpace (S × (∀ i, A i)) := ⊤
    letI : MeasurableSpace (Outcome oracleSig s' (fun _ => (T × (∀ j, B j)) × WOut)
      (fun _ => T × (∀ j, B j))) := ⊤
    letI : MeasurableSpace WIn := ⊤
    let interface := V.classicalStraightLine
      (Out := fun _ => (T × (∀ j, B j)) × WOut) (Wout := fun _ => WOut)
      (fun _ => WIn) oracle (fun _ o => o.2)
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _) Function.injective_id
    (V.classicalModel (Out := fun _ => (T × (∀ j, B j)) × WOut) oracle
      (OracleSpec.SubSpec.identity _) (OracleSpec.SubSpec.identity_lawful _)
      Function.injective_id).knowledgeSoundness
      (legacyRel relIn) ((legacyRel relOut).const _) (knowledgeJudgementOn s' relOut)
      interface ε) := by
  subst e; exact Iff.rfl

/-- Transporting a verifier, its joint oracle and its honest prover along a tree equality
preserves completeness for legacy relations. -/
theorem completeness_cast (e : s' = s) (V : OracleVerifier ambient s' S (fun _ => T)
    (OracleBundle.ofIndexed A Oᵢ) (fun _ => OracleBundle.ofIndexed B Oₒ))
    (oracle : StatefulOracle unifSpec (ambient + challengeSpec oracleSig s'))
    (relIn : Set ((S × ∀ i, A i) × WIn)) (relOut : Set ((T × ∀ j, B j) × WOut))
    (honestProver : ∀ (_ : S × ∀ i, A i) (_ : WIn),
      Prover oracleSig ambient s' (fun _ => (T × (∀ j, B j)) × WOut))
    (ε : ℝ≥0∞) :
    (letI : MeasurableSpace (Outcome oracleSig s (fun _ => (T × (∀ j, B j)) × WOut)
      (fun _ => T × (∀ j, B j))) := ⊤
    Interactive.completeness (legacyRel relIn) ((legacyRel relOut).const _)
      (knowledgeJudgementOn s relOut)
      (fun stmt wit => 𝒟[(e ▸ oracle).experiment
        (liftComp ((e ▸ V).run stmt.1 stmt.2 (e ▸ honestProver stmt wit)) _)])
      ε) ↔
    (letI : MeasurableSpace (Outcome oracleSig s' (fun _ => (T × (∀ j, B j)) × WOut)
      (fun _ => T × (∀ j, B j))) := ⊤
    Interactive.completeness (legacyRel relIn) ((legacyRel relOut).const _)
      (knowledgeJudgementOn s' relOut)
      (fun stmt wit => 𝒟[oracle.experiment
        (liftComp (V.run stmt.1 stmt.2 (honestProver stmt wit)) _)])
      ε) := by
  subst e; exact Iff.rfl

end TreeTransport

end Interactive.Legacy
