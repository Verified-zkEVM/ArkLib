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

Legacy knowledge soundness of an oracle verifier `V` over the empty spec `[]ₒ` is knowledge
soundness of the induced plain verifier `V.toVerifier`. This file transfers it to
`embedOracleVerifier V` in the non-adaptive straight-line oracle interface. The experiment draws
challenges from the reindexed legacy implementation `oracleChallengeImpl challengeQueryImpl`.
The oracle slots are private coins and challenges. The legacy comparison gives the prover and
extractor access to the same uniform coin oracle, and its world over `[]ₒ` answers no query.

* The logged prover-sampler run of the oracle tree is the logged run of the transported prover on
  the plain tree (`runEq_ambientLogged_oracleProver`): the same decoded transcript, outputs,
  shared-oracle log and final shared state.
* The extraction game of the embedded oracle verifier is the legacy knowledge program on the
  oracle tree (`oracleExtractionGame_embed`). The legacy query logs are over `[]ₒ`, so they are
  empty, and the legacy decision answers its input-oracle and message queries by `simOracle2`.
* Extractors correspond through the oracle transcript equivalence (`liftOracleExtractor`,
  `lowerOracleExtractor`). The equivalences `oracleNonAdaptiveKnowledgeSoundnessWithExtractor_iff`
  and `oracleNonAdaptiveKnowledgeSoundness_iff` compare the coin-enabled legacy predicates to their
  interaction-layer counterparts. The theorems
  `oracleNonAdaptiveKnowledgeSoundnessWithExtractor_of_legacy` and
  `oracleNonAdaptiveKnowledgeSoundness_of_legacy` transfer guarantees for the original legacy
  predicates.
* Along an equality of oracle trees, transporting a verifier, its challenge oracle and its honest
  prover preserves knowledge soundness and completeness for legacy relations
  (`nonAdaptiveKnowledgeSoundness_cast`, `completeness_cast`). On each tree the output judgement
  reads the verdict from the verifier and the claim and witness from the prover's output.
-/

@[expose] public section

noncomputable section

namespace Interactive.Legacy

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec _root_.ProtocolSpec
open MeasureTheory
open scoped ENNReal NNReal

/-! ### The logged prover phase -/

section LoggedProver

variable {n : ℕ} {pSpec : _root_.ProtocolSpec n} [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]
  {ι : Type} {oSpec : OracleSpec ι} {σ : Type}

/-- **Logged prover phase on the oracle tree.** For every starting state, the decoded logged
prover-sampler run on the oracle tree agrees in distribution with the decoded logged run of the
transported prover on the plain tree, including the transcript, prover output, shared-oracle log and
final shared state. -/
theorem runEq_ambientLogged_oracleProver (impl : QueryImpl oSpec (StateT σ ProbComp))
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp) {X : Type}
    (p : Interactive.OracleProverStrategy oSpec (oracleProtocol pSpec) (fun _ => X)) :
    RunEq (expHandler impl (oracleChallengeImpl chImpl))
      (expHandler impl (plainChallengeImpl chImpl))
      ((fun z : ((_ : OracleTranscript (oracleProtocol pSpec)) × X × PUnit) × QueryLog oSpec
        =>
          ((oracleDecode pSpec z.1.1, z.1.2.1), z.2)) <$> ambientLogged
        (Interaction.TwoParty.Lens.run (oracleProtocol pSpec)
          (p.simulate ⟨fun q =>
            liftM ((oSpec + challengeSpec oracleRoles (oracleProtocol pSpec)).query (.inl q))⟩)
          (sampler oracleRoles (oracleProtocol pSpec) (fun c =>
            liftM ((oSpec + challengeSpec oracleRoles (oracleProtocol pSpec)).query
              (.inr c))))))
      ((fun z : ((_ : Transcript (protocol pSpec)) × X × PUnit) × QueryLog oSpec =>
          ((decode pSpec z.1.1, z.1.2.1), z.2)) <$> ambientLogged
        (Interaction.TwoParty.Lens.run (protocol pSpec)
          (Interactive.Generic.ProverStrategy.simulate ⟨fun q =>
              liftM ((oSpec + challengeSpec plainRoles (protocol pSpec)).query (.inl q))⟩
            (toPlainFrom .focal 0 n (Nat.zero_add n) p :
              Interactive.ProverStrategy oSpec (protocol pSpec) (fun _ => X)))
          (sampler plainRoles (protocol pSpec) (fun c =>
            liftM ((oSpec + challengeSpec plainRoles (protocol pSpec)).query (.inr c)))))) :=
  RunEq.of_eq fun st => by
    rw [simulateQ_map, StateT.run_map, run_ambientLogged_nil, simulateQ_map, StateT.run_map,
      run_ambientLogged_nil, Functor.map_map, Functor.map_map,
      (oracleLayout pSpec).simulateQ_expHandler_challengeReindex (logImpl impl) chImpl,
      simulateQ_expHandler_challengeReindex (logImpl impl) chImpl]
    erw [simulateQ_oracleChallengeReindex_run, simulateQ_challengeReindex_run]
    rw [runWith_oracleLegacySampler, simulateQ_map, StateT.run_map, Functor.map_map]
    simp only [oracleDecode_toOraclePath]

end LoggedProver

variable {n : ℕ} {pSpec : _root_.ProtocolSpec n} [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]
  {StmtIn WitIn StmtOut WitOut : Type}
  {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)]
  {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type} [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)]

/-! ### Extractors -/

local notation "CoinWorld" => unifSpec + emptySpec0

/-- The interaction-layer view of a legacy straight-line extractor of an oracle verifier over
`[]ₒ`: it reads the transcript decoded from the oracle tree. Both legacy query logs are over `[]ₒ`
and hence empty, and the extractor's coin queries are answered by the private coins. -/
def liftOracleExtractor
    (E : _root_.Extractor.StraightlineWithCoins emptySpec0
      (StmtIn × ∀ i, OStmtIn i) WitIn WitOut pSpec) :
    Interactive.Extractor.OracleStraightLine (oracleProtocol pSpec)
      (StmtIn × ∀ i, OStmtIn i) WitIn (fun _ => WitOut) :=
  fun stmt tr w => OptionT.mk (simulateQ OracleProtocolSpec.coinsOfPlain
    (E stmt w (oracleDecode pSpec tr) [] []).run)

/-- The legacy view of an interaction-layer straight-line extractor on the oracle tree. It ignores
the two legacy query logs, which are empty, and lifts its coin queries into `unifSpec + []ₒ`. -/
def lowerOracleExtractor
    (E : Interactive.Extractor.OracleStraightLine (oracleProtocol pSpec)
      (StmtIn × ∀ i, OStmtIn i) WitIn (fun _ => WitOut)) :
    _root_.Extractor.StraightlineWithCoins emptySpec0 (StmtIn × ∀ i, OStmtIn i) WitIn WitOut
      pSpec :=
  fun stmt w T _ _ => OptionT.mk
    (liftComp (E stmt ((oracleTranscriptEquiv pSpec).symm T) w).run CoinWorld)

omit Oₛᵢ Oₛₒ in
/-- Lifting the legacy view of an interaction-layer extractor recovers the extractor. -/
@[simp] theorem liftOracleExtractor_lowerOracleExtractor
    (E : Interactive.Extractor.OracleStraightLine (oracleProtocol pSpec)
      (StmtIn × ∀ i, OStmtIn i) WitIn (fun _ => WitOut)) :
    liftOracleExtractor (lowerOracleExtractor E) = E := by
  funext stmt tr w
  simp only [liftOracleExtractor, lowerOracleExtractor, oracleDecode, OptionT.run_mk]
  rw [Equiv.symm_apply_apply, liftComp_def, QueryImpl.simulateQ_simulateQ_eq_of_apply
    (impl := QueryImpl.id' unifSpec), simulateQ_id']
  · rfl
  · intro q
    change simulateQ OracleProtocolSpec.coinsOfPlain (liftM (unifSpec.query q)) = _
    rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query, simulateQ_spec_query]
    rfl

/-! ### The oracle knowledge program -/

/-- A query log over the empty spec `[]ₒ` is empty. -/
theorem queryLog_emptySpec0_eq_nil (log : QueryLog emptySpec0) : log = [] := by
  cases log with
  | nil => rfl
  | cons entry _ => exact entry.1.elim

omit Oₘ in
/-- The legacy knowledge tail of a coin-using extractor over `[]ₒ` does not depend on the prover's
log: the extractor reads only its part over `[]ₒ`, which is empty. -/
theorem knowledgeTail_combinedExtractor_log {κ S S' W W' : Type} (chal : OracleSpec κ)
    (V : _root_.Verifier CoinWorld S S' pSpec)
    (E : _root_.Extractor.StraightlineWithCoins emptySpec0 S W W' pSpec) (stmt : S)
    (a : FullTranscript pSpec × S' × W') (log : QueryLog CoinWorld) :
    knowledgeTail chal V (combinedExtractor E) stmt (a, log) =
      knowledgeTail chal V (combinedExtractor E) stmt (a, []) := by
  have h : log.publicQueries = QueryLog.publicQueries ([] : QueryLog CoinWorld) :=
    (queryLog_emptySpec0_eq_nil _).trans (queryLog_emptySpec0_eq_nil _).symm
  dsimp only [knowledgeTail, combinedExtractor]
  rw [h]

/-- **Oracle knowledge program.** The extraction game of the embedded oracle verifier with a lifted
legacy extractor, against a prover over the coins and `[]ₒ` answered by its coins alone
(`coinsOfPlain`), read as a legacy result, has the distribution of the decoded logged
prover-sampler run of the oracle tree followed by `knowledgeTail` for the induced plain verifier
`V.toVerifier`. -/
theorem oracleExtractionGame_embed (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (E : _root_.Extractor.StraightlineWithCoins emptySpec0 (StmtIn × ∀ i, OStmtIn i)
      WitIn WitOut pSpec)
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i)
    (adv : Interactive.OracleProverStrategy CoinWorld (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut)) :
    (StatefulOracle.ofStateless (oracleChallengeImpl chImpl)).experiment
        ((fun z => z.1.2.2.map fun t => ((stmt, oStmt), z.2, t, z.1.2.1.2)) <$>
          (embedOracleVerifier V).extractionGame Interactive.Extractor.OutputReader.ofPair
            (liftOracleExtractor E) (stmt, oStmt)
            (Generic.ProverStrategy.simulate OracleProtocolSpec.coinsOfPlain adv)) =ᵈ
      (world.withImports.prod (.ofStateless (oracleChallengeImpl chImpl))).experiment
        (liftComp (((fun z => ((oracleDecode pSpec z.1.1, z.1.2.1), z.2)) <$> ambientLogged
          (Interaction.TwoParty.Lens.run (oracleProtocol pSpec)
            (adv.simulate ⟨fun q => liftM ((CoinWorld +
              challengeSpec oracleRoles (oracleProtocol pSpec)).query (.inl q))⟩)
            (sampler oracleRoles (oracleProtocol pSpec) (fun c => liftM ((CoinWorld +
              challengeSpec oracleRoles (oracleProtocol pSpec)).query (.inr c)))))) >>=
          knowledgeTail (challengeSpec oracleRoles (oracleProtocol pSpec))
            (V.toVerifier.liftOracles (targetSpec := CoinWorld)) (combinedExtractor E)
            (stmt, oStmt))
          (unifSpec + (CoinWorld + challengeSpec oracleRoles (oracleProtocol pSpec)))) := by
  let : MeasurableSpace (Option ((StmtIn × ∀ i, OStmtIn i) × Option WitIn ×
    (StmtOut × ∀ i, OStmtOut i) × WitOut)) := ⊤
  refine evalDistEq_iff_evalDist_eq.mpr ?_
  rw [evalDist_experiment_withImports_emptySpec0 world, experiment_ofStateless]
  congr 1
  -- The prover-sampler run, answered by the coins and the challenge handler.
  set R : OracleComp (CoinWorld + challengeSpec oracleRoles (oracleProtocol pSpec))
      ((tr : OracleTranscript (oracleProtocol pSpec)) ×
        ((StmtOut × ∀ i, OStmtOut i) × WitOut) × PUnit) :=
    Interaction.TwoParty.Lens.run (oracleProtocol pSpec)
      (adv.simulate (⟨fun q => liftM ((CoinWorld +
        challengeSpec oracleRoles (oracleProtocol pSpec)).query (.inl q))⟩ :
          QueryImpl CoinWorld
            (OracleComp (CoinWorld + challengeSpec oracleRoles (oracleProtocol pSpec)))))
      (sampler oracleRoles (oracleProtocol pSpec) (fun c => liftM ((CoinWorld +
        challengeSpec oracleRoles (oracleProtocol pSpec)).query (.inr c)))) with hR
  have hcompose : ∀ {α : Type} (x : OracleComp (CoinWorld +
      challengeSpec oracleRoles (oracleProtocol pSpec)) α),
      simulateQ (QueryImpl.id' unifSpec + oracleChallengeImpl chImpl)
        (simulateQ (QueryImpl.add
          (⟨fun q => simulateQ ⟨fun t => liftM
            ((unifSpec + challengeSpec oracleRoles (oracleProtocol pSpec)).query (.inl t))⟩
            (OracleProtocolSpec.coinsOfPlain q)⟩ :
            QueryImpl CoinWorld
              (OracleComp (unifSpec + challengeSpec oracleRoles (oracleProtocol pSpec))))
          (⟨fun c => liftM ((unifSpec + challengeSpec oracleRoles (oracleProtocol pSpec)).query
            (.inr c))⟩ : QueryImpl (challengeSpec oracleRoles (oracleProtocol pSpec))
              (OracleComp (unifSpec + challengeSpec oracleRoles (oracleProtocol pSpec))))) x) =
        simulateQ ((QueryImpl.id' unifSpec + QueryImpl.empty (m := ProbComp)) +
          oracleChallengeImpl chImpl) x := by
    intro α x
    refine QueryImpl.simulateQ_simulateQ_eq_of_apply ?_ x
    rintro ((q | q) | c)
    · simp [QueryImpl.add_apply_eq, OracleProtocolSpec.coinsOfPlain]
    · exact PEmpty.elim q
    · simp [QueryImpl.add_apply_eq]
  have hcoins : ∀ {α : Type} (x : ProbComp α),
      simulateQ (QueryImpl.id' unifSpec + oracleChallengeImpl chImpl)
        (liftComp x (unifSpec + challengeSpec oracleRoles (oracleProtocol pSpec))) = x := by
    intro α x
    rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply _ (QueryImpl.id' unifSpec)
      (fun _ => rfl), simulateQ_id']
  have hlogged : Prod.fst <$> ambientLogged R = R := by
    rw [ambientLogged, Functor.map_map]
    exact (QueryImpl.fst_map_run_withLogging _ R).trans (simulateQ_id' R)
  -- The legacy program is the run followed by the knowledge tail on the empty log.
  have hprogram : ((fun z => ((oracleDecode pSpec z.1.1, z.1.2.1), z.2)) <$> ambientLogged R) >>=
        knowledgeTail (challengeSpec oracleRoles (oracleProtocol pSpec))
          (V.toVerifier.liftOracles (targetSpec := CoinWorld)) (combinedExtractor E)
          (stmt, oStmt) =
      R >>= fun r => knowledgeTail (challengeSpec oracleRoles (oracleProtocol pSpec))
        (V.toVerifier.liftOracles (targetSpec := CoinWorld)) (combinedExtractor E)
        (stmt, oStmt) ((oracleDecode pSpec r.1, r.2.1), []) := by
    rw [bind_map_left]
    refine (bind_congr fun z => knowledgeTail_combinedExtractor_log _ _ _ _ _ _).trans ?_
    conv_rhs => rw [← hlogged]
    rw [bind_map_left]
  -- The extraction game with the output reader `ofPair` runs the extractor on every accepted run.
  have hgame : (embedOracleVerifier V).extractionGame Interactive.Extractor.OutputReader.ofPair
      (liftOracleExtractor E) (stmt, oStmt)
        (Generic.ProverStrategy.simulate OracleProtocolSpec.coinsOfPlain adv) =
      (embedOracleVerifier V).run stmt oStmt
          (Generic.ProverStrategy.simulate OracleProtocolSpec.coinsOfPlain adv) >>= fun obs =>
        Prod.mk obs <$> (match obs.2.2 with
          | none => pure none
          | some _ => liftComp (liftOracleExtractor E (stmt, oStmt) obs.1 obs.2.1.2).run
              (unifSpec + challengeSpec oracleRoles (oracleProtocol pSpec))) := by
    rw [Interactive.OracleVerifier.extractionGame]
    refine bind_congr fun obs => ?_
    rcases obs with ⟨tr, out, _ | v⟩ <;> rfl
  rw [hprogram, hgame, ← simulateQ_oracleVerifier_run_simulate, Interactive.OracleVerifier.run_eq,
    ← hR]
  simp only [simulateQ_bind, _root_.map_bind, bind_assoc, simulateQ_map, hcompose, simulateQ_pure]
  refine bind_congr fun r => ?_
  rcases r with ⟨tr, out, ⟨⟩⟩
  dsimp only
  rw [embedOracleVerifier_verifyWith, embedOracleVerifier_outputMap_f]
  simp only [knowledgeTail, _root_.Verifier.liftOracles, _root_.OracleVerifier.toVerifier,
    OptionT.run_mk, liftComp_emptySpec0, emptyValue_map]
  have hextract : ∀ log₁ log₂ : QueryLog CoinWorld,
      simulateQ ((QueryImpl.id' unifSpec + QueryImpl.empty (m := ProbComp)) +
          oracleChallengeImpl chImpl)
        (liftComp (combinedExtractor E (stmt, oStmt) out.2 (oracleDecode pSpec tr) log₁ log₂).run
          (CoinWorld + challengeSpec oracleRoles (oracleProtocol pSpec))) =
      simulateQ OracleProtocolSpec.coinsOfPlain
        (E (stmt, oStmt) out.2 (oracleDecode pSpec tr) [] []).run := by
    intro log₁ log₂
    rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply _
      (QueryImpl.id' unifSpec + QueryImpl.empty (m := ProbComp)) (fun _ => rfl)]
    dsimp only [combinedExtractor]
    rw [queryLog_emptySpec0_eq_nil log₁.publicQueries,
      queryLog_emptySpec0_eq_nil log₂.publicQueries]
    rfl
  generalize emptyValue (simulateQ (OracleInterface.simOracle2 emptySpec0 oStmt
    (oracleDecode pSpec tr).messages) (V.verify stmt (oracleDecode pSpec tr).challenges).run) = w
  cases w with
  | none => simp [OptionT.mk]
  | some s =>
    simp only [OptionT.mk, liftOracleExtractor, Option.map_some, liftComp_eq_liftM,
      Functor.map_map, LawfulMonad.pure_bind, simulateQ_pure, WriterT.run_pure, List.empty_eq,
      _root_.liftM_pure, LawfulMonad.bind_pure_comp, simulateQ_map, Option.some.injEq,
      Prod.mk.injEq, and_true, true_and, imp_self, implies_true, map_inj_right_of_nonempty]
    exact (hcoins _).trans (hextract [] []).symm

/-! ### Transfers -/

/-- Decode a legacy oracle prover's output on an oracle tree. Validity and extraction use the same
output witness. -/
def knowledgeOutputDecoderOn {J T WOut : Type} {B : J → Type}
    (protocol : OracleProtocolSpec) :
    Interactive.Extractor.OutputDecoder (roles := oracleRoles) (protocol := protocol)
      (ProverOut := fun _ => (T × (∀ j, B j)) × WOut) (WitOut := fun _ => WOut)
      (T × ∀ j, B j) WOut where
  claim _ out := some out.1
  witness := Interactive.Extractor.OutputReader.ofPair
  convert _ _ := id

variable [∀ i, SampleableType (pSpec.Challenge i)]

/-- The legacy knowledge event of a legacy prover, read through `OptionT`, has the
interaction-layer measure of the knowledge bad event on the extraction game of any oracle-tree
prover over the coins and `[]ₒ` whose transport is the legacy prover's plain embedding. The
oracle-tree prover's queries are answered by its coins alone (`coinsOfPlain`). -/
theorem prEvent_legacy_oracleKnowledge {Aux : Type}
    (world : StatefulOracle unifSpec emptySpec0)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (E : _root_.Extractor.StraightlineWithCoins emptySpec0 (StmtIn × ∀ i, OStmtIn i)
      WitIn WitOut pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut))
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i) (aux : Aux)
    (P : _root_.Prover CoinWorld (StmtIn × ∀ i, OStmtIn i) Aux
      (StmtOut × ∀ i, OStmtOut i) WitOut pSpec)
    (adv : Interactive.OracleProverStrategy CoinWorld (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut))
    (hadv : toPlainFrom .focal 0 n (Nat.zero_add n) adv = embedProver P (stmt, oStmt) aux) :
    Pr{let r ← OptionT.mk ((world.withImports.prod
          (.ofStateless (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec)))).experiment
        (liftComp (ambientLogged (P.run (stmt, oStmt) aux) >>=
          knowledgeTail [pSpec.Challenge]ₒ (V.toVerifier.liftOracles (targetSpec := CoinWorld))
            (combinedExtractor E) (stmt, oStmt)) _))}[
        (∀ w ∈ r.2.1, (r.1, w) ∉ relIn) ∧ (r.2.2.1, r.2.2.2) ∈ relOut] =
      letI : MeasurableSpace (Outcome oracleRoles (oracleProtocol pSpec)
        (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut)
        (StmtOut × (∀ i, OStmtOut i)) × Option WitIn) := ⊤
      𝒟[(StatefulOracle.ofStateless
          (oracleChallengeImpl _root_.ProtocolSpec.challengeQueryImpl)).experiment
        ((embedOracleVerifier V).extractionGame Interactive.Extractor.OutputReader.ofPair
          (liftOracleExtractor E) (stmt, oStmt)
          (Generic.ProverStrategy.simulate OracleProtocolSpec.coinsOfPlain adv))]
        {z | (knowledgeOutputDecoderOn (oracleProtocol pSpec)).judgement.valid relOut z.1 ∧
          ∀ wit ∈ z.2, ((stmt, oStmt), wit) ∉ relIn} := by
  let : MeasurableSpace (Outcome oracleRoles (oracleProtocol pSpec)
    (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (StmtOut × (∀ i, OStmtOut i)) ×
      Option WitIn) := ⊤
  have hprover := runEq_ambientLogged_oracleProver world.withImports.impl
    _root_.ProtocolSpec.challengeQueryImpl adv
  rw [hadv] at hprover
  have hrun :
      (StatefulOracle.ofStateless
        (oracleChallengeImpl _root_.ProtocolSpec.challengeQueryImpl)).experiment
      ((fun z => z.1.2.2.map fun t => ((stmt, oStmt), z.2, t, z.1.2.1.2)) <$>
        (embedOracleVerifier V).extractionGame Interactive.Extractor.OutputReader.ofPair
          (liftOracleExtractor E) (stmt, oStmt)
          (Generic.ProverStrategy.simulate OracleProtocolSpec.coinsOfPlain adv)) =ᵈ
      (world.withImports.prod
        (.ofStateless (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec)))).experiment
        (liftComp (ambientLogged (P.run (stmt, oStmt) aux) >>=
          knowledgeTail [pSpec.Challenge]ₒ (V.toVerifier.liftOracles (targetSpec := CoinWorld))
            (combinedExtractor E) (stmt, oStmt)) _) := by
    refine (oracleExtractionGame_embed world _root_.ProtocolSpec.challengeQueryImpl V E stmt oStmt
      adv).trans ?_
    refine experiment_prod_ofStateless_evalDistEq world.withImports _ _ ?_
    exact RunEq.bind (fun st => (hprover st).trans
        (runEq_ambientLogged_prover world.withImports.impl _ P (stmt, oStmt) aux st))
      (runEq_knowledgeTail world.withImports.impl _ _
        (V.toVerifier.liftOracles (targetSpec := CoinWorld)) (combinedExtractor E) (stmt, oStmt))
  rw [OptionT.prEvent_mk, ← hrun.prEvent_eq, StatefulOracle.experiment_map, prEvent_map]
  refine Eq.trans ?_
    (prEvent_eq_evalDist _ _ (measurableSet_setOfPred.mp MeasurableSpace.measurableSet_top))
  congr 1
  congr 1
  funext ⟨⟨tr, out, v⟩, ex⟩
  cases v <;> simp [knowledgeOutputDecoderOn,
    Interactive.Extractor.OutputDecoder.judgement, OutputJudgement.valid, OutputJudgement.ofOutcome,
    Interactive.Extractor.OutputReader.ofPair, and_comm]

/-- **Knowledge-soundness transfer for oracle verifiers.** A legacy straight-line extractor
certifies knowledge soundness of the embedded oracle verifier, in the non-adaptive straight-line
oracle interface under the reindexed legacy challenge implementation, exactly when the
coin-enabled legacy knowledge-soundness predicate holds with the same relations and error.

The lifted extractor decodes the oracle transcript. Both legacy query logs are over `[]ₒ` and
hence empty. A rejected run yields no witness. On an accepting run, extraction failure stays in
the bad event whenever the output relation holds. A legacy prover embeds on the oracle tree and
reads as a prover with private coins through `coinsOfPlain`. A prover with private coins lifts its
coins into `unifSpec + []ₒ`, transports to the plain tree and translates to a legacy prover with
the same outputs. -/
theorem oracleNonAdaptiveKnowledgeSoundnessWithExtractor_iff
    (world : StatefulOracle unifSpec emptySpec0)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut))
    (E : _root_.Extractor.StraightlineWithCoins emptySpec0 (StmtIn × ∀ i, OStmtIn i)
      WitIn WitOut pSpec)
    (ε : ℝ≥0) :
    (embedOracleVerifier V).nonAdaptiveKnowledgeSoundnessWithExtractor
      (.ofStateless (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))
      relIn relOut (knowledgeOutputDecoderOn (oracleProtocol pSpec)) (liftOracleExtractor E) ε ↔
      (V.toVerifier.liftOracles (targetSpec := CoinWorld)).knowledgeSoundnessWith
        world.init world.withImports.impl relIn relOut (combinedExtractor E) ε := by
  simp only [Interactive.OracleVerifier.nonAdaptiveKnowledgeSoundnessWithExtractor_iff,
    Interactive.OracleVerifier.nonAdaptiveStraightLine,
    Interactive.OracleVerifier.nonAdaptiveModel,
    AdversaryModel.knowledgeSoundnessWithExtractor_ofFamily_iff]
  constructor
  · intro h Aux stmt aux P
    dsimp only
    rw [legacy_exec_run]
    have hp := prEvent_legacy_oracleKnowledge world V E relIn relOut stmt.1 stmt.2
      aux P (embedOracleProver P stmt.1 stmt.2 aux)
      (toPlainFrom_embedOracleProver P stmt.1 stmt.2 aux)
    rw [StatefulOracle.experiment_prod_ofStateless] at hp
    exact le_of_eq_of_le hp (h stmt (Generic.ProverStrategy.simulate OracleProtocolSpec.coinsOfPlain
      (embedOracleProver P stmt.1 stmt.2 aux))).2.2
  · intro h stmt adv
    have hm := Interactive.OracleVerifier.nonAdaptiveStraightLine_marginal
      (ProverOut := fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (WitOut := fun _ => WitOut)
      WitIn (embedOracleVerifier V)
      (.ofStateless (oracleChallengeImpl _root_.ProtocolSpec.challengeQueryImpl))
      Interactive.Extractor.OutputReader.ofPair (liftOracleExtractor E) stmt adv
    refine ⟨hm, le_rfl, ?_⟩
    let adv' : Interactive.OracleProverStrategy CoinWorld (oracleProtocol pSpec)
        (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) :=
      Generic.ProverStrategy.simulate (QueryImpl.ofLift unifSpec (OracleComp CoinWorld)) adv
    have h' := h PUnit stmt ⟨⟩ (translate (toPlainFrom .focal 0 n (Nat.zero_add n) adv'))
    dsimp only at h'
    rw [legacy_exec_run] at h'
    have hp := prEvent_legacy_oracleKnowledge world V E relIn relOut stmt.1 stmt.2 ⟨⟩
      (translate (toPlainFrom .focal 0 n (Nat.zero_add n) adv')) adv'
      (embedProver_translate (toPlainFrom .focal 0 n (Nat.zero_add n) adv') (stmt.1, stmt.2)).symm
    rw [StatefulOracle.experiment_prod_ofStateless] at hp
    simp only [adv', OracleProtocolSpec.simulate_coinsOfPlain_simulate_ofLift] at hp
    exact le_of_eq_of_le hp.symm h'

/-- **Existential knowledge-soundness transfer for oracle verifiers.** The embedded oracle
verifier has a straight-line extractor in the non-adaptive oracle interface, under the reindexed
legacy challenge implementation, exactly when the coin-enabled legacy predicate holds.
Extractors correspond through the oracle transcript equivalence (`liftOracleExtractor`,
`lowerOracleExtractor`), with the same relations and error. -/
theorem oracleNonAdaptiveKnowledgeSoundness_iff (world : StatefulOracle unifSpec emptySpec0)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut)) (ε : ℝ≥0) :
    (embedOracleVerifier V).nonAdaptiveKnowledgeSoundness
      (.ofStateless (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))
      relIn relOut (knowledgeOutputDecoderOn (oracleProtocol pSpec)) ε ↔
      ∃ E : _root_.Extractor.StraightlineWithCoins emptySpec0 (StmtIn × ∀ i, OStmtIn i) WitIn
        WitOut pSpec, (V.toVerifier.liftOracles (targetSpec := CoinWorld)).knowledgeSoundnessWith
          world.init world.withImports.impl relIn relOut (combinedExtractor E) ε := by
  constructor
  · rintro ⟨E', h⟩
    obtain ⟨E, rfl⟩ := Interactive.Extractor.OracleStraightLine.toPlain_surjective
      (protocol := oracleProtocol pSpec) (StmtIn := StmtIn × ∀ i, OStmtIn i)
      (WitIn := WitIn) (WitOut := fun _ => WitOut) E'
    refine ⟨lowerOracleExtractor E,
      (oracleNonAdaptiveKnowledgeSoundnessWithExtractor_iff world V relIn relOut _ ε).mp ?_⟩
    rw [liftOracleExtractor_lowerOracleExtractor]
    exact h
  · rintro ⟨E, h⟩
    exact ⟨(liftOracleExtractor E).toPlain,
      (oracleNonAdaptiveKnowledgeSoundnessWithExtractor_iff world V relIn relOut E ε).mpr h⟩

/-- Transfer original legacy knowledge soundness for a fixed extractor to the embedded oracle
verifier. The lifted extractor preserves the error bound. -/
theorem oracleNonAdaptiveKnowledgeSoundnessWithExtractor_of_legacy
    (world : StatefulOracle unifSpec emptySpec0)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut))
    (E : _root_.Extractor.Straightline emptySpec0 (StmtIn × ∀ i, OStmtIn i) WitIn WitOut pSpec)
    (ε : ℝ≥0)
    (h : V.knowledgeSoundnessWith world.init world.impl relIn relOut E ε) :
    (embedOracleVerifier V).nonAdaptiveKnowledgeSoundnessWithExtractor
      (.ofStateless (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))
      relIn relOut (knowledgeOutputDecoderOn (oracleProtocol pSpec))
      (liftOracleExtractor E.withCoins) ε :=
  (oracleNonAdaptiveKnowledgeSoundnessWithExtractor_iff world V relIn relOut E.withCoins ε).mpr
    (_root_.Verifier.knowledgeSoundnessWith_withCoins world.init world.impl h)

/-- Transfer original legacy knowledge soundness to the embedded oracle verifier.
One lifted extractor works for every prover with private coins at the same error. -/
theorem oracleNonAdaptiveKnowledgeSoundness_of_legacy (world : StatefulOracle unifSpec emptySpec0)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (relIn : Set ((StmtIn × ∀ i, OStmtIn i) × WitIn))
    (relOut : Set ((StmtOut × ∀ i, OStmtOut i) × WitOut)) (ε : ℝ≥0)
    (h : V.knowledgeSoundness world.init world.impl relIn relOut ε) :
    (embedOracleVerifier V).nonAdaptiveKnowledgeSoundness
      (.ofStateless (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))
      relIn relOut (knowledgeOutputDecoderOn (oracleProtocol pSpec)) ε := by
  obtain ⟨E, hE⟩ := h
  exact ⟨(liftOracleExtractor E.withCoins).toPlain,
    oracleNonAdaptiveKnowledgeSoundnessWithExtractor_of_legacy world V relIn relOut E ε hE⟩

/-! ### Transport along a tree equality -/

section TreeTransport
variable {J StmtOut' WIn WOut : Type} {StmtIn' : Type} {I : Type}
  {protocol protocol' : OracleProtocolSpec} {A : I → Type} {B : J → Type}
  {Oᵢ : ∀ i, OracleInterface (A i)} {Oₒ : ∀ j, OracleInterface (B j)}

/-- Transporting a verifier and its challenge oracle along a tree equality preserves knowledge
soundness for legacy relations. -/
theorem nonAdaptiveKnowledgeSoundness_cast (e : protocol' = protocol) (V : OracleVerifier protocol'
    StmtIn' StmtOut'
    (OracleBundle.ofIndexed A Oᵢ) (OracleBundle.ofIndexed B Oₒ))
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol'))
    (relIn : Set ((StmtIn' × ∀ i, A i) × WIn)) (relOut : Set ((StmtOut' × ∀ j, B j) × WOut))
    (ε : ℝ≥0∞) :
    ((e ▸ V).nonAdaptiveKnowledgeSoundness (e ▸ oracle) relIn
      relOut (knowledgeOutputDecoderOn protocol) ε) ↔
    (V.nonAdaptiveKnowledgeSoundness oracle relIn
      relOut (knowledgeOutputDecoderOn protocol') ε) := by
  subst e; exact Iff.rfl

/-- Transporting a verifier, its challenge oracle and its honest prover along a tree equality
preserves completeness for legacy relations. -/
theorem completeness_cast (e : protocol' = protocol) (V : OracleVerifier protocol' StmtIn'
    StmtOut'
    (OracleBundle.ofIndexed A Oᵢ) (OracleBundle.ofIndexed B Oₒ))
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles protocol'))
    (relIn : Set ((StmtIn' × ∀ i, A i) × WIn)) (relOut : Set ((StmtOut' × ∀ j, B j) × WOut))
    (honestProver : ∀ (_ : StmtIn' × ∀ i, A i) (_ : WIn),
      OracleProverStrategy unifSpec protocol' (fun _ => (StmtOut' × (∀ j, B j)) × WOut))
    (ε : ℝ≥0∞) :
    (letI : MeasurableSpace (Outcome oracleRoles protocol (fun _ => (StmtOut' × (∀ j, B j)) × WOut)
      (StmtOut' × (∀ j, B j))) := ⊤
    Interactive.completeness relIn relOut
      (knowledgeOutputDecoderOn protocol).judgement
      (fun stmt wit => 𝒟[(e ▸ oracle).experiment
        ((e ▸ V).run stmt.1 stmt.2 (e ▸ honestProver stmt wit))]) ε) ↔
    (letI : MeasurableSpace (Outcome oracleRoles protocol' (fun _ => (StmtOut' × (∀ j, B j)) × WOut)
      (StmtOut' × (∀ j, B j))) := ⊤
    Interactive.completeness relIn relOut
      (knowledgeOutputDecoderOn protocol').judgement
      (fun stmt wit => 𝒟[oracle.experiment
        (V.run stmt.1 stmt.2 (honestProver stmt wit))]) ε) := by
  subst e; exact Iff.rfl

end TreeTransport

end Interactive.Legacy
