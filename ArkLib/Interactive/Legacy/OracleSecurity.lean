/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Legacy.OracleExecution
public import ArkLib.Interactive.Legacy.Security

/-!
# Security transfers for embedded legacy oracle reductions

We state these notions for `embedOracleVerifier V`, where `V` is a legacy oracle verifier over the
empty spec `[]ₒ`, under `OracleVerifier.nonAdaptiveModel` on the oracle tree. The model draws
challenges using the reindexed legacy implementation `oracleChallengeImpl challengeQueryImpl`.
Legacy oracle notions are defined through the induced plain verifier `OracleVerifier.toVerifier`.
An oracle verifier of the interaction layer queries no shared oracle, and its honest and
adversarial provers draw only private coins. The legacy side keeps its world over `[]ₒ`, which
answers no query.

* For a coin-free prover, `experiment_embedOracleVerifier_run` relates the embedded oracle run
  to the plain run of `V.toVerifier` with the transported prover. For a prover with private
  coins, `evalDist_experiment_embedOracleVerifier_run_coins` gives the event correspondence
  used by the soundness proof. Transport preserves the verifier's verdict.
* `oracleCompleteness_iff` compares the embedded oracle verifier's completeness with the legacy
  predicate. `oracleNonAdaptiveSoundness_iff` compares its soundness with the coin-enabled legacy
  predicate. `oracleNonAdaptiveSoundness_of_legacy` transfers the original legacy soundness
  guarantee at the same error.
* The oracle verifier's valid acceptance agrees with legacy `verify` on the decoded transcript
  from every state (`oracleAcceptanceAgrees`), so the round-by-round transfers of `Layout` apply
  to the oracle layout.
-/

@[expose] public section

noncomputable section

namespace Interactive.Legacy

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec _root_.ProtocolSpec
open MeasureTheory
open scoped ENNReal NNReal

variable {n : ℕ} {pSpec : _root_.ProtocolSpec n} [Oₘ : ∀ i, OracleInterface (pSpec.Message i)]
  {StmtIn StmtOut : Type}
  {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} [Oₛᵢ : ∀ i, OracleInterface (OStmtIn i)]
  {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type} [Oₛₒ : ∀ i, OracleInterface (OStmtOut i)]
  {σ : Type}

/-! ### Acceptance of the oracle decision -/

section Acceptance

/-- **Oracle acceptance agrees with the legacy verifier.** Valid acceptance of the embedded
oracle verifier is a possible accepted output of the induced legacy verifier on the decoded
transcript, from some state. The legacy verifier queries no oracle, so every state gives the same
output. -/
theorem oracleAcceptanceAgrees [Nonempty σ] (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) :
    (oracleLayout pSpec).AcceptanceAgrees impl V.toVerifier
      (fun p stmt tr => (embedOracleVerifier V).validAcceptance stmt tr p) := by
  rintro p ⟨stmt, oStmt⟩ tr
  dsimp only
  rw [Interactive.OracleVerifier.validAcceptance_iff_verifyWith, embedOracleVerifier_verifyWith,
    embedOracleVerifier_outputMap_f]
  change _ ↔ ∃ st t, some t ∈ support (StateT.run' (simulateQ impl
      (Option.map (fun s => (s, V.materializeOutput (oracleDecode pSpec tr).challenges oStmt
        (oracleDecode pSpec tr).messages)) <$>
        simulateQ (OracleInterface.simOracle2 emptySpec0 oStmt (oracleDecode pSpec tr).messages)
          (V.verify stmt (oracleDecode pSpec tr).challenges).run)) st) ∧ t ∈ p
  rw [simulateQ_emptySpec0 impl, emptyValue_map]
  simp only [StateT.run'_pure', support_pure, Set.mem_singleton_iff]
  obtain ⟨st⟩ := ‹Nonempty σ›
  constructor
  · rintro ⟨s, hs, hp⟩
    exact ⟨st, _, by rw [hs]; rfl, hp⟩
  · rintro ⟨_, t, ht, hp⟩
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp ht.symm
    exact ⟨s, hs, hp⟩

end Acceptance

/-! ### Oracle experiments -/

section Experiments

/-- **Oracle outcomes are plain outcomes.** The measure of an event on the oracle outcome of
the embedded oracle verifier is the measure of its preimage on the plain outcome of the
induced legacy verifier, against the transported prover. -/
theorem evalDist_experiment_embedOracleVerifier_run (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec) (stmt : StmtIn)
    (oStmt : ∀ i, OStmtIn i) {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy emptySpec0 (oracleProtocol pSpec) ProverOut)
    (E : Set (Outcome oracleRoles (oracleProtocol pSpec) ProverOut
      (StmtOut × (∀ i, OStmtOut i)))) :
    letI : MeasurableSpace
      (Outcome oracleRoles (oracleProtocol pSpec) ProverOut (StmtOut × (∀ i,
        OStmtOut i))) := ⊤
    letI : MeasurableSpace (Outcome plainRoles (protocol pSpec)
      (fun tr => ProverOut (toOraclePath 0 n (Nat.zero_add n) tr))
      (StmtOut × (∀ i, OStmtOut i))) := ⊤
    𝒟[(world.prod (.ofStateless (oracleChallengeImpl chImpl))).experiment
        (liftComp ((embedOracleVerifier V).run stmt oStmt p) _)] E =
      𝒟[(world.prod (.ofStateless (plainChallengeImpl chImpl))).experiment
        (liftComp ((embedVerifier V.toVerifier).run (stmt, oStmt)
          (toPlainFrom .focal 0 n (Nat.zero_add n) p)) _)] (toOracleOutcome ⁻¹' E) := by
  let : MeasurableSpace
    (Outcome oracleRoles (oracleProtocol pSpec) ProverOut (StmtOut × (∀ i,
      OStmtOut i))) := ⊤
  let : MeasurableSpace (Outcome plainRoles (protocol pSpec)
    (fun tr => ProverOut (toOraclePath 0 n (Nat.zero_add n) tr))
    (StmtOut × (∀ i, OStmtOut i))) := ⊤
  have h := experiment_embedOracleVerifier_run world chImpl V stmt oStmt p id
  have h0 : id <$> (embedOracleVerifier V).run stmt oStmt p =
      (embedOracleVerifier V).run stmt oStmt p := LawfulFunctor.id_map _
  rw [Function.id_comp, h0] at h
  rw [h, liftComp_map, StatefulOracle.experiment_map, evalDist_map _ measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]

/-- The run of the embedded oracle verifier against a prover over the coins and `[]ₒ`, with the
coins drawn uniformly and the challenges drawn by the reindexed legacy implementation, gives
an event the probability of its preimage under `toOracleOutcome` in the plain experiment of the
legacy verifier lifted to the coins, against the transported prover. -/
theorem evalDist_simulateQ_embedOracleVerifier_run (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i)
    {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy (unifSpec + emptySpec0) (oracleProtocol pSpec)
      ProverOut)
    (E : Set (Outcome oracleRoles (oracleProtocol pSpec) ProverOut
      (StmtOut × (∀ i, OStmtOut i)))) :
    letI : MeasurableSpace
      (Outcome oracleRoles (oracleProtocol pSpec) ProverOut (StmtOut × (∀ i,
        OStmtOut i))) := ⊤
    letI : MeasurableSpace (Outcome plainRoles (protocol pSpec)
      (fun tr => ProverOut (toOraclePath 0 n (Nat.zero_add n) tr))
      (StmtOut × (∀ i, OStmtOut i))) := ⊤
    𝒟[simulateQ ((QueryImpl.id' unifSpec + QueryImpl.empty (m := ProbComp)) +
        oracleChallengeImpl chImpl) ((embedOracleVerifier V).run stmt oStmt p)] E =
      𝒟[(world.withImports.prod (.ofStateless (plainChallengeImpl chImpl))).experiment
        (liftComp ((embedVerifier (V.toVerifier.liftOracles
          (targetSpec := unifSpec + emptySpec0))).run
          (stmt, oStmt) (toPlainFrom .focal 0 n (Nat.zero_add n) p)) _)]
        (toOracleOutcome ⁻¹' E) := by
  let : MeasurableSpace
    (Outcome oracleRoles (oracleProtocol pSpec) ProverOut (StmtOut × (∀ i,
      OStmtOut i))) := ⊤
  let : MeasurableSpace (Outcome plainRoles (protocol pSpec)
    (fun tr => ProverOut (toOraclePath 0 n (Nat.zero_add n) tr))
    (StmtOut × (∀ i, OStmtOut i))) := ⊤
  have run : (world.withImports.prod (.ofStateless (oracleChallengeImpl chImpl))).experiment
        (liftComp ((embedOracleVerifier V).run stmt oStmt p) _) =
      toOracleOutcome <$>
        (world.withImports.prod (.ofStateless (plainChallengeImpl chImpl))).experiment
        (liftComp ((embedVerifier (V.toVerifier.liftOracles
          (targetSpec := unifSpec + emptySpec0))).run
          (stmt, oStmt) (toPlainFrom .focal 0 n (Nat.zero_add n) p)) _) := by
    rw [Layout.experiment_challengeReindex (oracleLayout pSpec), experiment_challengeReindex]
    erw [simulateQ_oracleVerifier_run, oracleObserveWith_embed_coins, simulateQ_verifier_run]
    rw [liftComp_map, StatefulOracle.experiment_map]
  rw [← evalDist_experiment_withImports_emptySpec0 world, run, evalDist_map _ measurable_from_top,
    Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top]

/-- **Oracle outcomes against a prover with private coins.** For a prover over the coins and
`[]ₒ`, answered by its coins alone (`coinsOfPlain`), an event on the oracle outcome of the
embedded oracle verifier has the probability of its preimage under `toOracleOutcome` in the plain
experiment of the legacy verifier lifted to the coins, against the transported prover. -/
theorem evalDist_experiment_embedOracleVerifier_run_simulate
    (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i)
    {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy (unifSpec + emptySpec0) (oracleProtocol pSpec)
      ProverOut)
    (E : Set (Outcome oracleRoles (oracleProtocol pSpec) ProverOut
      (StmtOut × (∀ i, OStmtOut i)))) :
    letI : MeasurableSpace
      (Outcome oracleRoles (oracleProtocol pSpec) ProverOut (StmtOut × (∀ i,
        OStmtOut i))) := ⊤
    letI : MeasurableSpace (Outcome plainRoles (protocol pSpec)
      (fun tr => ProverOut (toOraclePath 0 n (Nat.zero_add n) tr))
      (StmtOut × (∀ i, OStmtOut i))) := ⊤
    𝒟[(StatefulOracle.ofStateless (oracleChallengeImpl chImpl)).experiment
        ((embedOracleVerifier V).run stmt oStmt
          (Generic.ProverStrategy.simulate OracleProtocolSpec.coinsOfPlain p))] E =
      𝒟[(world.withImports.prod (.ofStateless (plainChallengeImpl chImpl))).experiment
        (liftComp ((embedVerifier (V.toVerifier.liftOracles
          (targetSpec := unifSpec + emptySpec0))).run
          (stmt, oStmt) (toPlainFrom .focal 0 n (Nat.zero_add n) p)) _)]
        (toOracleOutcome ⁻¹' E) := by
  rw [← simulateQ_oracleVerifier_run_simulate, experiment_ofStateless,
    QueryImpl.simulateQ_simulateQ_eq_of_apply
      (impl := (QueryImpl.id' unifSpec + QueryImpl.empty (m := ProbComp)) +
        oracleChallengeImpl chImpl)]
  · exact evalDist_simulateQ_embedOracleVerifier_run world chImpl V stmt oStmt p E
  · rintro ((q | q) | c)
    · simp [QueryImpl.add_apply_eq, OracleProtocolSpec.coinsOfPlain]
    · exact PEmpty.elim q
    · simp [QueryImpl.add_apply_eq]

/-- **Oracle outcomes against a prover over the coins.** An event on the oracle outcome of the
embedded oracle verifier, against a prover over `unifSpec`, has the probability of its preimage
under `toOracleOutcome` in the plain experiment of the legacy verifier lifted to the coins, against
the transported prover with its coin queries lifted to `unifSpec + []ₒ`. -/
theorem evalDist_experiment_embedOracleVerifier_run_coins
    (world : StatefulOracle unifSpec emptySpec0)
    (chImpl : QueryImpl [pSpec.Challenge]ₒ ProbComp)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (stmt : StmtIn) (oStmt : ∀ i, OStmtIn i)
    {ProverOut : OracleTranscript (oracleProtocol pSpec) → Type}
    (p : Interactive.OracleProverStrategy unifSpec (oracleProtocol pSpec) ProverOut)
    (E : Set (Outcome oracleRoles (oracleProtocol pSpec) ProverOut
      (StmtOut × (∀ i, OStmtOut i)))) :
    letI : MeasurableSpace
      (Outcome oracleRoles (oracleProtocol pSpec) ProverOut (StmtOut × (∀ i,
        OStmtOut i))) := ⊤
    letI : MeasurableSpace (Outcome plainRoles (protocol pSpec)
      (fun tr => ProverOut (toOraclePath 0 n (Nat.zero_add n) tr))
      (StmtOut × (∀ i, OStmtOut i))) := ⊤
    𝒟[(StatefulOracle.ofStateless (oracleChallengeImpl chImpl)).experiment
        ((embedOracleVerifier V).run stmt oStmt p)] E =
      𝒟[(world.withImports.prod (.ofStateless (plainChallengeImpl chImpl))).experiment
        (liftComp ((embedVerifier (V.toVerifier.liftOracles
          (targetSpec := unifSpec + emptySpec0))).run
          (stmt, oStmt) (toPlainFrom .focal 0 n (Nat.zero_add n)
            (Generic.ProverStrategy.simulate
              (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + emptySpec0))) p))) _)]
        (toOracleOutcome ⁻¹' E) := by
  rw [← evalDist_simulateQ_embedOracleVerifier_run world, ← simulateQ_oracleVerifier_run_simulate,
    QueryImpl.simulateQ_simulateQ_eq_of_apply
      (impl := QueryImpl.id' unifSpec + oracleChallengeImpl chImpl), experiment_ofStateless]
  rintro (q | c)
  · simp only [QueryImpl.add_apply_eq, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
    rw [OracleComp.liftM_eq_liftM_liftM, OracleQuery.liftM_add_left_query, simulateQ_spec_query,
      simulateQ_spec_query]
    rfl
  · simp [QueryImpl.add_apply_eq]

end Experiments

/-! ### Completeness -/

section Completeness

variable {WitIn WitOut : Type} [∀ i, SampleableType (pSpec.Challenge i)]

/-- **Completeness transfer for oracle reductions.** The embedded oracle reduction is complete
for the honest-output judgement, under the reindexed legacy challenge implementation, exactly
when the legacy oracle reduction is complete, with the same relations and error. The embedded
honest prover queries no oracle, and `QueryImpl.empty` reads it as a prover with private coins. -/
theorem oracleCompleteness_iff (world : StatefulOracle unifSpec emptySpec0)
    (R : _root_.OracleReduction emptySpec0 StmtIn OStmtIn WitIn StmtOut OStmtOut WitOut pSpec)
    (relIn : Set ((StmtIn × (∀ i, OStmtIn i)) × WitIn))
    (relOut : Set ((StmtOut × (∀ i, OStmtOut i)) × WitOut)) (ε : ℝ≥0) :
    letI : MeasurableSpace (Outcome oracleRoles (oracleProtocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (StmtOut × (∀ i, OStmtOut i))) := ⊤
    Interactive.completeness relIn relOut OutputJudgement.ofPair
        (fun stmt wit => 𝒟[(StatefulOracle.ofStateless
            (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl
              (pSpec := pSpec)))).experiment
          ((embedOracleVerifier R.verifier).run stmt.1 stmt.2
            (Generic.ProverStrategy.simulate (QueryImpl.empty (m := OracleComp unifSpec))
              (embedOracleProver R.prover stmt.1 stmt.2 wit)))]) ε ↔
      R.completeness world.init world.impl relIn relOut ε := by
  refine Iff.trans ?_ (completeness_iff world R.toReduction relIn relOut ε)
  let : MeasurableSpace (Outcome oracleRoles (oracleProtocol pSpec)
    (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (StmtOut × (∀ i, OStmtOut i))) := ⊤
  let : MeasurableSpace (Outcome plainRoles (protocol pSpec)
    (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) (StmtOut × (∀ i, OStmtOut i))) := ⊤
  have hout : ∀ (stmt : StmtIn × (∀ i, OStmtIn i)) (wit : WitIn),
      𝒟[(StatefulOracle.ofStateless
            (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl
              (pSpec := pSpec)))).experiment
        ((embedOracleVerifier R.verifier).run stmt.1 stmt.2
          (Generic.ProverStrategy.simulate (QueryImpl.empty (m := OracleComp unifSpec))
            (embedOracleProver R.prover stmt.1 stmt.2 wit)))]
        {obs | (OutputJudgement.ofPair (roles := oracleRoles)
          (protocol := oracleProtocol pSpec)).honest relOut obs} =
      𝒟[(world.prod (.ofStateless
          (plainChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl
            (pSpec := pSpec))))).experiment
        (liftComp ((embedVerifier R.verifier.toVerifier).run stmt
          (embedProver R.prover stmt wit)) _)]
        {obs | (OutputJudgement.ofPair (roles := plainRoles)
          (protocol := protocol pSpec)).honest relOut obs} := by
    intro stmt wit
    rw [← simulateQ_oracleVerifier_run_simulate, experiment_ofStateless,
      QueryImpl.simulateQ_simulateQ_eq_of_apply
        (impl := QueryImpl.empty (m := ProbComp) +
          oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec)))
        (by
          rintro (q | c)
          exacts [PEmpty.elim q, by simp [QueryImpl.add_apply_eq]]),
      ← evalDist_experiment_prod_emptySpec0 world]
    refine (evalDist_experiment_embedOracleVerifier_run world _ R.verifier stmt.1 stmt.2
      _ _).trans ?_
    rw [toPlainFrom_embedOracleProver]
    rfl
  constructor
  · intro h stmt wit hrel
    apply (h stmt wit hrel).trans_eq
    simpa only [embedReduction_runOutcome, _root_.OracleReduction.toReduction] using hout stmt wit
  · intro h stmt wit hrel
    apply (h stmt wit hrel).trans_eq
    simpa only [embedReduction_runOutcome, _root_.OracleReduction.toReduction] using
      (hout stmt wit).symm

end Completeness

/-! ### Soundness -/

section Soundness

/-- Soundness of the embedded oracle verifier against oracle-tree provers with private coins is
equivalent to the coin-enabled legacy soundness predicate. The games use the same languages, error
and legacy challenge distribution. The legacy world is over `[]ₒ`, so it answers no query.

An oracle-tree prover is transported to the plain tree, with its coin queries lifted to
`unifSpec + []ₒ`. A legacy prover is embedded on the oracle tree and answered by its coins alone
(`coinsOfPlain`). -/
theorem oracleNonAdaptiveSoundness_iff [∀ i, SampleableType (pSpec.Challenge i)]
    (world : StatefulOracle unifSpec emptySpec0)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (langIn : Set (StmtIn × (∀ i, OStmtIn i))) (langOut : Set (StmtOut × (∀ i, OStmtOut i)))
    (ε : ℝ≥0) :
    (∀ ProverOut : OracleTranscript (oracleProtocol pSpec) → Type,
      ((embedOracleVerifier V).nonAdaptiveModel (ProverOut := ProverOut)
          (.ofStateless
            (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl
              (pSpec := pSpec))))).soundness
        langIn langOut
        (fun obs => obs.2.2) ε) ↔
      (V.toVerifier.liftOracles (targetSpec := unifSpec + emptySpec0)).soundness
        world.init world.withImports.impl langIn langOut ε := by
  let ch := _root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec)
  let V' := V.toVerifier.liftOracles (targetSpec := unifSpec + emptySpec0)
  rw [← Interactive.OracleVerifier.nonAdaptiveSoundness_iff_nonAdaptiveModel,
    Interactive.OracleVerifier.nonAdaptiveSoundness_iff]
  constructor
  · intro h WitIn WitOut witIn P stmt hstmt
    let p := embedOracleProver P stmt.1 stmt.2 witIn
    have h' := h (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut) stmt
      (hstmt) (Generic.ProverStrategy.simulate OracleProtocolSpec.coinsOfPlain p)
    have hrun := prEvent_legacy_run world.withImports ch ⟨P, V'⟩ stmt witIn
      (fun r => r.2 ∈ langOut)
    rw [embedReduction_runOutcome, StatefulOracle.experiment_prod_ofStateless] at hrun
    refine le_of_eq_of_le hrun ?_
    refine le_of_eq_of_le ?_ h'
    refine Eq.trans ?_ (evalDist_experiment_embedOracleVerifier_run_simulate
      world ch V stmt.1 stmt.2 p _).symm
    rw [toPlainFrom_embedOracleProver]
    let : MeasurableSpace (Outcome plainRoles (protocol pSpec)
      (fun _ => (StmtOut × (∀ i, OStmtOut i)) × WitOut)
      (StmtOut × (∀ i, OStmtOut i))) := ⊤
    exact congrArg (fun S => 𝒟[
      (world.withImports.prod (.ofStateless (plainChallengeImpl ch))).experiment
      (liftComp ((embedVerifier V').run stmt (embedProver P stmt witIn)) _)] S)
      (setOf_accept_eq langOut (fun _ o => o)).symm
  · intro h ProverOut stmt hstmt adv
    refine le_of_eq_of_le (evalDist_experiment_embedOracleVerifier_run_coins world ch
      V stmt.1 stmt.2 adv _) ?_
    have hs := (nonAdaptiveSoundness_iff world V.toVerifier langIn langOut ε).mpr h
    rw [Interactive.Verifier.nonAdaptiveSoundness_iff] at hs
    have h' := hs (fun tr => ProverOut (toOraclePath 0 n (Nat.zero_add n) tr)) stmt hstmt
      (toPlainFrom .focal 0 n (Nat.zero_add n) (Generic.ProverStrategy.simulate
        (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + emptySpec0))) adv))
    have heq := (embedVerifier V.toVerifier).runWithCoins_eq_reassocRight stmt
      (toPlainFrom .focal 0 n (Nat.zero_add n) (Generic.ProverStrategy.simulate
        (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + emptySpec0))) adv))
      (OracleSpec.SubSpec.identity _)
    simp only [Interactive.Verifier.liftWorld_self] at heq
    rw [heq, ← OracleComp.reassocRight, StatefulOracle.experiment_reassocRight] at h'
    exact h'

/-- Transfer an original legacy oracle soundness guarantee to the embedded oracle verifier
against provers with private coins, at the same error. -/
theorem oracleNonAdaptiveSoundness_of_legacy [∀ i, SampleableType (pSpec.Challenge i)]
    (world : StatefulOracle unifSpec emptySpec0)
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    {langIn : Set (StmtIn × (∀ i, OStmtIn i))} {langOut : Set (StmtOut × (∀ i, OStmtOut i))}
    {ε : ℝ≥0} (h : V.soundness world.init world.impl langIn langOut ε) :
    (embedOracleVerifier V).nonAdaptiveSoundness
      (.ofStateless (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec))))
      langIn langOut ε :=
  (Interactive.OracleVerifier.nonAdaptiveSoundness_iff_nonAdaptiveModel _ _ _ _ _).mpr
    ((oracleNonAdaptiveSoundness_iff world V langIn langOut ε).mpr
      (_root_.Verifier.soundness_withCoins world.init world.impl h))

end Soundness

/-! ### Round-by-round soundness -/

section RoundByRound

variable {WitIn WitOut : Type} [∀ i, SampleableType (pSpec.Challenge i)]

/-- **Round-by-round soundness of an oracle verifier, legacy to interaction layer.** A legacy
round-by-round sound oracle verifier embeds as a round-by-round sound oracle verifier on the
oracle tree, under the reindexed legacy challenge implementation, with the legacy error of each
challenge node's round. The hypothesis `hcert` gives every legacy state function of
`V.toVerifier` an all-state terminal certificate. -/
theorem embedOracleVerifier_rbrSoundnessUsing [Nonempty σ] (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (langIn : Set (StmtIn × (∀ i, OStmtIn i))) (langOut : Set (StmtOut × (∀ i, OStmtOut i)))
    (ε : pSpec.ChallengeIdx → ℝ≥0)
    (hcert : ∀ S : V.toVerifier.StateFunction init impl langIn langOut,
      StateTerminalCertificate S)
    (h : V.rbrSoundness init impl langIn langOut ε) :
    (embedOracleVerifier V).rbrSoundnessUsing langIn langOut
      (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec)))
      (fun c => ε (oracleChallengeRound 0 n (Nat.zero_add n) c)) :=
  (Interactive.OracleVerifier.rbrSoundnessUsing_iff _ _ _ _ _).2
    ((oracleLayout pSpec).rbrSoundnessUsing_of_legacy
      (oracleAcceptanceAgrees impl V) langIn langOut ε
      hcert h)

/-- **Round-by-round soundness of an oracle verifier, interaction layer to legacy.** If the
embedded oracle verifier is round-by-round sound under the reindexed legacy challenge
implementation, with the legacy error of each node's round, then the legacy oracle verifier is
round-by-round sound, for every `init` and every `impl`. -/
theorem rbrSoundness_of_embedOracleVerifier [Nonempty σ] (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (langIn : Set (StmtIn × (∀ i, OStmtIn i))) (langOut : Set (StmtOut × (∀ i, OStmtOut i)))
    (ε : pSpec.ChallengeIdx → ℝ≥0)
    (h : (embedOracleVerifier V).rbrSoundnessUsing langIn langOut
      (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec)))
      (fun c => ε (oracleChallengeRound 0 n (Nat.zero_add n) c))) :
    V.rbrSoundness init impl langIn langOut ε :=
  (oracleLayout pSpec).legacy_rbrSoundness (oracleAcceptanceAgrees impl V) langIn langOut ε
    ((Interactive.OracleVerifier.rbrSoundnessUsing_iff _ _ _ _ _).1 h)

/-- **Round-by-round knowledge soundness of an oracle verifier, legacy to interaction layer.**
The supplied extraction functions are kept, reindexed by legacy transcript prefixes. The
hypothesis `hcert` gives every legacy knowledge state function of `V.toVerifier` an all-state
terminal certificate. -/
theorem embedOracleVerifier_rbrKnowledgeSoundnessUsing [Nonempty σ] (init : ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (relIn : Set ((StmtIn × (∀ i, OStmtIn i)) × WitIn))
    (relOut : Set ((StmtOut × (∀ i, OStmtOut i)) × WitOut))
    (ε : pSpec.ChallengeIdx → ℝ≥0)
    (hcert : ∀ (M : Fin (n + 1) → Type)
      (E : Extractor.RoundByRound emptySpec0 (StmtIn × (∀ i, OStmtIn i)) WitIn WitOut pSpec M)
      (K : V.toVerifier.KnowledgeStateFunction init impl relIn relOut E),
      KnowledgeTerminalCertificate K)
    (h : V.rbrKnowledgeSoundness init impl relIn relOut ε) :
    Interactive.OracleVerifier.rbrKnowledgeSoundnessUsing
      (embedOracleVerifier V)
      (fun stmt w => (stmt, w) ∈ relIn) (fun _ _ t w => (t, w) ∈ relOut)
      (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec)))
      (fun c => ε (oracleChallengeRound 0 n (Nat.zero_add n) c)) :=
  (Interactive.OracleVerifier.rbrKnowledgeSoundnessUsing_iff _ _ _ _ _).2
    ((oracleLayout pSpec).rbrKnowledgeSoundnessUsing_of_legacy (oracleAcceptanceAgrees impl V) relIn
      relOut ε hcert h)

/-- **Round-by-round knowledge soundness of an oracle verifier, interaction layer to legacy.** If
the embedded oracle verifier is round-by-round knowledge sound, then the legacy oracle verifier is
round-by-round knowledge sound, for every `init` and every `impl`, with a classically chosen
extractor. This direction needs an inhabited input witness type. -/
theorem rbrKnowledgeSoundness_of_embedOracleVerifier [Nonempty σ] [Nonempty WitIn] (init :
    ProbComp σ)
    (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (V : _root_.OracleVerifier emptySpec0 StmtIn OStmtIn StmtOut OStmtOut pSpec)
    (relIn : Set ((StmtIn × (∀ i, OStmtIn i)) × WitIn))
    (relOut : Set ((StmtOut × (∀ i, OStmtOut i)) × WitOut))
    (ε : pSpec.ChallengeIdx → ℝ≥0)
    (h : Interactive.OracleVerifier.rbrKnowledgeSoundnessUsing
      (embedOracleVerifier V)
      (fun stmt w => (stmt, w) ∈ relIn) (fun _ _ t w => (t, w) ∈ relOut)
      (oracleChallengeImpl (_root_.ProtocolSpec.challengeQueryImpl (pSpec := pSpec)))
      (fun c => ε (oracleChallengeRound 0 n (Nat.zero_add n) c))) :
    V.rbrKnowledgeSoundness init impl relIn relOut ε :=
  (oracleLayout pSpec).legacy_rbrKnowledgeSoundness (oracleAcceptanceAgrees impl V) relIn relOut
    ε ((Interactive.OracleVerifier.rbrKnowledgeSoundnessUsing_iff _ _ _ _ _).1 h)

end RoundByRound

end Interactive.Legacy
