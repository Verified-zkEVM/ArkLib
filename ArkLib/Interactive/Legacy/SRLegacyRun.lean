/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Legacy.SRTable
public import ArkLib.Interactive.Security.Extractor
public import ArkLib.OracleReduction.InteractiveProof.StateRestorationSoundness
public import ArkLib.OracleReduction.ProtocolSpec.DeriveTranscript
public import ArkLib.OracleReduction.Composition.Sequential.NoAmbient

/-!
# Fixed-table execution of the legacy state-restoration game

The empty ambient interface leaves the sampled challenge table unchanged throughout the game.
The verifier's decision is a function of the statement and the reconstructed transcript.
-/

@[expose] public section

namespace Interactive.Legacy

open OracleComp OracleSpec _root_.ProtocolSpec

variable {StmtIn T Salt : Type} {n : ℕ} {pSpec : _root_.ProtocolSpec n}

private theorem simulate_fixed {ι σ α : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (fixed : QueryImpl spec ProbComp) (s : σ)
    (hs : ∀ q, (impl q).run s = (·, s) <$> fixed q) (p : OracleComp spec α) :
    (simulateQ impl p).run s = (·, s) <$> simulateQ fixed p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q next ih =>
    rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
      simulateQ_spec_query, hs, bind_map_left, _root_.map_bind]
    exact bind_congr ih

private theorem derive_fixed (messages : pSpec.Messages) (x : StmtIn × Salt)
    (table : QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id)
    (fixed : QueryImpl (emptySpec.{0, 0} + srVerifierMessageOracle (StmtIn × Salt) pSpec) ProbComp)
    (hit : ∀ q, fixed (.inr q) = pure (table q)) :
    simulateQ fixed (messages.deriveTranscriptSR x) =
      pure (messages.transcriptOfTable x table) := by
  let handler := fixed.liftTarget (StateT Unit ProbComp)
  have result := simulateQ_deriveTranscriptSR_of_table handler messages x table () (fun q => by
    change (do let z ← fixed (.inr q); pure (z, ())) = _
    rw [hit, pure_bind])
  rw [simulateQ_liftTarget] at result
  have projected := congrArg (Functor.map Prod.fst) result
  simpa [StateT.run_monadLift, Functor.map_map, Function.comp_def] using projected

private abbrev LegacySpec (StmtIn Salt : Type) (pSpec : _root_.ProtocolSpec n) :=
  srVerifierMessageOracle (StmtIn × Salt) pSpec

private theorem run_fixed {α : Type} (table : QueryImpl (LegacySpec StmtIn Salt pSpec) Id)
    (p : OracleComp (unifSpec + (emptySpec.{0, 0} + LegacySpec StmtIn Salt pSpec)) α) :
    (simulateQ ((QueryImpl.id' unifSpec).addLift
      (IP.emptyImpl (σ := QueryImpl (LegacySpec StmtIn Salt pSpec) Id) +
      srChallengeQueryImpl' (Statement := StmtIn × Salt) (pSpec := pSpec)) :
      QueryImpl _ (StateT (QueryImpl (LegacySpec StmtIn Salt pSpec) Id) ProbComp)) p).run
      table = (·, table) <$> simulateQ (srFixedTableImpl table) p := by
  apply simulate_fixed
  rintro (q | q | q)
  · rfl
  · exact q.elim
  · change pure (table q, table) = (·, table) <$> (pure (table q) : ProbComp _)
    rw [LawfulApplicative.map_pure]

private theorem simulate_derive (table : QueryImpl (LegacySpec StmtIn Salt pSpec) Id)
    (x : StmtIn × Salt) (messages : pSpec.Messages) :
    simulateQ (srFixedTableImpl table)
      (liftComp (messages.deriveTranscriptSR (oSpec := emptySpec.{0, 0}) x) _) =
      pure (messages.transcriptOfTable x table) := by
  unfold srFixedTableImpl
  erw [simulateQ_add_liftComp_sum_right]
  exact derive_fixed messages x table _ (fun _ => rfl)

/-- The legacy soundness experiment samples a table, runs the prover with that table and
returns the statement and verifier verdict on the transcript reconstructed from the same table. -/
theorem srLegacySoundnessExperiment
    (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (V : _root_.Verifier emptySpec.{0, 0} StmtIn T pSpec)
    (P : Prover.StateRestoration.Soundness emptySpec.{0, 0} StmtIn pSpec (Salt := Salt)) :
    _root_.Verifier.StateRestoration.soundnessExperiment init IP.emptyImpl V P = (do
      let table ← init
      let (x, messages) ← simulateQ (srFixedTableImpl table) P
      pure (x.1, (V.verify x.1 (messages.transcriptOfTable x table)).run.runEmpty)) := by
  unfold _root_.Verifier.StateRestoration.soundnessExperiment AdaptiveGame.run
  apply bind_congr
  intro table
  rw [StateT.run'_eq, run_fixed, Functor.map_map]
  erw [id_map]
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc]
  apply bind_congr
  rintro ⟨x, msgs⟩
  rw [simulate_derive, pure_bind]
  rw [eq_pure_runEmpty (V.run _ _)]
  simp [liftComp_pure, _root_.Verifier.run]
  rfl

private theorem verify_fixed (V : IP.Verifier StmtIn pSpec)
    (x : StmtIn × Salt) (msgs : pSpec.Messages) (table : QueryImpl (LegacySpec StmtIn Salt pSpec)
      Id) :
    simulateQ (srFixedTableImpl table)
      (_root_.Verifier.StateRestoration.reconstructAndVerifyWithLog V x msgs) =
      pure (msgs.transcriptOfTable x table,
        (V.verify x.1 (msgs.transcriptOfTable x table)).run.runEmpty, []) := by
  unfold _root_.Verifier.StateRestoration.reconstructAndVerifyWithLog
  rw [simulateQ_bind, simulate_derive, pure_bind]
  rw [eq_pure_runEmpty (V.run _ _).run]
  simp [_root_.Verifier.run]
  rfl

/-- The legacy knowledge experiment runs the prover, reconstructs its transcript from the
sampled table and gives the transcript and prover's move log to the extractor. The result
contains the input statement, optional extracted witness, verifier verdict and unit output. -/
theorem srLegacyKnowledgeExperiment {W : Type}
    (init : ProbComp (QueryImpl (srVerifierMessageOracle (StmtIn × Salt) pSpec) Id))
    (V : IP.Verifier StmtIn pSpec) (E : IP.SRExtractor StmtIn W pSpec (Salt := Salt))
    (P : IP.SRProver StmtIn pSpec (Salt := Salt)) :
    _root_.Verifier.StateRestoration.knowledgeSoundnessExperiment init IP.emptyImpl
      E.toReduction V P.toReduction = (do
      let table ← init
      let ((x, msgs), log) ← simulateQ (srFixedTableImpl table) P.withQueryLog
      let tr := msgs.transcriptOfTable x table
      let w ← (E x.1 x.2 tr log.publicQueries.snd).run
      pure (x.1, w, (V.verify x.1 tr).run.runEmpty, ())) := by
  unfold _root_.Verifier.StateRestoration.knowledgeSoundnessExperiment AdaptiveGame.runWithExtractor
  apply bind_congr
  intro table
  rw [StateT.run'_eq, StateT.run_bind, run_fixed, bind_map_left]
  simp only [AdaptiveGame.execute, IP.SRProver.toReduction, withQueryLog_map,
    simulateQ_bind, simulateQ_pure, bind_map_left, bind_assoc, pure_bind, _root_.map_bind]
  apply bind_congr
  rintro ⟨⟨x, msgs⟩, log⟩
  rw [verify_fixed, pure_bind]
  simp only [IP.SRExtractor.toReduction, OptionT.run_mk, QueryImpl.addLift_def,
    QueryImpl.simulateQ_add_liftComp_left, simulateQ_liftTarget,
    simulateQ_id', StateT.run_bind, StateT.run_pure, StateT.run_monadLift,
    _root_.map_bind, bind_assoc, pure_bind, LawfulApplicative.map_pure]
  rfl

end Interactive.Legacy
