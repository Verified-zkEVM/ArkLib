/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
module

public import ArkLib.Interactive.Legacy.SRTable
public import ArkLib.Interactive.Security.Extractor
public import ArkLib.OracleReduction.InteractiveProof.StateRestorationSoundness
public import ArkLib.OracleReduction.NARG.FiatShamir.Canonical.Completeness.Shared
public import ArkLib.OracleReduction.Composition.Sequential.NoAmbient

/-!
# Fixed-table execution of the legacy state-restoration game

The empty ambient interface leaves the sampled challenge table unchanged throughout the game.
The verifier's decision is a function of the statement and the reconstructed transcript.
-/

@[expose] public section

namespace Interactive.Legacy

open OracleComp OracleSpec ProtocolSpec

variable {S T Salt : Type} {n : ℕ} {pSpec : ProtocolSpec n}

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

private theorem derive_fixed (messages : pSpec.Messages) (x : S × Salt)
    (table : QueryImpl (srVerifierMessageOracle (S × Salt) pSpec) Id)
    (fixed : QueryImpl (emptySpec.{0, 0} + srVerifierMessageOracle (S × Salt) pSpec) ProbComp)
    (hit : ∀ q, fixed (.inr q) = pure (table q)) :
    simulateQ fixed (messages.deriveTranscriptSR x) =
      pure (messages.transcriptOfTable x table) := by
  let tr := MessagesUpTo.transcriptOfTable (k := Fin.last n) messages x table
  have hm : tr.toMessagesUpTo = messages := by
    funext i
    exact MessagesUpTo.transcriptOfTable_message _ _ _ i.1 i.2
  let handler := fixed.liftTarget (StateT Unit ProbComp)
  have replay := simulateQ_deriveTranscriptSRAux handler tr x () (j := Fin.last n)
  have hits : ∀ (i : Fin (Fin.last n)) (h : pSpec.dir (i.castLE (by omega)) = .V_to_P),
      (handler (.inr ⟨⟨i.castLE (by omega), h⟩, x,
        tr.toMessagesUpTo.take i.castSucc⟩)).run () = pure (tr i, ()) := by
    intro i h
    change (do let z ← fixed (.inr _); pure (z, ())) = _
    rw [hit, pure_bind]
    dsimp only [tr]
    erw [MessagesUpTo.transcriptOfTable_challenge _ _ _ _ h]
    rw [hm]
    rfl
  have result := replay hits
  rw [hm] at result
  change (simulateQ handler (messages.deriveTranscriptSR x)).run () = pure (_, ()) at result
  rw [simulateQ_liftTarget] at result
  have projected := congrArg (Functor.map Prod.fst) result
  change _ = pure (show pSpec.FullTranscript from fun i => tr i)
  simpa [StateT.run_monadLift, Functor.map_map, Function.comp_def] using projected

private abbrev LegacySpec (S Salt : Type) (pSpec : ProtocolSpec n) :=
  srVerifierMessageOracle (S × Salt) pSpec

private theorem run_fixed {α : Type} (table : QueryImpl (LegacySpec S Salt pSpec) Id)
    (p : OracleComp (unifSpec + (emptySpec.{0, 0} + LegacySpec S Salt pSpec)) α) :
    (simulateQ ((QueryImpl.id' unifSpec).addLift
      (IP.emptyImpl (σ := QueryImpl (LegacySpec S Salt pSpec) Id) +
      srChallengeQueryImpl' (Statement := S × Salt) (pSpec := pSpec)) :
      QueryImpl _ (StateT (QueryImpl (LegacySpec S Salt pSpec) Id) ProbComp)) p).run
      table = (·, table) <$> simulateQ (srFixedTableImpl table) p := by
  apply simulate_fixed
  rintro (q | q | q)
  · rfl
  · exact q.elim
  · change pure (table q, table) = (·, table) <$> (pure (table q) : ProbComp _)
    rw [LawfulApplicative.map_pure]

private theorem simulate_derive (table : QueryImpl (LegacySpec S Salt pSpec) Id)
    (x : S × Salt) (messages : pSpec.Messages) :
    simulateQ (srFixedTableImpl table)
      (liftComp (messages.deriveTranscriptSR (oSpec := emptySpec.{0, 0}) x) _) =
      pure (messages.transcriptOfTable x table) := by
  unfold srFixedTableImpl
  erw [simulateQ_add_liftComp_sum_right]
  exact derive_fixed messages x table _ (fun _ => rfl)

/-- Under a fixed table, reconstruction and the plain verifier are deterministic. -/
theorem srLegacySoundnessExperiment
    (init : ProbComp (QueryImpl (srVerifierMessageOracle (S × Salt) pSpec) Id))
    (V : _root_.Verifier emptySpec.{0, 0} S T pSpec)
    (P : Prover.StateRestoration.Soundness emptySpec.{0, 0} S pSpec (Salt := Salt)) :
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

private theorem verify_fixed (V : IP.Verifier S pSpec)
    (x : S × Salt) (msgs : pSpec.Messages) (table : QueryImpl (LegacySpec S Salt pSpec) Id) :
    simulateQ (srFixedTableImpl table)
      (_root_.Verifier.StateRestoration.reconstructAndVerifyWithLog V x msgs) =
      pure (msgs.transcriptOfTable x table,
        (V.verify x.1 (msgs.transcriptOfTable x table)).run.runEmpty, []) := by
  unfold _root_.Verifier.StateRestoration.reconstructAndVerifyWithLog
  rw [simulateQ_bind, simulate_derive, pure_bind]
  rw [eq_pure_runEmpty (V.run _ _).run]
  simp [_root_.Verifier.run]
  rfl

/-- The ordinary SR extractor receives the prover's move log and the full transcript obtained
from the same fixed table. -/
theorem srLegacyKnowledgeExperiment {W : Type}
    (init : ProbComp (QueryImpl (srVerifierMessageOracle (S × Salt) pSpec) Id))
    (V : IP.Verifier S pSpec) (E : IP.SRExtractor S W pSpec (Salt := Salt))
    (P : IP.SRProver S pSpec (Salt := Salt)) :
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
