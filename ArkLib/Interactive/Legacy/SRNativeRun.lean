/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.Legacy.SRCompletion
public import ArkLib.Interactive.Legacy.SRRoute
public import ArkLib.Interactive.Legacy.Security
public import ArkLib.Interactive.Security.StateRestoration.Completion
public import ArkLib.Interactive.Security.StateRestoration.Notions
public import ArkLib.OracleReduction.Composition.Sequential.NoAmbient
public import ArkLib.OracleReduction.InteractiveProof.StateRestorationSoundness

/-!
# Fixed-table execution of the salted native game

Under a fixed challenge table, the salted verifier sees the legacy transcript. A translated
extractor receives the same transcript and the prover's relabelled challenge log.
-/

@[expose] public section

namespace Interactive.Legacy

open PFunctor.FreeM OracleComp OracleSpec _root_.ProtocolSpec

variable {StmtIn T W Salt : Type} {n : ℕ} {pSpec : _root_.ProtocolSpec n}

local notation "Tree" => saltedProtocol Salt pSpec
local notation "LegacySpec" => srVerifierMessageOracle (StmtIn × Salt) pSpec
local notation "NativeSpec" => keyedChallengeSpec StmtIn Tree

private abbrev nativeFixed (table : QueryImpl LegacySpec Id) :
    QueryImpl (unifSpec + (emptySpec.{0, 0} + NativeSpec)) ProbComp :=
  srFixedTableImpl (srTransportTable (srKeyEquiv StmtIn Salt pSpec) (srAnswerEquiv StmtIn Salt
    pSpec) table)

private def fixedView (table : QueryImpl LegacySpec Id) (stmt : StmtIn) (path : Path Tree) :
    TranscriptAt plainRoles Tree path :=
  completeWith (m := Id) Tree path (fun c =>
    (srAnswerEquiv StmtIn Salt pSpec (stmt, c)).symm (table (srKeyEquiv StmtIn Salt pSpec (stmt,
      c))))

private theorem fixedView_decode (table : QueryImpl LegacySpec Id) (stmt : StmtIn)
    (path : Path Tree) :
    decode pSpec (fixedView table stmt path).val.2 =
      (srPathMessages pSpec path.2).transcriptOfTable (stmt, path.1) table :=
  decode_completeWith_srTable (M := Id) table stmt path

private theorem simulate_nativeCompletion (table : QueryImpl LegacySpec Id)
    (stmt : StmtIn) (path : Path Tree) :
    simulateQ (nativeFixed table) (simulateQ QueryImpl.challengeWithCoins (complete stmt path)) =
      pure (fixedView table stmt path) := by
  rw [complete, simulateQ_completeWith, simulateQ_completeWith]
  trans completeWith (m := ProbComp) Tree path (fun c =>
    pure ((srAnswerEquiv StmtIn Salt pSpec (stmt, c)).symm (table (srKeyEquiv StmtIn Salt pSpec
      (stmt, c)))))
  · rfl
  · exact completeWith_pure _ _ _

private theorem simulate_nativeVerify (V : _root_.Verifier emptySpec.{0, 0} StmtIn T pSpec)
    (table : QueryImpl LegacySpec Id) (stmt : StmtIn) (path : Path Tree) :
    simulateQ (nativeFixed table)
      (simulateQ QueryImpl.verifierWithCoins ((embedSaltedVerifier Salt V).verify stmt
        (fixedView table stmt path).1).run.withQueryLog) =
      pure ((V.verify stmt ((srPathMessages pSpec path.2).transcriptOfTable (stmt, path.1)
        table)).run.runEmpty, []) := by
  change simulateQ (nativeFixed table) (simulateQ QueryImpl.verifierWithCoins
    ((V.verify stmt (decode pSpec (fixedView table stmt path).val.2)).run).withQueryLog) = _
  rw [fixedView_decode, eq_pure_runEmpty (V.verify _ _).run, withQueryLog_pure,
    simulateQ_pure, simulateQ_pure]
  rfl

private theorem srNativeRun {Out : StmtIn → Path (saltedProtocol Salt pSpec) → Type}
    (V : _root_.Verifier emptySpec.{0, 0} StmtIn T pSpec)
    (table : QueryImpl LegacySpec Id) (adv : SRProver emptySpec.{0, 0} StmtIn Tree Out) :
    simulateQ (nativeFixed table) (srGame (embedSaltedVerifier Salt V) adv) = (do
      let z ← simulateQ (nativeFixed table) adv.withQueryLog
      let stmt := z.1.1
      let path := z.1.2.1
      let tr := (srPathMessages pSpec path.2).transcriptOfTable (stmt, path.1) table
      let verdict := (V.verify stmt tr).run.runEmpty
      pure ⟨stmt, path, fixedView table stmt path, z.1.2.2, verdict,
        z.2.publicQueries, []⟩) := by
  simp only [srGame, Verifier.liftWorld_self, simulateQ_bind, simulateQ_pure]
  apply bind_congr
  rintro ⟨⟨stmt, path, out⟩, log⟩
  rw [simulate_nativeCompletion, LawfulMonad.pure_bind, simulate_nativeVerify,
    LawfulMonad.pure_bind]

/-- Under a fixed table, the salted native verifier returns the legacy verdict on the
reconstructed transcript. -/
theorem srNativeSoundnessRun {Out : StmtIn → Path (saltedProtocol Salt pSpec) → Type}
    (V : _root_.Verifier emptySpec.{0, 0} StmtIn T pSpec)
    (table : QueryImpl LegacySpec Id) (adv : SRProver emptySpec.{0, 0} StmtIn Tree Out) :
    simulateQ (srFixedTableImpl
      (srTransportTable (srKeyEquiv StmtIn Salt pSpec) (srAnswerEquiv StmtIn Salt pSpec) table))
      ((fun obs => (obs.stmt, obs.verdict)) <$> srGame (embedSaltedVerifier Salt V) adv) = (do
      let result ← simulateQ (srFixedTableImpl
        (srTransportTable (srKeyEquiv StmtIn Salt pSpec) (srAnswerEquiv StmtIn Salt pSpec) table))
          adv
      let stmt := result.1
      let path := result.2.1
      let tr := (srPathMessages pSpec path.2).transcriptOfTable (stmt, path.1) table
      pure (stmt, (V.verify stmt tr).run.runEmpty)) := by
  rw [simulateQ_map, srNativeRun, _root_.map_bind]
  have hlog : Prod.fst <$> simulateQ (nativeFixed table) adv.withQueryLog =
      simulateQ (nativeFixed table) adv := by
    rw [← simulateQ_map]
    exact congrArg (simulateQ (nativeFixed table)) (loggingOracle.fst_map_run_simulateQ adv)
  rw [← hlog, bind_map_left]
  apply bind_congr
  rintro ⟨⟨stmt, path, out⟩, log⟩
  exact LawfulApplicative.map_pure _ _

/-- Run the legacy extractor on the salt, decoded transcript and relabelled prover log. -/
def embedSRExtractor (E : IP.SRExtractor StmtIn W pSpec (Salt := Salt)) :
    SRExtractor emptySpec.{0, 0} StmtIn Tree W (fun _ _ => Unit) where
  extract stmt path view _ log _ := OptionT.mk (liftComp
    (E stmt path.1 (decode pSpec view.val.2) (srTranslateLog StmtIn Salt pSpec log.snd)).run _)

private theorem simulate_nativeCoins {A : Type}
    (table : QueryImpl LegacySpec Id) (program : ProbComp A) :
    simulateQ (nativeFixed table)
      (liftComp program (unifSpec + (emptySpec.{0, 0} + NativeSpec))) = program := by
  calc
    _ = simulateQ (QueryImpl.id' unifSpec) program := by
      rw [liftComp_def]
      apply QueryImpl.simulateQ_simulateQ_eq_of_apply
      intro q
      exact simulateQ_spec_query (nativeFixed table) (.inl q)
    _ = _ := simulateQ_id' program

/-- The native extraction failure event under a fixed table uses the legacy verdict and the
translated extractor's answer. The event is false when the verifier returns no verdict. -/
theorem srNativeKnowledgeRun {Out : StmtIn → Path (saltedProtocol Salt pSpec) → Type}
    (relation : Set (StmtIn × W)) (V : IP.Verifier StmtIn pSpec)
    (E : IP.SRExtractor StmtIn W pSpec (Salt := Salt)) (table : QueryImpl LegacySpec Id)
    (adv : SRProver emptySpec.{0, 0} StmtIn Tree Out) :
    Pr{let z ← (simulateQ (srFixedTableImpl
      (srTransportTable (srKeyEquiv StmtIn Salt pSpec) (srAnswerEquiv StmtIn Salt pSpec) table))
      (srExtractionGame (embedSaltedVerifier Salt V)
        (fun _ _ _ _ _ => some ())
        (fun _ _ _ => id) (embedSRExtractor E) adv))}[
      relationKSFailEvent relation IP.acceptRelation (z.1, z.2.2, z.2.1.verdict, ())] =
    Pr{let z ← (do
      let result ← simulateQ (srFixedTableImpl
        (srTransportTable (srKeyEquiv StmtIn Salt pSpec) (srAnswerEquiv StmtIn Salt pSpec) table))
        adv.withQueryLog
      let stmt := result.1.1
      let path := result.1.2.1
      let tr := (srPathMessages pSpec path.2).transcriptOfTable (stmt, path.1) table
      let log := srTranslateLog StmtIn Salt pSpec result.2.publicQueries.snd
      let w ← (E stmt path.1 tr log).run
      pure (stmt, w, (V.verify stmt tr).run.runEmpty, ()))}[
      relationKSFailEvent relation IP.acceptRelation z] := by
  simp only [srExtractionGame, simulateQ_bind, simulateQ_map, srNativeRun, bind_assoc,
    LawfulMonad.pure_bind]
  apply prEvent_bind_congr
  rintro ⟨⟨stmt, path, out⟩, log⟩
  let tr := (srPathMessages pSpec path.2).transcriptOfTable (stmt, path.1) table
  cases h : (V.verify stmt tr).run.runEmpty with
  | none =>
    simp only [SROutcome.extractWith, simulateQ_pure, LawfulApplicative.map_pure]
    rw [← map_eq_pure_bind, prEvent_map]
    rw [prEvent_congr _ _ (fun _ => False) (fun w => by cases w <;> rfl)]
    simp [relationKSFailEvent]
  | some verdict =>
    simp only [SROutcome.extractWith, embedSRExtractor, OptionT.run_mk, id_eq]
    erw [simulate_nativeCoins, fixedView_decode]
    rw [← map_eq_pure_bind, prEvent_map, prEvent_map]

end Interactive.Legacy
