/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.StateRestoration.Plain
import ArkLib.Interactive.LiftContext

/-!
# Honest execution in the state-restoration game

A prover can run the interaction against the keyed sampler and return its path. The
state-restoration game then reads the same challenges from the cache before deciding.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι κ : Type} {ambient : OracleSpec ι} {verifierSpec : OracleSpec κ}
  {s : Protocol} {S : Type} {T : Path s → Type} {Out : S → Path s → Type}

/-- Use the messages and output of a prover that plays the protocol on a fixed statement. -/
def SRProver.ofProver (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s (fun tr => Out stmt tr.path)) :
    SRProver ambient S s Out :=
  (fun z => ⟨stmt, (Transcript.path z.1), z.2.1⟩) <$>
    keyRunByStatement stmt (Interaction.TwoParty.Lens.run s (p.simulate QueryImpl.proverWithCoins)
      (sampler plainSig s QueryImpl.challengeWithCoins))

/-- Retain a transcript-indexed prover output together with the transcript that types it. -/
def SRProver.ofTranscriptProver {Payload : Transcript plainSig s → Type} (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Payload) :
    SRProver ambient S s (fun _ path => (view : PlainView s path) × Payload view.1) :=
  SRProver.ofProver (Out := fun _ path => (view : PlainView s path) × Payload view.1) stmt
    (Strategy.mapOutput (fun tr output => ⟨toPlainView s tr, output⟩) p)

/-- Keep the input statement, transcript, prover output and verdict of a state-restoration run. -/
def SROutcome.toOutcome (result : SROutcome ambient S s Out T) :
    (stmt : S) × Outcome plainSig s (fun tr => Out stmt tr.path) T :=
  ⟨result.stmt, result.view.1,
    cast (congrArg (Out result.stmt) result.view.2.symm) result.proverOut,
    cast (congrArg (fun path => Option (T path)) result.view.2.symm) result.verdict⟩

private theorem simulateQ_withQueryLog_bind_fst {ι₀ ι₁ α β : Type}
    {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
    (impl : QueryImpl spec₀ (OracleComp spec₁)) (program : OracleComp spec₀ α)
    (k : α → OracleComp spec₁ β) :
    (simulateQ impl program.withQueryLog >>= fun z => k z.1) =
      simulateQ impl program >>= k := by
  have dropLog : Prod.fst <$> program.withQueryLog = program :=
    loggingOracle.fst_map_run_simulateQ program
  rw [← bind_map_left Prod.fst, ← simulateQ_map, dropLog]

private theorem map_srGame_ofProver (V : Verifier verifierSpec s S T) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s (fun tr => Out stmt tr.path))
    (embedding : verifierSpec ⊂ₒ ambient) :
    SROutcome.toOutcome <$> srGame V (SRProver.ofProver stmt p) embedding = (do
      let ⟨tr, out, _⟩ ← keyRunByStatement stmt
        (Interaction.TwoParty.Lens.run s (p.simulate QueryImpl.proverWithCoins)
          (sampler plainSig s QueryImpl.challengeWithCoins))
      let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt (Transcript.path tr))
      let verdict ← simulateQ QueryImpl.verifierWithCoins
        ((V.liftWorld embedding).decide stmt (Transcript.path tr) view).run
      pure ⟨stmt, view.1, cast (congrArg (Out stmt) view.2.symm) out,
        cast (congrArg (fun path => Option (T path)) view.2.symm) verdict⟩) := by
  let finish (z : (stmt : S) × (path : Path s) × Out stmt path) :
      OracleComp (unifSpec + (ambient + keyedChallengeSpec S s))
        ((stmt : S) × Outcome plainSig s (fun tr => Out stmt tr.path) T) := do
    let view ← simulateQ QueryImpl.challengeWithCoins (complete z.1 z.2.1)
    let decision := ((V.liftWorld embedding).decide z.1 z.2.1 view).run
    let ⟨verdict, _⟩ ← simulateQ QueryImpl.verifierWithCoins decision.withQueryLog
    pure ⟨z.1, view.1, cast (congrArg (Out z.1) view.2.symm) z.2.2,
      cast (congrArg (fun path => Option (T path)) view.2.symm) verdict⟩
  simp only [srGame, _root_.map_bind, LawfulApplicative.map_pure, SROutcome.toOutcome]
  change ((SRProver.ofProver stmt p).withQueryLog >>= fun z => finish z.1) = _
  have dropLog : ((SRProver.ofProver stmt p).withQueryLog >>= fun z => finish z.1) =
      SRProver.ofProver stmt p >>= finish :=
    loggingOracle.run_simulateQ_bind_fst (SRProver.ofProver stmt p) finish
  erw [dropLog, SRProver.ofProver, bind_map_left]
  apply bind_congr
  rintro ⟨tr, out, ⟨⟩⟩
  dsimp only
  apply bind_congr
  intro view
  let decision := ((V.liftWorld embedding).decide stmt (Transcript.path tr) view).run
  let pack (verdict : Option (T (Transcript.path tr))) :
      (stmt : S) × Outcome plainSig s (fun tr => Out stmt tr.path) T :=
    ⟨stmt, view.1, cast (congrArg (Out stmt) view.2.symm) out,
      cast (congrArg (fun path => Option (T path)) view.2.symm) verdict⟩
  exact simulateQ_withQueryLog_bind_fst QueryImpl.verifierWithCoins decision
    (fun v => pure (pack v))

private theorem keyRunByStatement_verifierWithCoins {α : Type}
    (stmt : S) (program : OracleComp ambient α) :
    keyRunByStatement (s := s) stmt (simulateQ QueryImpl.verifierWithCoins program) =
      simulateQ QueryImpl.verifierWithCoins program := by
  unfold keyRunByStatement
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro q
  let keyed : QueryImpl (ambient + challengeSpec plainSig s)
      (OracleComp (ambient + keyedChallengeSpec S s)) :=
    (QueryImpl.id' ambient).addLift (keyByStatement stmt)
  let routed := keyed.routeWithCoins
  exact simulateQ_spec_query routed (.inr (.inl q))

private theorem keyRunByStatement_bind {α β : Type} (stmt : S)
    (p : OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) α)
    (k : α → OracleComp (unifSpec + (ambient + challengeSpec plainSig s)) β) :
    keyRunByStatement stmt (p >>= k) =
      keyRunByStatement stmt p >>= fun a => keyRunByStatement stmt (k a) :=
  simulateQ_bind _ _ _

private theorem keyRunByStatement_pure {α : Type} (stmt : S) (x : α) :
    keyRunByStatement (ambient := ambient) (s := s) stmt (pure x) = pure x :=
  simulateQ_pure _ _

private theorem runWithCoins_mapOutput {A B : Transcript plainSig s → Type}
    (V : Verifier verifierSpec s S T) (stmt : S) (f : ∀ tr, A tr → B tr)
    (p : Prover plainSig (unifSpec + ambient) s A) (embedding : verifierSpec ⊂ₒ ambient) :
    V.runWithCoins stmt (Strategy.mapOutput f p) embedding =
      (fun obs => ⟨obs.1, f obs.1 obs.2.1, obs.2.2⟩) <$>
        V.runWithCoins stmt p embedding := by
  rw [Verifier.runWithCoins, Verifier.runWithCoins, Prover.simulate_mapOutput,
    run_mapOutput_focal, bind_map_left, _root_.map_bind]
  apply bind_congr
  rintro ⟨tr, output, ⟨⟩⟩
  simp only [_root_.map_bind, LawfulApplicative.map_pure]

section Cached

variable [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
  [∀ q, SampleableType (challengeSpec plainSig s q)]

/-- Completing the messages of an interactive prover gives the same outcome and final state
as its keyed cached run. The projection keeps the input and outcome and drops the two logs. -/
theorem Verifier.runStage_srGame_ofProver (V : Verifier verifierSpec s S T)
    (world : StatefulOracle unifSpec ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s (fun tr => Out stmt tr.path))
    (state : world.State × (keyedChallengeSpec S s).QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (simulateQ (world.prod (.cached _)).withImports.impl
      (SROutcome.toOutcome <$> srGame V (SRProver.ofProver stmt p) embedding)).run state =
      (simulateQ (world.prod (.cached _)).withImports.impl
        ((Sigma.mk stmt) <$> keyRunByStatement stmt (V.runWithCoins stmt p embedding))).run
        state := by
  rw [map_srGame_ofProver]
  rw [Verifier.runWithCoins, keyRunByStatement_bind, _root_.map_bind]
  erw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  apply bind_congr_of_forall_mem_support
  rintro ⟨⟨tr, out, ⟨⟩⟩, afterInteraction⟩ hr
  have hit := cache_hits_of_mem_support_keyed_run world stmt p state hr
  dsimp only
  erw [simulateQ_bind, StateT.run_bind]
  erw [StatefulOracle.runStage_complete world (.cached _),
    complete_cached stmt tr _ hit, LawfulApplicative.map_pure,
    LawfulMonad.pure_bind]
  erw [keyRunByStatement_bind, keyRunByStatement_verifierWithCoins]
  simp only [keyRunByStatement_pure, _root_.map_bind, LawfulApplicative.map_pure]
  rfl

/-- Running state restoration on the messages of an interactive prover gives the same joint
law of statement and outcome as running that prover with cached challenges at the fixed input. -/
theorem Verifier.experiment_srGame_ofProver (V : Verifier verifierSpec s S T)
    (world : StatefulOracle unifSpec ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s (fun tr => Out stmt tr.path))
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    SROutcome.toOutcome <$> (world.prod (.cached _)).experiment
      (srGame V (SRProver.ofProver stmt p) embedding) =
      (Sigma.mk stmt) <$>
        (world.prod (.cached _)).experiment (V.runWithCoins stmt p embedding) := by
  rw [← V.experiment_cached_keyRunByStatement world stmt p embedding,
    ← StatefulOracle.experiment_map, ← StatefulOracle.experiment_map]
  unfold StatefulOracle.experiment StatefulOracle.runGame
  apply bind_congr
  intro state
  simp only [StateT.run'_eq, V.runStage_srGame_ofProver world stmt p state embedding]

/-- For a prover with transcript-dependent output, the state-restoration experiment has the law
of the ordinary cached run with the fixed input and completed view attached to its result. -/
theorem Verifier.experiment_srGame_ofTranscriptProver {Payload : Transcript plainSig s → Type}
    (V : Verifier verifierSpec s S T) (world : StatefulOracle unifSpec ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Payload)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    SROutcome.toOutcome <$> (world.prod (.cached _)).experiment
      (srGame V (SRProver.ofTranscriptProver stmt p) embedding) =
      (fun obs : Outcome plainSig s Payload T =>
        ⟨stmt, obs.1, ⟨toPlainView s obs.1, obs.2.1⟩, obs.2.2⟩) <$>
        (world.prod (.cached _)).experiment (V.runWithCoins stmt p embedding) := by
  unfold SRProver.ofTranscriptProver
  have agreement := V.experiment_srGame_ofProver
    (Out := fun _ path => (view : PlainView s path) × Payload view.1) world stmt
    (Strategy.mapOutput (fun tr out => ⟨toPlainView s tr, out⟩) p) embedding
  erw [agreement, runWithCoins_mapOutput, StatefulOracle.experiment_map, Functor.map_map]
  rfl

end Cached

end Interactive
