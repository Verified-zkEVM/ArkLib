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
  {protocol' : Protocol} {StmtIn : Type} {StmtOut : Path protocol' → Type} {Out : StmtIn → Path
    protocol' → Type}

/-- Use the messages and output of a prover strategy that plays the protocol on a fixed
statement. -/
def SRProver.ofProverStrategy (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' (fun tr => Out stmt tr.path)) :
    SRProver ambient StmtIn protocol' Out :=
  (fun z => ⟨stmt, (Generic.Transcript.path z.1), z.2.1⟩) <$>
    keyRunByStatement stmt (Interaction.TwoParty.Lens.run protocol'
      (p.simulate QueryImpl.proverWithCoins)
      (sampler plainRoles protocol' QueryImpl.challengeWithCoins))

/-- Retain the transcript-indexed output of a prover strategy together with the transcript that
types it. -/
def SRProver.ofTranscriptProverStrategy {Payload : Transcript protocol' → Type} (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' Payload) :
    SRProver ambient StmtIn protocol' (fun _ path => (view : PlainView protocol' path)
      × Payload view.1) :=
  SRProver.ofProverStrategy
    (Out := fun _ path => (view : PlainView protocol' path) × Payload view.1) stmt
    (Strategy.mapOutput (fun tr output => ⟨toPlainView protocol' tr, output⟩) p)

/-- Keep the input statement, transcript, prover output and verdict of a state-restoration run. -/
def SROutcome.toOutcome (result : SROutcome ambient StmtIn protocol' Out StmtOut) :
    (stmt : StmtIn) × Outcome plainRoles protocol' (fun tr => Out stmt tr.path) StmtOut :=
  ⟨result.stmt, result.view.1,
    cast (congrArg (Out result.stmt) result.view.2.symm) result.proverOut,
    cast (congrArg (fun path => Option (StmtOut path)) result.view.2.symm) result.verdict⟩

private theorem simulateQ_withQueryLog_bind_fst {ι₀ ι₁ α β : Type}
    {spec₀ : OracleSpec ι₀} {spec₁ : OracleSpec ι₁}
    (impl : QueryImpl spec₀ (OracleComp spec₁)) (program : OracleComp spec₀ α)
    (k : α → OracleComp spec₁ β) :
    (simulateQ impl program.withQueryLog >>= fun z => k z.1) =
      simulateQ impl program >>= k := by
  have dropLog : Prod.fst <$> program.withQueryLog = program :=
    loggingOracle.fst_map_run_simulateQ program
  rw [← bind_map_left Prod.fst, ← simulateQ_map, dropLog]

private theorem map_srGame_ofProverStrategy (V : Verifier verifierSpec protocol' StmtIn StmtOut)
    (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' (fun tr => Out stmt tr.path))
    (embedding : verifierSpec ⊂ₒ ambient) :
    SROutcome.toOutcome <$> srGame V (SRProver.ofProverStrategy stmt p) embedding = (do
      let ⟨tr, out, _⟩ ← keyRunByStatement stmt
        (Interaction.TwoParty.Lens.run protocol' (p.simulate QueryImpl.proverWithCoins)
          (sampler plainRoles protocol' QueryImpl.challengeWithCoins))
      let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt (Generic.Transcript.path tr))
      let verdict ← simulateQ QueryImpl.verifierWithCoins
        ((V.liftWorld embedding).decide stmt (Generic.Transcript.path tr) view).run
      pure ⟨stmt, view.1, cast (congrArg (Out stmt) view.2.symm) out,
        cast (congrArg (fun path => Option (StmtOut path)) view.2.symm) verdict⟩) := by
  let finish (z : (stmt : StmtIn) × (path : Path protocol') × Out stmt path) :
      OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol'))
        ((stmt : StmtIn) × Outcome plainRoles protocol' (fun tr => Out stmt tr.path) StmtOut) := do
    let view ← simulateQ QueryImpl.challengeWithCoins (complete z.1 z.2.1)
    let decision := ((V.liftWorld embedding).decide z.1 z.2.1 view).run
    let ⟨verdict, _⟩ ← simulateQ QueryImpl.verifierWithCoins decision.withQueryLog
    pure ⟨z.1, view.1, cast (congrArg (Out z.1) view.2.symm) z.2.2,
      cast (congrArg (fun path => Option (StmtOut path)) view.2.symm) verdict⟩
  simp only [srGame, _root_.map_bind, LawfulApplicative.map_pure, SROutcome.toOutcome]
  change ((SRProver.ofProverStrategy stmt p).withQueryLog >>= fun z => finish z.1) = _
  have dropLog : ((SRProver.ofProverStrategy stmt p).withQueryLog >>= fun z => finish z.1) =
      SRProver.ofProverStrategy stmt p >>= finish :=
    loggingOracle.run_simulateQ_bind_fst (SRProver.ofProverStrategy stmt p) finish
  erw [dropLog, SRProver.ofProverStrategy, bind_map_left]
  apply bind_congr
  rintro ⟨tr, out, ⟨⟩⟩
  dsimp only
  apply bind_congr
  intro view
  let decision := ((V.liftWorld embedding).decide stmt (Generic.Transcript.path tr) view).run
  let pack (verdict : Option (StmtOut (Generic.Transcript.path tr))) :
      (stmt : StmtIn) × Outcome plainRoles protocol' (fun tr => Out stmt tr.path) StmtOut :=
    ⟨stmt, view.1, cast (congrArg (Out stmt) view.2.symm) out,
      cast (congrArg (fun path => Option (StmtOut path)) view.2.symm) verdict⟩
  exact simulateQ_withQueryLog_bind_fst QueryImpl.verifierWithCoins decision
    (fun v => pure (pack v))

private theorem runWithCoins_mapOutput {A B : Transcript protocol' → Type}
    (V : Verifier verifierSpec protocol' StmtIn StmtOut) (stmt : StmtIn) (f : ∀ tr, A tr → B tr)
    (p : ProverStrategy (unifSpec + ambient) protocol' A) (embedding : verifierSpec ⊂ₒ ambient) :
    V.runWithCoins stmt (Strategy.mapOutput f p) embedding =
      (fun obs => ⟨obs.1, f obs.1 obs.2.1, obs.2.2⟩) <$>
        V.runWithCoins stmt p embedding := by
  rw [Verifier.runWithCoins, Verifier.runWithCoins, Generic.ProverStrategy.simulate_mapOutput,
    run_mapOutput_focal, bind_map_left, _root_.map_bind]
  apply bind_congr
  rintro ⟨tr, output, ⟨⟩⟩
  simp only [_root_.map_bind, LawfulApplicative.map_pure]

section Cached

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol')]
  [∀ q, SampleableType (challengeSpec plainRoles protocol' q)]

/-- Completing the messages of an interactive prover gives the same outcome and final state
as its keyed cached run. The projection keeps the input and outcome and drops the two logs. -/
theorem Verifier.runStage_srGame_ofProverStrategy
    (V : Verifier verifierSpec protocol' StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' (fun tr => Out stmt tr.path))
    (state : world.State × (keyedChallengeSpec StmtIn protocol').QueryCache)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    (simulateQ (world.prod (.cached _)).withImports.impl
      (SROutcome.toOutcome <$> srGame V (SRProver.ofProverStrategy stmt p) embedding)).run state =
      (simulateQ (world.prod (.cached _)).withImports.impl
        ((Sigma.mk stmt) <$> keyRunByStatement stmt (V.runWithCoins stmt p embedding))).run
        state := by
  rw [map_srGame_ofProverStrategy]
  exact V.runStage_complete_then_decide
    (α := (stmt' : StmtIn) × Outcome plainRoles protocol' (fun tr => Out stmt' tr.path) StmtOut)
      world stmt p state
    (fun _ out view verdict =>
      ⟨stmt, view.1, cast (congrArg (Out stmt) view.2.symm) out,
        cast (congrArg (fun path => Option (StmtOut path)) view.2.symm) verdict⟩) embedding

/-- Running state restoration on the messages of an interactive prover gives the same joint
distribution of statement and outcome as running that prover with cached challenges at the fixed
input. -/
theorem Verifier.experiment_srGame_ofProverStrategy
    (V : Verifier verifierSpec protocol' StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' (fun tr => Out stmt tr.path))
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    SROutcome.toOutcome <$> (world.prod (.cached _)).experiment
      (srGame V (SRProver.ofProverStrategy stmt p) embedding) =
      (Sigma.mk stmt) <$>
        (world.prod (.cached _)).experiment (V.runWithCoins stmt p embedding) := by
  rw [← V.experiment_cached_keyRunByStatement world stmt p embedding,
    ← StatefulOracle.experiment_map, ← StatefulOracle.experiment_map]
  unfold StatefulOracle.experiment StatefulOracle.runGame
  apply bind_congr
  intro state
  simp only [StateT.run'_eq, V.runStage_srGame_ofProverStrategy world stmt p state embedding]

/-- For a prover with transcript-dependent output, the state-restoration experiment has the
distribution of the ordinary cached run with the fixed input and completed view attached to its
result. -/
theorem Verifier.experiment_srGame_ofTranscriptProverStrategy {Payload : Transcript protocol' →
    Type}
    (V : Verifier verifierSpec protocol' StmtIn StmtOut) (world : StatefulOracle unifSpec ambient)
      (stmt : StmtIn)
    (p : ProverStrategy (unifSpec + ambient) protocol' Payload)
    (embedding : verifierSpec ⊂ₒ ambient := by
      first | exact OracleSpec.SubSpec.identity _ | infer_instance) :
    SROutcome.toOutcome <$> (world.prod (.cached _)).experiment
      (srGame V (SRProver.ofTranscriptProverStrategy stmt p) embedding) =
      (fun obs : Outcome plainRoles protocol' Payload StmtOut =>
        ⟨stmt, obs.1, ⟨toPlainView protocol' obs.1, obs.2.1⟩, obs.2.2⟩) <$>
        (world.prod (.cached _)).experiment (V.runWithCoins stmt p embedding) := by
  unfold SRProver.ofTranscriptProverStrategy
  have agreement := V.experiment_srGame_ofProverStrategy
    (Out := fun _ path => (view : PlainView protocol' path) × Payload view.1) world stmt
    (Strategy.mapOutput (fun tr out => ⟨toPlainView protocol' tr, out⟩) p) embedding
  erw [agreement, runWithCoins_mapOutput, StatefulOracle.experiment_map, Functor.map_map]
  rfl

end Cached

end Interactive
