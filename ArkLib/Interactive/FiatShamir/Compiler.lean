/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.NonInteractive.Basic
public import ArkLib.Interactive.Security.StateRestoration.Completion

/-!
# The Fiat–Shamir compiler

In the unsalted case of [CO25, Construction 3.17] and in
[ChiesaYogev2024, Construction 14.1.1], each challenge is keyed by the
input statement and the preceding prover messages. The proof contains the messages from
the source interaction. The verifier reconstructs the challenges with the same keys
and runs the source decision.

The compiled prover retains its source transcript as local output. This lets the reduction
use a prover output type that depends on the actual challenges.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

variable {ι StmtIn : Type} {ambient : OracleSpec ι} {protocol : Protocol}
  {WitIn : StmtIn → Type} {StmtOut : Path protocol → Type} {ProverOut : Generic.Transcript
      plainRoles
    protocol → Type}

/-- Run the source prover with challenges keyed by the input statement and preceding prover
messages. Route the prover's private coins and world queries to their original oracles. -/
def FiatShamir.runProver (stmt : StmtIn) (p : Generic.Prover plainRoles (unifSpec + ambient)
    protocol ProverOut) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol))
      ((tr : Generic.Transcript plainRoles protocol) × ProverOut tr × Unit) :=
  keyRunByStatement stmt (Interaction.TwoParty.Lens.run protocol
    (p.simulate QueryImpl.proverWithCoins)
    (sampler plainRoles protocol QueryImpl.challengeWithCoins))

/-- The compiled prover's local output retains the source transcript and its dependent output. -/
abbrev FiatShamir.ProverOutput {protocol : Protocol} (ProverOut : Generic.Transcript plainRoles
    protocol →
    Type)
    (path : Path (Protocol.narg (Path protocol))) :=
  (view : PlainView protocol (Protocol.narg.pathEquiv path)) × ProverOut view.1

/-- Reconstruct the interactive transcript from the proof path and statement-keyed challenges.
Return the source verifier's verdict on that transcript. -/
def Verifier.fiatShamir (V : Verifier ambient protocol StmtIn StmtOut) :
    NARG.Verifier (ambient + keyedChallengeSpec StmtIn protocol) StmtIn (Path protocol)
      StmtOut where
  decide stmt proof _ := OptionT.mk do
    let path := Protocol.narg.pathEquiv proof
    let route := QueryImpl.id' (ambient + keyedChallengeSpec StmtIn protocol)
    let view ← simulateQ route.restrictRight (complete stmt path)
    simulateQ route.restrictLeft (V.decide stmt path view).run

/-- Compile a reduction by running its prover against the keyed challenge oracle and sending
the resulting path. The source transcript and prover output stay local to the prover. -/
def Reduction.fiatShamir (R : Reduction ambient protocol StmtIn WitIn StmtOut ProverOut) :
    NARG.Reduction (ambient + keyedChallengeSpec StmtIn protocol) StmtIn WitIn (Path protocol)
      StmtOut
      (fun tr => FiatShamir.ProverOutput ProverOut tr.path) where
  prover stmt wit := do
    let ⟨tr, out, _⟩ ← FiatShamir.runProver stmt (R.prover stmt wit)
    pure ⟨tr.path, pure ⟨toPlainView protocol tr, out⟩⟩
  verifier := R.verifier.fiatShamir

/-- Package a source outcome as a one-message outcome with the original verdict and local
prover output. -/
def FiatShamir.ofOutcome (obs : Outcome plainRoles protocol ProverOut StmtOut) :
    Outcome plainRoles (Protocol.narg (Path protocol)) (fun tr => FiatShamir.ProverOutput ProverOut
      tr.path)
      (fun path' => StmtOut (Protocol.narg.pathEquiv path')) :=
  ⟨⟨obs.1.path, ()⟩, ⟨toPlainView protocol obs.1, obs.2.1⟩, obs.2.2⟩

/-- The lifted Fiat–Shamir decision completes the proof path with statement-keyed challenges,
then runs the source verifier's decision on that view. -/
theorem liftComp_fiatShamir_decide (V : Verifier ambient protocol StmtIn StmtOut) (stmt : StmtIn)
    (path : Path (Protocol.narg (Path protocol))) (view : PlainView (Protocol.narg (Path protocol))
      path) :
    liftComp (V.fiatShamir.decide stmt path view).run
      (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)) =
      (do
        let completed ← simulateQ QueryImpl.challengeWithCoins
          (complete stmt (Protocol.narg.pathEquiv path))
        simulateQ QueryImpl.verifierWithCoins
          (V.decide stmt (Protocol.narg.pathEquiv path) completed).run) := by
  let route := QueryImpl.ofLift (ambient + keyedChallengeSpec StmtIn protocol)
    (OracleComp (unifSpec + (ambient + keyedChallengeSpec StmtIn protocol)))
  change simulateQ route (_ >>= _) = _
  rw [simulateQ_bind]
  congr 1
  · apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    intro q
    exact simulateQ_spec_query route (.inr q)
  · funext
    apply QueryImpl.simulateQ_simulateQ_eq_of_apply
    intro q
    exact simulateQ_spec_query route (.inl q)

section Cached

variable [DecidableEq StmtIn] [DecidableEq (ChallengeNode plainRoles protocol)]
  [∀ q, SampleableType (challengeSpec plainRoles protocol q)]

/-- At every support point of the compiled prover's local run, completion returns the prover's
transcript view. It preserves the world state and challenge cache. -/
theorem FiatShamir.complete_eq_of_mem_support_runProver
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (p : Generic.Prover plainRoles (unifSpec + ambient) protocol ProverOut)
    (state : world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)
    {z : ((tr : Generic.Transcript plainRoles protocol) × ProverOut tr × Unit) ×
      (world.State × (keyedChallengeSpec StmtIn protocol).QueryCache)}
    (hz : z ∈ support ((simulateQ (world.prod (.cached _)).withImports.impl
      (FiatShamir.runProver stmt p)).run state)) :
    (simulateQ (world.prod (.cached _)).withImports.impl
      (simulateQ QueryImpl.challengeWithCoins (complete stmt z.1.1.path))).run z.2 =
      pure (toPlainView protocol z.1.1, z.2) :=
  StatefulOracle.runStage_complete_of_mem_support_keyed_run world stmt p state hz

private theorem runStage_fiatShamir_replay (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn)
    (p : Generic.Prover plainRoles (unifSpec + ambient) protocol ProverOut)
    (state : world.State × (keyedChallengeSpec StmtIn protocol).QueryCache) :
    (simulateQ (world.prod (.cached _)).withImports.impl (do
      let ⟨tr, out, _⟩ ← FiatShamir.runProver stmt p
      let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt tr.path)
      let verdict ← simulateQ QueryImpl.verifierWithCoins (V.decide stmt tr.path view).run
      pure (FiatShamir.ofOutcome ⟨tr, out, verdict⟩))).run state =
    (simulateQ (world.prod (.cached _)).withImports.impl
      (FiatShamir.ofOutcome <$> keyRunByStatement stmt (V.runWithCoins stmt p))).run state := by
  have agreement := V.runStage_complete_then_decide world stmt p state
    (fun tr out _ verdict => FiatShamir.ofOutcome ⟨tr, out, verdict⟩) (SubSpec.identity ambient)
  erw [V.liftWorld_self] at agreement
  exact agreement

/-- The compiled honest experiment with an empty statement-keyed cache has the same distribution as
the source experiment with an empty challenge cache after encoding its outcome with
`FiatShamir.ofOutcome`. -/
theorem Reduction.experiment_fiatShamir_cached (R : Reduction ambient protocol StmtIn WitIn StmtOut
    ProverOut)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn) (wit : WitIn stmt) :
    ((world.prod (.cached (keyedChallengeSpec StmtIn protocol))).prod (.fresh _)).experiment
      (R.fiatShamir.runOutcome stmt wit) =
      FiatShamir.ofOutcome <$> (world.prod (.cached _)).experiment (R.runOutcome stmt wit) := by
  let p := R.prover stmt wit
  let keyed := world.prod (.cached (keyedChallengeSpec StmtIn protocol))
  calc
    _ = keyed.experiment (do
        let ⟨tr, out, _⟩ ← FiatShamir.runProver stmt p
        let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt tr.path)
        let verdict ← simulateQ QueryImpl.verifierWithCoins
          (R.verifier.decide stmt tr.path view).run
        pure (FiatShamir.ofOutcome ⟨tr, out, verdict⟩)) := by
      rw [Reduction.runOutcome, NARG.Verifier.runWithCoins_eq,
        Protocol.narg.experiment_prod keyed (.fresh _) PUnit.unit rfl]
      apply congrArg keyed.experiment
      simp only [Reduction.fiatShamir, bind_assoc]
      apply bind_congr
      rintro ⟨tr, out, ⟨⟩⟩
      erw [LawfulMonad.pure_bind]
      dsimp only
      erw [LawfulMonad.pure_bind, liftComp_fiatShamir_decide, bind_assoc]
      rfl
    _ = FiatShamir.ofOutcome <$>
        keyed.experiment (keyRunByStatement stmt (R.runOutcome stmt wit)) := by
      rw [← StatefulOracle.experiment_map]
      unfold StatefulOracle.experiment StatefulOracle.runGame
      apply bind_congr
      intro state
      simp only [StateT.run'_eq]
      exact congrArg (fun run => Prod.fst <$> run)
        (runStage_fiatShamir_replay R.verifier world stmt p state)
    _ = _ := by
      exact congrArg (fun run : ProbComp (Outcome plainRoles protocol ProverOut StmtOut) =>
        FiatShamir.ofOutcome <$>
        run)
        (Verifier.experiment_cached_keyRunByStatement (ambient := ambient) (verifierSpec := ambient)
          R.verifier world stmt p (SubSpec.identity ambient))

/-- The compiled honest experiment with an empty keyed cache has the distribution of the source
experiment with fresh challenges, after packaging the outcome. -/
theorem Reduction.experiment_fiatShamir (R : Reduction ambient protocol StmtIn WitIn StmtOut
    ProverOut)
    (world : StatefulOracle unifSpec ambient) (stmt : StmtIn) (wit : WitIn stmt) :
    ((world.prod (.cached (keyedChallengeSpec StmtIn protocol))).prod (.fresh _)).experiment
      (R.fiatShamir.runOutcome stmt wit) =
      FiatShamir.ofOutcome <$> (world.prod (.fresh _)).experiment (R.runOutcome stmt wit) := by
  rw [R.experiment_fiatShamir_cached world stmt wit]
  have fresh := Verifier.freshChallengeQueries_runWithCoins (ambient := ambient)
    R.verifier stmt (R.prover stmt wit) (SubSpec.identity ambient)
  exact congrArg (fun run : ProbComp (Outcome plainRoles protocol ProverOut StmtOut) =>
    FiatShamir.ofOutcome <$> run)
    (StatefulOracle.experiment_cached_eq_fresh world (R.runOutcome stmt wit) fresh)

end Cached

end Interactive
