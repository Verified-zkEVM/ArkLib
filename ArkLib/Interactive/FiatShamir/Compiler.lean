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

variable {ι S : Type} {ambient : OracleSpec ι} {s : Protocol}
  {W : S → Type} {T : Path s → Type} {Out : Transcript plainSig s → Type}

/-- Run the source prover, using statement-keyed challenges and the original coin and world
slots. -/
def FiatShamir.runProver (stmt : S) (p : Prover plainSig (unifSpec + ambient) s Out) :
    OracleComp (unifSpec + (ambient + keyedChallengeSpec S s))
      ((tr : Transcript plainSig s) × Out tr × Unit) :=
  keyRunByStatement stmt (Interaction.TwoParty.Lens.run s (p.simulate QueryImpl.proverWithCoins)
    (sampler plainSig s QueryImpl.challengeWithCoins))

/-- The compiled prover's local output retains the source transcript and its dependent output. -/
abbrev FiatShamir.ProverOutput {s : Protocol} (Out : Transcript plainSig s → Type)
    (path : Path (Protocol.narg (Path s))) :=
  (view : PlainView s (Protocol.narg.pathEquiv path)) × Out view.1

/-- Complete the proof's path for this statement and run the source decision. Rejection from the
source decision gives rejection of the proof. -/
def Verifier.fiatShamir (V : Verifier ambient s S T) :
    NARG.Verifier (ambient + keyedChallengeSpec S s) S (Path s) T where
  decide stmt proof _ := OptionT.mk do
    let path := Protocol.narg.pathEquiv proof
    let route := QueryImpl.id' (ambient + keyedChallengeSpec S s)
    let view ← simulateQ route.restrictRight (complete stmt path)
    simulateQ route.restrictLeft (V.decide stmt path view).run

/-- Compile a reduction by running its prover against the keyed challenge oracle and sending
the resulting path. The source transcript and prover output stay local to the prover. -/
def Reduction.fiatShamir (R : Reduction ambient s S W T Out) :
    NARG.Reduction (ambient + keyedChallengeSpec S s) S W (Path s) T
      (fun tr => FiatShamir.ProverOutput Out tr.path) where
  prover stmt wit := do
    let ⟨tr, out, _⟩ ← FiatShamir.runProver stmt (R.prover stmt wit)
    pure ⟨tr.path, pure ⟨toPlainView s tr, out⟩⟩
  verifier := R.verifier.fiatShamir

/-- Package a source outcome as a one-message outcome with the original verdict and local
prover output. -/
def FiatShamir.ofOutcome (obs : Outcome plainSig s Out T) :
    Outcome plainSig (Protocol.narg (Path s)) (fun tr => FiatShamir.ProverOutput Out tr.path)
      (fun p => T (Protocol.narg.pathEquiv p)) :=
  ⟨⟨obs.1.path, ()⟩, ⟨toPlainView s obs.1, obs.2.1⟩, obs.2.2⟩

private theorem liftComp_fiatShamir_decide (V : Verifier ambient s S T) (stmt : S)
    (path : Path (Protocol.narg (Path s))) (view : PlainView (Protocol.narg (Path s)) path) :
    liftComp (V.fiatShamir.decide stmt path view).run
      (unifSpec + (ambient + keyedChallengeSpec S s)) =
      (do
        let completed ← simulateQ QueryImpl.challengeWithCoins
          (complete stmt (Protocol.narg.pathEquiv path))
        simulateQ QueryImpl.verifierWithCoins
          (V.decide stmt (Protocol.narg.pathEquiv path) completed).run) := by
  let route := QueryImpl.ofLift (ambient + keyedChallengeSpec S s)
    (OracleComp (unifSpec + (ambient + keyedChallengeSpec S s)))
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

variable [DecidableEq S] [DecidableEq (ChallengeNode plainSig s)]
  [∀ q, SampleableType (challengeSpec plainSig s q)]

/-- At every support point of the compiled prover's local run, completion returns the prover's
transcript view. It preserves the world state and challenge cache. -/
theorem FiatShamir.complete_eq_of_mem_support_runProver
    (world : StatefulOracle ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out)
    (state : world.State × (keyedChallengeSpec S s).QueryCache)
    {z : ((tr : Transcript plainSig s) × Out tr × Unit) ×
      (world.State × (keyedChallengeSpec S s).QueryCache)}
    (hz : z ∈ support (((world.prod (.cached _)).runStage (FiatShamir.runProver stmt p)).run
      state)) :
    ((world.prod (.cached _)).runStage
      (simulateQ QueryImpl.challengeWithCoins (complete stmt z.1.1.path))).run z.2 =
      pure (toPlainView s z.1.1, z.2) := by
  have hit := cache_hits_of_mem_support_keyed_run world stmt p state hz
  erw [world.runStage_complete (.cached _), complete_cached stmt z.1.1 z.2.2 hit,
    LawfulApplicative.map_pure]
  rfl

private theorem runStage_fiatShamir_replay (V : Verifier ambient s S T)
    (world : StatefulOracle ambient) (stmt : S)
    (p : Prover plainSig (unifSpec + ambient) s Out)
    (state : world.State × (keyedChallengeSpec S s).QueryCache) :
    ((world.prod (.cached _)).runStage (do
      let ⟨tr, out, _⟩ ← FiatShamir.runProver stmt p
      let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt tr.path)
      let verdict ← simulateQ QueryImpl.verifierWithCoins (V.decide stmt tr.path view).run
      pure (FiatShamir.ofOutcome ⟨tr, out, verdict⟩))).run state =
    ((world.prod (.cached _)).runStage
      (FiatShamir.ofOutcome <$> keyRunByStatement stmt (V.runWithCoins stmt p))).run state := by
  rw [Verifier.runWithCoins, keyRunByStatement_bind, _root_.map_bind]
  erw [StatefulOracle.runStage_bind, StatefulOracle.runStage_bind]
  apply bind_congr_of_forall_mem_support
  rintro ⟨⟨tr, out, ⟨⟩⟩, afterProver⟩ hz
  dsimp only
  erw [StatefulOracle.runStage_bind,
    FiatShamir.complete_eq_of_mem_support_runProver world stmt p state hz,
    LawfulMonad.pure_bind]
  rw [keyRunByStatement_bind, V.liftWorld_self, keyRunByStatement_verifierWithCoins,
    _root_.map_bind]
  simp only [keyRunByStatement_pure, LawfulApplicative.map_pure]

/-- The compiled honest experiment has the law of the source cached experiment, with the source
outcome packaged as a one-message outcome. The keyed oracle starts with an empty cache. -/
theorem Reduction.experiment_fiatShamir_cached (R : Reduction ambient s S W T Out)
    (world : StatefulOracle ambient) (stmt : S) (wit : W stmt) :
    experiment ((world.prod (.cached (keyedChallengeSpec S s))).prod (.fresh _))
      (R.fiatShamir.runOutcome stmt wit) =
      FiatShamir.ofOutcome <$> experiment (world.prod (.cached _)) (R.runOutcome stmt wit) := by
  let p := R.prover stmt wit
  let keyed := world.prod (.cached (keyedChallengeSpec S s))
  calc
    _ = experiment keyed (do
        let ⟨tr, out, _⟩ ← FiatShamir.runProver stmt p
        let view ← simulateQ QueryImpl.challengeWithCoins (complete stmt tr.path)
        let verdict ← simulateQ QueryImpl.verifierWithCoins
          (R.verifier.decide stmt tr.path view).run
        pure (FiatShamir.ofOutcome ⟨tr, out, verdict⟩)) := by
      rw [Reduction.runOutcome, NARG.Verifier.runWithCoins_eq,
        Protocol.narg.experiment_prod keyed (.fresh _) PUnit.unit rfl]
      apply congrArg (experiment keyed)
      simp only [Reduction.fiatShamir, bind_assoc]
      apply bind_congr
      rintro ⟨tr, out, ⟨⟩⟩
      erw [LawfulMonad.pure_bind]
      dsimp only
      erw [LawfulMonad.pure_bind, liftComp_fiatShamir_decide, bind_assoc]
      rfl
    _ = FiatShamir.ofOutcome <$>
        experiment keyed (keyRunByStatement stmt (R.runOutcome stmt wit)) := by
      rw [← experiment_map]
      unfold experiment StatefulOracle.runGame
      apply bind_congr
      intro state
      simp only [StateT.run'_eq]
      exact congrArg (fun run => Prod.fst <$> run)
        (runStage_fiatShamir_replay R.verifier world stmt p state)
    _ = _ := by
      exact congrArg (fun run : ProbComp (Outcome plainSig s Out T) => FiatShamir.ofOutcome <$> run)
        (Verifier.experiment_cached_keyRunByStatement (ambient := ambient) (verifierSpec := ambient)
          R.verifier world stmt p (SubSpec.identity ambient))

/-- The compiled honest experiment with an empty keyed cache has the law of the source
experiment with fresh challenges, after packaging the outcome. -/
theorem Reduction.experiment_fiatShamir (R : Reduction ambient s S W T Out)
    (world : StatefulOracle ambient) (stmt : S) (wit : W stmt) :
    experiment ((world.prod (.cached (keyedChallengeSpec S s))).prod (.fresh _))
      (R.fiatShamir.runOutcome stmt wit) =
      FiatShamir.ofOutcome <$> experiment (world.prod (.fresh _)) (R.runOutcome stmt wit) := by
  rw [R.experiment_fiatShamir_cached world stmt wit]
  have fresh := Verifier.freshChallengeQueries_runWithCoins (ambient := ambient)
    R.verifier stmt (R.prover stmt wit) (SubSpec.identity ambient)
  exact congrArg (fun run : ProbComp (Outcome plainSig s Out T) => FiatShamir.ofOutcome <$> run)
    (world.experiment_cached_eq_fresh (R.runOutcome stmt wit) fresh)

end Cached

end Interactive
