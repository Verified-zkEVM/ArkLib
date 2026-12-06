/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.CapacityMonitor
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Compiler
public import VCVio.OracleComp.QueryTracking.QueryBound.Simulation

/-!
# The context-tagged honest prover

The honest DSFS prover with its permutation calls tagged by role: absorption calls are normal
conditional-permutation exposures and challenge squeezes are programming calls.
-/

@[expose] public section

/-!
## Routing prover queries into the conditional capacity game

Forward permutation calls become normal conditional-permutation exposures. Other calls retain
their query labels in the auxiliary summand. The tagged compiler uses this route for
non-challenge calls.
-/

namespace Interactive.DuplexSponge.TaggedProver

open OracleComp OracleSpec

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

abbrev Full (ambient : OracleSpec ι) (StmtIn U : Type) [SpongeSize U] :=
  unifSpec + (ambient + duplexSpongeOracle StmtIn U)

/-- Interpret exactly the compiler's forward calls as honest normal exposures. -/
def route : QueryImpl (Full ambient StmtIn U)
    (OracleComp (CapacityMonitor.HonestSpec (Full ambient StmtIn U) (CanonicalSpongeState U))) where
  toFun
  | .inr (.inr (.inr (.inl x))) =>
      query (spec := CapacityMonitor.HonestSpec (Full ambient StmtIn U) (CanonicalSpongeState U))
        (.inr (.normal, x))
  | q =>
      query (spec := CapacityMonitor.HonestSpec (Full ambient StmtIn U) (CanonicalSpongeState U))
        (.inl q)

end Interactive.DuplexSponge.TaggedProver

/-!
## Context-tagged honest compiler

Salt and message absorption use normal conditional-permutation calls. Challenge squeezing
uses programming calls, so its sampled replies become the deferred permutation program.
Source prover coins and ambient calls retain their explicit compiler routes.
-/

namespace Interactive.DuplexSponge.TaggedProver

open OracleComp OracleSpec Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι}
  [SpongeUnit U] [SpongeSize U]

/-- Tag the compiler's forward permutation slot as a programming exposure. -/
def routeProgram : QueryImpl
    (unifSpec + (ambient + duplexSpongeOracle StmtIn U))
    (OracleComp (CapacityMonitor.HonestSpec
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (CanonicalSpongeState U))) where
  toFun
  | .inr (.inr (.inr (.inl x))) =>
      query (spec := CapacityMonitor.HonestSpec
        (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (CanonicalSpongeState U))
        (.inr (.program, x))
  | q => query (spec := CapacityMonitor.HonestSpec
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (CanonicalSpongeState U)) (.inl q)

/-- Erase normal/program tags by forwarding both to the original forward slot. -/
def realRoute : QueryImpl
    (CapacityMonitor.HonestSpec
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (CanonicalSpongeState U))
    (OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U))) where
  toFun
  | .inl q => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U)) q
  | .inr (_, x) => query (spec := unifSpec + (ambient + duplexSpongeOracle StmtIn U))
      (.inr (.inr (.inr (.inl x))))

omit [SpongeUnit U] in
/-- Normal routing followed by tag erasure is exactly the identity on computations. -/
private theorem real_route_normal {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    simulateQ (realRoute (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (simulateQ (TaggedProver.route (ambient := ambient) (StmtIn := StmtIn) (U := U))
        program) = program := by
  calc
    _ = simulateQ (QueryImpl.id' _) program := by
      apply QueryImpl.simulateQ_simulateQ_eq_of_apply
      intro q
      rcases q with priv | amb | stmt | input | output <;>
        rfl
    _ = program := simulateQ_id' program

omit [SpongeUnit U] in
/-- Programming routing also erases to the unchanged forward query. -/
private theorem real_route_program {α : Type}
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α) :
    simulateQ (realRoute (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (simulateQ (routeProgram (ambient := ambient) (StmtIn := StmtIn) (U := U))
        program) = program := by
  calc
    _ = simulateQ (QueryImpl.id' _) program := by
      apply QueryImpl.simulateQ_simulateQ_eq_of_apply
      intro q
      rcases q with priv | amb | stmt | input | output <;>
        rfl
    _ = program := simulateQ_id' program

/-- Run the source prover with normal absorption and programmed challenge squeezing. -/
def runProverSpongeTagged : (schedule : StaticProtocol) →
    (codec : Codec schedule.toProtocol U) →
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type} →
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) →
    (sponge : CanonicalDuplexSponge U) →
    OracleComp (CapacityMonitor.HonestSpec
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (CanonicalSpongeState U))
      (Path schedule.toProtocol)
  | .done, _, _, _, _ => pure ⟨⟩
  | .message X tail, codec, _, prover, sponge => do
    let ⟨message, nextProver⟩ ← simulateQ TaggedProver.route (liftAmbient prover)
    let root : MessageNode (StaticProtocol.message X tail).toProtocol := ⟨.inl (), rfl⟩
    let next ← if tail.hasChallengeBeforeMessage then
      simulateQ TaggedProver.route
        (liftForwardPermutation (sponge.absorb (codec.encode root message).toList))
    else pure sponge
    let path ← runProverSpongeTagged tail (codec.child message) nextProver next
    pure ⟨message, path⟩
  | .challenge C tail, codec, _, prover, sponge =>
    if h : tail.hasMessage = false then
      pure ⟨⟨⟩, tail.pathWithoutMessages h⟩
    else do
      let continuations ← simulateQ TaggedProver.route (liftAmbient prover)
      let root : ChallengeNode plainRoles (StaticProtocol.challenge C tail).toProtocol :=
        ⟨.inl (), rfl⟩
      let (encoded, next) ← simulateQ routeProgram
        (liftForwardPermutation (sponge.squeeze (codec.challengeSize root)))
      let challenge := codec.decode root encoded
      let path ← runProverSpongeTagged tail (codec.child ()) (continuations challenge) next
      pure ⟨⟨⟩, path⟩

/-- Start, draw the salt, absorb it normally, and run the context-tagged prover. -/
def runProverFromStartTagged {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) :
    OracleComp (CapacityMonitor.HonestSpec
      (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) (CanonicalSpongeState U))
      (Proof U δ schedule.toProtocol) := do
  let sponge0 ← simulateQ TaggedProver.route (liftM (DuplexSponge.start stmt))
  let salt ← simulateQ TaggedProver.route (liftAmbient sampleSalt)
  let sponge ← simulateQ TaggedProver.route
    (liftForwardPermutation (sponge0.absorb salt.toList))
  let path ← runProverSpongeTagged schedule codec prover sponge
  pure (salt, path)

/-- Erasing the contextual tags gives the original executable honest prover, including
all source private coins and ambient calls. -/
private theorem runProverSpongeTagged_real
    (schedule : StaticProtocol) (codec : Codec schedule.toProtocol U)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut)
    (sponge : CanonicalDuplexSponge U) :
    simulateQ (realRoute (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (runProverSpongeTagged schedule codec prover sponge) =
      runProverSponge schedule codec prover sponge := by
  induction schedule generalizing sponge with
  | done => rfl
  | message X tail ih =>
      simp only [runProverSpongeTagged, runProverSponge, simulateQ_bind,
        real_route_normal]
      refine bind_congr fun z => ?_
      rcases z with ⟨message, nextProver⟩
      split_ifs with h
      · simp only [simulateQ_bind, real_route_normal]
        refine bind_congr fun next => ?_
        rw [ih (codec.child message) nextProver next]
        rfl
      · simp only [simulateQ_bind, LawfulMonad.pure_bind]
        rw [ih (codec.child message) nextProver sponge]
        rfl
  | challenge C tail ih =>
      simp only [runProverSpongeTagged, runProverSponge]
      split
      · rfl
      · simp only [simulateQ_bind, real_route_normal,
          real_route_program]
        refine bind_congr fun continuations => ?_
        refine bind_congr fun result => ?_
        rw [ih (codec.child ())
          (continuations (codec.decode ⟨.inl (), rfl⟩ result.1)) result.2]
        rfl

/-- The fully tagged honest prover erases to the original compiler. -/
theorem runProverFromStartTagged_real {δ : Nat} (schedule : StaticProtocol)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut) :
    simulateQ (realRoute (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (runProverFromStartTagged schedule codec sampleSalt stmt prover) =
      runProverFromStart schedule codec sampleSalt stmt prover := by
  simp only [runProverFromStartTagged, runProverFromStart, simulateQ_bind,
    real_route_normal]
  refine bind_congr fun sponge0 => ?_
  refine bind_congr fun salt => ?_
  refine bind_congr fun sponge => ?_
  rw [runProverSpongeTagged_real]
  rfl

end Interactive.DuplexSponge.TaggedProver
