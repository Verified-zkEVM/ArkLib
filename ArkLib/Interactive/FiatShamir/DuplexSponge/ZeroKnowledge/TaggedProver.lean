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

/-- Run every source move with normal absorption and programmed verifier-message squeezing. -/
def runProverSpongeTagged {Out : Type} : (protocol : ProtocolSpec) →
    (codec : Codec protocol U) →
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) →
    (sponge : CanonicalDuplexSponge U) →
    OracleComp (CapacityMonitor.HonestSpec (Full ambient StmtIn U) (CanonicalSpongeState U))
      (Path protocol × Out)
  | .pure _, _, prover, _ => do
    let out ← simulateQ TaggedProver.route (liftAmbient prover)
    pure (⟨⟩, out)
  | .liftBind (.message X) rest, codec, prover, sponge => do
    let ⟨message, nextProver⟩ ← simulateQ TaggedProver.route (liftAmbient prover)
    let root : MessageNode (.liftBind (.message X) rest) := ⟨.inl (), rfl⟩
    let next ← simulateQ TaggedProver.route
      (liftForwardPermutation (sponge.absorb (codec.encode root message).toList))
    let (path, out) ← runProverSpongeTagged (rest message) (codec.child message) nextProver next
    pure (⟨message, path⟩, out)
  | .liftBind (.challenge C) rest, codec, prover, sponge => do
    let continuations ← simulateQ TaggedProver.route (liftAmbient prover)
    let root : ChallengeNode plainRoles (.liftBind (.challenge C) rest) := ⟨.inl (), rfl⟩
    let (encoded, next) ← simulateQ routeProgram
      (liftForwardPermutation (sponge.squeeze (codec.challengeSize root)))
    let message := codec.decode root encoded
    let (path, out) ← runProverSpongeTagged (rest ()) (codec.child ()) (continuations message) next
    pure (⟨⟨⟩, path⟩, out)

/-- Start, draw the salt, absorb it normally, and run the context-tagged prover to its output. -/
def runProverFromStartTagged {protocol : ProtocolSpec} {δ : Nat} {Out : Type}
    (codec : Codec protocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) :
    OracleComp (CapacityMonitor.HonestSpec (Full ambient StmtIn U) (CanonicalSpongeState U))
      (Proof U δ protocol × Out) := do
  let sponge0 ← simulateQ TaggedProver.route (liftM (DuplexSponge.start stmt))
  let salt ← simulateQ TaggedProver.route (liftAmbient sampleSalt)
  let sponge ← simulateQ TaggedProver.route
    (liftForwardPermutation (sponge0.absorb salt.toList))
  let (path, out) ← runProverSpongeTagged protocol codec prover sponge
  pure ((salt, path), out)

/-- Erasing the contextual tags recovers the executable source prover, including
its terminal output and all of its ambient effects. -/
private theorem runProverSpongeTagged_real
    (protocol : ProtocolSpec) (codec : Codec protocol U) {Out : Type}
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out))
    (sponge : CanonicalDuplexSponge U) :
    simulateQ (realRoute (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (runProverSpongeTagged protocol codec prover sponge) =
      runProverSponge protocol codec prover sponge := by
  induction protocol generalizing sponge with
  | pure =>
      simp only [runProverSpongeTagged, runProverSponge, simulateQ_bind, simulateQ_pure,
        real_route_normal]
  | liftBind a rest ih =>
      cases a with
      | message X =>
          simp only [runProverSpongeTagged, runProverSponge, simulateQ_bind,
            real_route_normal]
          refine bind_congr fun step => ?_
          obtain ⟨message, nextProver⟩ := step
          simp only [simulateQ_bind, simulateQ_pure, real_route_normal]
          refine bind_congr fun next => ?_
          rw [ih message (codec.child message) nextProver next]
      | challenge C =>
          simp only [runProverSpongeTagged, runProverSponge, simulateQ_bind,
            real_route_normal, real_route_program]
          refine bind_congr fun continuations => ?_
          refine bind_congr fun response => ?_
          obtain ⟨encoded, next⟩ := response
          simp only [simulateQ_pure]
          rw [ih () (codec.child ())
            (continuations (codec.decode ⟨.inl (), rfl⟩ encoded)) next]

/-- The fully tagged honest prover erases to the original compiler. -/
theorem runProverFromStartTagged_real {protocol : ProtocolSpec} {δ : Nat} {Out : Type}
    (codec : Codec protocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) protocol (fun _ => Out)) :
    simulateQ (realRoute (ambient := ambient) (StmtIn := StmtIn) (U := U))
      (runProverFromStartTagged codec sampleSalt stmt prover) =
      runProverFromStart codec sampleSalt stmt prover := by
  simp only [runProverFromStartTagged, runProverFromStart, simulateQ_bind, simulateQ_pure,
    real_route_normal]
  refine bind_congr fun sponge0 => ?_
  refine bind_congr fun salt => ?_
  refine bind_congr fun sponge => ?_
  rw [runProverSpongeTagged_real]

end Interactive.DuplexSponge.TaggedProver
