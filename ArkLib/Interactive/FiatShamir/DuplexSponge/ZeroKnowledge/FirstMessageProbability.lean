/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.AbsorbTrace
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HybridHandler
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestTraversal

/-!
# The first-message candidate bound for duplex-sponge Fiat–Shamir

On a fixed good chooser trace, charge the probability of a replay of the first
programmed input to the point masses of the source first prover message.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec
open scoped NNReal ENNReal

variable {ι StmtIn X : Type} {ambient : OracleSpec ι} {rest : X → ProtocolSpec}

/-- The point probabilities of the first honest prover message on each admissible input,
using private coins and the stateless ambient handler. -/
def FirstMessageProbabilityBound
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient (ProtocolSpec.message X rest)
      StmtIn WitIn StmtOut WitOut)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp) (μ : ℝ≥0) : Prop :=
  ∀ stmt wit, (stmt, wit) ∈ inputRelation → ∀ m : X,
    Pr{let z ← simulateQ (QueryImpl.id' unifSpec + ambImpl) (R.prover stmt wit)}[
      z.1 = m] ≤ (μ : ℝ≥0∞)

namespace FirstMessageBound

open AbsorbTraceProof

section FixedChooser

variable {U : Type} [SpongeSize U] [Finite U]

/-- A chosen trace with at most `Q` edges traps at most `Q` distinct root messages.
The law is evaluated with the same stateless handler for each chooser outcome. -/
private theorem prEvent_rootCandidate_le
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient (ProtocolSpec.message X rest)
      StmtIn WitIn StmtOut WitOut)
    (codec : Codec (ProtocolSpec.message X rest) U)
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp) (μ : ℝ≥0)
    (hμ : FirstMessageProbabilityBound R inputRelation ambImpl μ)
    (stmt : StmtIn) (wit : WitIn) (hw : (stmt, wit) ∈ inputRelation)
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (root : Vector U (SpongeSize.C U)) (Q : ℕ)
    (forest : CapacityForest trace HonestTraversal.capacity rateList)
    (hlen : trace.length ≤ Q) :
    Pr{let z ← simulateQ (QueryImpl.id' unifSpec + ambImpl) (R.prover stmt wit)}[
      PrefixCandidate trace HonestTraversal.capacity rateList root
        (codec.encode ⟨.inl (), rfl⟩ z.1)] ≤ (Q : ℝ≥0∞) * μ := by
  let node : MessageNode (ProtocolSpec.message X rest) := ⟨.inl (), rfl⟩
  let encode : X ↪ Vector U (codec.messageSize node) :=
    ⟨codec.encode node, codec.encode_injective node⟩
  refine (prEvent_prefixCandidate_le trace HonestTraversal.capacity rateList root encode
    forest _ (fun z => Sigma.fst z) μ (hμ stmt wit hw)).trans ?_
  gcongr

end FixedChooser

section MonitoredRoot

variable {U : Type} [SpongeSize U] [SpongeUnit U] [VCVCompatible StmtIn] [VCVCompatible U]
  [DecidableEq U] [Fintype (CanonicalSpongeState U)]
  [SampleableType (CanonicalSpongeState U)]

omit [SpongeUnit U] in
/-- The source root step uses the stateless source handler and leaves the chooser history
and monitor flag intact. This is the interpreter used by the monitored honest traversal. -/
private theorem monitored_liftAmbient_run {β : Type}
    (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (oa : OracleComp (unifSpec + ambient) β)
    (st : PUnit × CapacityMonitor.History (CanonicalSpongeState U) × Bool) :
    (simulateQ (CapacityMonitor.monitor
      (FixedWorld.fixedWorldHandler (StatefulOracle.ofStateless ambImpl) hash p)
      HonestTraversal.capacity)
      (simulateQ TaggedProver.route (liftAmbient (StmtIn := StmtIn) (U := U) oa))).run st =
      (fun r => (r, st)) <$> simulateQ (QueryImpl.id' unifSpec + ambImpl) oa := by
  unfold liftAmbient
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine HybridHandler.run_simulateQ_stateless _ _ (fun q s => ?_) oa st
  obtain ⟨u, h, flag⟩ := s
  rcases q with q | q
  · simp [CapacityMonitor.monitor, FixedWorld.fixedWorldHandler, TaggedProver.route]
  · simp [CapacityMonitor.monitor, FixedWorld.fixedWorldHandler, TaggedProver.route,
      QueryImpl.Stateful.ofStateless]

/-- The tagged honest continuation can satisfy an event on the first message only when the
actual source root step satisfies that event. -/
theorem prEvent_monitoredHonest_firstMessage_le
    (ambImpl : QueryImpl ambient ProbComp)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U))
    (codec : Codec (ProtocolSpec.message X rest) U) {δ : ℕ}
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    {Out : Type}
    (prover : ProverStrategy (unifSpec + ambient)
      (ProtocolSpec.message X rest) (fun _ => Out))
    (st : PUnit × CapacityMonitor.History (CanonicalSpongeState U) × Bool)
    (event : X → Prop) :
    Pr{let z ← (simulateQ (CapacityMonitor.monitor
      (FixedWorld.fixedWorldHandler (StatefulOracle.ofStateless ambImpl) hash p)
      HonestTraversal.capacity)
      (TaggedProver.runProverFromStartTagged codec sampleSalt stmt
        prover)).run st}[event z.1.1.2.1] ≤
      Pr{let z ← simulateQ (QueryImpl.id' unifSpec + ambImpl) prover}[event z.1] := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun start => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun salt => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun absorbed => ?_
  simp only [TaggedProver.runProverSpongeTagged, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure]
  have hroot := monitored_liftAmbient_run ambImpl hash p prover absorbed.2
  rw [bind_assoc, hroot, bind_map_left]
  refine (prEvent_bind_le_prEvent_mul_of_forall_le _ _ (fun z => event z.1) _
    (ε := 1) (fun _ _ => prEvent_le_one _) (fun z hz => ?_)).trans_eq (mul_one _)
  apply prEvent_eq_zero_of_forall_mem_support
  intro output hs hEvent
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs
  obtain ⟨walked, hwalked, rfl⟩ := hs
  rcases z with ⟨message, nextProver⟩
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hwalked
  obtain ⟨_, -, _, -, hend⟩ := hwalked
  obtain rfl := HonestTraversal.eq_of_mem_support_pure_run _ _ _ hend
  exact hz hEvent


/-- Bound the real tagged root-message candidate event after a fixed chooser outcome. The
remaining program can affect the transcript or table, but it keeps the first message. -/
theorem prEvent_monitored_honest_rootCandidate_le
    [Finite U]
    {WitIn StmtOut WitOut : Type}
    (R : Interactive.Reduction ambient (ProtocolSpec.message X rest)
      StmtIn WitIn StmtOut WitOut)
    (codec : Codec (ProtocolSpec.message X rest) U) {δ : ℕ}
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    (inputRelation : Set (StmtIn × WitIn))
    (ambImpl : QueryImpl ambient ProbComp) (μ : ℝ≥0)
    (hμ : FirstMessageProbabilityBound R inputRelation ambImpl μ)
    (stmt : StmtIn) (wit : WitIn) (hw : (stmt, wit) ∈ inputRelation)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) (s : PUnit)
    (h : CapacityMonitor.History (CanonicalSpongeState U))
    (Q : ℕ) (hlen : h.original.length ≤ Q)
    (forest : CapacityForest h.original HonestTraversal.capacity rateList) :
    Pr{let z ← (simulateQ (CapacityMonitor.monitor
      (FixedWorld.fixedWorldHandler (StatefulOracle.ofStateless ambImpl) hash p)
      HonestTraversal.capacity)
      (TaggedProver.runProverFromStartTagged codec sampleSalt stmt
        (R.prover stmt wit))).run (s, h, false)}[
      PrefixCandidate h.original HonestTraversal.capacity rateList (hash stmt)
        (codec.encode ⟨.inl (), rfl⟩ z.1.1.2.1)] ≤ (Q : ℝ≥0∞) * μ := by
  exact (prEvent_monitoredHonest_firstMessage_le ambImpl hash p codec sampleSalt stmt
    (R.prover stmt wit) (s, h, false) (fun m =>
      PrefixCandidate h.original HonestTraversal.capacity rateList (hash stmt)
        (codec.encode ⟨.inl (), rfl⟩ m))).trans
    (prEvent_rootCandidate_le R codec inputRelation ambImpl μ hμ
      stmt wit hw h.original (hash stmt) Q forest hlen)

end MonitoredRoot

end FirstMessageBound
end Interactive.DuplexSponge
