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

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec Oracle
open scoped NNReal ENNReal

variable {ι StmtIn X : Type} {ambient : OracleSpec ι} {tail : StaticProtocol}

/-- The point probabilities of the first honest prover message on each admissible input,
using private coins and the stateless ambient handler. -/
def FirstMessageProbabilityBound
    {WitIn : StmtIn → Type}
    {StmtOut : Path (StaticProtocol.message X tail).toProtocol → Type}
    {ProverOut : Transcript plainRoles (StaticProtocol.message X tail).toProtocol → Type}
    (R : Interactive.Reduction ambient (StaticProtocol.message X tail).toProtocol
      StmtIn WitIn StmtOut ProverOut)
    (inputRelation : PromiseRelation StmtIn)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (ambImpl : QueryImpl ambient ProbComp) (μ : ℝ≥0) : Prop :=
  ∀ stmt (w : inputRelation.Witness stmt) (m : X),
    Pr{let z ← simulateQ (QueryImpl.id' unifSpec + ambImpl) (R.prover stmt (witness stmt w))}[
      z.1 = m] ≤ (μ : ℝ≥0∞)

namespace FirstMessageBound

open AbsorbTraceProof

section FixedChooser

variable {U : Type} [SpongeSize U] [Finite U]

/-- A chosen trace with at most `Q` edges traps at most `Q` distinct root messages.
The law is evaluated with the same stateless handler for each chooser outcome. -/
private theorem prEvent_rootCandidate_le
    {WitIn : StmtIn → Type}
    {StmtOut : Path (StaticProtocol.message X tail).toProtocol → Type}
    {ProverOut : Transcript plainRoles (StaticProtocol.message X tail).toProtocol → Type}
    (R : Interactive.Reduction ambient (StaticProtocol.message X tail).toProtocol
      StmtIn WitIn StmtOut ProverOut)
    (codec : Codec (StaticProtocol.message X tail).toProtocol U)
    (inputRelation : PromiseRelation StmtIn)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (ambImpl : QueryImpl ambient ProbComp) (μ : ℝ≥0)
    (hμ : FirstMessageProbabilityBound R inputRelation witness ambImpl μ)
    (stmt : StmtIn) (w : inputRelation.Witness stmt)
    (trace : List (CanonicalSpongeState U × CanonicalSpongeState U))
    (root : Vector U (SpongeSize.C U)) (Q : ℕ)
    (forest : CapacityForest trace HonestTraversal.capacity rateList)
    (hlen : trace.length ≤ Q) :
    Pr{let z ← simulateQ (QueryImpl.id' unifSpec + ambImpl) (R.prover stmt (witness stmt w))}[
      PrefixCandidate trace HonestTraversal.capacity rateList root
        (codec.encode ⟨.inl (), rfl⟩ z.1)] ≤ (Q : ℝ≥0∞) * μ := by
  let node : MessageNode (StaticProtocol.message X tail).toProtocol := ⟨.inl (), rfl⟩
  let encode : X ↪ Vector U (codec.messageSize node) :=
    ⟨codec.encode node, codec.encode_injective node⟩
  refine (prEvent_prefixCandidate_le trace HonestTraversal.capacity rateList root encode
    forest _ (fun z => Sigma.fst z) μ (hμ stmt w)).trans ?_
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
    (codec : Codec (StaticProtocol.message X tail).toProtocol U) {δ : ℕ}
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles (StaticProtocol.message X tail).toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient)
      (StaticProtocol.message X tail).toProtocol ProverOut)
    (st : PUnit × CapacityMonitor.History (CanonicalSpongeState U) × Bool)
    (event : X → Prop) :
    Pr{let z ← (simulateQ (CapacityMonitor.monitor
      (FixedWorld.fixedWorldHandler (StatefulOracle.ofStateless ambImpl) hash p)
      HonestTraversal.capacity)
      (TaggedProver.runProverFromStartTagged (.message X tail) codec sampleSalt stmt
        prover)).run st}[event z.1.2.1] ≤
      Pr{let z ← simulateQ (QueryImpl.id' unifSpec + ambImpl) prover}[event z.1] := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind]
  refine prEvent_bind_le_of_forall_le _ _ _ fun start => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun salt => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun absorbed => ?_
  simp only [TaggedProver.runProverSpongeTagged, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, LawfulMonad.pure_bind]
  have hroot := monitored_liftAmbient_run ambImpl hash p prover absorbed.2
  rw [bind_assoc, hroot, bind_map_left]
  refine (prEvent_bind_le_prEvent_mul_of_forall_le _ _ (fun z => event z.1) _
    (ε := 1) (fun _ _ => prEvent_le_one _) (fun z hz => ?_)).trans_eq (mul_one _)
  apply prEvent_eq_zero_of_forall_mem_support
  intro output hs hEvent
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs
  obtain ⟨walked, hwalked, rfl⟩ := hs
  rcases z with ⟨message, nextProver⟩
  cases hnext : tail.hasChallengeBeforeMessage
  · simp only [hnext, Bool.false_eq_true, ite_false, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hwalked
    obtain ⟨_, -, hend⟩ := hwalked
    obtain rfl := HonestTraversal.eq_of_mem_support_pure_run _ _ _ hend
    exact hz hEvent
  · simp only [hnext, ite_true, simulateQ_bind, StateT.run_bind,
      mem_support_bind_iff] at hwalked
    obtain ⟨_, -, _, -, hend⟩ := hwalked
    obtain rfl := HonestTraversal.eq_of_mem_support_pure_run _ _ _ hend
    exact hz hEvent


/-- Bound the real tagged root-message candidate event after a fixed chooser outcome. The
remaining program can affect the transcript or table, but it keeps the first message. -/
theorem prEvent_monitored_honest_rootCandidate_le
    [Finite U]
    {WitIn : StmtIn → Type}
    {StmtOut : Path (StaticProtocol.message X tail).toProtocol → Type}
    {ProverOut : Transcript plainRoles (StaticProtocol.message X tail).toProtocol → Type}
    (R : Interactive.Reduction ambient (StaticProtocol.message X tail).toProtocol
      StmtIn WitIn StmtOut ProverOut)
    (codec : Codec (StaticProtocol.message X tail).toProtocol U) {δ : ℕ}
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U δ))
    (inputRelation : PromiseRelation StmtIn)
    (witness : ∀ stmt, inputRelation.Witness stmt → WitIn stmt)
    (ambImpl : QueryImpl ambient ProbComp) (μ : ℝ≥0)
    (hμ : FirstMessageProbabilityBound R inputRelation witness ambImpl μ)
    (stmt : StmtIn) (w : inputRelation.Witness stmt)
    (hash : QueryImpl (StmtIn →ₒ Vector U (SpongeSize.C U)) Id)
    (p : Equiv.Perm (CanonicalSpongeState U)) (s : PUnit)
    (h : CapacityMonitor.History (CanonicalSpongeState U))
    (Q : ℕ) (hlen : h.original.length ≤ Q)
    (forest : CapacityForest h.original HonestTraversal.capacity rateList) :
    Pr{let z ← (simulateQ (CapacityMonitor.monitor
      (FixedWorld.fixedWorldHandler (StatefulOracle.ofStateless ambImpl) hash p)
      HonestTraversal.capacity)
      (TaggedProver.runProverFromStartTagged (.message X tail) codec sampleSalt stmt
        (R.prover stmt (witness stmt w)))).run (s, h, false)}[
      PrefixCandidate h.original HonestTraversal.capacity rateList (hash stmt)
        (codec.encode ⟨.inl (), rfl⟩ z.1.2.1)] ≤ (Q : ℝ≥0∞) * μ := by
  exact (prEvent_monitoredHonest_firstMessage_le ambImpl hash p codec sampleSalt stmt
    (R.prover stmt (witness stmt w)) (s, h, false) (fun m =>
      PrefixCandidate h.original HonestTraversal.capacity rateList (hash stmt)
        (codec.encode ⟨.inl (), rfl⟩ m))).trans
    (prEvent_rootCandidate_le R codec inputRelation witness ambImpl μ hμ
      stmt w h.original (hash stmt) Q forest hlen)

end MonitoredRoot

end FirstMessageBound
end Interactive.DuplexSponge
