/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.ReplayWarmup

/-!
# First-message replay with empty salt

The actual tagged prover first absorbs its encoded opening message. If a later productive
squeeze reuses a chooser input during replay, the chooser trace identifies a candidate for the
whole opening message. The protocol may branch and may contain zero-length verifier messages.

## Main results

* `fromStart_first_message_candidate_or_safe` classifies the observable first message
  and the final monitor state in the zero-salt experiment.
-/

@[expose] public section

namespace Interactive.DuplexSponge.FirstMessageBound

open OracleSpec OracleComp Interaction PFunctor FreeM
open HonestTraversal ReplayWarmup AbsorbTraceProof

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι StmtIn σ : Type} {ambient : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

/-- In a complete native tagged run with empty salt, a replay at the first productive squeeze
makes the actual first prover message a candidate. Other outcomes raise the capacity flag,
leave the program empty, or establish the fresh-input invariant. -/
theorem fromStart_first_message_candidate_or_safe
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    {X Out : Type} (rest : X → ProtocolSpec)
    (codec : Codec (ProtocolSpec.message X rest) U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U 0)) (stmt : StmtIn)
    (prover : ProverStrategy (unifSpec + ambient) (ProtocolSpec.message X rest) (fun _ => Out))
    (s : σ) (h : History) (hProg : h.programmed = []) (root : Vector U (SpongeSize.C U))
    (hRoot : ∀ a ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (simulateQ TaggedProver.route
        (liftM (DuplexSponge.start (U := U) (C := State) stmt) :
          OracleComp (TaggedProver.Full ambient StmtIn U) _))).run (s, h, false)),
      capacity a.1.state = root)
    {z : (Proof U 0 (ProtocolSpec.message X rest) × Out) × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (TaggedProver.runProverFromStartTagged codec sampleSalt stmt prover)).run
        (s, h, false))) :
    PrefixCandidate h.original capacity rateList root
      (codec.encode ⟨.inl (), rfl⟩ z.1.1.2.1) ∨
      z.2.2.2 = true ∨ z.2.2.1.programmed = [] ∨
        ∃ current, HonestFreshness.Invariant z.2.2.1 capacity current := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hz⟩ := hz
  have ha2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_start stmt)) s h false ha
  have hroot := hRoot a ha
  have hcur := start_cursors auxImpl stmt _ ha
  obtain ⟨sp0, s0, h0, f0⟩ := a
  obtain ⟨rfl, rfl⟩ : h = h0 ∧ false = f0 := by simpa [eq_comm] using ha2
  have hb2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _))
    s0 h false hb
  obtain ⟨salt, s1, h2, f2⟩ := b
  obtain ⟨rfl, rfl⟩ : h = h2 ∧ false = f2 := by simpa [eq_comm] using hb2
  rw [monitor_route_forward] at hc
  have hsalt : salt.toList = [] := List.eq_nil_of_length_eq_zero (by simp)
  dsimp only at hroot hcur hc
  rw [hsalt, DuplexSponge.absorb] at hc
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hc
  obtain ⟨⟨path, out⟩, s2, h2, f2⟩ := d
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
  simp only [TaggedProver.runProverSpongeTagged, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hd
  obtain ⟨w, hw, hd⟩ := hd
  have hw2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _))
    s1 h false hw
  obtain ⟨⟨message, nextProver⟩, s', h', f'⟩ := w
  obtain ⟨rfl, rfl⟩ : h = h' ∧ false = f' := by simpa [eq_comm] using hw2
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hd
  obtain ⟨v, hv, q, hq, hd⟩ := hd
  obtain ⟨⟨tail, tailOut⟩, s3, h3, f3⟩ := q
  have hresult := eq_of_mem_support_pure_run _ _ _ hd
  rw [hresult]
  rw [monitor_route_forward] at hv
  have hprefix := (forward_run_retarget_auxState auxImpl .normal _ _ _ _ hv).2 v.2.1
  have hstatus := absorb_status auxImpl h.original _ sp0 s' h false
    (Or.inr (Or.inl ⟨fun _ he => he, hProg⟩)) hv
  have harmed := absorb_armed auxImpl _ sp0 s' h false hcur.2 hv
  rw [← hroot]
  exact tagged_prefixCandidate_or_safe auxImpl sp0 hcur.1 h (codec.encode ⟨.inl (), rfl⟩ message)
    (rest message) (codec.child message) nextProver v.1 v.2.1 v.2.2.1 v.2.2.2 []
    harmed hstatus (by simpa only [List.append_nil] using hprefix) hq

end Interactive.DuplexSponge.FirstMessageBound
