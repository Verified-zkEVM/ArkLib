/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.ReplayWarmup
public import ArkLib.Interactive.FiatShamir.DuplexSponge.Nondegeneracy

/-!
# First prover message and permutation replay

An unsalted execution starts by absorbing its first prover message. If its first
programmed call uses an old chooser input and every preceding normal call replays a chooser
edge, that fixed trace witnesses the entire first encoded message. Fresh calls pass control
to the ordinary honest traversal.

## Main results

* `fromStart_first_message_replay_or_final`: a supported zero-salt run through a first
  productive verifier message either yields a first-message candidate or the native
  freshness result.
* `fromStart_of_no_programming`: a zero-salt run without a productive verifier message
  preserves the original table.
-/

@[expose] public section

namespace Interactive.DuplexSponge.FirstMessageBound

open OracleSpec OracleComp PermutationConditioning Interaction PFunctor FreeM
open HonestTraversal ReplayWarmup AbsorbTraceProof

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι StmtIn σ : Type} {ambient : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

private theorem positive_squeeze_replay_or_fresh
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    (trace : List (State × State)) (len : Nat) (hpos : 0 < len) (sp : CanonicalDuplexSponge U)
    (s : σ) (h : History) (f : Bool)
    (harmed : sp.squeezePos = Fin.last (SpongeSize.R U))
    (hstatus : Status trace h f sp.state)
    {z : (Vector U len × CanonicalDuplexSponge U) × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (forwardMonitor auxImpl .program) (sp.squeeze len)).run
      (s, h, f))) :
    ((∃ e ∈ h.original, e.1 = sp.state) ∧ h.original ⊆ trace ∧ h.programmed = []) ∨
      Inv (emptyHistory State) [] z.2.2.1 z.2.2.2 z.1.2 [] := by
  cases len with
  | zero => exact False.elim (Nat.lt_irrefl _ hpos)
  | succ n =>
    exact armed_squeeze_replay_or_fresh auxImpl trace n sp s h f harmed hstatus hz

/-- In a first active pair, a repeated programmed input certifies a candidate for the entire
first prover message. Otherwise reuse the native fresh-invariant proof through the tail. -/
theorem first_message_replay_or_final
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    {X C : Type} (tail : StaticProtocol) (hMore : tail.hasMessage = true)
    (codec : Codec (.message X (.challenge C tail) : StaticProtocol).toProtocol U)
    (hPos : ∀ message : X, 0 < (codec.child message).challengeSize ⟨.inl (), rfl⟩)
    {ProverOut : Transcript plainRoles
      (.message X (.challenge C tail) : StaticProtocol).toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient)
      (.message X (.challenge C tail) : StaticProtocol).toProtocol ProverOut)
    (sp : CanonicalDuplexSponge U) (s : σ) (h : History) (hProg : h.programmed = [])
    (hInitAbsorb : sp.absorbPos = 0) (hInitSqueeze : sp.squeezePos = Fin.last (SpongeSize.R U))
    {z : Path (.message X (.challenge C tail) : StaticProtocol).toProtocol × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (TaggedProver.runProverSpongeTagged (StmtIn := StmtIn) (.message X (.challenge C tail))
        codec prover sp)).run (s, h, false))) :
    PrefixCandidate h.original capacity rateList (capacity sp.state)
      (codec.encode ⟨.inl (), rfl⟩ z.1.1) ∨ Final (emptyHistory State) z.2.2.1 z.2.2.2 := by
  rw [TaggedProver.runProverSpongeTagged] at hz
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have hw2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _))
    s h false hw
  obtain ⟨⟨message, nextProver⟩, s', h', f'⟩ := w
  obtain ⟨rfl, rfl⟩ : h = h' ∧ false = f' := by simpa [eq_comm] using hw2
  simp only [StaticProtocol.hasChallengeBeforeMessage, hMore, ite_true, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨v, hv, u, hu, hz⟩ := hz
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
  rw [monitor_route_forward] at hv
  obtain ⟨sp', s'', h', f'⟩ := v
  have hstatus := absorb_status auxImpl h.original _ sp s' h false
    (Or.inr (Or.inl ⟨fun _ he => he, hProg⟩)) hv
  have harmed := absorb_armed auxImpl _ sp s' h false hInitSqueeze hv
  rw [TaggedProver.runProverSpongeTagged, dite_eq_right (by simp [hMore])] at hu
  simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hu
  obtain ⟨w, hw, v, hsqueeze, z, htail, hu⟩ := hu
  have hw2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _))
    s'' h' f' hw
  obtain ⟨continuations, s''', h'', f''⟩ := w
  obtain ⟨rfl, rfl⟩ : h' = h'' ∧ f' = f'' := by simpa [eq_comm] using hw2
  rw [monitor_routeProgram_forward] at hsqueeze
  obtain ⟨⟨encoded, sp''⟩, s4, h4, f4⟩ := v
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hu
  have hstep := positive_squeeze_replay_or_fresh auxImpl h.original _ (hPos message) sp'
    s''' h' f' harmed hstatus hsqueeze
  rcases hstep with ⟨⟨e, he, hx⟩, hReplay, _⟩ | hready
  · left
    refine ⟨[], e.1, e.2, by simpa using hReplay he, ?_⟩
    have htrace := absorb_trace_of_replay auxImpl sp _ s' h false hv h.original hReplay
    rw [hx]
    unfold capacity
    simpa only [absorbedPrefix, hInitAbsorb, Fin.val_zero, List.take_zero, List.nil_append,
      List.append_nil] using htrace
  · exact Or.inr (tagged_from_ready auxImpl tail _ _ _ _ _ _ hready htail)

end Interactive.DuplexSponge.FirstMessageBound

namespace Interactive.DuplexSponge.FirstMessageBound

open OracleSpec OracleComp PermutationConditioning Interaction PFunctor FreeM
open HonestTraversal ReplayWarmup AbsorbTraceProof

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι StmtIn σ : Type} {ambient : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

/-- Native honest warmup from a zero-salt start. A replay at the first programmed input
identifies a candidate for the actual full first prover message in the resulting proof. -/
theorem fromStart_first_message_replay_or_final
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    {X C : Type} (tail : StaticProtocol) (hMore : tail.hasMessage = true)
    (codec : Codec (.message X (.challenge C tail) : StaticProtocol).toProtocol U)
    (hPos : ∀ message : X, 0 < (codec.child message).challengeSize ⟨.inl (), rfl⟩)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U 0)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles
      (.message X (.challenge C tail) : StaticProtocol).toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient)
      (.message X (.challenge C tail) : StaticProtocol).toProtocol ProverOut)
    (s : σ) (h : History) (hProg : h.programmed = []) (root : Vector U (SpongeSize.C U))
    (hRoot : ∀ a ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (simulateQ TaggedProver.route
        (liftM (DuplexSponge.start (U := U) (C := State) stmt) :
          OracleComp (TaggedProver.Full ambient StmtIn U) _))).run (s, h, false)),
      capacity a.1.state = root)
    {z : Proof U 0 (.message X (.challenge C tail) : StaticProtocol).toProtocol ×
      σ × History × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (TaggedProver.runProverFromStartTagged (.message X (.challenge C tail)) codec sampleSalt stmt
        prover)).run (s, h, false))) :
    PrefixCandidate h.original capacity rateList root
      (codec.encode ⟨.inl (), rfl⟩ z.1.2.1) ∨ Final (emptyHistory State) z.2.2.1 z.2.2.2 := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hz⟩ := hz
  have ha2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_start stmt)) s h false ha
  have hroot := hRoot a ha
  have hcur := start_cursors auxImpl stmt _ ha
  obtain ⟨sp0, s0, h0, f0⟩ := a
  obtain ⟨rfl, rfl⟩ : h = h0 ∧ false = f0 := by simpa [eq_comm] using ha2
  have hb2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _)) s0 h
    false hb
  obtain ⟨salt, s1, h2, f2⟩ := b
  obtain ⟨rfl, rfl⟩ : h = h2 ∧ false = f2 := by simpa [eq_comm] using hb2
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
  rw [monitor_route_forward] at hc
  have hsalt : salt.toList = [] := List.eq_nil_of_length_eq_zero (by simp)
  dsimp only at hroot hcur hc
  rw [hsalt, DuplexSponge.absorb] at hc
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hc
  rw [← hroot]
  exact first_message_replay_or_final auxImpl tail hMore codec hPos prover _ s1 h hProg
    hcur.1 hcur.2 hd

end Interactive.DuplexSponge.FirstMessageBound

namespace Interactive.DuplexSponge.FirstMessageBound

open OracleSpec OracleComp Interaction PFunctor FreeM
open HonestTraversal

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι StmtIn σ : Type} {ambient : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

/-- If there is no verifier message before a later prover message, the optimization performs
no sponge permutation calls, regardless of the source prover's private and ambient calls. -/
private theorem tagged_of_no_programming
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    (schedule : StaticProtocol) (hs : schedule.hasChallengeBeforeMessage = false)
    (codec : Codec schedule.toProtocol U)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut)
    (sp : CanonicalDuplexSponge U) (s : σ) (h : History) (f : Bool)
    {z : Path schedule.toProtocol × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (TaggedProver.runProverSpongeTagged (StmtIn := StmtIn) schedule codec prover sp)).run
        (s, h, f))) :
    z.2.2 = (h, f) := by
  induction schedule generalizing s h f with
  | done =>
    rw [TaggedProver.runProverSpongeTagged] at hz
    obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
    rfl
  | message X tail ih =>
    rw [TaggedProver.runProverSpongeTagged] at hz
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hw2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _))
      s h f hw
    obtain ⟨⟨message, nextProver⟩, s', h', f'⟩ := w
    simp only [StaticProtocol.hasChallengeBeforeMessage] at hs
    simp only [hs, Bool.false_eq_true, ite_false, simulateQ_bind, StateT.run_bind,
      LawfulMonad.pure_bind, mem_support_bind_iff] at hz
    obtain ⟨u, hu, hz⟩ := hz
    obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
    exact (ih hs _ _ _ _ _ hu).trans hw2
  | challenge C tail =>
    simp only [StaticProtocol.hasChallengeBeforeMessage] at hs
    rw [TaggedProver.runProverSpongeTagged, dite_eq_left hs] at hz
    obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
    rfl

/-- A zero-salt run with no productive verifier move leaves the chooser history unchanged. -/
theorem fromStart_of_no_programming
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    (schedule : StaticProtocol) (hs : schedule.hasChallengeBeforeMessage = false)
    (codec : Codec schedule.toProtocol U)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U 0)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles schedule.toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient) schedule.toProtocol ProverOut)
    (s : σ) (h : History) (f : Bool)
    {z : Proof U 0 schedule.toProtocol × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (TaggedProver.runProverFromStartTagged schedule codec sampleSalt stmt prover)).run
        (s, h, f))) :
    z.2.2 = (h, f) := by
  simp only [TaggedProver.runProverFromStartTagged, simulateQ_bind, StateT.run_bind,
    mem_support_bind_iff] at hz
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hz⟩ := hz
  have ha2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_start stmt)) s h f ha
  obtain ⟨sp0, s0, h0, f0⟩ := a
  obtain ⟨rfl, rfl⟩ : h = h0 ∧ f = f0 := by simpa [eq_comm] using ha2
  have hb2 := monitor_left_run auxImpl (allQueries_route_left (allQueries_liftAmbient _)) s0 h f hb
  obtain ⟨salt, s1, h2, f2⟩ := b
  obtain ⟨rfl, rfl⟩ : h = h2 ∧ f = f2 := by simpa [eq_comm] using hb2
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hz
  rw [monitor_route_forward] at hc
  have hsalt : salt.toList = [] := List.eq_nil_of_length_eq_zero (by simp)
  dsimp only at hc
  rw [hsalt, DuplexSponge.absorb] at hc
  obtain rfl := eq_of_mem_support_pure_run _ _ _ hc
  exact tagged_of_no_programming auxImpl schedule hs codec prover sp0 s1 h f hd

end Interactive.DuplexSponge.FirstMessageBound

namespace Interactive.DuplexSponge.FirstMessageBound

open OracleSpec OracleComp Interaction PFunctor FreeM
open HonestTraversal AbsorbTraceProof

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι StmtIn σ : Type} {ambient : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

/-- The zero-salt first message is a candidate whenever the tagged run reaches an old
programming input before establishing freshness. Without such a replay, the monitor either
raises its flag or ends with a good history. Positive verifier lengths retain the private
entropy theorem's round assumption. -/
theorem fromStart_first_message_candidate_or_safe
    (auxImpl : QueryImpl (TaggedProver.Full ambient StmtIn U) (StateT σ ProbComp))
    {X : Type} (tail : StaticProtocol)
    (codec : Codec (.message X tail : StaticProtocol).toProtocol U)
    (hRounds : NondegenerateRounds (.message X tail) codec)
    (hPositive : ∀ node, 0 < codec.challengeSize node)
    (sampleSalt : OracleComp (unifSpec + ambient) (Vector U 0)) (stmt : StmtIn)
    {ProverOut : Transcript plainRoles (.message X tail : StaticProtocol).toProtocol → Type}
    (prover : Prover plainRoles (unifSpec + ambient)
      (.message X tail : StaticProtocol).toProtocol ProverOut)
    (s : σ) (h : History) (hProg : h.programmed = []) (root : Vector U (SpongeSize.C U))
    (hRoot : ∀ a ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (simulateQ TaggedProver.route
        (liftM (DuplexSponge.start (U := U) (C := State) stmt) :
          OracleComp (TaggedProver.Full ambient StmtIn U) _))).run (s, h, false)),
      capacity a.1.state = root)
    {z : Proof U 0 (.message X tail : StaticProtocol).toProtocol × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (CapacityMonitor.monitor auxImpl capacity)
      (TaggedProver.runProverFromStartTagged (.message X tail) codec sampleSalt stmt
        prover)).run (s, h, false))) :
    PrefixCandidate h.original capacity rateList root (codec.encode ⟨.inl (), rfl⟩ z.1.2.1) ∨
      z.2.2.2 = true ∨ z.2.2.1.programmed = [] ∨
        ∃ current, HonestFreshness.Invariant z.2.2.1 capacity current := by
  have noProgram (hs : (StaticProtocol.message X tail).hasChallengeBeforeMessage = false) :
      z.2.2.1.programmed = [] := by
    have hsame := fromStart_of_no_programming auxImpl (.message X tail) hs codec sampleSalt
      stmt prover s h false hz
    rw [congrArg Prod.fst hsame]
    exact hProg
  cases tail with
  | done => exact Or.inr (Or.inr (Or.inl (noProgram rfl)))
  | message Y tail =>
    exact False.elim (by simpa [alternatingSchedule] using hRounds.alternates)
  | challenge C tail =>
    by_cases hMore : tail.hasMessage = true
    · have hPos message : 0 < (codec.child message).challengeSize ⟨.inl (), rfl⟩ :=
        hPositive ⟨.inr ⟨message, .inl ()⟩, rfl⟩
      rcases fromStart_first_message_replay_or_final auxImpl tail hMore codec hPos sampleSalt
        stmt prover s h hProg root hRoot hz with hCandidate | hFinal
      · exact Or.inl hCandidate
      · right
        rcases hFinal with hflag | hempty | hinv
        · exact Or.inl hflag
        · exact Or.inr (Or.inl (by rw [hempty]; rfl))
        · exact Or.inr (Or.inr hinv)
    · exact Or.inr (Or.inr (Or.inl (noProgram (Bool.eq_false_iff.mpr hMore))))

end Interactive.DuplexSponge.FirstMessageBound
