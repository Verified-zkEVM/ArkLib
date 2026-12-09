/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.AbsorbTrace
public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.HonestTraversal

/-!
# Replay before the first programmed squeeze

Ordinary absorption can replay permutation edges from the chooser. Until a fresh answer is
observed, these edges give an exact absorption trace. The first programmed squeeze either
uses an old input in that trace or establishes the standard fresh-input invariant.

## Main results

* `absorb_trace_of_replay`: an actual monitored absorb using only the chooser's edges follows
  a fixed sequence of rate blocks.
* `absorb_status`: normal absorption preserves replay or establishes freshness.
* `armed_squeeze_replay_or_fresh`: a positive squeeze at an armed cursor either repeats a
  chooser input or reaches the native traversal continuation.
-/

@[expose] public section

namespace Interactive.DuplexSponge.ReplayWarmup

open OracleSpec OracleComp PermutationConditioning
open HonestTraversal AbsorbTraceProof

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι σ : Type} {aux : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

omit [SpongeUnit U] in
/-- A supported normal run extends the original table. Its actual query log uses only edges
of that final table and leaves the programmed table alone, whether or not the flag was raised. -/
private theorem normal_run_trace (auxImpl : QueryImpl aux (StateT σ ProbComp))
    {α : Type} (oa : OracleComp (forwardPermutationOracle State) α)
    (s : σ) (h : History) (f : Bool)
    {z : α × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (forwardMonitor auxImpl .normal) oa).run (s, h, f))) :
    h.original ⊆ z.2.2.1.original ∧ z.2.2.1.programmed = h.programmed ∧
      ∃ log : QueryLog (forwardPermutationOracle State),
        (z.1, log) ∈ support oa.withQueryLog ∧ forwardEdges log ⊆ z.2.2.1.original := by
  induction oa using OracleComp.inductionOn generalizing s h f with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    refine ⟨fun _ he => he, rfl, [], ?_, ?_⟩
    · simp [withQueryLog_pure]
    · simp [forwardEdges]
  | query_bind input next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨mid, hm, hz⟩ := hz
    simp only [forwardMonitor, CapacityMonitor.monitor, StateT.run_mk, support_map,
      Set.mem_image] at hm
    obtain ⟨w, hw, rfl⟩ := hm
    simp only [CapacityMonitor.step, support_map, Set.mem_image] at hw
    obtain ⟨p, _, rfl⟩ := hw
    obtain ⟨hsub, hprog, log, hlog, htrace⟩ := ih _ _ _ _ hz
    refine ⟨fun _ he => hsub (List.mem_cons_of_mem _ he), hprog, ⟨input, p.1 input⟩ :: log, ?_, ?_⟩
    · simp only [withQueryLog_bind, withQueryLog_query, bind_pure_comp, support_map,
        Set.mem_image, mem_support_bind_iff]
      exact ⟨⟨p.1 input, [⟨input, p.1 input⟩]⟩, ⟨p.1 input, by simp, rfl⟩,
        (z.1, log), hlog, rfl⟩
    · intro edge he
      simp only [forwardEdges, List.map_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hsub (List.mem_cons_self ..)
      · exact htrace he

/-- If a normal absorb uses only original chooser edges, the actual sponge run follows its
fixed absorb trace. In particular its endpoint represents all the absorbed units. -/
theorem absorb_trace_of_replay (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (sp : CanonicalDuplexSponge U) (l : List U) (s : σ) (h : History) (f : Bool)
    {z : CanonicalDuplexSponge U × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (forwardMonitor auxImpl .normal) (sp.absorb l)).run (s, h, f)))
    (trace : List (State × State)) (hreplay : z.2.2.1.original ⊆ trace) :
    AbsorbTrace trace CanonicalSpongeState.capacitySegment rateList
      (CanonicalSpongeState.capacitySegment sp.state) (absorbedPrefix sp ++ l) z.1.state := by
  obtain ⟨_, _, log, hlog, htrace⟩ := normal_run_trace auxImpl (sp.absorb l) s h f hz
  exact absorbTrace_of_mem_support_withQueryLog trace sp l hlog
    (fun _ edge => hreplay (htrace edge))

end Interactive.DuplexSponge.ReplayWarmup

namespace Interactive.DuplexSponge.ReplayWarmup

open OracleSpec OracleComp PermutationConditioning
open HonestTraversal AbsorbTraceProof

variable {U : Type} [SpongeUnit U] [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι σ : Type} {aux : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State
local notation "EdgeList" => List (State × State)

/-- Before programming, the run either raised the collision flag, queried only old chooser
edges, or has established the standard fresh-input invariant. -/
def Status (trace : EdgeList) (h : History) (f : Bool) (x : State) : Prop :=
  f = true ∨ (h.original ⊆ trace ∧ h.programmed = []) ∨
    HonestFreshness.Invariant h capacity x

omit [SpongeUnit U] [DecidableEq U] [Fintype (CanonicalSpongeState U)]
    [SampleableType (CanonicalSpongeState U)] in
private theorem Status.of_capacity_eq {trace : EdgeList} {h : History} {f : Bool} {x y : State}
    (hst : Status trace h f x) (heq : capacity y = capacity x) :
    Status trace h f y := by
  rcases hst with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h.of_capacity_eq heq))

omit [SpongeUnit U] in
/-- A normal call replays a known edge or establishes standard freshness; collision flags
remain raised. The original table may gain duplicate entries on replay. -/
private theorem normal_status (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (trace : EdgeList) (x : State) (s : σ) (h : History) (f : Bool)
    (hinit : Status trace h f x)
    {z : State × σ × History × Bool}
    (hz : z ∈ support ((forwardMonitor auxImpl .normal x).run (s, h, f))) :
    Status trace z.2.2.1 z.2.2.2 z.1 := by
  classical
  simp only [forwardMonitor, CapacityMonitor.monitor, StateT.run_mk, support_map,
    Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  by_cases hflag : (f || decide (CapacityMonitor.Hit capacity h .normal x w.1)) = true
  · exact Or.inl hflag
  have hclear : (f || decide (CapacityMonitor.Hit capacity h .normal x w.1)) = false :=
    Bool.eq_false_iff.mpr hflag
  obtain ⟨hf, hno⟩ := (Bool.or_eq_false_iff.mp hclear)
  have hNoHit := decide_eq_false_iff_not.mp hno
  rcases hinit with hflag | ⟨htrace, hprog⟩ | hinv
  · rw [hf] at hflag
    cases hflag
  · simp only [CapacityMonitor.step, support_map, Set.mem_image] at hw
    obtain ⟨p, _, rfl⟩ := hw
    by_cases hr : (x, p.1 x) ∈ h.original
    · refine Or.inr (Or.inl ⟨fun e he => ?_, hprog⟩)
      rcases List.mem_cons.mp he with rfl | hm
      · exact htrace hr
      · exact htrace hm
    · exact Or.inr (Or.inr (HonestFreshness.firstNormal hprog hr _ hNoHit))
  · exact Or.inr (Or.inr (hinv.of_step .normal hw hNoHit))

/-- Actual normal absorption preserves replay-or-fresh status. -/
theorem absorb_status (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (trace : EdgeList) (l : List U) (sp : CanonicalDuplexSponge U) (s : σ)
    (h : History) (f : Bool) (hinit : Status trace h f sp.state)
    {z : CanonicalDuplexSponge U × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (forwardMonitor auxImpl .normal) (sp.absorb l)).run (s, h, f))) :
    Status trace z.2.2.1 z.2.2.2 z.1.state := by
  induction l generalizing sp s h f with
  | nil =>
    simp only [DuplexSponge.absorb, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst z
    exact hinit
  | cons x xs ih =>
    simp only [DuplexSponge.absorb] at hz
    split_ifs at hz with hR
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      replace hw : w ∈ support ((forwardMonitor auxImpl .normal sp.state).run (s, h, f)) := by
        simpa using hw
      refine ih _ _ _ _ ?_ hz
      apply (normal_status auxImpl trace _ _ _ _ hinit hw).of_capacity_eq
      exact capacitySegment_modify_set _ _ (SpongeSize.R_pos U) _
    · have ha : sp.absorbPos.val < SpongeSize.R U := by
        have := sp.absorbPos.isLt
        omega
      refine ih _ _ _ _ ?_ hz
      apply hinit.of_capacity_eq
      exact capacitySegment_modify_set _ _ ha _

/-- The result of a positive normal absorb is armed for the first productive squeeze.
An empty absorb preserves an already armed cursor. -/
theorem absorb_armed (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (l : List U) (sp : CanonicalDuplexSponge U) (s : σ) (h : History) (f : Bool)
    (harmed : sp.squeezePos = Fin.last (SpongeSize.R U))
    {z : CanonicalDuplexSponge U × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (forwardMonitor auxImpl .normal) (sp.absorb l)).run (s, h, f))) :
    z.1.squeezePos = Fin.last (SpongeSize.R U) := by
  induction l generalizing sp s h f with
  | nil =>
    simp only [DuplexSponge.absorb, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst z
    exact harmed
  | cons x xs ih =>
    simp only [DuplexSponge.absorb] at hz
    split_ifs at hz
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨w, _, hz⟩ := hz
      exact ih _ _ _ _ rfl hz
    · exact ih _ _ _ _ rfl hz

end Interactive.DuplexSponge.ReplayWarmup

namespace Interactive.DuplexSponge.ReplayWarmup

open OracleSpec OracleComp PermutationConditioning
open HonestTraversal

variable {U : Type} [SpongeSize U] [DecidableEq U]
  [Fintype (CanonicalSpongeState U)] [SampleableType (CanonicalSpongeState U)]
  {ι σ : Type} {aux : OracleSpec ι}

local notation "State" => CanonicalSpongeState U
local notation "History" => CapacityMonitor.History State

/-- At the initial programmed call, the exact input already belongs to an old chooser edge,
the monitor detects a capacity collision, or the standard fresh invariant holds. -/
private theorem program_status (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (trace : List (State × State)) (x : State) (s : σ) (h : History) (f : Bool)
    (hinit : Status trace h f x)
    {z : State × σ × History × Bool}
    (hz : z ∈ support ((forwardMonitor auxImpl .program x).run (s, h, f))) :
    (∃ e ∈ h.original, e.1 = x) ∧ h.original ⊆ trace ∧ h.programmed = [] ∨
      z.2.2.2 = true ∨ HonestFreshness.Invariant z.2.2.1 capacity z.1 := by
  classical
  simp only [forwardMonitor, CapacityMonitor.monitor, StateT.run_mk, support_map,
    Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  by_cases hflag : (f || decide (CapacityMonitor.Hit capacity h .program x w.1)) = true
  · exact Or.inr (Or.inl hflag)
  have hclear : (f || decide (CapacityMonitor.Hit capacity h .program x w.1)) = false :=
    Bool.eq_false_iff.mpr hflag
  obtain ⟨hf, hno⟩ := Bool.or_eq_false_iff.mp hclear
  have hNoHit := decide_eq_false_iff_not.mp hno
  rcases hinit with hflag | ⟨htrace, hprog⟩ | hinv
  · rw [hf] at hflag
    cases hflag
  · by_cases hReplay : ∃ e ∈ h.original, e.1 = x
    · exact Or.inl ⟨hReplay, htrace, hprog⟩
    · push Not at hReplay
      simp only [CapacityMonitor.step, support_map, Set.mem_image] at hw
      obtain ⟨y, _, rfl⟩ := hw
      exact Or.inr (Or.inr (HonestFreshness.firstProgram hprog
        (fun e he hEq => hReplay e he hEq.symm) hNoHit))
  · exact Or.inr (Or.inr (hinv.of_step .program hw hNoHit))

variable [SpongeUnit U]

/-- An armed positive squeeze either replays a chooser input at its first programmed call
while still in warmup, or reaches the existing traversal continuation. -/
theorem armed_squeeze_replay_or_fresh (auxImpl : QueryImpl aux (StateT σ ProbComp))
    (trace : List (State × State)) (n : Nat) (sp : CanonicalDuplexSponge U)
    (s : σ) (h : History) (f : Bool)
    (harmed : sp.squeezePos = Fin.last (SpongeSize.R U))
    (hstatus : Status trace h f sp.state)
    {z : (Vector U (n + 1) × CanonicalDuplexSponge U) × σ × History × Bool}
    (hz : z ∈ support ((simulateQ (forwardMonitor auxImpl .program) (sp.squeeze (n + 1))).run
      (s, h, f))) :
    ((∃ e ∈ h.original, e.1 = sp.state) ∧ h.original ⊆ trace ∧ h.programmed = []) ∨
      Inv (emptyHistory State) [] z.2.2.1 z.2.2.2 z.1.2 [] := by
  simp only [DuplexSponge.squeeze] at hz
  split_ifs at hz with hS
  · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
      StateT.run_pure, support_pure, Set.mem_singleton_iff, exists_eq_left] at hz
    obtain ⟨w, hw, v, hv, rfl⟩ := hz
    replace hw : w ∈ support ((forwardMonitor auxImpl .program sp.state).run (s, h, f)) := by
      simpa using hw
    rcases program_status auxImpl trace _ _ _ _ hstatus hw with hReplay | hready
    · exact Or.inl hReplay
    · right
      exact squeeze_from_ready auxImpl n _ _ _ _ hready (z := v) hv
  · exact absurd (by rw [harmed]; simp) hS

end Interactive.DuplexSponge.ReplayWarmup
