/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.ZeroKnowledge.CapacityMonitor

/-!
# Freshness after the first honest permutation answer

The first honest input is handled by the salt replay event. Once a fresh answer has occurred,
the current sponge capacity is distinct from every recorded input capacity. A rate-only edit
preserves this property. Under the no-hit event it survives both normal and programmed steps,
and every programmed edge remains fresh for the original permutation trace.
-/

@[expose] public section

namespace Interactive.DuplexSponge.HonestFreshness

open OracleComp PermutationConditioning

variable {S C : Type}

/-- The current capacity has not been used as an input capacity by either table. -/
def InputFresh (h : CapacityMonitor.History S) (cap : S → C) (current : S) : Prop :=
  ∀ e ∈ h.edges, cap current ≠ cap e.1

/-- A rate-only edit preserves the next-input invariant. -/
theorem InputFresh.of_capacity_eq {h : CapacityMonitor.History S} {cap : S → C}
    {current next : S} (hf : InputFresh h cap current)
    (heq : cap next = cap current) : InputFresh h cap next := by
  intro e he
  rw [heq]
  exact hf e he

/-- The post-warmup invariant needed for fresh permutation installation. -/
structure Invariant (h : CapacityMonitor.History S) (cap : S → C) (current : S) : Prop where
  programFresh : FreshProgram h.original h.programmed
  inputFresh : InputFresh h cap current

theorem Invariant.of_capacity_eq {h : CapacityMonitor.History S} {cap : S → C}
    {current next : S} (hinv : Invariant h cap current)
    (heq : cap next = cap current) : Invariant h cap next :=
  ⟨hinv.programFresh, hinv.inputFresh.of_capacity_eq heq⟩

/-- A non-hit target is distinct in capacity from the current input and from both endpoints
of every previously exposed edge. -/
private theorem target_fresh [DecidableEq C]
    {h : CapacityMonitor.History S} {cap : S → C} {x y : S}
    (hy : cap y ∉ CapacityMonitor.forbidden cap h.edges x) :
    cap y ≠ cap x ∧
      (∀ e ∈ h.edges, cap y ≠ cap e.1 ∧ cap y ≠ cap e.2) := by
  constructor
  · intro heq
    exact hy (heq ▸ Finset.mem_insert_self ..)
  · intro e he
    constructor
    · intro heq
      apply hy
      apply Finset.mem_insert_of_mem
      simp only [List.mem_toFinset, List.mem_append, List.mem_map,
        Function.comp_apply]
      exact .inl ⟨e, he, heq.symm⟩
    · intro heq
      apply hy
      apply Finset.mem_insert_of_mem
      simp only [List.mem_toFinset, List.mem_append, List.mem_map,
        Function.comp_apply]
      exact .inr ⟨e, he, heq.symm⟩

/-- Add a separately sampled programmed target to the history. -/
def recordProgram (h : CapacityMonitor.History S) (x y : S) :
    CapacityMonitor.History S :=
  { h with programmed := (x, y) :: h.programmed }

/-- Once the current input is fresh, a non-hit programmed target preserves fresh installation
and establishes freshness of the next input. -/
theorem Invariant.recordProgram [DecidableEq C]
    {h : CapacityMonitor.History S} {cap : S → C} {x y : S}
    (hinv : Invariant h cap x)
    (hy : cap y ∉ CapacityMonitor.forbidden cap h.edges x) :
    Invariant (recordProgram h x y) cap y := by
  obtain ⟨hne, hOld⟩ := target_fresh hy
  have hProg : FreshProgram h.original ((x, y) :: h.programmed) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hinv.programFresh.sourcesNodup⟩
      intro hx
      obtain ⟨e, he, hEq⟩ := List.mem_map.mp hx
      exact hinv.inputFresh e (List.mem_append_right _ he) (by
        simp [hEq])
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hinv.programFresh.targetsNodup⟩
      intro hy'
      obtain ⟨e, he, hEq⟩ := List.mem_map.mp hy'
      exact (hOld e (List.mem_append_right _ he)).2 (by
        simp [hEq])
    · intro e he old hold
      rcases List.mem_cons.mp he with rfl | he
      · intro hEq
        exact hinv.inputFresh old (List.mem_append_left _ hold) (by
          simpa [hEq] using congrArg cap hEq)
      · exact hinv.programFresh.inputsFresh e he old hold
    · intro e he old hold
      rcases List.mem_cons.mp he with rfl | he
      · intro hEq
        exact (hOld old (List.mem_append_left _ hold)).2 (by
          simpa [hEq] using congrArg cap hEq)
      · exact hinv.programFresh.outputsFresh e he old hold
  refine ⟨hProg, ?_⟩
  intro e he
  rcases List.mem_append.mp he with horig | hprog
  · exact (hOld e (List.mem_append_left _ horig)).1
  · rcases List.mem_cons.mp hprog with rfl | hprog
    · exact hne
    · exact (hOld e (List.mem_append_right _ hprog)).1

/-- Record one compatible normal answer in the original permutation trace. -/
def recordNormal (h : CapacityMonitor.History S) (x y : S)
    (hcompat : Nonempty (Extensions ((x, y) :: h.original))) :
    CapacityMonitor.History S :=
  ⟨(x, y) :: h.original, hcompat, h.programmed⟩

/-- A normal answer from a fresh input cannot replay a recorded original edge. Its non-hit
target therefore preserves the fresh program and next-input capacity invariant. -/
theorem Invariant.recordNormal [DecidableEq C]
    {h : CapacityMonitor.History S} {cap : S → C} {x y : S}
    (hinv : Invariant h cap x)
    (hcompat : Nonempty (Extensions ((x, y) :: h.original)))
    (hNoHit : ¬ CapacityMonitor.Hit cap h .normal x y) :
    Invariant (recordNormal h x y hcompat) cap y := by
  have hNew : (x, y) ∉ h.original := by
    intro he
    exact hinv.inputFresh (x, y) (List.mem_append_left _ he) rfl
  have hTarget : cap y ∉ CapacityMonitor.forbidden cap h.edges x := by
    intro hy
    exact hNoHit ⟨Or.inr hNew, hy⟩
  obtain ⟨hne, hOld⟩ := target_fresh hTarget
  have hProg : FreshProgram ((x, y) :: h.original) h.programmed := by
    refine ⟨hinv.programFresh.sourcesNodup, hinv.programFresh.targetsNodup,
      ?_, ?_⟩
    · intro e he old hold
      rcases List.mem_cons.mp hold with rfl | hold
      · intro hEq
        exact hinv.inputFresh e (List.mem_append_right _ he) (by
          simp [hEq])
      · exact hinv.programFresh.inputsFresh e he old hold
    · intro e he old hold
      rcases List.mem_cons.mp hold with rfl | hold
      · intro hEq
        exact (hOld e (List.mem_append_right _ he)).2 (by
          simp [hEq])
      · exact hinv.programFresh.outputsFresh e he old hold
  refine ⟨hProg, ?_⟩
  intro e he
  rcases List.mem_append.mp he with horig | hprog
  · rcases List.mem_cons.mp horig with rfl | horig
    · exact hne
    · exact (hOld e (List.mem_append_left _ horig)).1
  · exact (hOld e (List.mem_append_right _ hprog)).1

/-- Every supported no-hit honest call preserves the post-warmup invariant. -/
theorem Invariant.of_step [Fintype S] [DecidableEq S] [SampleableType S]
    [DecidableEq C] {h : CapacityMonitor.History S} {cap : S → C} {x : S}
    (hinv : Invariant h cap x) (kind : CapacityMonitor.Kind)
    {z : S × CapacityMonitor.History S}
    (hz : z ∈ support (CapacityMonitor.step h kind x))
    (hNoHit : ¬ CapacityMonitor.Hit cap h kind x z.1) :
    Invariant z.2 cap z.1 := by
  cases kind with
  | program =>
      simp only [CapacityMonitor.step, support_map, Set.mem_image] at hz
      obtain ⟨y, _, rfl⟩ := hz
      exact hinv.recordProgram (by simpa [CapacityMonitor.Hit] using hNoHit)
  | normal =>
      simp only [CapacityMonitor.step, support_map, Set.mem_image] at hz
      obtain ⟨p, _, rfl⟩ := hz
      exact hinv.recordNormal _ hNoHit

/-- The first honest normal call establishes the invariant when it does not replay a chooser
edge and does not hit a forbidden capacity. No input-freshness assumption is needed before
this call. -/
theorem firstNormal [DecidableEq C]
    {h : CapacityMonitor.History S} {cap : S → C} {x y : S}
    (hEmpty : h.programmed = [])
    (hReplay : (x, y) ∉ h.original)
    (hcompat : Nonempty (Extensions ((x, y) :: h.original)))
    (hNoHit : ¬ CapacityMonitor.Hit cap h .normal x y) :
    Invariant (recordNormal h x y hcompat) cap y := by
  have hy : cap y ∉ CapacityMonitor.forbidden cap h.edges x := by
    intro hbad
    exact hNoHit ⟨Or.inr hReplay, hbad⟩
  obtain ⟨hne, hold⟩ := target_fresh hy
  refine ⟨?_, ?_⟩
  · simp only [recordNormal, hEmpty]
    exact ⟨by simp, by simp, by simp, by simp⟩
  · intro e he
    simp only [recordNormal, CapacityMonitor.History.edges, hEmpty,
      List.append_nil, List.mem_cons] at he
    rcases he with rfl | he
    · exact hne
    · exact (hold e (by simpa [CapacityMonitor.History.edges, hEmpty] using he)).1

/-- If the first honest call is a challenge squeeze, its source must miss the chooser's
original input table. A non-hit independent target then seeds the same post-warmup invariant
as a first normal call. -/
theorem firstProgram [DecidableEq C]
    {h : CapacityMonitor.History S} {cap : S → C} {x y : S}
    (hEmpty : h.programmed = [])
    (hSource : ∀ e ∈ h.original, x ≠ e.1)
    (hNoHit : ¬ CapacityMonitor.Hit cap h .program x y) :
    Invariant (recordProgram h x y) cap y := by
  have hy : cap y ∉ CapacityMonitor.forbidden cap h.edges x := by
    intro hbad
    exact hNoHit ⟨Or.inl rfl, hbad⟩
  obtain ⟨hne, hold⟩ := target_fresh hy
  refine ⟨?_, ?_⟩
  · simp only [recordProgram, hEmpty]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · intro e he old ho
      simp only [List.mem_singleton] at he
      cases he
      exact hSource old ho
    · intro e he old ho
      simp only [List.mem_singleton] at he
      cases he
      intro heq
      exact (hold old (by simpa [CapacityMonitor.History.edges, hEmpty] using ho)).2
        (congrArg cap heq)
  · intro e he
    simp only [recordProgram, CapacityMonitor.History.edges, hEmpty,
      List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact (hold e (by simpa [CapacityMonitor.History.edges, hEmpty] using he)).1
    · cases he
      exact hne

end Interactive.DuplexSponge.HonestFreshness
