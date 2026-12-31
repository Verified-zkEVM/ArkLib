/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.Soundness.NativeAdaptiveCoupling

/-!
# Collision-free native execution paths

The sampled table only grows and the total wrapper never clears its abort flag. A good final
state therefore comes from a path that the stopped handler retains. For uniform source words,
the adaptive coupling provides a valid history that completes to the same native state.

## Main results

* `trackedTotalGame_run_mem_stopped_of_good` puts every collision-free, unaborted total run in
  the stopped native run's support.
* `trackedTotalGame_good_mem_historyCompletion` recovers a valid history and its completion
  that match the native wrapper, source cache and ambient state.
* `stoppedHistoryGame_mem_support` relates the stopped history run to the full history run.
-/

@[expose] public section

namespace Interactive.DuplexSponge.D2SQuery

open OracleComp OracleSpec Interaction PFunctor FreeM

variable {StmtIn U : Type} [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [∀ n, SampleableType (Vector U n)] {δ : Nat} {protocol : ProtocolSpec}
  (codec : Codec protocol U)

omit [SpongeUnit U] [∀ n, SampleableType (Vector U n)] in
private theorem recordSample_collisionFree_before
    (table : SpongeTable StmtIn U) (entry : SpongeTableEntry StmtIn U)
    (h : (recordSample table entry).CollisionFree) :
    table.CollisionFree := by
  cases entry <;> simp only [recordSample] at h <;> split at h
  all_goals first | exact h | exact h.2.2

variable (source : QueryImpl (challengeWordSpec StmtIn U δ codec + unifSpec)
  (StateT (challengeWordSpec StmtIn U δ codec).QueryCache ProbComp))

/-- A successful collision-free total query comes from the stopped query on a good prefix. -/
theorem trackedTotalImpl_mem_stopped_of_good
    (q : (duplexSpongeOracle StmtIn U).Domain) (s : TrackedWordState StmtIn U δ codec)
    (z : (duplexSpongeOracle StmtIn U).Range q × TrackedWordState StmtIn U δ codec)
    (hz : z ∈ support ((trackedTotalImpl codec source q).run s))
    (hcf : z.2.table.CollisionFree) (habort : z.2.aborted = false) :
    s.table.CollisionFree ∧ s.aborted = false ∧
      z ∈ support ((trackedNativeImpl codec source q).run s) := by
  have htable : z.2.table = recordSample s.table (SpongeTableEntry.ofQuery q z.1) := by
    have hz' := hz
    simp only [trackedTotalImpl, QueryImpl.mk_apply, StateT.run_mk, _root_.support_map,
      Set.mem_image] at hz'
    obtain ⟨result, _, rfl⟩ := hz'
    rfl
  refine ⟨recordSample_collisionFree_before _ _ (htable ▸ hcf), ?_⟩
  have hactive : s.aborted = false := by
    cases ha : s.aborted
    · rfl
    · have htotal : ((totalImpl (δ := δ) codec q).run ⟨s.wrapper, s.aborted⟩) =
          (do
            let answer ← fallback codec q
            pure (answer, (⟨s.wrapper, true⟩ : TotalState StmtIn U))) := by
        simp [totalImpl, ha]
      simp only [trackedTotalImpl, cachedTotalImpl, QueryImpl.mk_apply, StateT.run_mk, htotal,
        LawfulMonad.bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map,
        _root_.support_map, Set.mem_image] at hz
      obtain ⟨x, _, rfl⟩ := hz
      cases habort
  refine ⟨hactive, ?_⟩
  rw [trackedTotalImpl_run_active codec source q s (by simp [hactive]),
    mem_support_bind_iff] at hz
  obtain ⟨⟨r, cache⟩, hraw, hz⟩ := hz
  cases r with
  | none =>
    rw [_root_.support_map] at hz
    obtain ⟨x, _, rfl⟩ := hz
    cases habort
  | some p =>
    rcases p with ⟨answer, wrapper⟩
    rw [mem_support_pure_iff] at hz
    subst z
    rw [OptionT.mem_support_iff]
    simp only [trackedNativeImpl, QueryImpl.mk_apply, StateT.run_mk, hactive,
      Bool.false_eq_true, ite_false, OptionT.run_mk, nativeCachedStep, Functor.map_map,
      _root_.support_map, Set.mem_image]
    refine ⟨(some (answer, wrapper), cache), hraw, ?_⟩
    simp only [Option.map_some, trackGoodResponse, Option.bind_some,
      hcf, ite_true]


section Ambient

variable {ι σ α : Type} {ambient : OracleSpec ι}
  (ambientImpl : QueryImpl ambient (StateT σ ProbComp))

local notation "full" => gameImpl ambientImpl (trackedTotalImpl codec source)
local notation "stopped" => optionGameImpl ambientImpl (trackedNativeImpl codec source)

private theorem trackedTotalGame_step_mem_stopped_of_good
    (q : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Domain)
    (s : σ × TrackedWordState StmtIn U δ codec)
    (z : (unifSpec + (ambient + duplexSpongeOracle StmtIn U)).Range q ×
      (σ × TrackedWordState StmtIn U δ codec))
    (hz : z ∈ support ((full q).run s))
    (hcf : z.2.2.table.CollisionFree) (habort : z.2.2.aborted = false) :
    s.2.table.CollisionFree ∧ s.2.aborted = false ∧ z ∈ support ((stopped q).run s) := by
  rcases q with coin | ambientQuery | spongeQuery
  · have he : ((stopped (.inl coin)).run s) =
        OptionT.lift ((full (.inl coin)).run s) := by
      simp only [optionGameImpl, gameImpl, QueryImpl.mk_apply, StateT.run_lift, OptionT.ext_iff,
        OptionT.run_bind, OptionT.run_lift, OptionT.run_pure, Option.elimM, map_eq_pure_bind,
        bind_assoc, LawfulMonad.pure_bind, Option.elim_some]
    have hz' := hz
    simp only [gameImpl, StateT.run_lift, mem_support_bind_iff] at hz'
    obtain ⟨reply, _, heq⟩ := hz'
    rw [mem_support_pure_iff] at heq
    subst z
    exact ⟨hcf, habort, by rw [he, OptionT.support_lift]; exact hz⟩
  · have he : ((stopped (.inr (.inl ambientQuery))).run s) =
        OptionT.lift ((full (.inr (.inl ambientQuery))).run s) := by
      simp only [optionGameImpl, gameImpl, QueryImpl.mk_apply, StateT.run_mk, map_eq_pure_bind]
    have hz' := hz
    simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, mem_support_bind_iff] at hz'
    obtain ⟨reply, _, heq⟩ := hz'
    rw [mem_support_pure_iff] at heq
    subst z
    exact ⟨hcf, habort, by rw [he, OptionT.support_lift]; exact hz⟩
  · simp only [gameImpl, QueryImpl.mk_apply, StateT.run_mk, mem_support_bind_iff] at hz
    obtain ⟨reply, hreply, heq⟩ := hz
    rw [mem_support_pure_iff] at heq
    subst z
    obtain ⟨hbefore, habort', hs⟩ :=
      trackedTotalImpl_mem_stopped_of_good codec source spongeQuery s.2 reply hreply hcf habort
    refine ⟨hbefore, habort', ?_⟩
    simp only [optionGameImpl, QueryImpl.mk_apply, StateT.run_mk, _root_.support_map,
      Set.mem_image]
    exact ⟨reply, hs, rfl⟩

/-- Every collision-free, unaborted outcome of the full run also occurs in the stopped run.
The same conclusion holds for the starting state, so the retained path is good throughout. -/
theorem trackedTotalGame_run_mem_stopped_of_good
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × TrackedWordState StmtIn U δ codec)
    (z : α × (σ × TrackedWordState StmtIn U δ codec))
    (hz : z ∈ support ((simulateQ full program).run start))
    (hcf : z.2.2.table.CollisionFree) (habort : z.2.2.aborted = false) :
    start.2.table.CollisionFree ∧ start.2.aborted = false ∧
      z ∈ support ((simulateQ stopped program).run start) := by
  induction program using OracleComp.inductionOn generalizing start with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hz
    subst z
    exact ⟨hcf, habort, by simp [simulateQ_pure, StateT.run_pure]⟩
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨mid, hmid, hfinal⟩ := hz
    obtain ⟨hmidCf, hmidAbort, hfinal'⟩ := ih mid.1 mid.2 hfinal
    obtain ⟨hstartCf, hstartAbort, hmid'⟩ :=
      trackedTotalGame_step_mem_stopped_of_good codec source ambientImpl q start mid hmid
        hmidCf hmidAbort
    refine ⟨hstartCf, hstartAbort, ?_⟩
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff]
    exact ⟨mid, hmid', hfinal'⟩

end Ambient


private theorem option_mem_support_iff_prEvent_pos {α : Type}
    (p : OptionT ProbComp α) (a : α) :
    a ∈ support p ↔ 0 < Pr{let x ← p}[x = a] := by
  have heq : OptionT.mk p.run = p := by
    rw [OptionT.ext_iff]
    rfl
  rw [OptionT.mem_support_iff]
  have h := OptionT.prEvent_mk_pos_iff p.run (· = a)
  rw [heq] at h
  simpa using h.symm

private theorem option_support_eq_of_evalDistEq {α : Type}
    {p q : OptionT ProbComp α} (h : p =ᵈ q) : support p = support q := by
  ext a
  rw [option_mem_support_iff_prEvent_pos, option_mem_support_iff_prEvent_pos,
    h.prEvent_eq (· = a)]

section HistorySupport

variable {ι σ α : Type} {ambient : OracleSpec ι}

/-- Every retained history outcome also occurs in the full history game. -/
theorem stoppedHistoryGame_mem_support
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ × HistoryState StmtIn U δ protocol) (hstart : start.2.table.CollisionFree)
    (z : α × (σ × HistoryState StmtIn U δ protocol))
    (hz : z ∈ support ((simulateQ (optionGameImpl ambientImpl (stoppedHistoryImpl codec))
      program).run start)) :
    z ∈ support ((simulateQ (gameImpl ambientImpl (historyImpl codec)) program).run start) := by
  have h := (option_mem_support_iff_prEvent_pos _ z).mp hz
  rw [stoppedHistoryGame_prEvent_eq codec ambientImpl program start hstart (· = z)] at h
  obtain ⟨_, hz', rfl, _⟩ := (OracleComp.prEvent_pos_iff _ _).mp h
  exact hz'

end HistorySupport

section Uniform

variable {ι σ α : Type} {ambient : OracleSpec ι}
  (schedule : StaticProtocol) (sc : StaticCodec U schedule)
  [DecidableEq (ChallengeNode plainRoles schedule.toProtocol)]

/-- Every successful collision-free outcome of the total native run arises by completing a
valid history, with the same output, ambient state, wrapper and source cache. -/
theorem trackedTotalGame_good_mem_historyCompletion
    (haligned : sc.ChallengesAligned)
    (ambientImpl : QueryImpl ambient (StateT σ ProbComp))
    (program : OracleComp (unifSpec + (ambient + duplexSpongeOracle StmtIn U)) α)
    (start : σ)
    (z : α × (σ × TrackedWordState StmtIn U δ (StaticCodec.toCodec schedule sc)))
    (hz : z ∈ support ((simulateQ (gameImpl ambientImpl (trackedTotalImpl
      (StaticCodec.toCodec schedule sc) (uniformWordSource (StaticCodec.toCodec schedule sc))))
      program).run (start, ⟨[], {}, ∅, false⟩)))
    (hcf : z.2.2.table.CollisionFree) (habort : z.2.2.aborted = false) :
    ∃ h : HistoryState StmtIn U δ schedule.toProtocol,
      (z.1, (z.2.1, h)) ∈ support ((simulateQ (optionGameImpl ambientImpl
        (stoppedHistoryImpl (StaticCodec.toCodec schedule sc))) program).run (start, {})) ∧
      HistoryState.Valid schedule sc h ∧ h.table = z.2.2.table ∧
      h.occurrences = z.2.2.wrapper.table ∧
      (z.2.2.cache, z.2.2.wrapper.pending) ∈
        support (fillHistories (StaticCodec.toCodec schedule sc) h.histories) := by
  let C := StaticCodec.toCodec schedule sc
  have hstop := (trackedTotalGame_run_mem_stopped_of_good C (uniformWordSource C)
    ambientImpl program _ z hz hcf habort).2.2
  let historyRun := (simulateQ (optionGameImpl ambientImpl (stoppedHistoryImpl C))
    program).run (start, ({} : HistoryState StmtIn U δ schedule.toProtocol))
  have heq := stoppedHistoryGame_run_uniform_evalDistEq schedule sc haligned ambientImpl
    program (start, ({} : HistoryState StmtIn U δ schedule.toProtocol))
    (HistoryState.valid_empty schedule sc) (by trivial)
  rw [completeGameHistory_empty C start, LawfulMonad.pure_bind] at heq
  have hz' : z ∈ support (do
      let r ← historyRun
      let t ← completeGameHistory C r.2
      pure (r.1, t)) := by
    rw [option_support_eq_of_evalDistEq heq]
    exact hstop
  simp only [completeGameHistory, completeHistoryState, mem_support_bind_iff,
    OptionT.support_lift, _root_.support_map, Set.mem_image, mem_support_pure_iff] at hz'
  obtain ⟨⟨value, side, h⟩, hrun, t, ⟨u, ⟨filled, hfilled, rfl⟩, rfl⟩, rfl⟩ := hz'
  have hv := simulateQ_run_preservesInv
    (optionGameImpl ambientImpl (stoppedHistoryImpl C))
    (fun s => HistoryState.Valid schedule sc s.2 ∧ s.2.table.CollisionFree)
    (optionGameImpl_preservesInv ambientImpl (stoppedHistoryImpl_preservesInv schedule sc haligned))
    program (start, {}) ⟨HistoryState.valid_empty schedule sc, by trivial⟩
    (value, (side, h)) hrun
  exact ⟨h, hrun, hv.1, rfl, rfl, hfilled⟩

end Uniform

end Interactive.DuplexSponge.D2SQuery
