/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/
module

public import ArkLib.Interactive.FiatShamir.DuplexSponge.KnowledgeSoundness.NativeProverReplay

/-!
# Successful runs of the partial D2S wrapper

The total wrapper records aborts and continues with fallback responses. The partial
wrapper stops as soon as it aborts. On success the two executions return the same
value, wrapper state, ambient state, word cache and chronological source log.

## Main results

* `trackedTotalLogged_partial_evalDistEq` identifies the successful outcomes of the
  tracked wrapper with the actual partial run.
* `trackedTotalLogged_withQueryLog_partial_evalDistEq` projects away the public program's
  own query log while keeping the source log of the wrapper.
-/

@[expose] public section
namespace Interactive.DuplexSponge.D2SQuery

open OracleComp OracleSpec PFunctor FreeM Interaction PFunctor.FreeM

variable {ι κ σ τ α : Type} {spec : OracleSpec ι} {source : OracleSpec κ}

/-- Run a partial wrapper step, keeping the actual source log and external state on success. -/
def loggedPartialImpl
    (inner : QueryImpl spec (StateT σ (OptionT (OracleComp source))))
    (outer : QueryImpl source (StateT τ ProbComp)) :
    QueryImpl spec (StateT (σ × τ × QueryLog source) (OptionT ProbComp)) :=
  ⟨fun q => StateT.mk fun s => OptionT.mk <|
    (fun r => r.1.1.map fun v => (v.1, v.2, r.2, s.2.2 ++ r.1.2)) <$>
      (simulateQ outer ((inner q).run s.1).run.withQueryLog).run s.2.1⟩

/-- Logging a partial run step by step gives the actual source log of the nested run.
Failed runs return `none`. The correspondence does not alter the program on any step. -/
theorem loggedPartialImpl_run
    (inner : QueryImpl spec (StateT σ (OptionT (OracleComp source))))
    (outer : QueryImpl source (StateT τ ProbComp))
    (p : OracleComp spec α) (s : σ) (t : τ) (log : QueryLog source) :
    ((simulateQ (loggedPartialImpl inner outer) p).run (s, t, log)).run =
      (fun z => z.1.1.map fun v => (v.1, v.2, z.2, log ++ z.1.2)) <$>
        (simulateQ outer ((simulateQ inner p).run s).run.withQueryLog).run t := by
  induction p using OracleComp.inductionOn generalizing s t log with
  | pure x => simp [OptionT.run_pure]
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, loggedPartialImpl,
      StateT.run_mk, OptionT.run_bind, OptionT.run_mk, Option.elimM, bind_map_left]
    rw [withQueryLog_bind, simulateQ_bind, StateT.run_bind, _root_.map_bind]
    refine bind_congr fun z => ?_
    rcases z with ⟨⟨value, stepLog⟩, ext⟩
    cases value with
    | none => simp
    | some answer =>
      rcases answer with ⟨answer, state⟩
      simp only [Option.map_some, Option.elim_some]
      change ((simulateQ (loggedPartialImpl inner outer) (next answer)).run
        (state, ext, log ++ stepLog)).run = _
      rw [ih]
      simp only [simulateQ_map, StateT.run_map, Functor.map_map, Prod.map, id_eq,
        List.append_assoc]


/-- Discard the final state of a total run once it has aborted. -/
private def dropAborted {S T α : Type} (keep : S → Bool) (project : S → T) :
    α × S → Option (α × T) :=
  fun z => if keep z.2 then some (z.1, project z.2) else none

/-- An abort-preserving one-step projection extends to a run and keeps every successful
outcome. The target retains only the projected final state. -/
private theorem dropAborted_simulateQ_evalDistEq
    {κ S T β : Type} {spec : OracleSpec κ}
    (total : QueryImpl spec (StateT S ProbComp))
    (target : QueryImpl spec (StateT T (OptionT ProbComp)))
    (keep : S → Bool) (project : S → T)
    (fails : QueryImpl.PreservesInv total (fun s => keep s = false))
    (step : ∀ q s, keep s = true →
      dropAborted keep project <$> (total q).run s =ᵈ
        ((target q).run (project s)).run)
    (p : OracleComp spec β) (s : S) (hs : keep s = true) :
    dropAborted keep project <$> (simulateQ total p).run s =ᵈ
      ((simulateQ target p).run (project s)).run := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure value =>
    simp only [simulateQ_pure, StateT.run_pure, dropAborted, ite_true, hs,
      LawfulApplicative.map_pure, OptionT.run_pure]
    exact EvalDistEq.rfl
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, OptionT.run_bind,
      _root_.map_bind]
    let tail : Option (spec.Range q × T) → ProbComp (Option (β × T)) :=
      fun z => z.elim (pure none) (fun x => ((simulateQ target (next x.1)).run x.2).run)
    refine (EvalDistEq.bind_congr_of_support _ (g := fun z =>
      tail (dropAborted keep project z)) (fun z hz => ?_)).trans ?_
    · cases h : keep z.2
      · have hf := simulateQ_run_preservesInv total (fun s => keep s = false) fails
          (next z.1) z.2 h
        simp only [dropAborted, h, Bool.false_eq_true, ite_false, tail, Option.elim_none]
        rw [map_eq_pure_bind]
        refine (EvalDistEq.bind_congr_of_support _ (g := fun _ => pure none) ?_).trans
          (EvalDistEq.bind_const _ _)
        intro u hu
        simp only [dropAborted, hf u hu, Bool.false_eq_true, ite_false]
        exact EvalDistEq.rfl
      · simpa only [dropAborted, h, ite_true, tail, Option.elim_some] using ih z.1 z.2 h
    · simpa only [tail, bind_map_left, Option.elimM] using (step q s hs).bind_left tail


section Wrapper

open Interaction.TwoParty.Lens

variable {ι StmtIn U : Type} {ambient : OracleSpec ι} {δ : Nat} {protocol : ProtocolSpec}
  [SpongeSize U] [SpongeUnit U] [DecidableEq StmtIn] [DecidableEq U]
  [DecidableEq (ChallengeNode plainRoles protocol)] [∀ n, SampleableType (Vector U n)]

local notation "Word" c => challengeWordSpec StmtIn U δ c
local notation "Source" c => unifSpec + (ambient + Word c)
local notation "PublicGame" => unifSpec + (ambient + duplexSpongeOracle StmtIn U)

variable (codec : Codec protocol U)
  (world : StatefulOracle unifSpec ambient)
  (sampler : QueryImpl (challengeWordSpec StmtIn U δ codec) ProbComp)

local notation "SourceState" => StatefulOracle.State world × QueryCache (Word codec)
local notation "RawLogs" => QueryLog (Source codec)
local notation "Total" => TotalState StmtIn U × SourceState × RawLogs
local notation "Partial" => D2SQuery.State StmtIn U × SourceState × RawLogs

private def dropState (s : Total) : Partial := (s.1.wrapper, s.2)

private def keepState (s : Total) : Bool := !s.1.aborted

private theorem totalHandler_partialHandler_source_step
    (q : (PublicGame).Domain) (s : Total) (hs : keepState codec world s = true) :
    dropAborted (keepState codec world) (dropState codec world) <$>
      (loggedTotalImpl (totalHandler codec) (cachedWordSourceImpl codec world sampler) q).run s
      =ᵈ
    ((loggedPartialImpl (partialHandler codec) (cachedWordSourceImpl codec world sampler) q).run
        (dropState codec world s)).run := by
  have ha : s.1.aborted = false := by
    cases h : s.1.aborted
    · rfl
    · simp [keepState, h] at hs
  rcases q with n | q | q
  · simp only [dropAborted, keepState, dropState, loggedTotalImpl, loggedPartialImpl,
      totalHandler, partialHandler, QueryImpl.mk_apply, StateT.run_mk, StateT.run_lift,
      LawfulMonad.bind_pure_comp, OptionT.run_map, OptionT.run_lift, OptionT.run_mk,
      withQueryLog_map, simulateQ_map, StateT.run_map, Functor.map_map, ha, Bool.not_false,
      ite_true]
    exact EvalDistEq.rfl
  · simp only [dropAborted, keepState, dropState, loggedTotalImpl, loggedPartialImpl,
      totalHandler, partialHandler, QueryImpl.mk_apply, StateT.run_mk, StateT.run_lift,
      LawfulMonad.bind_pure_comp, OptionT.run_map, OptionT.run_lift, OptionT.run_mk,
      withQueryLog_map, simulateQ_map, StateT.run_map, Functor.map_map, ha, Bool.not_false,
      ite_true]
    exact EvalDistEq.rfl
  · let impl' := cachedWordSourceImpl codec world sampler
    let program := simulateQ (wrapperSourceRoute (ambient := ambient) (δ := δ) codec)
      (((impl codec q).run s.1.wrapper).run)
    let finish (v : Option ((duplexSpongeOracle StmtIn U).Range q × State StmtIn U)) :
        OracleComp (Source codec) ((duplexSpongeOracle StmtIn U).Range q × TotalState StmtIn U) :=
      match v with
      | some z => pure (z.1, ⟨z.2, false⟩)
      | none =>
        (fun answer => (answer, {s.1 with aborted := true})) <$>
          simulateQ (wrapperSourceRoute codec) (fallback codec q)
    have hprog : simulateQ (wrapperSourceRoute codec) ((totalImpl codec q).run s.1) =
        program >>= finish := by
      unfold totalImpl
      simp only [StateT.run_mk, ha, Bool.false_eq_true, ite_false,
        simulateQ_bind]
      refine bind_congr fun z => ?_
      cases z <;> simp [finish]
    simp only [loggedTotalImpl, loggedPartialImpl, totalHandler, partialHandler,
      QueryImpl.mk_apply, StateT.run_mk, OptionT.run_mk, LawfulMonad.bind_pure_comp]
    change (dropAborted (keepState codec world) (dropState codec world) <$>
        ((fun r => (r.1.1.1, r.1.1.2, r.2, s.2.2 ++ r.1.2)) <$>
          (simulateQ impl'
            (simulateQ (wrapperSourceRoute codec) ((totalImpl codec q).run s.1)).withQueryLog).run
            s.2.1)) =ᵈ
      (fun r => r.1.1.map fun v => (v.1, v.2, r.2, s.2.2 ++ r.1.2)) <$>
        (simulateQ impl' program.withQueryLog).run s.2.1
    rw [hprog, withQueryLog_bind, Functor.map_map]
    simp only [simulateQ_bind, StateT.run_bind, _root_.map_bind]
    rw [← LawfulMonad.bind_pure_comp]
    refine EvalDistEq.bind_right _ fun r => ?_
    rcases r with ⟨⟨v, pLog⟩, cache⟩
    cases v with
    | none =>
      simp only [finish, withQueryLog_map, simulateQ_map, StateT.run_map, Functor.map_map,
        dropAborted, keepState, Option.map_none]
      exact EvalDistEq.map_const _ _
    | some pair =>
      simp only [finish, withQueryLog_pure, simulateQ_pure,
        StateT.run_pure, LawfulApplicative.map_pure, dropAborted, keepState, dropState,
        Bool.not_false, ite_true, List.append_nil, Option.map_some, Prod.map, id_eq]
      exact EvalDistEq.rfl


private theorem loggedTotal_abort_preserves :
    QueryImpl.PreservesInv
      (loggedTotalImpl (totalHandler codec) (cachedWordSourceImpl codec world sampler))
      (fun s : Total => keepState codec world s = false) := by
  intro q s h z hz
  have ha : s.1.aborted = true := by
    cases ha : s.1.aborted <;> simp_all [keepState]
  obtain ⟨program, hp⟩ : ∃ p : OracleComp (Source codec) ((PublicGame).Range q),
      ((totalHandler codec q).run s.1) = (·, s.1) <$> p := by
    rcases q with n | q | q
    · refine ⟨query (spec := Source codec) (.inl n), ?_⟩
      simp only [totalHandler, QueryImpl.mk_apply, StateT.run_lift, LawfulMonad.bind_pure_comp]
    · refine ⟨query (spec := Source codec) (.inr (.inl q)), ?_⟩
      simp only [totalHandler, QueryImpl.mk_apply, StateT.run_lift, LawfulMonad.bind_pure_comp]
    · refine ⟨simulateQ (wrapperSourceRoute codec) (fallback codec q), ?_⟩
      simp only [totalHandler, totalImpl, QueryImpl.mk_apply, StateT.run_mk, ha, ite_true,
        LawfulMonad.bind_pure_comp, simulateQ_map]
      rfl
  simp only [loggedTotalImpl, QueryImpl.mk_apply, StateT.run_mk, hp, withQueryLog_map,
    simulateQ_map, StateT.run_map, LawfulMonad.bind_pure_comp, Functor.map_map,
    _root_.support_map, Set.mem_image] at hz
  obtain ⟨v, _, rfl⟩ := hz
  exact h

/-- The concrete partial run has exactly the successful outcomes of the tracked total run,
with the true chronological source log, final ambient state, and cached words. An aborted
execution is observed as `none` on both sides. -/
theorem trackedTotalLogged_partial_evalDistEq {β : Type} (p : OracleComp PublicGame β)
    (start : LoggedTrackedState ambient StmtIn δ codec world.State)
    (hstart : start.1.2.aborted = false) :
    (fun z => if z.2.1.2.aborted then none else
        some (z.1, z.2.1.2.wrapper, (z.2.1.1, z.2.1.2.cache), z.2.2)) <$>
      (simulateQ (trackedTotalLoggedImpl codec world sampler) p).run start =ᵈ
    (fun z => z.1.1.map fun v => (v.1, v.2, z.2, start.2 ++ z.1.2)) <$>
      (simulateQ (cachedWordSourceImpl codec world sampler)
        ((simulateQ (partialHandler codec) p).run start.1.2.wrapper).run.withQueryLog).run
          (start.1.1, start.1.2.cache) := by
  have h := (trackedTotalLogged_source_evalDistEq codec world sampler p start).symm.map
    (dropAborted (keepState codec world) (dropState codec world))
  have hr := dropAborted_simulateQ_evalDistEq
    (loggedTotalImpl (totalHandler codec) (cachedWordSourceImpl codec world sampler))
    (loggedPartialImpl (partialHandler codec) (cachedWordSourceImpl codec world sampler))
    (keepState codec world) (dropState codec world)
    (loggedTotal_abort_preserves codec world sampler)
    (totalHandler_partialHandler_source_step codec world sampler) p
    (projectLoggedTracked codec start) (by simp [keepState, projectLoggedTracked, hstart])
  rw [loggedTotalImpl_run, loggedPartialImpl_run] at hr
  have flip {A : Type} (b : Bool) (x y : A) :
      (if !b then x else y) = (if b then y else x) := by cases b <;> rfl
  have hkeep :
      (fun z : β × LoggedTrackedState ambient StmtIn δ codec world.State =>
        dropAborted (keepState codec world) (dropState codec world)
          (Prod.map id (projectLoggedTracked codec) z)) =
      (fun z => if z.2.1.2.aborted then none else
        some (z.1, z.2.1.2.wrapper, (z.2.1.1, z.2.1.2.cache), z.2.2)) := by
    funext z
    exact flip z.2.1.2.aborted _ _
  have he := h.trans hr
  simp only [Functor.map_map, hkeep] at he
  exact he

/-- Project away the program's own log on the tracked side. The successful outcomes
retain the wrapper's actual source log and both final states. -/
theorem trackedTotalLogged_withQueryLog_partial_evalDistEq {β : Type}
    (p : OracleComp PublicGame β) (start : LoggedTrackedState ambient StmtIn δ codec world.State)
    (hstart : start.1.2.aborted = false) :
    (fun z => if z.2.1.2.aborted then none else some
        (z.1.1, z.2.1.2.wrapper, (z.2.1.1, z.2.1.2.cache), z.2.2)) <$>
      (simulateQ (trackedTotalLoggedImpl codec world sampler) p.withQueryLog).run start =ᵈ
    (fun z => z.1.1.map fun v => (v.1, v.2, z.2, start.2 ++ z.1.2)) <$>
      (simulateQ (cachedWordSourceImpl codec world sampler)
        ((simulateQ (partialHandler codec) p).run start.1.2.wrapper).run.withQueryLog).run
          (start.1.1, start.1.2.cache) := by
  let drop : Option ((β × QueryLog PublicGame) × Partial) → Option (β × Partial) :=
    Option.map fun v => (v.1.1, v.2)
  have h := (trackedTotalLogged_partial_evalDistEq codec world sampler
    p.withQueryLog start hstart).map drop
  simp only [Functor.map_map] at h
  have hlog : Prod.fst <$> p.withQueryLog = p := loggingOracle.fst_map_run_simulateQ p
  have hp := congrArg (fun q : OracleComp PublicGame β =>
    ((simulateQ (partialHandler (δ := δ) codec) q).run start.1.2.wrapper).run) hlog
  simp only [simulateQ_map, StateT.run_map, OptionT.run_map] at hp
  rw [← hp, withQueryLog_map, simulateQ_map, StateT.run_map, Functor.map_map]
  convert h using 2
  · funext z
    change (if z.2.1.2.aborted then none else some _) =
      drop (if z.2.1.2.aborted then none else some _)
    by_cases hAbort : z.2.1.2.aborted = true <;> simp [drop, hAbort]
  · funext z
    rcases z with ⟨⟨result, log⟩, state⟩
    cases result <;> rfl

end Wrapper
end Interactive.DuplexSponge.D2SQuery
