/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
public import ArkLib.Interactive.Security.Model

/-!
# Splitting a security experiment at the append boundary

The composition theorems for soundness and completeness both cut a run of an appended protocol
at the boundary between the prefix and the suffix, and compare each half with a standalone run.
This file holds the tools they share.

## Main definitions

* `experimentWithState`: run a program in the experiment and keep the ambient state it ends in.
* `experimentResume`: run a program in the experiment from a given ambient state.
* `prefixQueries l s₁ s₂`, `suffixQueries l s₁ s₂ p`: answer the queries of a standalone run of
  the prefix `s₁`, or of the suffix `s₂ p`, through the query interface of the appended protocol.
  Ambient queries pass through, and challenge queries go to the matching challenge node of the
  appended protocol (`prefixDraw`, `suffixDraw`).

## Main statements

* `experiment_bind`: the experiment of `first >>= next` runs `first`, keeps its ambient state,
  and resumes `next` from that state.
* `experimentWithState_simulateQ`, `experimentResume_simulateQ`: rewriting a program's queries
  does not change its experiment when the rewritten queries mean the same.
* `simulateQ_prefixQueries`, `simulateQ_suffixQueries`: under the appended experiment, the
  routed queries mean the restricted challenge draws. With the two previous lemmas, a standalone
  prefix or suffix run routed into the appended protocol has the law of the standalone run.
* `simulateQ_inl_eq_liftComp`: routing ambient queries to the left summand is `liftComp`.

## Implementation notes

The query routing is stated for any lens `l`, so `plainSig` and `oracleSig` protocols share it.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM OracleComp

/-! ## The experiment split at a bind -/

section experiment

variable {ι κ σ α β : Type} {ambient : OracleSpec ι} {chal : OracleSpec κ}

/-- Run a program in the experiment and keep the ambient state it ends in. -/
def experimentWithState (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challengeQueryImpl : QueryImpl chal ProbComp) (program : OracleComp (ambient + chal) α) :
    ProbComp (α × σ) := do
  (simulateQ (QueryImpl.addLift impl challengeQueryImpl :
    QueryImpl (ambient + chal) (StateT σ ProbComp)) program).run (← init)

/-- Resume a program in the experiment from a given ambient state. -/
def experimentResume (impl : QueryImpl ambient (StateT σ ProbComp))
    (challengeQueryImpl : QueryImpl chal ProbComp) (state : σ)
    (program : OracleComp (ambient + chal) β) : ProbComp β :=
  (simulateQ (QueryImpl.addLift impl challengeQueryImpl :
    QueryImpl (ambient + chal) (StateT σ ProbComp)) program).run' state

/-- The experiment of `first >>= next` runs `first`, keeps its result and ambient state, and
resumes `next` from that state. -/
theorem experiment_bind (init : ProbComp σ) (impl : QueryImpl ambient (StateT σ ProbComp))
    (challengeQueryImpl : QueryImpl chal ProbComp) (first : OracleComp (ambient + chal) α)
    (next : α → OracleComp (ambient + chal) β) :
    experiment init impl challengeQueryImpl (first >>= next) =
      experimentWithState init impl challengeQueryImpl first >>= fun b =>
        experimentResume impl challengeQueryImpl b.2 (next b.1) := by
  simp only [experiment, experimentWithState, experimentResume, simulateQ_bind,
    StateT.run'_eq, StateT.run_bind, bind_assoc, _root_.map_bind]

end experiment

/-! ## Rewriting the queries of a program -/

section transfer

variable {ι σ : Type} {ambient : OracleSpec ι}
  {κ κ₁ : Type} {chal : OracleSpec κ} {chal₁ : OracleSpec κ₁} {α : Type}

/-- An experiment over a program whose queries are rewritten keeps its law when the rewritten
queries mean the same in both experiments. -/
theorem experimentWithState_simulateQ (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp)) (ch : QueryImpl chal ProbComp)
    (ch₁ : QueryImpl chal₁ ProbComp) (G : QueryImpl (ambient + chal₁) (OracleComp (ambient + chal)))
    (hG : ∀ t, simulateQ (QueryImpl.addLift impl ch : QueryImpl _ (StateT σ ProbComp)) (G t) =
      (QueryImpl.addLift impl ch₁ : QueryImpl _ (StateT σ ProbComp)) t)
    (x : OracleComp (ambient + chal₁) α) :
    experimentWithState init impl ch (simulateQ G x) = experimentWithState init impl ch₁ x := by
  simp only [experimentWithState, QueryImpl.simulateQ_simulateQ_eq_of_apply hG]

/-- Resuming a program whose queries are rewritten from a state is the experiment started in
that state, when the rewritten queries mean the same in both experiments. -/
theorem experimentResume_simulateQ
    (impl : QueryImpl ambient (StateT σ ProbComp)) (ch : QueryImpl chal ProbComp)
    (ch₁ : QueryImpl chal₁ ProbComp) (G : QueryImpl (ambient + chal₁) (OracleComp (ambient + chal)))
    (hG : ∀ t, simulateQ (QueryImpl.addLift impl ch : QueryImpl _ (StateT σ ProbComp)) (G t) =
      (QueryImpl.addLift impl ch₁ : QueryImpl _ (StateT σ ProbComp)) t)
    (state : σ) (x : OracleComp (ambient + chal₁) α) :
    experimentResume impl ch state (simulateQ G x) = experiment (pure state) impl ch₁ x := by
  simp only [experimentResume, experiment, QueryImpl.simulateQ_simulateQ_eq_of_apply hG]
  exact (LawfulMonad.pure_bind _ _).symm

end transfer

/-! ## Routing standalone queries into an appended protocol -/

section routing

variable {ι σ : Type} {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}

/-- Answer the queries of a standalone run of the prefix `s₁` through the query interface of the
appended protocol. -/
def prefixQueries (l : PFunctor.Lens P rolePoly0) (s₁ : FreeM P Unit)
    (s₂ : Path s₁ → FreeM P Unit) :
    QueryImpl (ambient + challengeSpec l s₁)
      (OracleComp (ambient + challengeSpec l (s₁.append s₂))) :=
  (((QueryImpl.id' (ambient + challengeSpec l (s₁.append s₂))).restrictLeft) :
    QueryImpl ambient (OracleComp (ambient + challengeSpec l (s₁.append s₂)))) +
  QueryImpl.mk (prefixDraw (m := OracleComp (ambient + challengeSpec l (s₁.append s₂)))
    l s₁ s₂ ((QueryImpl.id' (ambient + challengeSpec l (s₁.append s₂))).restrictRight))

/-- Answer the queries of a standalone run of the suffix `s₂ p` through the query interface of
the appended protocol. -/
def suffixQueries (l : PFunctor.Lens P rolePoly0) (s₁ : FreeM P Unit)
    (s₂ : Path s₁ → FreeM P Unit) (p : Path s₁) :
    QueryImpl (ambient + challengeSpec l (s₂ p))
      (OracleComp (ambient + challengeSpec l (s₁.append s₂))) :=
  (((QueryImpl.id' (ambient + challengeSpec l (s₁.append s₂))).restrictLeft) :
    QueryImpl ambient (OracleComp (ambient + challengeSpec l (s₁.append s₂)))) +
  QueryImpl.mk (suffixDraw (m := OracleComp (ambient + challengeSpec l (s₁.append s₂)))
    l s₁ s₂ ((QueryImpl.id' (ambient + challengeSpec l (s₁.append s₂))).restrictRight) p)

variable {l : PFunctor.Lens P rolePoly0} {s₁ : FreeM P Unit} {s₂ : Path s₁ → FreeM P Unit}

/-- The prefix queries of the appended interface mean the restricted challenge draws. -/
theorem simulateQ_prefixQueries (impl : QueryImpl ambient (StateT σ ProbComp))
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp)
    (t : (ambient + challengeSpec l s₁).Domain) :
    simulateQ (QueryImpl.addLift impl ch : QueryImpl _ (StateT σ ProbComp))
      (prefixQueries l s₁ s₂ t) =
      (QueryImpl.addLift impl ⟨prefixDraw l s₁ s₂ ch⟩ :
        QueryImpl _ (StateT σ ProbComp)) t := by
  rcases t with q | c
  · simp only [prefixQueries, QueryImpl.add_apply_inl, QueryImpl.restrictLeft,
      QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [prefixQueries, QueryImpl.add_apply_inr]
    rw [← prefixDraw_comp l (m' := StateT σ ProbComp)
      (fun x => simulateQ (QueryImpl.addLift impl ch : QueryImpl _ (StateT σ ProbComp)) x)]
    simp only [QueryImpl.restrictRight, QueryImpl.id'_apply, simulateQ_spec_query,
      QueryImpl.addLift_def, QueryImpl.add_apply_inr,
      QueryImpl.liftTarget_apply]
    exact prefixDraw_comp l (fun x => liftM x) s₁ s₂ ch c

/-- The suffix queries of the appended interface mean the restricted challenge draws. -/
theorem simulateQ_suffixQueries (impl : QueryImpl ambient (StateT σ ProbComp))
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp) (p : Path s₁)
    (t : (ambient + challengeSpec l (s₂ p)).Domain) :
    simulateQ (QueryImpl.addLift impl ch : QueryImpl _ (StateT σ ProbComp))
      (suffixQueries l s₁ s₂ p t) =
      (QueryImpl.addLift impl ⟨suffixDraw l s₁ s₂ ch p⟩ :
        QueryImpl _ (StateT σ ProbComp)) t := by
  rcases t with q | c
  · simp only [suffixQueries, QueryImpl.add_apply_inl, QueryImpl.restrictLeft,
      QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [suffixQueries, QueryImpl.add_apply_inr]
    rw [← suffixDraw_comp l (m' := StateT σ ProbComp)
      (fun x => simulateQ (QueryImpl.addLift impl ch : QueryImpl _ (StateT σ ProbComp)) x)]
    simp only [QueryImpl.restrictRight, QueryImpl.id'_apply, simulateQ_spec_query,
      QueryImpl.addLift_def, QueryImpl.add_apply_inr,
      QueryImpl.liftTarget_apply]
    exact suffixDraw_comp l (fun x => liftM x) s₁ s₂ ch p c

/-- Sending ambient queries to the left summand is `liftComp`. This is `liftComp_def` with the
lift written as a query to the left summand, the form that unfolding `prefixQueries` and
`suffixQueries` produces. -/
theorem simulateQ_inl_eq_liftComp {κ : Type} {chal : OracleSpec κ} {α : Type}
    (x : OracleComp ambient α) :
    simulateQ (⟨fun q => liftM ((ambient + chal).query (.inl q))⟩ :
      QueryImpl ambient (OracleComp (ambient + chal))) x = liftComp x (ambient + chal) := rfl

end routing

end Interactive
