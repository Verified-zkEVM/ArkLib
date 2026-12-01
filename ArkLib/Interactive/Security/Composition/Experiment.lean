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

* `prefixQueries l s₁ s₂`, `suffixQueries l s₁ s₂ p`: answer the queries of a standalone run of
  the prefix `s₁`, or of the suffix `s₂ p`, through the query interface of the appended protocol.
  Ambient queries pass through, and challenge queries go to the matching challenge node of the
  appended protocol (`prefixDraw`, `suffixDraw`).

## Main statements

* `experiment_bind` splits a stage into two stages that share the oracle state.
* `StatefulOracle.runGame_bind` runs the continuation from the first stage's result and state.
* `runStage_prefixQueries` and `runStage_suffixQueries` identify a routed stage with its standalone
  run when the ambient oracle and the stateless challenge handler form a product.
* `simulateQ_inl_eq_liftComp` identifies routing ambient queries to the left summand with
  `liftComp`.

## Implementation notes

The query routing is stated for any lens `l`, so `plainSig` and `oracleSig` protocols share it.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM OracleComp

/-! ## The experiment split at a bind -/

section stages

variable {ι κ α β : Type} {spec : OracleSpec ι} {other : OracleSpec κ}

/-- Draw the oracle's initial state and return both the stage result and its final state. -/
def experimentWithState (oracle : StatefulOracle spec) (program : OracleComp spec α) :
    ProbComp (α × oracle.State) :=
  oracle.init >>= (oracle.runStage program).run

/-- Run a stage from a specified oracle state and return its result. -/
def experimentResume (oracle : StatefulOracle spec) (state : oracle.State)
    (program : OracleComp spec α) : ProbComp α :=
  (oracle.runStage program).run' state

/-- Routing queries preserves the result and final state of the initialized experiment. -/
theorem experimentWithState_simulateQ (oracle : StatefulOracle spec)
    (routing : QueryImpl other (OracleComp spec)) (program : OracleComp other α) :
    experimentWithState oracle (simulateQ routing program) =
      experimentWithState (oracle.route routing) program := by
  simp only [experimentWithState, StatefulOracle.runStage_simulateQ]
  rfl

/-- Resuming a routed program gives the same result as starting its routed oracle at that state. -/
theorem experimentResume_simulateQ (oracle : StatefulOracle spec)
    (routing : QueryImpl other (OracleComp spec)) (state : oracle.State)
    (program : OracleComp other α) :
    experimentResume oracle state (simulateQ routing program) =
      experiment { oracle.route routing with init := pure state } program := by
  simp only [experimentResume, StatefulOracle.runStage_simulateQ, experiment,
    StatefulOracle.runGame]
  rfl

/-- Running two programs in sequence carries the oracle state from the first to the second. -/
theorem experiment_bind (oracle : StatefulOracle spec) (first : OracleComp spec α)
    (next : α → OracleComp spec β) :
    oracle.runStage (first >>= next) =
      (oracle.runStage first >>= fun x => oracle.runStage (next x)) :=
  simulateQ_bind _ _ _

/-- Run the continuation of a game from the result and state returned by its first step. -/
theorem StatefulOracle.runGame_bind (oracle : StatefulOracle spec)
    (first : StateT oracle.State ProbComp α) (next : α → StateT oracle.State ProbComp β) :
    oracle.runGame (first >>= next) =
      ((oracle.init >>= first.run) >>= fun x => (next x.1).run' x.2) := by
  simp only [runGame, StateT.run'_eq, StateT.run_bind, _root_.map_bind, bind_assoc]

/-- Project the result from a stage run that also returns its final oracle state. -/
theorem StatefulOracle.experiment_eq_map_runStage (oracle : StatefulOracle spec)
    (program : OracleComp spec α) :
    experiment oracle program = Prod.fst <$> (oracle.init >>= (oracle.runStage program).run) := by
  simp only [experiment, runGame, StateT.run'_eq, _root_.map_bind]

/-- Run a mapped stage from a given state and map its result. -/
theorem StatefulOracle.runStage_map (oracle : StatefulOracle spec) (f : α → β)
    (program : OracleComp spec α) (state : oracle.State) :
    (oracle.runStage (f <$> program)).run' state = f <$> (oracle.runStage program).run' state := by
  simp only [runStage, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- A stage followed by a pure return maps the result of that stage. -/
theorem StatefulOracle.runStage_bind_pure (oracle : StatefulOracle spec) (f : α → β)
    (program : OracleComp spec α) (state : oracle.State) :
    (oracle.runStage (program >>= fun x => pure (f x))).run' state =
      f <$> (oracle.runStage program).run' state := by
  rw [show (program >>= fun x => pure (f x)) = f <$> program from
    (map_eq_bind_pure_comp _ f program).symm]
  exact oracle.runStage_map f program state

/-- A stage starting at a product state with a stateless second component is the experiment
whose ambient oracle starts at the first component. -/
theorem StatefulOracle.runStage_prod_ofStateless (world : StatefulOracle spec)
    (ch : QueryImpl other ProbComp) (program : OracleComp (spec + other) α)
    (state : (world.prod (.ofStateless ch)).State) :
    ((world.prod (.ofStateless ch)).runStage program).run' state =
      experiment (({ world with init := pure state.1 }).prod (.ofStateless ch)) program := by
  rcases state with ⟨state, ⟨⟩⟩
  simp only [experiment, runGame, prod, ofStateless, LawfulMonad.pure_bind]
  rfl

end stages

/-! ## Routing standalone queries into an appended protocol -/

section routing

variable {ι α : Type} {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}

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
theorem simulateQ_prefixQueries (world : StatefulOracle ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp)
    (t : (ambient + challengeSpec l s₁).Domain) :
    (world.prod (.ofStateless ch)).runStage (prefixQueries l s₁ s₂ t) =
      (world.prod (.ofStateless ⟨prefixDraw l s₁ s₂ ch⟩)).impl t := by
  rcases t with q | c
  · simp only [StatefulOracle.runStage, prefixQueries, QueryImpl.add_apply_inl,
      QueryImpl.restrictLeft, QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [StatefulOracle.runStage, prefixQueries, QueryImpl.add_apply_inr]
    refine (prefixDraw_comp l (m := OracleComp (ambient + challengeSpec l (s₁.append s₂)))
      (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => simulateQ (world.prod (.ofStateless ch)).impl x) s₁ s₂
      (fun q => (QueryImpl.id' (ambient + challengeSpec l (s₁.append s₂))).restrictRight q)
      c).symm.trans ?_
    simp only [QueryImpl.restrictRight, QueryImpl.id'_apply, simulateQ_spec_query]
    exact prefixDraw_comp l (m := ProbComp) (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => StateT.mk fun (s, u) =>
        Prod.map id (s, ·) <$> (liftM x : StateT PUnit ProbComp _).run u) s₁ s₂ ch c

/-- The suffix queries of the appended interface mean the restricted challenge draws. -/
theorem simulateQ_suffixQueries (world : StatefulOracle ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp) (p : Path s₁)
    (t : (ambient + challengeSpec l (s₂ p)).Domain) :
    (world.prod (.ofStateless ch)).runStage (suffixQueries l s₁ s₂ p t) =
      (world.prod (.ofStateless ⟨suffixDraw l s₁ s₂ ch p⟩)).impl t := by
  rcases t with q | c
  · simp only [StatefulOracle.runStage, suffixQueries, QueryImpl.add_apply_inl,
      QueryImpl.restrictLeft, QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [StatefulOracle.runStage, suffixQueries, QueryImpl.add_apply_inr]
    refine (suffixDraw_comp l (m := OracleComp (ambient + challengeSpec l (s₁.append s₂)))
      (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => simulateQ (world.prod (.ofStateless ch)).impl x) s₁ s₂
      (fun q => (QueryImpl.id' (ambient + challengeSpec l (s₁.append s₂))).restrictRight q)
      p c).symm.trans ?_
    simp only [QueryImpl.restrictRight, QueryImpl.id'_apply, simulateQ_spec_query]
    exact suffixDraw_comp l (m := ProbComp) (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => StateT.mk fun (s, u) =>
        Prod.map id (s, ·) <$> (liftM x : StateT PUnit ProbComp _).run u) s₁ s₂ ch p c

/-- The prefix stage under the appended oracle runs with the restricted challenge draws. -/
theorem runStage_prefixQueries (world : StatefulOracle ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp)
    (program : OracleComp (ambient + challengeSpec l s₁) α) :
    (world.prod (.ofStateless ch)).runStage (simulateQ (prefixQueries l s₁ s₂) program) =
      (world.prod (.ofStateless ⟨prefixDraw l s₁ s₂ ch⟩)).runStage program :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (simulateQ_prefixQueries world ch) program

/-- The suffix stage under the appended oracle runs with the restricted challenge draws. -/
theorem runStage_suffixQueries (world : StatefulOracle ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp) (p : Path s₁)
    (program : OracleComp (ambient + challengeSpec l (s₂ p)) α) :
    (world.prod (.ofStateless ch)).runStage (simulateQ (suffixQueries l s₁ s₂ p) program) =
      (world.prod (.ofStateless ⟨suffixDraw l s₁ s₂ ch p⟩)).runStage program :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (simulateQ_suffixQueries world ch p) program

/-- Sending ambient queries to the left summand is `liftComp`. This is `liftComp_def` with the
lift written as a query to the left summand, the form that unfolding `prefixQueries` and
`suffixQueries` produces. -/
theorem simulateQ_inl_eq_liftComp {κ : Type} {chal : OracleSpec κ} {α : Type}
    (x : OracleComp ambient α) :
    simulateQ (⟨fun q => liftM ((ambient + chal).query (.inl q))⟩ :
      QueryImpl ambient (OracleComp (ambient + chal))) x = liftComp x (ambient + chal) := rfl

end routing

end Interactive
