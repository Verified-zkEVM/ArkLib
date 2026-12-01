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
Both stages use the slot order coins, world, then challenges. The verifier's oracle embedding
uses the world slot. This file holds the tools the two proofs share.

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

open PFunctor FreeM OracleComp OracleSpec

/-! ## The experiment split at a bind -/

section stages

variable {ι κ α β : Type} {spec : OracleSpec ι} {other : OracleSpec κ}

/-- Draw the oracle's initial state and return both the stage result and its final state. -/
def experimentWithState (oracle : StatefulOracle spec) (program : OracleComp (unifSpec + spec) α) :
    ProbComp (α × oracle.State) :=
  oracle.init >>= (oracle.runStage program).run

/-- Run a stage from a specified oracle state and return its result. -/
def experimentResume (oracle : StatefulOracle spec) (state : oracle.State)
    (program : OracleComp (unifSpec + spec) α) : ProbComp α :=
  (oracle.runStage program).run' state

/-- Routing queries preserves the result and final state of the initialized experiment. -/
theorem experimentWithState_simulateQ (oracle : StatefulOracle spec)
    (routing : QueryImpl other (OracleComp spec)) (program : OracleComp (unifSpec + other) α) :
    experimentWithState oracle (simulateQ routing.routeWithCoins program) =
      experimentWithState (oracle.route routing) program := by
  simp only [experimentWithState, StatefulOracle.runStage_simulateQ]
  rfl

/-- Resuming a routed program gives the same result as starting its routed oracle at that state. -/
theorem experimentResume_simulateQ (oracle : StatefulOracle spec)
    (routing : QueryImpl other (OracleComp spec)) (state : oracle.State)
    (program : OracleComp (unifSpec + other) α) :
    experimentResume oracle state (simulateQ routing.routeWithCoins program) =
      experiment { oracle.route routing with init := pure state } program := by
  simp only [experimentResume, StatefulOracle.runStage_simulateQ, experiment,
    StatefulOracle.runGame]
  rfl

/-- Running two programs in sequence carries the oracle state from the first to the second. -/
theorem experiment_bind (oracle : StatefulOracle spec) (first : OracleComp (unifSpec + spec) α)
    (next : α → OracleComp (unifSpec + spec) β) :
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
    (program : OracleComp (unifSpec + spec) α) :
    experiment oracle program = Prod.fst <$> (oracle.init >>= (oracle.runStage program).run) := by
  simp only [experiment, runGame, StateT.run'_eq, _root_.map_bind]

/-- Run a mapped stage from a given state and map its result. -/
theorem StatefulOracle.runStage_map (oracle : StatefulOracle spec) (f : α → β)
    (program : OracleComp (unifSpec + spec) α) (state : oracle.State) :
    (oracle.runStage (f <$> program)).run' state = f <$> (oracle.runStage program).run' state := by
  simp only [runStage, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map]

/-- A stage followed by a pure return maps the result of that stage. -/
theorem StatefulOracle.runStage_bind_pure (oracle : StatefulOracle spec) (f : α → β)
    (program : OracleComp (unifSpec + spec) α) (state : oracle.State) :
    (oracle.runStage (program >>= fun x => pure (f x))).run' state =
      f <$> (oracle.runStage program).run' state := by
  rw [show (program >>= fun x => pure (f x)) = f <$> program from
    (map_eq_bind_pure_comp _ f program).symm]
  exact oracle.runStage_map f program state

/-- A stage starting at a product state with a stateless second component is the experiment
whose ambient oracle starts at the first component. -/
theorem StatefulOracle.runStage_prod_ofStateless (world : StatefulOracle spec)
    (ch : QueryImpl other ProbComp) (program : OracleComp (unifSpec + (spec + other)) α)
    (state : (world.prod (.ofStateless ch)).State) :
    ((world.prod (.ofStateless ch)).runStage program).run' state =
      experiment (({ world with init := pure state.1 }).prod (.ofStateless ch)) program := by
  rcases state with ⟨state, ⟨⟩⟩
  simp only [experiment, runGame, prod, ofStateless, LawfulMonad.pure_bind]
  rfl

/-- Present the private coin handler in the leading slot of an ordinary oracle interface. -/
@[reducible]
def StatefulOracle.withCoins (oracle : StatefulOracle spec) : StatefulOracle (unifSpec + spec) where
  State := oracle.State
  init := oracle.init
  impl := (QueryImpl.id' unifSpec).liftTarget (StateT oracle.State ProbComp) + oracle.impl

/-- Reassociating the three program slots commutes with combining the coin and world handlers. -/
theorem StatefulOracle.runStage_reassocRight (world : StatefulOracle spec)
    (answers : QueryImpl other ProbComp) (program : OracleComp ((unifSpec + spec) + other) α) :
    (world.prod (.ofStateless answers)).runStage
      (simulateQ QueryImpl.reassocRight program) =
    (world.withCoins.prod (.ofStateless answers)).runStage (liftComp program _) := by
  rw [runStage_liftComp, runStage]
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro ((coin | query) | challenge)
  · simp only [QueryImpl.reassocRight, QueryImpl.mk_apply, simulateQ_spec_query]
    apply StateT.ext
    rintro ⟨s, u⟩
    change (liftM (QueryImpl.id' unifSpec coin) :
      StateT (world.State × PUnit) ProbComp _).run (s, u) = _
    simp [StatefulOracle.withCoins, StatefulOracle.prod, QueryImpl.parallelStateT,
      Functor.map_map]
    rfl
  · simp only [QueryImpl.reassocRight, QueryImpl.mk_apply, simulateQ_spec_query]
    rfl
  · simp only [QueryImpl.reassocRight, QueryImpl.mk_apply, simulateQ_spec_query]
    rfl

/-- Experiments agree when a program reassociates coins, world and challenge queries. -/
theorem experiment_reassocRight (world : StatefulOracle spec)
    (answers : QueryImpl other ProbComp) (program : OracleComp ((unifSpec + spec) + other) α) :
    experiment (world.prod (.ofStateless answers)) (simulateQ QueryImpl.reassocRight program) =
    experiment (world.withCoins.prod (.ofStateless answers)) (liftComp program _) := by
  rw [experiment, StatefulOracle.runStage_reassocRight]
  rfl

/-- If both oracle handlers are stateless, an experiment interprets all three slots directly
after sampling the initial state. -/
theorem experiment_stateless_withCoins {σ : Type} (init : ProbComp σ)
    (g : QueryImpl spec ProbComp) (ch : QueryImpl other ProbComp)
    (x : OracleComp (unifSpec + (spec + other)) α) :
    experiment ((StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless ch)) x =
      (init >>= fun _ => simulateQ (QueryImpl.id' unifSpec + (g + ch)) x) := by
  let impl := QueryImpl.id' unifSpec + (g + ch)
  let world := (StatefulOracle.mk σ init (g.liftTarget _)).prod (.ofStateless ch)
  have heq : world.runStage x = simulateQ (impl.liftTarget (StateT (σ × PUnit) ProbComp)) x := by
    unfold StatefulOracle.runStage
    congr 1
    ext q state
    rcases state with ⟨st, ⟨⟩⟩
    rcases q with q | q | q
    · rfl
    all_goals simp [world, impl, StatefulOracle.prod, StatefulOracle.ofStateless,
      QueryImpl.parallelStateT, QueryImpl.liftTarget, Functor.map_map]
    all_goals rfl
  change world.runGame (world.runStage x) = _
  rw [heq, simulateQ_liftTarget]
  simp [StatefulOracle.runGame, world, impl, StatefulOracle.prod, StatefulOracle.ofStateless]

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
    (world.prod (.ofStateless ch)).runStage (liftComp (prefixQueries l s₁ s₂ t) _) =
      (world.prod (.ofStateless ⟨prefixDraw l s₁ s₂ ch⟩)).impl t := by
  rcases t with q | c
  · simp only [StatefulOracle.runStage_liftComp, prefixQueries, QueryImpl.add_apply_inl,
      QueryImpl.restrictLeft, QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [StatefulOracle.runStage_liftComp, prefixQueries, QueryImpl.add_apply_inr]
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
    (world.prod (.ofStateless ch)).runStage (liftComp (suffixQueries l s₁ s₂ p t) _) =
      (world.prod (.ofStateless ⟨suffixDraw l s₁ s₂ ch p⟩)).impl t := by
  rcases t with q | c
  · simp only [StatefulOracle.runStage_liftComp, suffixQueries, QueryImpl.add_apply_inl,
      QueryImpl.restrictLeft, QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [StatefulOracle.runStage_liftComp, suffixQueries, QueryImpl.add_apply_inr]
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
    (world.prod (.ofStateless ch)).runStage
        (liftComp (simulateQ (prefixQueries l s₁ s₂) program) _) =
      (world.prod (.ofStateless ⟨prefixDraw l s₁ s₂ ch⟩)).runStage (liftComp program _) := by
  simp only [StatefulOracle.runStage_liftComp]
  exact QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => by
    simpa only [StatefulOracle.runStage_liftComp] using simulateQ_prefixQueries world ch q) program

/-- The suffix stage under the appended oracle runs with the restricted challenge draws. -/
theorem runStage_suffixQueries (world : StatefulOracle ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp) (p : Path s₁)
    (program : OracleComp (ambient + challengeSpec l (s₂ p)) α) :
    (world.prod (.ofStateless ch)).runStage
        (liftComp (simulateQ (suffixQueries l s₁ s₂ p) program) _) =
      (world.prod (.ofStateless ⟨suffixDraw l s₁ s₂ ch p⟩)).runStage (liftComp program _) := by
  simp only [StatefulOracle.runStage_liftComp]
  exact QueryImpl.simulateQ_simulateQ_eq_of_apply (fun q => by
    simpa only [StatefulOracle.runStage_liftComp] using simulateQ_suffixQueries world ch p q)
    program

/-- Route private coins and world queries unchanged and use `draw` for each stage challenge. -/
def stageQueries {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + (ambient + full)))) :
    QueryImpl (unifSpec + (ambient + ch)) (OracleComp (unifSpec + (ambient + full))) :=
  QueryImpl.ofLift unifSpec (OracleComp (unifSpec + (ambient + full))) +
    (QueryImpl.verifierWithCoins (ambient := ambient) (chal := full) + draw)

/-- Routing a stage preserves the two interfaces accessible to the prover. -/
theorem stageQueries_prover {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + (ambient + full)))) :
    (⟨fun q => simulateQ (stageQueries draw) (QueryImpl.proverWithCoins q)⟩ :
      QueryImpl (unifSpec + ambient) _) = QueryImpl.proverWithCoins := by
  ext q
  rcases q with q | q
  · exact simulateQ_spec_query (stageQueries draw) (.inl q)
  · exact simulateQ_spec_query (stageQueries draw) (.inr (.inl q))

/-- Routing a stage uses its prescribed challenge handler. -/
theorem stageQueries_challenge {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + (ambient + full)))) (c : κ) :
    simulateQ (stageQueries draw) (QueryImpl.challengeWithCoins c) = draw c :=
  simulateQ_spec_query (stageQueries draw) (.inr (.inr c))

/-- A verifier's world queries are independent of the challenge routing. -/
theorem stageQueries_verifier {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + (ambient + full)))) (x : OracleComp ambient α) :
    simulateQ (stageQueries draw) (simulateQ QueryImpl.verifierWithCoins x) =
      simulateQ QueryImpl.verifierWithCoins x :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply
    (fun q => simulateQ_spec_query (stageQueries draw) (.inr (.inl q))) x

/-- Run the prefix with private coins and the restricted challenge draws. -/
theorem runStage_prefixWithCoins (world : StatefulOracle ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp)
    (program : OracleComp (unifSpec + (ambient + challengeSpec l s₁)) α) :
    (world.prod (.ofStateless ch)).runStage
        (simulateQ (stageQueries ⟨prefixDraw l s₁ s₂ QueryImpl.challengeWithCoins⟩) program) =
      (world.prod (.ofStateless ⟨prefixDraw l s₁ s₂ ch⟩)).runStage program := by
  unfold StatefulOracle.runStage
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (coin | worldQuery | c)
  · exact simulateQ_spec_query (spec := unifSpec + (ambient + challengeSpec l (s₁.append s₂)))
      _ (.inl coin)
  · exact simulateQ_spec_query (spec := unifSpec + (ambient + challengeSpec l (s₁.append s₂)))
      _ (.inr (.inl worldQuery))
  · have h := simulateQ_prefixQueries (l := l) (s₁ := s₁) (s₂ := s₂) world ch (.inr c)
    change (world.prod (.ofStateless ch)).runStage
      (prefixDraw l s₁ s₂ QueryImpl.challengeWithCoins c) = _
    refine Eq.trans ?_ h
    apply congrArg (world.prod (.ofStateless ch)).runStage
    exact prefixDraw_comp l (m := OracleComp (ambient + challengeSpec l (s₁.append s₂)))
      (fun x => liftComp x (unifSpec + (ambient + challengeSpec l (s₁.append s₂)))) s₁ s₂
      (QueryImpl.id' (ambient + challengeSpec l (s₁.append s₂))).restrictRight c

/-- Run the suffix with private coins and the restricted challenge draws. -/
theorem runStage_suffixWithCoins (world : StatefulOracle ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp) (p : Path s₁)
    (program : OracleComp (unifSpec + (ambient + challengeSpec l (s₂ p))) α) :
    (world.prod (.ofStateless ch)).runStage
        (simulateQ (stageQueries ⟨suffixDraw l s₁ s₂ QueryImpl.challengeWithCoins p⟩) program) =
      (world.prod (.ofStateless ⟨suffixDraw l s₁ s₂ ch p⟩)).runStage program := by
  unfold StatefulOracle.runStage
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (coin | worldQuery | c)
  · exact simulateQ_spec_query (spec := unifSpec + (ambient + challengeSpec l (s₁.append s₂)))
      _ (.inl coin)
  · exact simulateQ_spec_query (spec := unifSpec + (ambient + challengeSpec l (s₁.append s₂)))
      _ (.inr (.inl worldQuery))
  · have h := simulateQ_suffixQueries (l := l) (s₁ := s₁) (s₂ := s₂) world ch p (.inr c)
    change (world.prod (.ofStateless ch)).runStage
      (suffixDraw l s₁ s₂ QueryImpl.challengeWithCoins p c) = _
    refine Eq.trans ?_ h
    apply congrArg (world.prod (.ofStateless ch)).runStage
    exact suffixDraw_comp l (m := OracleComp (ambient + challengeSpec l (s₁.append s₂)))
      (fun x => liftComp x (unifSpec + (ambient + challengeSpec l (s₁.append s₂)))) s₁ s₂
      (QueryImpl.id' (ambient + challengeSpec l (s₁.append s₂))).restrictRight p c

/-- Sending ambient queries to the left summand is `liftComp`. This is `liftComp_def` with the
lift written as a query to the left summand, the form that unfolding `prefixQueries` and
`suffixQueries` produces. -/
theorem simulateQ_inl_eq_liftComp {κ : Type} {chal : OracleSpec κ} {α : Type}
    (x : OracleComp ambient α) :
    simulateQ (⟨fun q => liftM ((ambient + chal).query (.inl q))⟩ :
      QueryImpl ambient (OracleComp (ambient + chal))) x = liftComp x (ambient + chal) := rfl

end routing

end Interactive
