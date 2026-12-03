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

* `runGame_bind` runs the continuation of a game from the first stage's result and state. A
  stage is `simulateQ oracle.impl program`, so `simulateQ_bind` splits it into two stages that
  share the oracle state.
* `simulateQ_simulateQ_prefixQueries` and `simulateQ_simulateQ_suffixQueries` identify a routed
  stage with its standalone run when the ambient oracle and the stateless challenge handler form
  a product.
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

/-- Run the continuation of a game from the result and state returned by its first step. -/
theorem runGame_bind (oracle : StatefulOracle unifSpec spec)
    (first : StateT oracle.State ProbComp α) (next : α → StateT oracle.State ProbComp β) :
    oracle.runGame (first >>= next) =
      ((oracle.init >>= first.run) >>= fun x => (next x.1).run' x.2) := by
  simp only [StatefulOracle.runGame, StateT.run'_eq, StateT.run_bind, _root_.map_bind, bind_assoc]

/-- Project the result from a stage run that also returns its final oracle state. -/
theorem experiment_eq_map_run (oracle : StatefulOracle unifSpec spec)
    (program : OracleComp spec α) :
    experiment oracle program =
      Prod.fst <$> (oracle.init >>= (simulateQ oracle.impl program).run) := by
  simp only [experiment, StatefulOracle.runGame, StateT.run'_eq, _root_.map_bind]

/-- A stage starting at a product state with a stateless second component is the experiment
whose ambient oracle starts at the first component. -/
theorem run'_simulateQ_prod_ofStateless (world : StatefulOracle unifSpec spec)
    (ch : QueryImpl other ProbComp) (program : OracleComp (spec + other) α)
    (state : (world.prod (.ofStateless ch)).State) :
    (simulateQ (world.prod (.ofStateless ch)).impl program).run' state =
      experiment (({ world with init := pure state.1 }).prod (.ofStateless ch)) program := by
  rcases state with ⟨state, ⟨⟩⟩
  simp only [experiment, StatefulOracle.runGame, LawfulMonad.pure_bind]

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

/-- Under `world` and the stateless challenge handler `ch`, answering a query through
`prefixQueries` equals answering it under `world` and the restricted handler
`prefixDraw l s₁ s₂ ch`. -/
theorem simulateQ_prefixQueries (world : StatefulOracle unifSpec ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp)
    (t : (ambient + challengeSpec l s₁).Domain) :
    simulateQ (world.prod (.ofStateless ch)).impl (prefixQueries l s₁ s₂ t) =
      (world.prod (.ofStateless ⟨prefixDraw l s₁ s₂ ch⟩)).impl t := by
  rcases t with q | c
  · simp only [prefixQueries, QueryImpl.add_apply_inl,
      QueryImpl.restrictLeft, QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [prefixQueries, QueryImpl.add_apply_inr]
    refine (prefixDraw_comp l (m := OracleComp (ambient + challengeSpec l (s₁.append s₂)))
      (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => simulateQ (world.prod (.ofStateless ch)).impl x) s₁ s₂
      (fun q => (QueryImpl.id' (ambient + challengeSpec l (s₁.append s₂))).restrictRight q)
      c).symm.trans ?_
    simp only [QueryImpl.restrictRight, QueryImpl.id'_apply, simulateQ_spec_query]
    exact prefixDraw_comp l (m := ProbComp) (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => StateT.mk fun (s, u) =>
        Prod.map id (s, ·) <$> (liftM x : StateT PUnit ProbComp _).run u) s₁ s₂ ch c

/-- Under `world` and the stateless challenge handler `ch`, answering a query through
`suffixQueries` equals answering it under `world` and the restricted handler
`suffixDraw l s₁ s₂ ch p`. -/
theorem simulateQ_suffixQueries (world : StatefulOracle unifSpec ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp) (p : Path s₁)
    (t : (ambient + challengeSpec l (s₂ p)).Domain) :
    simulateQ (world.prod (.ofStateless ch)).impl (suffixQueries l s₁ s₂ p t) =
      (world.prod (.ofStateless ⟨suffixDraw l s₁ s₂ ch p⟩)).impl t := by
  rcases t with q | c
  · simp only [suffixQueries, QueryImpl.add_apply_inl,
      QueryImpl.restrictLeft, QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [suffixQueries, QueryImpl.add_apply_inr]
    refine (suffixDraw_comp l (m := OracleComp (ambient + challengeSpec l (s₁.append s₂)))
      (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => simulateQ (world.prod (.ofStateless ch)).impl x) s₁ s₂
      (fun q => (QueryImpl.id' (ambient + challengeSpec l (s₁.append s₂))).restrictRight q)
      p c).symm.trans ?_
    simp only [QueryImpl.restrictRight, QueryImpl.id'_apply, simulateQ_spec_query]
    exact suffixDraw_comp l (m := ProbComp) (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => StateT.mk fun (s, u) =>
        Prod.map id (s, ·) <$> (liftM x : StateT PUnit ProbComp _).run u) s₁ s₂ ch p c

/-- Running a prefix program through `prefixQueries` under `world` and the challenge handler
`ch` equals running it directly under `world` and the restricted handler
`prefixDraw l s₁ s₂ ch`. -/
theorem simulateQ_simulateQ_prefixQueries (world : StatefulOracle unifSpec ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp)
    (program : OracleComp (ambient + challengeSpec l s₁) α) :
    simulateQ (world.prod (.ofStateless ch)).impl (simulateQ (prefixQueries l s₁ s₂) program) =
      simulateQ (world.prod (.ofStateless ⟨prefixDraw l s₁ s₂ ch⟩)).impl program :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply (simulateQ_prefixQueries world ch) program

/-- Running a suffix program through `suffixQueries` under `world` and the challenge handler
`ch` equals running it directly under `world` and the restricted handler
`suffixDraw l s₁ s₂ ch p`. -/
theorem simulateQ_simulateQ_suffixQueries (world : StatefulOracle unifSpec ambient)
    (ch : QueryImpl (challengeSpec l (s₁.append s₂)) ProbComp) (p : Path s₁)
    (program : OracleComp (ambient + challengeSpec l (s₂ p)) α) :
    simulateQ (world.prod (.ofStateless ch)).impl (simulateQ (suffixQueries l s₁ s₂ p) program) =
      simulateQ (world.prod (.ofStateless ⟨suffixDraw l s₁ s₂ ch p⟩)).impl program :=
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
