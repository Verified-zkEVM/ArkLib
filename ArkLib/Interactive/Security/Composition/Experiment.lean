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

* `prefixQueries roles protocol₁ protocol₂`, `suffixQueries roles protocol₁ protocol₂ path`: answer
  the queries of a standalone run of the prefix `protocol₁`, or of the suffix `protocol₂ path`,
  through the query interface of the appended protocol. Ambient queries pass through, and challenge
  queries go to the matching challenge node of the appended protocol (`prefixDraw`, `suffixDraw`).
* `coinStageQueries draw`: the same routing for an oracle run, which has only coin and challenge
  slots.

## Main statements

* `runGame_bind` runs the continuation of a game from the first stage's result
  and state. For a stage interpreted by `oracle.withImports.impl`, `simulateQ_bind` expresses
  the stage's bind as successive simulations in the same state transformer.
* `simulateQ_simulateQ_prefixQueries` and `simulateQ_simulateQ_suffixQueries` identify a routed
  stage with its standalone run when the ambient oracle and the stateless challenge handler form
  a product.
* `simulateQ_coinStageQueries_prefixDraw` and `simulateQ_coinStageQueries_suffixDraw` do the same
  for a stateless challenge handler and an oracle run.
* `simulateQ_inl_eq_liftComp` identifies routing ambient queries to the left summand with
  `liftComp`.

## Implementation notes

The query routing is stated for any lens `roles`, so `plainRoles` and `oracleRoles` protocols share
it.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM OracleComp OracleSpec

/-! ## The experiment split at a bind -/

section stages

variable {ι κ α β : Type} {spec : OracleSpec ι} {other : OracleSpec κ}

/-- Run the continuation of a game from the result and state returned by its first step. -/
theorem runGame_bind (oracle : StatefulOracle unifSpec spec)
    (first : StateT oracle.State ProbComp α) (next : α → StateT oracle.State ProbComp β) :
    oracle.runGame (first >>= next) =
      ((oracle.init >>= first.run) >>= fun x => (next x.1).run' x.2) := by
  simp only [StatefulOracle.runGame, StateT.run'_eq, StateT.run_bind, _root_.map_bind, bind_assoc]

/-- A stage starting at a product state with a stateless second component is the experiment
whose ambient oracle starts at the first component. -/
theorem run'_simulateQ_prod_ofStateless (world : StatefulOracle unifSpec spec)
    (ch : QueryImpl other ProbComp) (program : OracleComp (unifSpec + (spec + other)) α)
    (state : (world.prod (.ofStateless ch)).State) :
    (simulateQ (world.prod (.ofStateless ch)).withImports.impl program).run' state =
      (({ world with init := pure state.1 }).prod (.ofStateless ch)).experiment program := by
  rcases state with ⟨state, ⟨⟩⟩
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, StatefulOracle.prod,
    StatefulOracle.ofStateless, StatefulOracle.ofHandler, LawfulMonad.pure_bind]

end stages

/-! ## Routing standalone queries into an appended protocol -/

/-- Routing a lifted coin-free program gives the lift of the routed program. -/
theorem _root_.QueryImpl.simulateQ_routeWithCoins_liftComp {ι κ α : Type} {a : OracleSpec ι}
    {b : OracleSpec κ} (routing : QueryImpl a (OracleComp b)) (program : OracleComp a α) :
    simulateQ routing.routeWithCoins (liftComp program (unifSpec + a)) =
      liftComp (simulateQ routing program) (unifSpec + b) := by
  rw [QueryImpl.routeWithCoins, QueryImpl.simulateQ_add_liftComp_right, simulateQ_liftTarget]
  rfl

section routing

variable {ι α : Type} {ambient : OracleSpec ι} {P : PFunctor.{uA, 0}}

/-- Answer the queries of a standalone run of the prefix `protocol₁` through the query interface of
the appended protocol. -/
def prefixQueries (roles : PFunctor.Lens P rolePoly0) (protocol₁ : FreeM P Unit)
    (protocol₂ : Path protocol₁ → FreeM P Unit) :
    QueryImpl (ambient + challengeSpec roles protocol₁)
      (OracleComp (ambient + challengeSpec roles (protocol₁.append protocol₂))) :=
  (((QueryImpl.id' (ambient + challengeSpec roles (protocol₁.append protocol₂))).restrictLeft) :
    QueryImpl ambient (OracleComp (ambient + challengeSpec roles (protocol₁.append protocol₂)))) +
  QueryImpl.mk (prefixDraw (m := OracleComp (ambient + challengeSpec roles (protocol₁.append
    protocol₂)))
    roles protocol₁ protocol₂ ((QueryImpl.id' (ambient + challengeSpec roles (protocol₁.append
      protocol₂))).restrictRight))

/-- Answer the queries of a standalone run of the suffix `protocol₂ path` through the query
interface of the appended protocol. -/
def suffixQueries (roles : PFunctor.Lens P rolePoly0) (protocol₁ : FreeM P Unit)
    (protocol₂ : Path protocol₁ → FreeM P Unit) (path : Path protocol₁) :
    QueryImpl (ambient + challengeSpec roles (protocol₂ path))
      (OracleComp (ambient + challengeSpec roles (protocol₁.append protocol₂))) :=
  (((QueryImpl.id' (ambient + challengeSpec roles (protocol₁.append protocol₂))).restrictLeft) :
    QueryImpl ambient (OracleComp (ambient + challengeSpec roles (protocol₁.append protocol₂)))) +
  QueryImpl.mk (suffixDraw (m := OracleComp (ambient + challengeSpec roles (protocol₁.append
    protocol₂)))
    roles protocol₁ protocol₂ ((QueryImpl.id' (ambient + challengeSpec roles (protocol₁.append
      protocol₂))).restrictRight) path)

variable {roles : PFunctor.Lens P rolePoly0} {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁
    → FreeM P Unit}

/-- Under `world` and the stateless challenge handler `ch`, answering a query through
`prefixQueries` equals answering it under `world` and the restricted handler
`prefixDraw roles protocol₁ protocol₂ ch`. -/
theorem simulateQ_prefixQueries (world : StatefulOracle unifSpec ambient)
    (ch : QueryImpl (challengeSpec roles (protocol₁.append protocol₂)) ProbComp)
    (t : (ambient + challengeSpec roles protocol₁).Domain) :
    simulateQ (world.prod (.ofStateless ch)).impl (prefixQueries roles protocol₁ protocol₂ t) =
      (world.prod (.ofStateless ⟨prefixDraw roles protocol₁ protocol₂ ch⟩)).impl t := by
  rcases t with q | c
  · simp only [prefixQueries, QueryImpl.add_apply_inl,
      QueryImpl.restrictLeft, QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [prefixQueries, QueryImpl.add_apply_inr]
    refine (prefixDraw_comp roles (m := OracleComp (ambient + challengeSpec roles (protocol₁.append
      protocol₂)))
      (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => simulateQ (world.prod (.ofStateless ch)).impl x) protocol₁ protocol₂
      (fun q => (QueryImpl.id' (ambient + challengeSpec roles (protocol₁.append
        protocol₂))).restrictRight q)
      c).symm.trans ?_
    simp only [QueryImpl.restrictRight, QueryImpl.id'_apply, simulateQ_spec_query]
    exact prefixDraw_comp roles (m := ProbComp) (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => StateT.mk fun (s, u) =>
        Prod.map id (s, ·) <$> (liftM x : StateT PUnit ProbComp _).run u) protocol₁ protocol₂ ch c

/-- Under `world` and the stateless challenge handler `ch`, answering a query through
`suffixQueries` equals answering it under `world` and the restricted handler
`suffixDraw roles protocol₁ protocol₂ ch path`. -/
theorem simulateQ_suffixQueries (world : StatefulOracle unifSpec ambient)
    (ch : QueryImpl (challengeSpec roles (protocol₁.append protocol₂)) ProbComp)
      (path : Path protocol₁)
    (t : (ambient + challengeSpec roles (protocol₂ path)).Domain) :
    simulateQ (world.prod (.ofStateless ch)).impl (suffixQueries roles protocol₁ protocol₂ path t) =
      (world.prod (.ofStateless ⟨suffixDraw roles protocol₁ protocol₂ ch path⟩)).impl t := by
  rcases t with q | c
  · simp only [suffixQueries, QueryImpl.add_apply_inl,
      QueryImpl.restrictLeft, QueryImpl.id'_apply, simulateQ_spec_query]
    rfl
  · simp only [suffixQueries, QueryImpl.add_apply_inr]
    refine (suffixDraw_comp roles (m := OracleComp (ambient + challengeSpec roles (protocol₁.append
      protocol₂)))
      (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => simulateQ (world.prod (.ofStateless ch)).impl x) protocol₁ protocol₂
      (fun q => (QueryImpl.id' (ambient + challengeSpec roles (protocol₁.append
        protocol₂))).restrictRight q)
      path c).symm.trans ?_
    simp only [QueryImpl.restrictRight, QueryImpl.id'_apply, simulateQ_spec_query]
    exact suffixDraw_comp roles (m := ProbComp) (m' := StateT (world.State × PUnit) ProbComp)
      (fun x => StateT.mk fun (s, u) =>
        Prod.map id (s, ·) <$> (liftM x : StateT PUnit ProbComp _).run u) protocol₁ protocol₂ ch
          path c

/-- Running a prefix program through `prefixQueries` under `world` and the challenge handler
`ch` equals running it directly under `world` and the restricted handler
`prefixDraw roles protocol₁ protocol₂ ch`. Both runs use the same private coin handler. -/
theorem simulateQ_simulateQ_prefixQueries (world : StatefulOracle unifSpec ambient)
    (ch : QueryImpl (challengeSpec roles (protocol₁.append protocol₂)) ProbComp)
    (program : OracleComp (unifSpec + (ambient + challengeSpec roles protocol₁)) α) :
    simulateQ (world.prod (.ofStateless ch)).withImports.impl
        (simulateQ (prefixQueries roles protocol₁ protocol₂).routeWithCoins program) =
      simulateQ (world.prod (.ofStateless ⟨prefixDraw roles protocol₁ protocol₂
        ch⟩)).withImports.impl program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q)
  · exact simulateQ_spec_query (world.prod (.ofStateless ch)).withImports.impl (.inl q)
  · exact (QueryImpl.simulateQ_add_liftComp_right _ _ _).trans
      (simulateQ_prefixQueries world ch q)

/-- Running a suffix program through `suffixQueries` under `world` and the challenge handler
`ch` equals running it directly under `world` and the restricted handler
`suffixDraw roles protocol₁ protocol₂ ch path`. Both runs use the same private coin handler. -/
theorem simulateQ_simulateQ_suffixQueries (world : StatefulOracle unifSpec ambient)
    (ch : QueryImpl (challengeSpec roles (protocol₁.append protocol₂)) ProbComp)
      (path : Path protocol₁)
    (program : OracleComp (unifSpec + (ambient + challengeSpec roles (protocol₂ path))) α) :
    simulateQ (world.prod (.ofStateless ch)).withImports.impl
        (simulateQ (suffixQueries roles protocol₁ protocol₂ path).routeWithCoins program) =
      simulateQ (world.prod (.ofStateless ⟨suffixDraw roles protocol₁ protocol₂ ch
        path⟩)).withImports.impl program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | q)
  · exact simulateQ_spec_query (world.prod (.ofStateless ch)).withImports.impl (.inl q)
  · exact (QueryImpl.simulateQ_add_liftComp_right _ _ _).trans
      (simulateQ_suffixQueries world ch path q)

/-- Route private coins and world queries unchanged and use `draw` for each stage challenge. -/
def stageQueries {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + (ambient + full)))) :
    QueryImpl (unifSpec + (ambient + ch)) (OracleComp (unifSpec + (ambient + full))) :=
  QueryImpl.ofLift unifSpec (OracleComp (unifSpec + (ambient + full))) +
    (QueryImpl.verifierWithCoins (ambient := ambient) (chal := full) + draw)

/-- Composing `proverWithCoins` with `stageQueries draw` sends private coin and world queries
to their corresponding slots in the target interface. -/
theorem stageQueries_prover {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + (ambient + full)))) :
    (⟨fun q => simulateQ (stageQueries draw) (QueryImpl.proverWithCoins q)⟩ :
      QueryImpl (unifSpec + ambient) _) = QueryImpl.proverWithCoins := by
  ext q
  rcases q with q | q
  · exact simulateQ_spec_query (stageQueries draw) (.inl q)
  · exact simulateQ_spec_query (stageQueries draw) (.inr (.inl q))

/-- Routing a stage challenge query `c` with `stageQueries draw` returns `draw c`. -/
theorem stageQueries_challenge {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + (ambient + full)))) (c : κ) :
    simulateQ (stageQueries draw) (QueryImpl.challengeWithCoins c) = draw c :=
  simulateQ_spec_query (stageQueries draw) (.inr (.inr c))

/-- Routing a verifier's world computation through `stageQueries draw` equals lifting it
directly into the target world slot. -/
theorem stageQueries_verifier {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + (ambient + full)))) (x : OracleComp ambient α) :
    simulateQ (stageQueries draw) (simulateQ QueryImpl.verifierWithCoins x) =
      simulateQ QueryImpl.verifierWithCoins x :=
  QueryImpl.simulateQ_simulateQ_eq_of_apply
    (fun q => simulateQ_spec_query (stageQueries draw) (.inr (.inl q))) x

/-- Routing a prefix stage with the appended protocol's challenge queries gives `prefixQueries`
extended to preserve private coin queries. -/
theorem stageQueries_prefixDraw :
    stageQueries (ambient := ambient) ⟨prefixDraw roles protocol₁ protocol₂
      QueryImpl.challengeWithCoins⟩ =
      (prefixQueries roles protocol₁ protocol₂).routeWithCoins := by
  ext (coin | q | c)
  · rfl
  · rfl
  · exact prefixDraw_comp roles (m := OracleComp (ambient + challengeSpec roles (protocol₁.append
    protocol₂)))
      (fun x => liftComp x (unifSpec + (ambient + challengeSpec roles (protocol₁.append
        protocol₂)))) protocol₁ protocol₂
      (QueryImpl.id' (ambient + challengeSpec roles (protocol₁.append protocol₂))).restrictRight c

/-- At prefix path `path`, routing a suffix stage with the appended protocol's challenge queries
gives `suffixQueries` extended to preserve private coin queries. -/
theorem stageQueries_suffixDraw (path : Path protocol₁) :
    stageQueries (ambient := ambient) ⟨suffixDraw roles protocol₁ protocol₂
      QueryImpl.challengeWithCoins path⟩ =
      (suffixQueries roles protocol₁ protocol₂ path).routeWithCoins := by
  ext (coin | q | c)
  · rfl
  · rfl
  · exact suffixDraw_comp roles (m := OracleComp (ambient + challengeSpec roles (protocol₁.append
    protocol₂)))
      (fun x => liftComp x (unifSpec + (ambient + challengeSpec roles (protocol₁.append
        protocol₂)))) protocol₁ protocol₂
      (QueryImpl.id' (ambient + challengeSpec roles (protocol₁.append protocol₂))).restrictRight
        path c

/-- Sending ambient queries to the left summand is `liftComp`. This is `liftComp_def` with the
lift written as a query to the left summand, the form that unfolding `prefixQueries` and
`suffixQueries` produces. -/
theorem simulateQ_inl_eq_liftComp {κ : Type} {chal : OracleSpec κ} {α : Type}
    (x : OracleComp ambient α) :
    simulateQ (⟨fun q => liftM ((ambient + chal).query (.inl q))⟩ :
      QueryImpl ambient (OracleComp (ambient + chal))) x = liftComp x (ambient + chal) := rfl

end routing

/-! ## Routing standalone oracle runs into an appended protocol

An oracle run has no world slot: its queries are private coins and challenges. -/

section coinRouting

variable {α : Type} {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
  {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}

/-- Route private coins unchanged and use `draw` for each stage challenge. This is `stageQueries`
for a run with only coin and challenge slots, such as an oracle run. -/
def coinStageQueries {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + full))) :
    QueryImpl (unifSpec + ch) (OracleComp (unifSpec + full)) :=
  QueryImpl.ofLift unifSpec (OracleComp (unifSpec + full)) + draw

/-- Routing a private coin query with `coinStageQueries draw` sends it to the coin slot. -/
theorem coinStageQueries_coins {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + full))) :
    (⟨fun q => simulateQ (coinStageQueries draw)
        (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + ch)) q)⟩ : QueryImpl unifSpec _) =
      QueryImpl.ofLift unifSpec (OracleComp (unifSpec + full)) := by
  ext q
  exact simulateQ_spec_query (coinStageQueries draw) (.inl q)

/-- Routing a stage challenge query `c` with `coinStageQueries draw` returns `draw c`. -/
theorem coinStageQueries_challenge {κ ν : Type} {ch : OracleSpec κ} {full : OracleSpec ν}
    (draw : QueryImpl ch (OracleComp (unifSpec + full))) (c : κ) :
    simulateQ (coinStageQueries draw) (QueryImpl.ofLift ch (OracleComp (unifSpec + ch)) c) =
      draw c :=
  simulateQ_spec_query (coinStageQueries draw) (.inr c)

/-- Running a prefix program routed by `coinStageQueries` under the challenge handler `ch` of the
appended protocol equals running it under the restricted handler
`prefixDraw roles protocol₁ protocol₂ ch`. Both runs answer private coins directly. -/
theorem simulateQ_coinStageQueries_prefixDraw
    (ch : QueryImpl (challengeSpec roles (protocol₁.append protocol₂)) ProbComp)
    (program : OracleComp (unifSpec + challengeSpec roles protocol₁) α) :
    simulateQ (QueryImpl.id' unifSpec + ch)
        (simulateQ (coinStageQueries (ch := challengeSpec roles protocol₁)
          (full := challengeSpec roles (protocol₁.append protocol₂))
          ⟨prefixDraw roles protocol₁ protocol₂
            (QueryImpl.ofLift (challengeSpec roles (protocol₁.append protocol₂))
              (OracleComp (unifSpec + challengeSpec roles (protocol₁.append protocol₂))))⟩)
          program) =
      simulateQ (QueryImpl.id' unifSpec +
        (⟨prefixDraw roles protocol₁ protocol₂ ch⟩ :
          QueryImpl (challengeSpec roles protocol₁) ProbComp)) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | c)
  · exact simulateQ_spec_query (QueryImpl.id' unifSpec + ch) (.inl q)
  · refine (prefixDraw_comp roles
      (m := OracleComp (unifSpec + challengeSpec roles (protocol₁.append protocol₂)))
      (fun x => simulateQ (QueryImpl.id' unifSpec + ch) x) protocol₁ protocol₂
      (QueryImpl.ofLift (challengeSpec roles (protocol₁.append protocol₂))
        (OracleComp (unifSpec + challengeSpec roles (protocol₁.append protocol₂)))) c).symm.trans ?_
    exact congrArg (fun draw => prefixDraw roles protocol₁ protocol₂ draw c)
      (funext fun c' => simulateQ_spec_query (QueryImpl.id' unifSpec + ch) (.inr c'))

/-- Running a suffix program routed by `coinStageQueries` under the challenge handler `ch` of the
appended protocol equals running it under the restricted handler
`suffixDraw roles protocol₁ protocol₂ ch path`. Both runs answer private coins directly. -/
theorem simulateQ_coinStageQueries_suffixDraw
    (ch : QueryImpl (challengeSpec roles (protocol₁.append protocol₂)) ProbComp)
    (path : Path protocol₁)
    (program : OracleComp (unifSpec + challengeSpec roles (protocol₂ path)) α) :
    simulateQ (QueryImpl.id' unifSpec + ch)
        (simulateQ (coinStageQueries (ch := challengeSpec roles (protocol₂ path))
          (full := challengeSpec roles (protocol₁.append protocol₂))
          ⟨suffixDraw roles protocol₁ protocol₂
            (QueryImpl.ofLift (challengeSpec roles (protocol₁.append protocol₂))
              (OracleComp (unifSpec + challengeSpec roles (protocol₁.append protocol₂)))) path⟩)
          program) =
      simulateQ (QueryImpl.id' unifSpec +
        (⟨suffixDraw roles protocol₁ protocol₂ ch path⟩ :
          QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp)) program := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (q | c)
  · exact simulateQ_spec_query (QueryImpl.id' unifSpec + ch) (.inl q)
  · refine (suffixDraw_comp roles
      (m := OracleComp (unifSpec + challengeSpec roles (protocol₁.append protocol₂)))
      (fun x => simulateQ (QueryImpl.id' unifSpec + ch) x) protocol₁ protocol₂
      (QueryImpl.ofLift (challengeSpec roles (protocol₁.append protocol₂))
        (OracleComp (unifSpec + challengeSpec roles (protocol₁.append protocol₂)))) path
        c).symm.trans ?_
    exact congrArg (fun draw => suffixDraw roles protocol₁ protocol₂ draw path c)
      (funext fun c' => simulateQ_spec_query (QueryImpl.id' unifSpec + ch) (.inr c'))

end coinRouting

end Interactive
