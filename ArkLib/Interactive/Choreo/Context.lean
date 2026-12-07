/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.LiftContext

/-!
# Live oracle contexts, handles, verifier programs, and protocol modes

This module provides the context and verifier-program infrastructure for mode-indexed protocol
descriptions (`Choreo`):

* `Slot`, `LiveCtx`, `Handle`, `PrefixOf`, `fwd`: typed oracle slots and right-growing live
  contexts whose `PrefixOf` typeclass resolves linearly without unfolding bundle sums.
* `Check`, `VProg`: small computable verifier programs with named checks (`VProg.check`), handle
  queries (`VProg.ask`), pure evaluation (`VProg.eval`), oracle execution (`VProg.run`,
  `VProg.value`), and simulation agreement theorems (`VProg.simulate_run`, `VProg.simulate_value`).
* `Mode`: protocol mode (`.plain` or `.oracle`) indexing `Mode.Poly`, `Mode.roles`, and
  `Mode.Tree`. Because `Mode.Poly .plain` reduces to `PlainPoly` and `Mode.Poly .oracle` reduces
  to `OraclePoly`, `Mode.Tree .plain` is definitionally `Protocol` and `Mode.Tree .oracle` is
  definitionally `OracleProtocol`.
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-! ### Oracle slots, live contexts, and handles -/

/-- An oracle slot: a carrier type together with its query interface. -/
structure Slot : Type 1 where
  X : Type
  I : OracleInterface X

namespace Slot

/-- The query type of a slot. -/
abbrev Query (o : Slot) : Type := o.I.Query

/-- The response type of a query to a slot. -/
abbrev Resp (o : Slot) (q : o.Query) : Type := o.I.spec q

/-- The singleton `OracleBundle` for a slot. -/
@[reducible]
def bundle (o : Slot) : OracleBundle := OracleBundle.of o.X o.I

end Slot

/-- A structured live-oracle context that grows on the right at each `sendOracle`. Because
`LiveCtx` is an inductive type rather than `@[reducible] OracleBundle.sum`, typeclass synthesis for
`PrefixOf` matches directly on `.ext` without unfolding bundles. -/
inductive LiveCtx : Type 1 where
  | base (B : OracleBundle) : LiveCtx
  | ext (c : LiveCtx) (B : OracleBundle) : LiveCtx

namespace LiveCtx

/-- Interpret a `LiveCtx` as an `OracleBundle`. -/
@[reducible]
def bundle : LiveCtx → OracleBundle
  | .base B => B
  | .ext c B => c.bundle.sum B

end LiveCtx

/-- A handle to slot `o` created at live context `c` is an `OracleMap` from `c.bundle` to
`o.bundle`. Because it is first-order (`f`, `impl`, `law`), both oracle verification and plain
evaluation run on the same handle term. -/
abbrev Handle (c : LiveCtx) (o : Slot) : Type := OracleMap c.bundle o.bundle

/-- `PrefixOf c₁ c₂` witnesses that `c₁` is a prefix of `c₂`. Only two linear instances exist
(reflexivity and `.ext`), giving a linear, unambiguous search in context depth. -/
class PrefixOf (c₁ c₂ : LiveCtx) : Type where
  map : OracleMap c₂.bundle c₁.bundle

instance (priority := high) PrefixOf.refl (c : LiveCtx) : PrefixOf c c where
  map := OracleMap.id c.bundle

instance PrefixOf.left {c₁ c₂ : LiveCtx} {B : OracleBundle} [h : PrefixOf c₁ c₂] :
    PrefixOf c₁ (.ext c₂ B) where
  map := h.map.comp (OracleMap.fst c₂.bundle B)

/-- Lift a handle from any earlier prefix context `c₀` into the current live context `c`. -/
@[reducible]
def liftHandle {c₀ c : LiveCtx} {o : Slot} [PrefixOf c₀ c] (h : Handle c₀ o) :
    Handle c o :=
  h.comp (PrefixOf.map (c₁ := c₀) (c₂ := c))

/-- Forward a single handle as a singleton output oracle map. -/
@[reducible]
def fwd {c₀ c : LiveCtx} {o : Slot} [PrefixOf c₀ c] (h : Handle c₀ o) :
    OracleMap c.bundle o.bundle :=
  liftHandle h

/-! ### Named checks and verifier programs (`VProg`) -/

/-- A named, decidable, computable verifier check. -/
structure Check where
  name : String
  holds : Bool
deriving DecidableEq, Repr

/-- A small verifier program over the live oracle context `c`. It can query any handle in scope
(via `PrefixOf`), emit named computable checks, and return a value of type `α` in `do` notation. -/
inductive VProg (c : LiveCtx) : Type → Type 1 where
  | ret {α : Type} (a : α) : VProg c α
  | query {c₀ : LiveCtx} (inst : PrefixOf c₀ c) {o : Slot}
      (h : Handle c₀ o) (q : o.Query) {α : Type} (k : o.Resp q → VProg c α) : VProg c α
  | require (name : String) (ok : Bool) {α : Type} (k : VProg c α) : VProg c α

namespace VProg

/-- Bind for `VProg`, enabling standard `do` notation. -/
def bind {c : LiveCtx} {α β : Type} : VProg c α → (α → VProg c β) → VProg c β
  | .ret a, f => f a
  | .query inst h q k, f => .query inst h q fun r => bind (k r) f
  | .require name ok k, f => .require name ok (bind k f)

instance (c : LiveCtx) : Monad (VProg c) where
  pure := VProg.ret
  bind := VProg.bind

/-- Query a handle in scope inside a `VProg` `do` block. -/
def ask {c₀ c : LiveCtx} [inst : PrefixOf c₀ c] {o : Slot}
    (h : Handle c₀ o) (q : o.Query) : VProg c (o.Resp q) :=
  .query inst h q .ret

/-- Emit a named computable check inside a `VProg` `do` block. -/
def check {c : LiveCtx} (name : String) (ok : Bool) : VProg c Unit :=
  .require name ok (.ret ())

/-- Translate a `VProg c α` into `VProg c' α` along `m : OracleMap c'.bundle c.bundle`. -/
def mapBundle {c c' : LiveCtx} {α : Type} :
    VProg c α → OracleMap c'.bundle c.bundle → VProg c' α
  | .ret a, _ => .ret a
  | .query inst h q k, m =>
      .query (PrefixOf.refl c') ((h.comp inst.map).comp m) q fun r => (k r).mapBundle m
  | .require name ok k, m => .require name ok (k.mapBundle m)

/-- Pure computable evaluation of a `VProg` against concrete context data `d : c.bundle.Data`,
returning the list of named checks and the computed output value. -/
def eval {c : LiveCtx} {α : Type} (d : c.bundle.Data) : VProg c α → List Check × α
  | .ret a => ([], a)
  | .query inst (o := o) h q k =>
      let ans : o.Resp q := o.I.answer (h.f (inst.map.f d)) q
      (k ans).eval d
  | .require name ok k =>
      let (cs, a) := k.eval d
      (⟨name, ok⟩ :: cs, a)

/-- Run a `VProg` as an oracle verifier computation over `FullB`, rejecting on any failed check. -/
def run {FullB : OracleBundle} {c : LiveCtx} (route : OracleMap FullB c.bundle) {α : Type} :
    VProg c α → OptionT (OracleComp FullB.spec) α
  | .ret a => OptionT.mk (Pure.pure (some a))
  | .query inst h q k => OptionT.mk do
      let ans ← ((h.comp inst.map).comp route).impl q
      ((k ans).run route).run
  | .require _ ok k => OptionT.mk do
      if ok then (k.run route).run else Pure.pure none

/-- Run a `VProg` as a total query computation over `FullB`, skipping checks. -/
def value {FullB : OracleBundle} {c : LiveCtx} (route : OracleMap FullB c.bundle) {α : Type} :
    VProg c α → OracleComp FullB.spec α
  | .ret a => Pure.pure a
  | .query inst h q k => do
      let ans ← ((h.comp inst.map).comp route).impl q
      (k ans).value route
  | .require _ _ k => k.value route

/-- Evaluating `prog.mapBundle m` on `d'` equals evaluating `prog` on `m.f d'`. -/
theorem eval_mapBundle {c c' : LiveCtx} {α : Type}
    (m : OracleMap c'.bundle c.bundle) (d' : c'.bundle.Data) : (prog : VProg c α) →
    (prog.mapBundle m).eval d' = prog.eval (m.f d')
  | .ret _ => rfl
  | .query _ _ _ k => eval_mapBundle m d' (k _)
  | .require name ok k => by
      simp only [mapBundle, eval, eval_mapBundle m d' k]

/-- Answering `prog.run route` from `fullData` returns `some val` iff every named check holds. -/
theorem simulate_run {FullB : OracleBundle} {c : LiveCtx} (route : OracleMap FullB c.bundle)
    (fullData : FullB.Data) {α : Type} : (prog : VProg c α) →
    simulateQ (FullB.answer fullData) (prog.run route).run =
      if (prog.eval (route.f fullData)).1.all Check.holds then
        some (prog.eval (route.f fullData)).2
      else none
  | .ret _ => rfl
  | .query inst (o := o) h q k => by
      simp only [run, OptionT.run_mk, simulateQ_bind]
      have hlaw := ((h.comp inst.map).comp route).law fullData q
      rw [hlaw]
      exact simulate_run route fullData
        (k (o.I.answer (h.f (inst.map.f (route.f fullData))) q))
  | .require name ok k => by
      simp only [run, OptionT.run_mk, eval]
      cases ok
      · rfl
      · simp [simulate_run route fullData k]

/-- Answering `prog.value route` from `fullData` always equals `(prog.eval _).2`. -/
theorem simulate_value {FullB : OracleBundle} {c : LiveCtx} (route : OracleMap FullB c.bundle)
    (fullData : FullB.Data) {α : Type} : (prog : VProg c α) →
    simulateQ (FullB.answer fullData) (prog.value route) = (prog.eval (route.f fullData)).2
  | .ret _ => rfl
  | .query inst (o := o) h q k => by
      simp only [value, simulateQ_bind]
      have hlaw := ((h.comp inst.map).comp route).law fullData q
      rw [hlaw]
      exact simulate_value route fullData
        (k (o.I.answer (h.f (inst.map.f (route.f fullData))) q))
  | .require _ _ k => simulate_value route fullData k

/-- `VProg.eval` distributes over `VProg.bind`. -/
@[simp] theorem eval_bind {c : LiveCtx} {α β : Type} (d : c.bundle.Data) :
    (p : VProg c α) → (f : α → VProg c β) →
    (p.bind f).eval d =
      let (cs₁, a) := p.eval d
      let (cs₂, b) := (f a).eval d
      (cs₁ ++ cs₂, b)
  | .ret a, f => rfl
  | .query _ _ _ k, f => eval_bind d (k _) f
  | .require name ok k, f => by
      simp only [bind, eval, eval_bind d k f, List.cons_append]

@[simp] theorem eval_ret {c : LiveCtx} {α : Type} (d : c.bundle.Data) (a : α) :
    (VProg.ret a : VProg c α).eval d = ([], a) := rfl

@[simp] theorem eval_pure {c : LiveCtx} {α : Type} (d : c.bundle.Data) (a : α) :
    (Pure.pure a : VProg c α).eval d = ([], a) := rfl

@[simp] theorem eval_monadBind {c : LiveCtx} {α β : Type} (d : c.bundle.Data)
    (p : VProg c α) (f : α → VProg c β) :
    (p >>= f).eval d =
      let (cs₁, a) := p.eval d
      let (cs₂, b) := (f a).eval d
      (cs₁ ++ cs₂, b) :=
  eval_bind d p f

@[simp] theorem eval_ask {c₀ c : LiveCtx} [inst : PrefixOf c₀ c] {o : Slot}
    (d : c.bundle.Data) (h : Handle c₀ o) (q : o.Query) :
    (VProg.ask h q : VProg c (o.Resp q)).eval d = ([], o.I.answer (h.f (inst.map.f d)) q) := rfl

@[simp] theorem eval_check {c : LiveCtx} (d : c.bundle.Data) (name : String) (ok : Bool) :
    (VProg.check name ok : VProg c Unit).eval d = ([⟨name, ok⟩], ()) := rfl

end VProg

/-! ### Protocol mode (`Mode`) -/

/-- Protocol mode: plain protocols (`PlainPoly`, `plainRoles`) or oracle protocols (`OraclePoly`,
`oracleRoles`). -/
inductive Mode : Type where
  | plain : Mode
  | oracle : Mode
deriving DecidableEq, Repr

namespace Mode

/-- Move polynomial functor of a mode. Because `Mode.Poly .plain` reduces to `PlainPoly` and
`Mode.Poly .oracle` reduces to `OraclePoly`, `Tree .plain` is definitionally `Protocol` and
`Tree .oracle` is definitionally `OracleProtocol`. -/
@[reducible]
def Poly : Mode → PFunctor.{1, 0}
  | .plain => PlainPoly
  | .oracle => OraclePoly

/-- Role assignment of a mode (`plainRoles` or `oracleRoles`). -/
@[reducible]
def roles : (m : Mode) → PFunctor.Lens m.Poly rolePoly0
  | .plain => plainRoles
  | .oracle => oracleRoles

/-- Protocol tree type of a mode (`Protocol` for `.plain`, `OracleProtocol` for `.oracle`). -/
abbrev Tree (m : Mode) : Type 1 := FreeM m.Poly Unit

/-- Prover public message node in mode `m`. -/
@[reducible]
def message : (m : Mode) → (X : Type) → (X → m.Tree) → m.Tree
  | .plain, X, rest => Protocol.message X rest
  | .oracle, X, rest => OracleProtocol.message X rest

/-- Verifier challenge node in mode `m`. -/
@[reducible]
def challenge : (m : Mode) → (C : Type) → m.Tree → m.Tree
  | .plain, C, rest => Protocol.challenge C rest
  | .oracle, C, rest => OracleProtocol.challenge C rest

end Mode

end Interactive
