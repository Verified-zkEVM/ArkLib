/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Oracle.LiftContext

/-!
# Oracle scopes and verifier computations for choreographies

This module defines what a `Choreo` script needs besides the protocol: the oracles the verifier
can query at each point of the script, the verifier's own computations over those oracles, and
the protocol mode.

**Oracle scopes.** In an interactive oracle reduction the verifier queries the input oracles and
every oracle message sent so far. An `OracleScope` lists these oracles: `.base B` for the input
oracles, and `.extend c B` when an oracle message `B` arrives after the oracles of `c`. An
`OracleHandle c o` is a way to answer queries to the oracle slot `o` from the oracles of `c`. A
handle made at an earlier scope `c₀` works at every later scope `c` through `PrefixOf c₀ c`.

**Verifier computations.** A `VerifierComp c α` is a verifier program over the scope `c`: it
queries handles in scope, makes named Boolean checks, and returns a value of type `α`. It has
three interpreters, which agree:

* `VerifierComp.eval d` answers every query from concrete oracle data `d` and returns the list of
  checks with the result. It is a pure function, so it runs with `#eval` and reduces by `dsimp`
  in proofs about concrete scripts.
* `VerifierComp.run route` is the oracle computation of the verifier: it sends every query to the
  oracles of a larger bundle through `route` and rejects when a check fails.
* `VerifierComp.value route` is the same oracle computation without the checks.

`VerifierComp.simulate_run` and `VerifierComp.simulate_value` state the agreement: answering the
queries of `run` and `value` from concrete data gives the result of `eval`. `VerifierComp` is a
separate type from `OracleComp`, rather than a program in `OracleComp`, for two reasons. Its pure
interpreter `eval` needs no probability or oracle simulation. Its checks have names and are
first-order data, so erasure (`ArkLib.Interactive.Choreo.Erase`) can turn each check into a
`check` step of a plain script.

**Modes.** `Choreo.Mode` is `.plain` for scripts of plain protocols (`ProtocolSpec`) and `.oracle`
for scripts of oracle protocols (`OracleProtocolSpec`). One script type covers both modes.

## Main definitions

* `OracleSlot`: an oracle, given by a carrier type and a query interface.
* `OracleScope`: the oracles in the verifier's scope, growing on the right.
* `OracleHandle c o`: a way to answer queries to `o` from the oracles of `c`.
* `PrefixOf c₀ c`: `c₀` is an earlier scope of `c`; `OracleMap.weaken` moves a handle, or any
  oracle map out of the oracles of `c₀`, to `c`.
* `VerifierCheck`: a named Boolean check.
* `VerifierComp`: verifier programs with queries and named checks, and their interpreters
  `VerifierComp.eval`, `VerifierComp.run` and `VerifierComp.value`. The `Monad` instance of
  `VerifierComp c` and core's `ForIn` instance for lists let programs use `do` notation, including
  `for` loops with `let mut` state. The `LawfulMonad` instance enables core's rewrites of such
  programs (`pure_bind`, `bind_assoc`, `bind_pure_comp` and the loop lemmas) in proofs.
* `VerifierComp.ofFn`: verifier computations indexed by `Fin n`, with their results as a function.
* `VerifierComp.sumFin`: a verifier sum over `Fin d`.
* `Choreo.Mode`: the protocol mode, with its move polynomial `Mode.Poly`, roles `Mode.roles` and
  protocol type `Mode.Tree`. The unification hints `Mode.treeOracle` and `Mode.treePlain` let Lean
  infer the mode from an `OracleProtocolSpec` or a `ProtocolSpec` where it expects a `Mode.Tree`.

## Main statements

* `VerifierComp.simulate_run`, `VerifierComp.simulate_value`: the oracle interpreters agree with
  `eval`.
* `VerifierComp.eval_bind`, `VerifierComp.eval_map`, `VerifierComp.eval_mapBundle`: `eval`
  commutes with `bind`, with `map` and with a change of scope. `eval_map` handles the mapped form
  `f <$> p` that core's rewrite `bind_pure_comp` produces.
* `VerifierComp.eval_ofFn`: the checks and the results of verifier computations indexed by
  `Fin n`.
* `VerifierComp.eval_ofFn_of_checks_eq_nil`: verifier computations indexed by `Fin n` that make no
  checks make no checks together.
* `VerifierComp.eval_sumFin`: the checks and the value of a verifier sum.
* `VerifierComp.eval_sumFin_of_checks_eq_nil`: a verifier sum whose summands make no checks makes
  no checks, and its value is the sum of the summands' values.
* `VerifierComp.eval_forIn`, `VerifierComp.eval_forIn_unit`: a `for` loop without `break` makes
  the checks of its iterations in list order, and returns the state after the last iteration.
* `VerifierComp.eval_foldlM`, `VerifierComp.eval_foldlM_unit`: the same for `List.foldlM`, the form
  to which `simp` rewrites a loop whose body is one program followed by `pure`.

## Implementation notes

* `OracleScope` is an inductive type rather than a reducible sum of bundles, so that instance
  search for `PrefixOf` matches on `.extend` without unfolding bundles. `PrefixOf` has two
  instances, reflexivity and `.extend`, so the search is linear in the depth of the scope.
* A handle is an `OracleMap`, which has a data map `f`, a query implementation `impl` and a law
  relating them. The same handle term therefore serves `eval` (through `f`) and `run` (through
  `impl`).
* `Mode.Poly .plain` reduces to `PlainPoly` and `Mode.Poly .oracle` to `OraclePoly`, so
  `Mode.Tree .plain` is definitionally `ProtocolSpec` and `Mode.Tree .oracle` is definitionally
  `OracleProtocolSpec`.
-/
@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-! ### Oracle slots, scopes, and handles -/

/-- An oracle slot: a carrier type together with its query interface. -/
structure OracleSlot : Type 1 where
  /-- The type of the oracle's value. -/
  X : Type
  /-- The queries to the oracle and their answers. -/
  I : OracleInterface X

namespace OracleSlot

/-- The query type of an oracle slot. -/
abbrev Query (o : OracleSlot) : Type := o.I.Query

/-- The response type of a query to an oracle slot. -/
abbrev Resp (o : OracleSlot) (q : o.Query) : Type := o.I.spec q

/-- The singleton `OracleBundle` for an oracle slot. -/
@[reducible]
def bundle (o : OracleSlot) : OracleBundle := OracleBundle.of o.X o.I

end OracleSlot

/-- A structured oracle scope that grows on the right at each `sendOracle`. Because
`OracleScope` is an inductive type rather than `@[reducible] OracleBundle.sum`, typeclass synthesis
for `PrefixOf` matches directly on `.extend` without unfolding bundles. -/
inductive OracleScope : Type 1 where
  /-- The scope at the start of a script: the input oracles `B`. -/
  | base (B : OracleBundle) : OracleScope
  /-- The scope `c` with the oracles `B` of a new oracle message added on the right. -/
  | extend (c : OracleScope) (B : OracleBundle) : OracleScope

namespace OracleScope

/-- Interpret an `OracleScope` as an `OracleBundle`. -/
@[reducible]
def bundle : OracleScope → OracleBundle
  | .base B => B
  | .extend c B => c.bundle.sum B

end OracleScope

/-- A handle to oracle slot `o` created at oracle scope `c` is an `OracleMap` from `c.bundle` to
`o.bundle`. Because it is first-order (`f`, `impl`, `law`), both oracle verification and plain
evaluation run on the same handle term. -/
abbrev OracleHandle (c : OracleScope) (o : OracleSlot) : Type := OracleMap c.bundle o.bundle

/-- `PrefixOf c₁ c₂` witnesses that `c₁` is a prefix of `c₂`. Only two linear instances exist
(reflexivity and `.extend`), giving a linear, unambiguous search in scope depth. -/
class PrefixOf (c₁ c₂ : OracleScope) : Type where
  /-- The map that answers queries to the oracles of `c₁` from the oracles of `c₂`. -/
  map : OracleMap c₂.bundle c₁.bundle

/-- Every scope is a prefix of itself, with the identity map. It has high priority, so that
instance search tries it before stepping back with `PrefixOf.left`. -/
instance (priority := high) PrefixOf.refl (c : OracleScope) : PrefixOf c c where
  map := OracleMap.id c.bundle

/-- If `c₁` is a prefix of `c₂`, it is a prefix of `c₂` extended by `B`: the map first drops the
new oracles `B` (`OracleMap.fst`) and then follows the map of `c₁` into `c₂`. -/
instance PrefixOf.left {c₁ c₂ : OracleScope} {B : OracleBundle} [h : PrefixOf c₁ c₂] :
    PrefixOf c₁ (.extend c₂ B) where
  map := h.map.comp (OracleMap.fst c₂.bundle B)

/-- Move an oracle map `h` from the oracles of an earlier scope `c₀` to those of the current scope
`c`, by composing with the inclusion `PrefixOf.map`. For a handle `h : OracleHandle c₀ o`,
`h.weaken : OracleHandle c o`.

The scopes are not determined by their bundles. A map stated over bundles names them:
`h.weaken (c₀ := .base A) (c := .extend (.base A) B)` for `h : OracleMap A A` gives an
`OracleMap (A.sum B) A`. -/
@[reducible]
def _root_.Interactive.OracleMap.weaken {c₀ c : OracleScope} {B : OracleBundle} [PrefixOf c₀ c]
    (h : OracleMap c₀.bundle B) : OracleMap c.bundle B :=
  h.comp (PrefixOf.map (c₁ := c₀) (c₂ := c))

/-! ### Named checks and verifier computations (`VerifierComp`) -/

/-- A named verifier check: the Boolean `holds` and a `name` for reporting which check failed.
The verifier accepts when every check holds. -/
structure VerifierCheck where
  /-- The name under which the check is reported. -/
  name : String
  /-- Whether the check holds. -/
  holds : Bool
deriving DecidableEq, Repr

/-- **A verifier program over the oracle scope `c`.** It queries oracles in scope, makes named
Boolean checks, and returns a value of type `α`. The monad instance supports `do` notation with
`VerifierComp.query` and `VerifierComp.check`. Every query in the program goes
through a handle at the scope `c` itself: `VerifierComp.query` moves a handle made at an earlier
scope to `c` with `OracleMap.weaken` before it builds the query. Its pure interpreter
`VerifierComp.eval` computes the checks and the result from concrete oracle data; the oracle
interpreters `VerifierComp.run` and `VerifierComp.value` agree with it
(`VerifierComp.simulate_run`, `VerifierComp.simulate_value`). -/
inductive VerifierComp (c : OracleScope) : Type → Type 1 where
  /-- Return `a` with no queries or checks. -/
  | pure {α : Type} (a : α) : VerifierComp c α
  /-- Query the handle `h` at `q`, and continue with the answer. The handle answers from the
  oracles of the scope `c` itself. Programs use the helper `VerifierComp.query`, which accepts a
  handle from an earlier scope, moves it to `c`, and continues with `pure`. -/
  | queryThen {o : OracleSlot} (h : OracleHandle c o) (q : o.Query) {α : Type}
      (k : o.Resp q → VerifierComp c α) : VerifierComp c α
  /-- Check `ok` under the name `name`, then continue with `k`. The interpreters treat a failed
  check differently: `eval` records it and evaluates `k`, `run` rejects without running `k` (so it
  makes no later query), and `value` ignores it and evaluates `k`. Programs use the helper
  `VerifierComp.check`. -/
  | checkThen (name : String) (ok : Bool) {α : Type} (k : VerifierComp c α) : VerifierComp c α

namespace VerifierComp

/-- Bind for `VerifierComp`, enabling standard `do` notation. -/
def bind {c : OracleScope} {α β : Type} :
    VerifierComp c α → (α → VerifierComp c β) → VerifierComp c β
  | .pure a, f => f a
  | .queryThen h q k, f => .queryThen h q fun r => bind (k r) f
  | .checkThen name ok k, f => .checkThen name ok (bind k f)

/-- `VerifierComp c` is a monad with `pure` and `VerifierComp.bind`. -/
instance (c : OracleScope) : Monad (VerifierComp c) where
  pure := VerifierComp.pure
  bind := VerifierComp.bind

/-- Binding a program to `pure` gives the program back. -/
private theorem bind_pure_right {c : OracleScope} {α : Type} :
    (p : VerifierComp c α) → p.bind VerifierComp.pure = p
  | .pure _ => rfl
  | .queryThen _ _ k => congrArg _ (funext fun r => bind_pure_right (k r))
  | .checkThen _ _ k => congrArg _ (bind_pure_right k)

/-- `VerifierComp.bind` is associative. -/
private theorem bind_bind {c : OracleScope} {α β γ : Type} :
    (p : VerifierComp c α) → (f : α → VerifierComp c β) → (g : β → VerifierComp c γ) →
    (p.bind f).bind g = p.bind fun a => (f a).bind g
  | .pure _, _, _ => rfl
  | .queryThen _ _ k, f, g => congrArg _ (funext fun r => bind_bind (k r) f g)
  | .checkThen _ _ k, f, g => congrArg _ (bind_bind k f g)

/-- `VerifierComp c` is a lawful monad. Core's lemmas about `do` blocks and `for` loops, which need
`LawfulMonad`, therefore apply to verifier programs. For example, `simp` turns a `for` loop whose
body is one program followed by `pure` into a `List.foldlM`, which `VerifierComp.eval_foldlM`
evaluates. -/
instance (c : OracleScope) : LawfulMonad (VerifierComp c) := LawfulMonad.mk'
  (id_map := bind_pure_right)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_bind)

/-- Query the oracle that the handle `h` selects at `q`, and return the answer. The handle may
come from an earlier scope `c₀`. The instance `PrefixOf c₀ c` moves it to the current scope with
`OracleMap.weaken`, and the program stores the moved handle in `queryThen`. -/
def query {c₀ c : OracleScope} [inst : PrefixOf c₀ c] {o : OracleSlot}
    (h : OracleHandle c₀ o) (q : o.Query) : VerifierComp c (o.Resp q) :=
  .queryThen h.weaken q .pure

/-- The named check `ok` as a program that returns `()`: `checkThen name ok (pure ())`. A
verifier that makes this check rejects if `ok` is false; `checkThen` says how each interpreter
treats it. -/
def check {c : OracleScope} (name : String) (ok : Bool) : VerifierComp c Unit :=
  .checkThen name ok (.pure ())

/-- Translate a `VerifierComp c α` into `VerifierComp c' α` along
`m : OracleMap c'.bundle c.bundle`. -/
def mapBundle {c c' : OracleScope} {α : Type} :
    VerifierComp c α → OracleMap c'.bundle c.bundle → VerifierComp c' α
  | .pure a, _ => .pure a
  | .queryThen h q k, m => .queryThen (h.comp m) q fun r => (k r).mapBundle m
  | .checkThen name ok k, m => .checkThen name ok (k.mapBundle m)

/-- **The pure interpreter.** `prog.eval d` answers each query of `prog` from the concrete oracle
data `d` and returns the checks of `prog`, in order, with its result. The verifier accepts when
every returned check holds. -/
def eval {c : OracleScope} {α : Type} (d : c.bundle.Data) :
    VerifierComp c α → List VerifierCheck × α
  | .pure a => ([], a)
  | .queryThen (o := o) h q k =>
      let ans : o.Resp q := o.I.answer (h.f d) q
      (k ans).eval d
  | .checkThen name ok k =>
      let (cs, a) := k.eval d
      (⟨name, ok⟩ :: cs, a)

/-- **The oracle interpreter.** `prog.run route` is the oracle computation of the verifier over a
larger bundle `FullB`: it answers each query through the oracles of `FullB`, mapped to the scope
by `route`, and returns `none` (rejects) at the first failed check. -/
def run {FullB : OracleBundle} {c : OracleScope} (route : OracleMap FullB c.bundle) {α : Type} :
    VerifierComp c α → OptionT (OracleComp FullB.spec) α
  | .pure a => OptionT.mk (Pure.pure (some a))
  | .queryThen h q k => OptionT.mk do
      let ans ← (h.comp route).impl q
      ((k ans).run route).run
  | .checkThen _ ok k => OptionT.mk do
      if ok then (k.run route).run else Pure.pure none

/-- **The oracle interpreter without checks.** `prog.value route` answers queries as
`VerifierComp.run` does but ignores the checks, so it always returns the result. The Choreo
projections use it where a value is needed without the checks: the output oracles after a
`verifierRun`, and the accepted statement in `Choreo.Public.oracleAccepts`. -/
def value {FullB : OracleBundle} {c : OracleScope} (route : OracleMap FullB c.bundle)
    {α : Type} : VerifierComp c α → OracleComp FullB.spec α
  | .pure a => Pure.pure a
  | .queryThen h q k => do
      let ans ← (h.comp route).impl q
      (k ans).value route
  | .checkThen _ _ k => k.value route

/-- Evaluating `prog.mapBundle m` on `d'` equals evaluating `prog` on `m.f d'`. -/
theorem eval_mapBundle {c c' : OracleScope} {α : Type}
    (m : OracleMap c'.bundle c.bundle) (d' : c'.bundle.Data) : (prog : VerifierComp c α) →
    (prog.mapBundle m).eval d' = prog.eval (m.f d')
  | .pure _ => rfl
  | .queryThen _ _ k => eval_mapBundle m d' (k _)
  | .checkThen name ok k => by
      simp only [mapBundle, eval, eval_mapBundle m d' k]

/-- **`run` agrees with `eval`.** Answering the queries of `prog.run route` from `fullData` gives
`some` of the result of `eval` on `route.f fullData` when every check holds, and `none`
otherwise. -/
theorem simulate_run {FullB : OracleBundle} {c : OracleScope} (route : OracleMap FullB c.bundle)
    (fullData : FullB.Data) {α : Type} : (prog : VerifierComp c α) →
    simulateQ (FullB.answer fullData) (prog.run route).run =
      if (prog.eval (route.f fullData)).1.all VerifierCheck.holds then
        some (prog.eval (route.f fullData)).2
      else none
  | .pure _ => rfl
  | .queryThen (o := o) h q k => by
      simp only [run, OptionT.run_mk, simulateQ_bind]
      rw [(h.comp route).law fullData q]
      exact simulate_run route fullData (k (o.I.answer (h.f (route.f fullData)) q))
  | .checkThen name ok k => by
      simp only [run, OptionT.run_mk, eval]
      cases ok
      · rfl
      · simp [simulate_run route fullData k]

/-- **`value` agrees with `eval`.** Answering the queries of `prog.value route` from `fullData`
gives the result of `eval` on `route.f fullData`. -/
theorem simulate_value {FullB : OracleBundle} {c : OracleScope} (route : OracleMap FullB c.bundle)
    (fullData : FullB.Data) {α : Type} : (prog : VerifierComp c α) →
    simulateQ (FullB.answer fullData) (prog.value route) = (prog.eval (route.f fullData)).2
  | .pure _ => rfl
  | .queryThen (o := o) h q k => by
      simp only [value, simulateQ_bind]
      rw [(h.comp route).law fullData q]
      exact simulate_value route fullData (k (o.I.answer (h.f (route.f fullData)) q))
  | .checkThen _ _ k => simulate_value route fullData k

/-- `VerifierComp.eval` distributes over `VerifierComp.bind`. -/
@[simp] theorem eval_bind {c : OracleScope} {α β : Type} (d : c.bundle.Data) :
    (p : VerifierComp c α) → (f : α → VerifierComp c β) →
    (p.bind f).eval d =
      let (cs₁, a) := p.eval d
      let (cs₂, b) := (f a).eval d
      (cs₁ ++ cs₂, b)
  | .pure a, f => rfl
  | .queryThen _ _ k, f => eval_bind d (k _) f
  | .checkThen name ok k, f => by
      simp only [bind, eval, eval_bind d k f, List.cons_append]

/-- `VerifierComp.pure a` makes no checks and evaluates to `a`. -/
@[simp] theorem eval_pure {c : OracleScope} {α : Type} (d : c.bundle.Data) (a : α) :
    (VerifierComp.pure a : VerifierComp c α).eval d = ([], a) := rfl

/-- The monad's `pure a` makes no checks and evaluates to `a`. -/
@[simp] theorem eval_monadPure {c : OracleScope} {α : Type} (d : c.bundle.Data) (a : α) :
    (Pure.pure a : VerifierComp c α).eval d = ([], a) := rfl

/-- `VerifierComp.eval` distributes over the monad's bind `p >>= f`: the checks of `p` come
before those of `f`, which runs on the result of `p`. -/
@[simp] theorem eval_monadBind {c : OracleScope} {α β : Type} (d : c.bundle.Data)
    (p : VerifierComp c α) (f : α → VerifierComp c β) :
    (p >>= f).eval d =
      let (cs₁, a) := p.eval d
      let (cs₂, b) := (f a).eval d
      (cs₁ ++ cs₂, b) :=
  eval_bind d p f

/-- `f <$> p` makes the checks of `p` and returns `f` of its result. -/
@[simp] theorem eval_map {c : OracleScope} {α β : Type} (d : c.bundle.Data) (f : α → β)
    (p : VerifierComp c α) :
    (f <$> p).eval d = ((p.eval d).1, f (p.eval d).2) := by
  rw [← LawfulMonad.bind_pure_comp, eval_monadBind]
  rcases p.eval d with ⟨cs, a⟩
  simp

/-- `VerifierComp.query h q` makes no checks and evaluates to the answer to `q` of the oracle data
that `h` selects. -/
@[simp] theorem eval_query {c₀ c : OracleScope} [inst : PrefixOf c₀ c] {o : OracleSlot}
    (d : c.bundle.Data) (h : OracleHandle c₀ o) (q : o.Query) :
    (VerifierComp.query h q : VerifierComp c (o.Resp q)).eval d =
      ([], o.I.answer (h.f (inst.map.f d)) q) := rfl

/-- `VerifierComp.check name ok` makes the single check `⟨name, ok⟩` and returns `()`. -/
@[simp] theorem eval_check {c : OracleScope} (d : c.bundle.Data) (name : String) (ok : Bool) :
    (VerifierComp.check name ok : VerifierComp c Unit).eval d = ([⟨name, ok⟩], ()) := rfl

/-- **Verifier computations indexed by `Fin n`.** `ofFn n f` runs `f 0, …, f (n - 1)` in this
order and returns their results as a function on `Fin n`. The result type `β i` of `f i` may depend
on `i`: for the queries `fun i => query h (q i)` it is the answer type `o.Resp (q i)`.

The pure interpreter `eval` collects the checks of `f 0, …, f (n - 1)` in this order
(`eval_ofFn`). The oracle interpreter `run` rejects at the first failed check and makes no query
after it. -/
def ofFn {c : OracleScope} : (n : ℕ) → {β : Fin n → Type} →
    ((i : Fin n) → VerifierComp c (β i)) → VerifierComp c ((i : Fin n) → β i)
  | 0, _, _ => pure fun i => i.elim0
  | n + 1, _, f => do
    let a ← f 0
    let as ← ofFn n fun i => f i.succ
    pure (Fin.cons a as)

/-- **Evaluating verifier computations indexed by `Fin n`.** Under `eval`, `ofFn n f` returns the
checks of `f 0, …, f (n - 1)` concatenated in that order, and the function of their results. -/
@[simp] theorem eval_ofFn {c : OracleScope} (d : c.bundle.Data) : (n : ℕ) → {β : Fin n → Type} →
    (f : (i : Fin n) → VerifierComp c (β i)) →
    (ofFn n f).eval d = ((List.finRange n).flatMap fun i => ((f i).eval d).1,
      fun i => ((f i).eval d).2)
  | 0, _, _ => by
    simp only [ofFn, List.finRange_zero, List.flatMap_nil]
    exact Prod.ext rfl (funext fun i => i.elim0)
  | n + 1, _, f => by
    simp only [ofFn, eval_monadBind, eval_ofFn d n]
    refine Prod.ext ?_ ?_
    · simp [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    · funext i
      exact Fin.cases rfl (fun _ => rfl) i

/-- Verifier computations indexed by `Fin n` that make no checks make no checks together, and
return the function of their results. Queries make no checks, so this applies to
`ofFn n fun i => query h (q i)`. -/
theorem eval_ofFn_of_checks_eq_nil {c : OracleScope} (d : c.bundle.Data) (n : ℕ)
    {β : Fin n → Type} (f : (i : Fin n) → VerifierComp c (β i))
    (hcs : ∀ i, ((f i).eval d).1 = []) :
    (ofFn n f).eval d = ([], fun i => ((f i).eval d).2) := by
  rw [eval_ofFn]
  exact Prod.ext (List.flatMap_eq_nil_iff.mpr fun i _ => hcs i) rfl

/-- **A verifier sum over `Fin d`.** Folds over the indices `0, …, d - 1` in ascending order,
sequencing the summands `f 0, …, f (d - 1)` and adding their results to a running total that
starts at `0`. A verifier that sums oracle answers over an evaluation domain, as the Sum-check
verifier does with the round polynomial, uses this instead of a `Finset` sum, which is not a
`VerifierComp`.

The pure interpreter `eval` visits every summand and collects all of their checks in index order
(`eval_sumFin`). The oracle interpreter `run` rejects at the first failed check and makes no
query after it. Apart from the summands themselves, the fold costs `d` additions. -/
def sumFin {c : OracleScope} {R : Type} [AddCommMonoid R] (d : ℕ) (f : Fin d → VerifierComp c R) :
    VerifierComp c R :=
  (List.finRange d).foldlM (fun acc i => do
    let val ← f i
    pure (acc + val)) 0

private theorem eval_foldlM_add {c : OracleScope} {R : Type} [AddCommMonoid R] {α : Type}
    (l : List α) (g : α → VerifierComp c R) (d : c.bundle.Data) (init : R) :
    (l.foldlM (fun acc a => do let val ← g a; pure (acc + val)) init).eval d =
      (l.flatMap fun a => ((g a).eval d).1, init + (l.map fun a => ((g a).eval d).2).sum) := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    rcases ha : (g a).eval d with ⟨cs, v⟩
    simp only [List.foldlM_cons, eval_monadBind, ha, eval_pure, List.append_nil, ih,
      List.flatMap_cons, List.map_cons, List.sum_cons, add_assoc]

/-- **Evaluating a verifier sum.** Under `eval`, `sumFin d f` returns the checks of
`f 0, …, f (d - 1)` concatenated in that order, and the sum of the summands' values. -/
theorem eval_sumFin {c : OracleScope} {R : Type} [AddCommMonoid R] (d : ℕ)
    (f : Fin d → VerifierComp c R) (data : c.bundle.Data) :
    (sumFin d f).eval data =
      ((List.finRange d).flatMap fun i => ((f i).eval data).1,
        ∑ i : Fin d, ((f i).eval data).2) := by
  rw [sumFin, eval_foldlM_add, zero_add, ← Fin.sum_univ_def]

/-- A verifier sum whose summands make no checks makes no checks and evaluates to the sum of the
summands' values. -/
theorem eval_sumFin_of_checks_eq_nil {c : OracleScope} {R : Type} [AddCommMonoid R] (d : ℕ)
    (f : Fin d → VerifierComp c R) (data : c.bundle.Data) (hcs : ∀ i, ((f i).eval data).1 = []) :
    (sumFin d f).eval data = ([], ∑ i : Fin d, ((f i).eval data).2) := by
  rw [eval_sumFin]
  simp [hcs]

/-! ### `for` loops

A verifier program may loop over a list with `for x in l do`, and may carry state across the
iterations with `let mut`. Lean elaborates such a loop to `forIn l init body`, where the body
returns `ForInStep.yield s` with the state `s` for the next iteration (or `ForInStep.done s` on
`break`). The lemmas below evaluate loops without `break`, in the two forms in which they appear
in proofs:

* `eval_forIn` and `eval_forIn_unit` evaluate `forIn` itself. They apply to a loop whose body
  makes binds before its final `pure`, which `simp` leaves as `forIn`.
* `eval_foldlM` and `eval_foldlM_unit` evaluate `List.foldlM`. When the body is a single program
  followed by `pure`, `simp` rewrites the loop to `List.foldlM` with core's
  `List.forIn_yield_eq_foldlM`. -/

/-- **Evaluating a monadic left fold.** `l.foldlM f init` makes the checks of `f s x` for the
elements `x` of `l`, in order. Here `s` is the state that the earlier steps returned, starting at
`init`. The fold returns the state after the last step. -/
@[simp] theorem eval_foldlM {c : OracleScope} {α σ : Type} (d : c.bundle.Data)
    (f : σ → α → VerifierComp c σ) (l : List α) (init : σ) :
    (l.foldlM f init).eval d =
      l.foldl (fun r x => (r.1 ++ ((f r.2 x).eval d).1, ((f r.2 x).eval d).2)) ([], init) := by
  suffices h : ∀ (cs : List VerifierCheck) (init : σ),
      (cs ++ ((l.foldlM f init).eval d).1, ((l.foldlM f init).eval d).2) =
        l.foldl (fun r x => (r.1 ++ ((f r.2 x).eval d).1, ((f r.2 x).eval d).2)) (cs, init) by
    simpa using h [] init
  induction l with
  | nil => intro cs init; simp
  | cons x l ih =>
    intro cs init
    simp only [List.foldlM_cons, eval_monadBind, List.foldl_cons, ← ih, List.append_assoc]

/-- **Evaluating a monadic fold without state.** When each step `f x` ignores the state and
returns `()`, `l.foldlM` makes the checks of `f x` for the elements `x` of `l`, in order. `simp`
produces this form from a loop `for x in l do f x`. -/
@[simp high] theorem eval_foldlM_unit {c : OracleScope} {α : Type} (d : c.bundle.Data)
    (f : α → VerifierComp c Unit) (l : List α) :
    (l.foldlM (fun _ x => f x) ()).eval d = (l.flatMap fun x => ((f x).eval d).1, ()) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.foldlM_cons, eval_monadBind, ih, List.flatMap_cons]

/-- **Evaluating a `for` loop.** Suppose the body `f` of the loop `forIn l init f` never stops the
loop: it returns `ForInStep.yield`, never `ForInStep.done`. Then the loop makes the checks of
`f x s` for the elements `x` of `l`, in order. Here `s` is the state that the earlier iterations
returned, starting at `init`. The loop returns the state after the last iteration.

Lean elaborates `for x in l do` with `let mut` state to such a loop. `simp` discharges the
hypothesis `hf` for a body that ends in `pure (ForInStep.yield _)` and has no `break`.

A body that branches with `if b then … else …` yields separately in each branch, and `simp` then
cannot discharge `hf` and leaves the loop unevaluated. The read-back is then done by hand. Expose
the loop with `simp only [program, VerifierComp.eval_monadBind]`, and rewrite with
`eval_forIn _ _ _ _ fun x _ _ => by by_cases h : b <;> simp [h]`. Then compare the fold with the
intended one pointwise, with `List.foldl_ext` and the same case split. The example
`conditionalClaim` in `ArkLibTest/Interactive/Choreo/Basic.lean` follows these steps. -/
@[simp] theorem eval_forIn {c : OracleScope} {α σ : Type} (d : c.bundle.Data) (l : List α)
    (init : σ) (f : α → σ → VerifierComp c (ForInStep σ))
    (hf : ∀ x ∈ l, ∀ s, ∃ s', ((f x s).eval d).2 = .yield s') :
    (forIn l init f).eval d =
      l.foldl (fun r x => (r.1 ++ ((f x r.2).eval d).1, ((f x r.2).eval d).2.value))
        ([], init) := by
  suffices h : ∀ (cs : List VerifierCheck) (init : σ),
      (cs ++ ((forIn l init f).eval d).1, ((forIn l init f).eval d).2) =
        l.foldl (fun r x => (r.1 ++ ((f x r.2).eval d).1, ((f x r.2).eval d).2.value))
          (cs, init) by
    simpa using h [] init
  induction l with
  | nil => intro cs init; simp
  | cons x l ih =>
    intro cs init
    obtain ⟨s', hs'⟩ := hf x List.mem_cons_self init
    rw [List.forIn_cons, eval_monadBind]
    simp only [hs', List.foldl_cons, ForInStep.value_yield]
    rw [← ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]
    simp

/-- **Evaluating a `for` loop without state.** If the body `f` of the loop `forIn l () f` never
stops the loop, the loop makes the checks of `f x ()` for the elements `x` of `l`, in order.

Lean elaborates `for x in l do body` without `let mut` to such a loop, with
`f x () = do body; pure (ForInStep.yield ())`. -/
@[simp high] theorem eval_forIn_unit {c : OracleScope} {α : Type} (d : c.bundle.Data)
    (l : List α) (f : α → Unit → VerifierComp c (ForInStep Unit))
    (hf : ∀ x ∈ l, ((f x ()).eval d).2 = .yield ()) :
    (forIn l () f).eval d = (l.flatMap fun x => ((f x ()).eval d).1, ()) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forIn_cons, eval_monadBind]
    simp only [hf x List.mem_cons_self, List.flatMap_cons]
    rw [ih fun y hy => hf y (List.mem_cons_of_mem _ hy)]

end VerifierComp

/-! ### Mode of a protocol spec (`Choreo.Mode`) -/

/-- Mode of a protocol spec: plain (`PlainPoly`, `plainRoles`) or oracle (`OraclePoly`,
`oracleRoles`). -/
inductive Mode : Type where
  /-- Plain protocols: every message is sent in the clear. -/
  | plain : Mode
  /-- Oracle protocols: a message may be sent as an oracle that the verifier queries. -/
  | oracle : Mode
deriving DecidableEq, Repr

namespace Mode

/-- Move polynomial functor of a mode. Because `Mode.Poly .plain` reduces to `PlainPoly` and
`Mode.Poly .oracle` reduces to `OraclePoly`, `Tree .plain` is definitionally `ProtocolSpec` and
`Tree .oracle` is definitionally `OracleProtocolSpec`. -/
@[reducible]
def Poly : Mode → PFunctor.{1, 0}
  | .plain => PlainPoly
  | .oracle => OraclePoly

/-- Role assignment of a mode (`plainRoles` or `oracleRoles`). -/
@[reducible]
def roles : (m : Mode) → PFunctor.Lens m.Poly rolePoly0
  | .plain => plainRoles
  | .oracle => oracleRoles

/-- Protocol spec type of a mode (`ProtocolSpec` for `.plain`, `OracleProtocolSpec` for
`.oracle`). -/
abbrev Tree (m : Mode) : Type 1 := FreeM m.Poly Unit

/-- Lean infers the mode `.oracle` from an `OracleProtocolSpec` where it expects a `Tree m`.
Unifying `Tree ?m` with `OracleProtocolSpec` would otherwise fail: it reduces to
`Mode.Poly ?m =?= OraclePoly`, and Lean cannot see that only `.oracle` solves it. With this hint, a
family `fun i => p i : ℕ → OracleProtocolSpec` fills an argument of type `ℕ → m.Tree` before
anything else fixes `m`, as in the `protocol` clause of a `repeat` line. -/
unif_hint treeOracle (m : Mode) where
  m =?= Mode.oracle
  ⊢ Tree m =?= OracleProtocolSpec

/-- Lean infers the mode `.plain` from a `ProtocolSpec` where it expects a `Tree m`, as
`treeOracle` does for `.oracle`. -/
unif_hint treePlain (m : Mode) where
  m =?= Mode.plain
  ⊢ Tree m =?= ProtocolSpec

/-- A public prover message of type `X`, followed by `rest`, as a protocol of mode `m`. -/
@[reducible]
def message : (m : Mode) → (X : Type) → (X → m.Tree) → m.Tree
  | .plain, X, rest => ProtocolSpec.message X rest
  | .oracle, X, rest => OracleProtocolSpec.message X rest

/-- A verifier challenge of type `C`, followed by `rest`, as a protocol of mode `m`. -/
@[reducible]
def challenge : (m : Mode) → (C : Type) → m.Tree → m.Tree
  | .plain, C, rest => ProtocolSpec.challenge C rest
  | .oracle, C, rest => OracleProtocolSpec.challenge C rest

end Mode

end Interactive.Choreo
