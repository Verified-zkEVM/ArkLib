/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Context
public import ArkLib.Interactive.Oracle.Accepts
public import ArkLib.Interactive.Oracle.Routing
public import ArkLib.Interactive.Security.Soundness

/-!
# The public part of a choreography, and the verifier it determines

A *choreography* (`Interactive.Choreo`, defined in `ArkLib.Interactive.Choreo.Basic`) is one
script that describes both parties of an interactive protocol: what the prover sends and how it
computes it, which challenges the verifier draws, and which checks the verifier makes. Projecting
the script onto one party gives that party's program; this is *endpoint projection* in the
choreographic-programming literature [CHY07, Mon23].

The verifier's projection never runs the prover's functions. This file therefore defines the
*public part* of a choreography, `Choreo.Public`, which has the same constructors as `Choreo`
minus the prover's message functions and private-state updates. A public script records exactly
what the verifier sees and does:

* the protocol spec (`m.Tree`, a plain `ProtocolSpec` or an `OracleProtocolSpec`);
* each prover message as a bound variable, and each oracle message as a handle the verifier can
  query;
* each challenge as a bound variable;
* the verifier's named checks and query computations (`VerifierComp`), and its output statement
  and output oracles.

`Choreo.Public` has five constructors: the six of `Choreo` except `proverUpdate`, the prover's
private step. A named check is the derived step `Choreo.Public.check name ok k`, defined as
`verifierRun (VerifierComp.check name ok) fun _ => k`, as for `Choreo.check`.

The verifier projections `Public.verifier`, `Public.oracleVerifier` and their acceptance
certificate `Public.oracleAccepts` are defined here, on the public part. `Choreo.toPublic` (in
`Basic.lean`) forgets the prover, and `Choreo.verifier s` is by definition
`Public.verifier (toPublic ∘ s)`. A verifier, its soundness statements and anything built from it
therefore depend only on the public script. In particular, a protocol whose honest prover is
noncomputable still has a computable verifier, by writing its public script directly.

## Main definitions

* `Choreo.Public m c Out StmtOut p`: a public script in mode `m` over oracle scope `c`, with
  output oracle bundle `Out` and output statement type `StmtOut`, whose protocol spec is
  `p : m.Tree`.
* `Choreo.PlainPublic`: a plain-mode public script with no input or output oracles.
* `Choreo.Public.check`: a named check of the verifier, derived from `verifierRun`.
* `Choreo.Public.eval`: the checks, output statement and output oracle data of a public script on
  a full transcript, computed from the concrete oracle data.
* `Choreo.Public.compile`: an oracle-mode public script, a view of the transcript and routes to
  the oracle data, compiled to one verifier computation `VerifierComp (.base FullB) StmtOut`.
* `Choreo.Public.outputMap`: the output oracles of an oracle-mode public script, as an oracle map.
* `Choreo.Public.verifier`: the plain `Interactive.Verifier` of a plain public script.
* `Choreo.Public.oracleVerifier`, `Choreo.Public.oracleAccepts`: the
  `Interactive.OracleVerifier` of an oracle-mode public script, and its
  `OracleVerifier.Accepts` certificate.

## Main statements

* `Choreo.Public.eval_check`, `Choreo.Public.compile_check`, `Choreo.Public.outputMap_check`: the
  rules of `eval`, `compile` and `outputMap` for a check.
* `Choreo.Public.eval_compile`, `Choreo.Public.outputMap_f`: on a full transcript, `compile` makes
  the checks of `eval` and returns its output statement, and `outputMap` materializes the output
  oracle data of `eval`.
* `Choreo.Public.verifier_verify_eq`, `Choreo.Public.verifier_validAcceptance_iff`: the plain
  verifier accepts exactly when every check of `eval` holds, and outputs the statement of `eval`.
* `Choreo.Public.oracleVerifier_verifyWith_eq`, `Choreo.Public.oracleVerifier_decisionOn_eq`,
  `Choreo.Public.oracleVerifier_validAcceptance_iff`: the same characterization for the oracle
  verifier, with the output oracle data.
* `Choreo.Public.oracleAccepts_claim`: the claim of the acceptance certificate is the output of
  `eval`.

## Implementation notes

* **Why a separate type.** Before this type existed, the verifier projections took a full
  `Choreo`, so a verifier's definition contained the honest prover's functions even though it
  never ran them. A `StageChain` built from such verifiers, and every soundness statement about
  them, then depended on the prover, and a noncomputable prover made the verifier noncomputable.
  `Choreo.Public` removes that dependency at the level of types.
* **Mode-indexed workers.** `compile` and `outputMap` interpret only oracle-mode scripts, but they
  are defined by structural recursion on `Public m c Out StmtOut p` for every mode `m`. Lean's
  structural recursion on an inductive family needs the index `m` to stay a variable, and
  `sendOracle` exists only at `m = .oracle`. Each worker therefore has a codomain family
  (`CompileType`, `OutputMapType`) that is `PUnit` at `.plain` and the intended function type at
  `.oracle`. On an oracle-mode script the worker's type reduces to the function type, so the
  worker is applied directly: `s.compile v route msgs`.
* **One compile worker.** `compile` turns the whole verifier side of a script into one
  `VerifierComp` program. The decision, the query program for the accepted statement and the
  accepted statement as a function of the oracle data are then `VerifierComp.run`,
  `VerifierComp.value` and `VerifierComp.eval` of the same program, and their agreement is
  `VerifierComp.simulate_run` and `VerifierComp.simulate_value`.
* **Output oracles outside the decision.** At `finish outputOracles decision`, the output oracles
  are `outputOracles`, a map from the oracle scope that does not see the output statement.
  Answering an output oracle query therefore runs no check of `decision`. A `verifierRun` before
  the leaf can still bind values that `outputOracles` uses; `outputMap` reruns that step's queries
  for each output query.
* **Routes.** The oracle data of a script at scope `c` is a function of the verifier's full oracle
  data `FullB` (the input oracles and the oracle messages on the view's path). `compile` carries
  this function as `route : OracleMap FullB c.bundle` and the oracle messages still to come as
  `msgs : OracleMap FullB (oracleMessageBundle p v.path)`. At each oracle message the head of
  `msgs` joins `route`.

## References

* [Carbone, M., Honda, K., and Yoshida, N., *Structured Communication-Centred Programming for Web
  Services*][CHY07]
* [Montesi, F., *Introduction to Choreographies*][Mon23]
-/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-! ### Public scripts -/

/-- **The public part of a choreography.** A public script of mode `m` (plain or oracle) over the
oracle scope `c` describes what the verifier sees and does in a protocol with protocol spec
`p : m.Tree`: the messages it receives, the challenges it draws, its checks and queries, and its
output statement of type `StmtOut` and output oracles `Out`. It has the constructors of `Choreo`
without the prover's message functions and private-state updates, so the verifier projections
defined on it cannot depend on the prover. `Choreo.toPublic` forgets the prover of a full script. -/
inductive Public :
    (m : Mode) → (c : OracleScope) → (Out : OracleBundle) → (StmtOut : Type) → m.Tree → Type 1
  /-- The verifier's last step. It runs `decision`, whose result is the output statement, and
  outputs the oracles `outputOracles`, a map from the current oracle scope that takes no input
  from `decision`. -/
  | finish {m : Mode} {c : OracleScope} {Out : OracleBundle} {StmtOut : Type}
      (outputOracles : OracleMap c.bundle Out) (decision : VerifierComp c StmtOut) :
      Public m c Out StmtOut (.pure ())
  /-- The prover sends a public message `x : X`, which enters the verifier's scope. The rest of
  the protocol may depend on `x`. -/
  | send {m : Mode} {c : OracleScope} {Out : OracleBundle} {StmtOut : Type}
      (X : Type) {rest : X → m.Tree} (k : (x : X) → Public m c Out StmtOut (rest x)) :
      Public m c Out StmtOut (m.message X rest)
  /-- The prover sends `x : X` as an oracle (oracle mode only). The verifier accesses `x` only
  through queries of the interface `I`. The oracle scope gains a slot for `x`, and the rest of the
  script receives a handle to that slot. The protocol spec of the rest of the protocol is fixed at
  this move and does not depend on `x`. -/
  | sendOracle {c : OracleScope} {Out : OracleBundle} {StmtOut : Type}
      (X : Type) (I : OracleInterface X) {rest : OracleProtocolSpec}
      (k : OracleHandle (.extend c (OracleBundle.of X I)) ⟨X, I⟩ →
        Public .oracle (.extend c (OracleBundle.of X I)) Out StmtOut rest) :
      Public .oracle c Out StmtOut (OracleProtocolSpec.oracle X I rest)
  /-- The verifier draws a public challenge `ch : C`, which enters its scope. The protocol spec of
  the rest of the protocol is fixed at this move and does not depend on `ch`. -/
  | challenge {m : Mode} {c : OracleScope} {Out : OracleBundle} {StmtOut : Type}
      (C : Type) {rest : m.Tree} (k : C → Public m c Out StmtOut rest) :
      Public m c Out StmtOut (m.challenge C rest)
  /-- The verifier runs a query-and-check computation `prog` in the middle of the protocol.
  Nothing is sent: the result `a : α` is bound for the rest of the script. -/
  | verifierRun {m : Mode} {c : OracleScope} {Out : OracleBundle} {StmtOut α : Type}
      {p : m.Tree} (prog : VerifierComp c α) (k : α → Public m c Out StmtOut p) :
      Public m c Out StmtOut p

/-- A plain-mode public script with no input or output oracles: the public part of a
`PlainChoreo`. -/
abbrev PlainPublic (StmtOut : Type) (p : ProtocolSpec) : Type 1 :=
  Public .plain (.base .empty) .empty StmtOut p

namespace Public

/-- **A named check in a public script.** The verifier checks the Boolean `ok` under the name
`name`, rejects if it is false, and continues with `k`. As for `Choreo.check`, a check is a
verifier program with no query and no result. It is therefore the step `verifierRun` with the
program `VerifierComp.check name ok` rather than a constructor. `compile` places the check before
every query of `k` (`compile_check`). -/
def check {m : Mode} {c : OracleScope} {Out : OracleBundle} {StmtOut : Type} {p : m.Tree}
    (name : String) (ok : Bool) (k : Public m c Out StmtOut p) : Public m c Out StmtOut p :=
  .verifierRun (VerifierComp.check name ok) fun _ => k

/-! ### Evaluation on a full transcript -/

/-- **Evaluation of a public script on a full transcript.** Given the concrete data
`d : c.bundle.Data` of the oracle scope and a full transcript, `eval` returns the list of the
verifier's named checks, the output statement and the output oracle data. An oracle message on
the transcript joins `d`. This is a pure, computable function: it answers every query of the
verifier from the concrete data. The verifier projections are characterized through it. -/
def eval : {m : Mode} → {c : OracleScope} → {Out : OracleBundle} → {StmtOut : Type} →
    {p : m.Tree} → Public m c Out StmtOut p → c.bundle.Data → Generic.Transcript m.roles p →
    List VerifierCheck × StmtOut × Out.Data
  | _, _, _, _, _, .finish outputOracles decision, d, _ =>
      let (cs, out) := decision.eval d
      (cs, out, outputOracles.f d)
  | .plain, _, _, _, _, .send _ k, d, ⟨x, tr⟩ => (k x).eval d tr
  | .oracle, _, _, _, _, .send _ k, d, ⟨x, tr⟩ => (k x).eval d tr
  | .oracle, c, _, _, _, .sendOracle X I k, d, ⟨x, tr⟩ =>
      (k (OracleMap.snd c.bundle (OracleBundle.of X I))).eval (d, x) tr
  | .plain, _, _, _, _, .challenge _ k, d, ⟨ch, tr⟩ => (k ch).eval d tr
  | .oracle, _, _, _, _, .challenge _ k, d, ⟨ch, tr⟩ => (k ch).eval d tr
  | _, _, _, _, _, .verifierRun prog k, d, tr =>
      let (cs₁, a) := prog.eval d
      let (cs₂, out, outD) := (k a).eval d tr
      (cs₁ ++ cs₂, out, outD)

/-- `eval` of a check: the check `⟨name, ok⟩` comes first, followed by the checks of the rest `k`,
and the output is that of `k`. -/
@[simp]
theorem eval_check {m : Mode} {c : OracleScope} {Out : OracleBundle} {StmtOut : Type}
    {p : m.Tree} (name : String) (ok : Bool) (k : Public m c Out StmtOut p) (d : c.bundle.Data)
    (tr : Generic.Transcript m.roles p) :
    (check name ok k).eval d tr =
      let (cs, out, outD) := k.eval d tr
      (⟨name, ok⟩ :: cs, out, outD) :=
  rfl

private theorem eval_checks_ite_eq_some_iff {α β : Type} (ev : List VerifierCheck × α × β)
    (out : α) :
    (if ev.1.all VerifierCheck.holds then some ev.2.1 else none) = some out ↔
      (∀ chk ∈ ev.1, chk.holds = true) ∧ ev.2.1 = out := by
  by_cases h : ev.1.all VerifierCheck.holds = true
  · have hall : ∀ chk ∈ ev.1, chk.holds = true := List.all_eq_true.mp h
    simp only [h, ↓reduceIte, Option.some.injEq]
    exact ⟨fun heq => ⟨hall, heq⟩, fun ⟨_, heq⟩ => heq⟩
  · have hnot : ¬ ∀ chk ∈ ev.1, chk.holds = true :=
      fun hall => h (List.all_eq_true.mpr hall)
    simp only [h]
    exact ⟨fun hc => (Option.some_ne_none _ hc.symm).elim, fun ⟨hall, _⟩ => (hnot hall).elim⟩

/-! ### The plain verifier -/

/-- **The verifier of a plain public script.** On input statement `stmt` and transcript `tr` it
evaluates `s stmt` on `tr`, accepts exactly when every check holds, and then outputs the
statement that `eval` computes. Its oracle specification is empty: a plain script makes no
oracle queries. -/
def verifier {StmtIn StmtOut : Type} {p : ProtocolSpec} (s : StmtIn → PlainPublic StmtOut p) :
    Verifier ([]ₒ : OracleSpec PEmpty.{1}) p StmtIn StmtOut where
  verify stmt tr := OptionT.mk (pure (
    let ev := (s stmt).eval () tr
    if ev.1.all VerifierCheck.holds then some ev.2.1 else none))

/-- The plain verifier's decision on `tr` is the check outcome and output statement of `eval`. -/
theorem verifier_verify_eq {StmtIn StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainPublic StmtOut p) (stmt : StmtIn) (tr : Transcript p) :
    ((verifier s).verify stmt tr).run = pure (
      if ((s stmt).eval () tr).1.all VerifierCheck.holds then
        some ((s stmt).eval () tr).2.1
      else none) :=
  rfl

/-- The plain verifier outputs `out` on `tr` exactly when every check of `eval` holds and the
output statement of `eval` is `out`. This is the form soundness proofs use. -/
theorem verifier_verify_eq_some_iff {StmtIn StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainPublic StmtOut p) (stmt : StmtIn) (tr : Transcript p) (out : StmtOut) :
    ((verifier s).verify stmt tr).run = pure (some out) ↔
      (∀ chk ∈ ((s stmt).eval () tr).1, chk.holds = true) ∧
      ((s stmt).eval () tr).2.1 = out := by
  rw [verifier_verify_eq, OracleComp.pure_inj _ _]
  exact eval_checks_ite_eq_some_iff ((s stmt).eval () tr) out

/-- The plain verifier accepts `tr` validly into `outputLanguage` exactly when every check of
`eval` holds and the output statement of `eval` lies in `outputLanguage`. The verifier makes no
oracle queries, so the oracle implementation `impl` and its state play no role. -/
theorem verifier_validAcceptance_iff {σ : Type} [Nonempty σ] {StmtIn StmtOut : Type}
    {p : ProtocolSpec} (s : StmtIn → PlainPublic StmtOut p)
    (impl : QueryImpl ([]ₒ : OracleSpec PEmpty.{1}) (StateT σ ProbComp))
    (stmt : StmtIn) (tr : Transcript p) (outputLanguage : Set StmtOut) :
    (verifier s).validAcceptanceWithImpl impl stmt tr outputLanguage ↔
      (∀ chk ∈ ((s stmt).eval () tr).1, chk.holds = true) ∧
      ((s stmt).eval () tr).2.1 ∈ outputLanguage := by
  rw [Verifier.validAcceptance_iff_support]
  simp only [verifier, OptionT.run_mk, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨_, out, _, ⟨hsome, -⟩, hout⟩
    have ⟨hall, heq⟩ := (eval_checks_ite_eq_some_iff ((s stmt).eval () tr) out).mp hsome.symm
    exact ⟨hall, heq ▸ hout⟩
  · rintro ⟨hall, hout⟩
    obtain ⟨st⟩ := ‹Nonempty σ›
    have hsome := (eval_checks_ite_eq_some_iff ((s stmt).eval () tr)
      ((s stmt).eval () tr).2.1).mpr ⟨hall, rfl⟩
    exact ⟨st, ((s stmt).eval () tr).2.1, st, ⟨hsome.symm, rfl⟩, hout⟩

/-! ### Compiling the verifier side of an oracle script -/

/-- The type of `compile` at mode `m`: `PUnit` for plain scripts, which `compile` does not
interpret, and the compiler's function type for oracle scripts. See the module's implementation
notes for why the worker is mode-indexed. -/
def CompileType (FullB : OracleBundle) (c : OracleScope) (StmtOut : Type) :
    (m : Mode) → m.Tree → Type 1
  | .plain, _ => PUnit
  | .oracle, p =>
      (v : ViewTranscript p) → OracleMap FullB c.bundle →
        OracleMap FullB (oracleMessageBundle p v.path) → VerifierComp (.base FullB) StmtOut

/-- **The verifier side of an oracle script as one verifier computation.** `compile` returns the
`VerifierComp` program over `FullB` that makes every check and query of the script along the
verifier's view `v` of the transcript, and returns its output statement. The route `route` goes
from the verifier's full oracle data `FullB` to the current scope. The route `msgs` goes to the
oracle messages still to come on `v`'s path. Each oracle message moves from `msgs` into the scope;
each `verifierRun`, including a check, and the final `decision` run their programs along `route`.
Plain scripts are sent to `PUnit.unit`.

`compile` builds the program after a check whether or not the check holds. A `check` becomes
`.checkThen name ok rest` with `rest` already in place (`compile_check`). `VerifierComp.bind`
applies the continuation of a `verifierRun` as soon as its program returns. `VerifierComp.run`
rejects at the first failed check and makes no later query. The verdict and the oracle queries
are therefore those of a verifier that stops there. A rejecting transcript can still cost pure
work after the failed check, up to the next query. -/
def compile {FullB Out : OracleBundle} {StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    Public m c Out StmtOut p → CompileType FullB c StmtOut m p
  | .plain, _, _, _ => PUnit.unit
  | .oracle, _, _, .finish _ decision => fun _ route _ =>
      decision.mapBundle (c' := .base FullB) route
  | .oracle, _, _, .send _ k => fun ⟨x, v⟩ route msgs => compile (k x) v route msgs
  | .oracle, c, _, .sendOracle X I k => fun ⟨⟨⟩, v⟩ route msgs =>
      compile (k (OracleMap.snd c.bundle (OracleBundle.of X I))) v
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs)
  | .oracle, _, _, .challenge _ k => fun ⟨ch, v⟩ route msgs => compile (k ch) v route msgs
  | .oracle, _, _, .verifierRun prog k => fun v route msgs =>
      (prog.mapBundle (c' := .base FullB) route).bind fun a => compile (k a) v route msgs

/-- `compile` of a check is the check followed by the compiled rest: the compiled verifier makes
the check before every query of `k`. -/
@[simp]
theorem compile_check {FullB Out : OracleBundle} {c : OracleScope} {StmtOut : Type}
    {p : OracleProtocolSpec} (name : String) (ok : Bool) (k : Public .oracle c Out StmtOut p)
    (v : ViewTranscript p) (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p v.path)) :
    (check name ok k).compile v route msgs = .checkThen name ok (k.compile v route msgs) :=
  rfl

/-- The type of `outputMap` at mode `m`: `PUnit` for plain scripts, which `outputMap` does not
interpret, and an oracle map into the output oracles for oracle scripts. -/
def OutputMapType (FullB : OracleBundle) (c : OracleScope) (Out : OracleBundle) :
    (m : Mode) → m.Tree → Type
  | .plain, _ => PUnit
  | .oracle, p =>
      (v : ViewTranscript p) → OracleMap FullB c.bundle →
        OracleMap FullB (oracleMessageBundle p v.path) → OracleMap FullB Out

/-- **The output oracles of an oracle script along a view.** With `v`, `route` and `msgs` as in
`compile`, `outputMap` is the oracle map from the verifier's full oracle data to the output
oracles: `outputOracles.comp route` at the leaf `finish outputOracles decision`. It does not run
the checks of `decision`. Values bound by an earlier `verifierRun` are recomputed with that step's
queries (`OracleMap.bind`) whenever an output oracle is queried. Plain scripts are sent to
`PUnit.unit`. -/
def outputMap {FullB Out : OracleBundle} {StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} →
    Public m c Out StmtOut p → OutputMapType FullB c Out m p
  | .plain, _, _, _ => PUnit.unit
  | .oracle, _, _, .finish outputOracles _ => fun _ route _ => outputOracles.comp route
  | .oracle, _, _, .send _ k => fun ⟨x, v⟩ route msgs => outputMap (k x) v route msgs
  | .oracle, c, _, .sendOracle X I k => fun ⟨⟨⟩, v⟩ route msgs =>
      outputMap (k (OracleMap.snd c.bundle (OracleBundle.of X I))) v
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs)
  | .oracle, _, _, .challenge _ k => fun ⟨ch, v⟩ route msgs => outputMap (k ch) v route msgs
  | .oracle, _, _, .verifierRun prog k => fun v route msgs =>
      OracleMap.bind (prog.value route) (fun d => (prog.eval (route.f d)).2)
        (fun d => VerifierComp.simulate_value route d prog)
        fun a => outputMap (k a) v route msgs

/-- A check does not change the output oracles: `outputMap` of a check is that of the rest. -/
@[simp]
theorem outputMap_check {FullB Out : OracleBundle} {c : OracleScope} {StmtOut : Type}
    {p : OracleProtocolSpec} (name : String) (ok : Bool) (k : Public .oracle c Out StmtOut p)
    (v : ViewTranscript p) (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p v.path)) :
    (check name ok k).outputMap v route msgs = k.outputMap v route msgs :=
  rfl

private def EvalCompileProp (FullB Out : OracleBundle) (StmtOut : Type) :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → Public m c Out StmtOut p → Prop
  | .plain, _, _, _ => True
  | .oracle, _, _, s =>
      ∀ (tr : OracleTranscript _) (route : OracleMap FullB _)
        (msgs : OracleMap FullB (oracleMessageBundle _ (toView _ tr).path)) (fullData : FullB.Data),
        msgs.f fullData = viewMessages _ tr →
        VerifierComp.eval (c := .base FullB) fullData (s.compile (toView _ tr) route msgs) =
          ((s.eval (route.f fullData) tr).1, (s.eval (route.f fullData) tr).2.1) ∧
        (s.outputMap (toView _ tr) route msgs).f fullData = (s.eval (route.f fullData) tr).2.2

private theorem eval_compile_aux {FullB Out : OracleBundle} {StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {p : m.Tree} → (s : Public m c Out StmtOut p) →
    EvalCompileProp FullB Out StmtOut s
  | .plain, _, _, _ => trivial
  | .oracle, _, _, .finish _ decision => fun ⟨⟩ route _ fullData _ =>
      ⟨by simp only [compile, eval, VerifierComp.eval_mapBundle], rfl⟩
  | .oracle, _, _, .send _ k => fun ⟨x, tr⟩ route msgs fullData hmsgs =>
      eval_compile_aux (k x) tr route msgs fullData hmsgs
  | .oracle, c, _, .sendOracle X I k => fun ⟨x, tr⟩ route msgs fullData hmsgs => by
      have hsnd : ((OracleMap.snd (OracleBundle.of X I) _).comp msgs).f fullData =
          viewMessages _ tr := by
        change (msgs.f fullData).2 = viewMessages _ tr
        rw [hmsgs]
        rfl
      have ih := eval_compile_aux (k (OracleMap.snd c.bundle (OracleBundle.of X I))) tr
        (route.pair ((OracleMap.fst _ _).comp msgs))
        ((OracleMap.snd (OracleBundle.of X I) _).comp msgs) fullData hsnd
      have hpair : (route.pair ((OracleMap.fst (OracleBundle.of X I) _).comp msgs)).f fullData =
          (route.f fullData, x) := by
        change (route.f fullData, (msgs.f fullData).1) = _
        rw [hmsgs]
        rfl
      rw [hpair] at ih
      exact ih
  | .oracle, _, _, .challenge _ k => fun ⟨ch, tr⟩ route msgs fullData hmsgs =>
      eval_compile_aux (k ch) tr route msgs fullData hmsgs
  | .oracle, _, _, .verifierRun prog k => fun tr route msgs fullData hmsgs => by
      have ⟨ih1, ih2⟩ := eval_compile_aux (k (prog.eval (route.f fullData)).2) tr route msgs
        fullData hmsgs
      refine ⟨?_, ?_⟩
      · change VerifierComp.eval (c := .base FullB) fullData
          ((prog.mapBundle (c' := .base FullB) route).bind
            fun a => (k a).compile (toView _ tr) route msgs) = _
        simp only [VerifierComp.eval_bind, VerifierComp.eval_mapBundle, ih1, eval]
      · simpa [outputMap, OracleMap.bind, eval] using ih2

/-- **What the compiled verifier computes.** On the view of a full transcript `tr`, with `msgs`
answering the oracle messages of `tr`, the compiled program makes the checks of `eval` and
returns its output statement, evaluated at the scope data `route.f fullData`. -/
theorem eval_compile {FullB Out : OracleBundle} {c : OracleScope} {StmtOut : Type}
    {p : OracleProtocolSpec} (s : Public .oracle c Out StmtOut p) (tr : OracleTranscript p)
    (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p (toView p tr).path)) (fullData : FullB.Data)
    (hmsgs : msgs.f fullData = viewMessages p tr) :
    VerifierComp.eval (c := .base FullB) fullData (s.compile (toView p tr) route msgs) =
      ((s.eval (route.f fullData) tr).1, (s.eval (route.f fullData) tr).2.1) :=
  (eval_compile_aux s tr route msgs fullData hmsgs).1

/-- **What the output oracles hold.** On the view of a full transcript `tr`, with `msgs`
answering the oracle messages of `tr`, the output oracle data is that of `eval`. -/
theorem outputMap_f {FullB Out : OracleBundle} {c : OracleScope} {StmtOut : Type}
    {p : OracleProtocolSpec} (s : Public .oracle c Out StmtOut p) (tr : OracleTranscript p)
    (route : OracleMap FullB c.bundle)
    (msgs : OracleMap FullB (oracleMessageBundle p (toView p tr).path)) (fullData : FullB.Data)
    (hmsgs : msgs.f fullData = viewMessages p tr) :
    (s.outputMap (toView p tr) route msgs).f fullData = (s.eval (route.f fullData) tr).2.2 :=
  (eval_compile_aux s tr route msgs fullData hmsgs).2

/-! ### The oracle verifier and its acceptance certificate -/

/-- **The oracle verifier of an oracle public script.** On input statement `stmt` and view `v`,
its decision runs the compiled program `(s stmt).compile v` as an oracle computation over the
input oracles and the oracle messages on `v`'s path. It rejects at the first failed check and
makes no later query; the pure work of `compile` after that check is not skipped (see `compile`).
Its output oracles are `(s stmt).outputMap v`. -/
def oracleVerifier {In Out : OracleBundle} {StmtIn StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Public .oracle (.base In) Out StmtOut p) :
    OracleVerifier p StmtIn StmtOut In Out where
  verify stmt v :=
    ((s stmt).compile v (OracleMap.fst In _) (OracleMap.snd In _)).run (OracleMap.id _)
  outputMap stmt v := (s stmt).outputMap v (OracleMap.fst In _) (OracleMap.snd In _)

/-- **The acceptance certificate of `oracleVerifier s`.** The accepted statement is the value of
the compiled program on the oracle data, its query program is the same program with the checks
skipped (`VerifierComp.value`), and a decision that accepts returns that value
(`VerifierComp.simulate_run`). Stage chains use this certificate to compose the verifier. -/
def oracleAccepts {In Out : OracleBundle} {StmtIn StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Public .oracle (.base In) Out StmtOut p) :
    (oracleVerifier s).Accepts where
  out stmt v data :=
    (VerifierComp.eval (c := .base _) data
      ((s stmt).compile v (OracleMap.fst In _) (OracleMap.snd In _))).2
  outQ stmt v :=
    ((s stmt).compile v (OracleMap.fst In _) (OracleMap.snd In _)).value (OracleMap.id _)
  simulateQ_outQ stmt v data := VerifierComp.simulate_value (c := .base _) (OracleMap.id _) data _
  accepted stmt v data t h := by
    have h' := (VerifierComp.simulate_run (c := .base _) (OracleMap.id _) data
      ((s stmt).compile v (OracleMap.fst In _) (OracleMap.snd In _))).symm.trans h
    split_ifs at h'
    exact (Option.some.inj h').symm

/-- **The claim of `oracleAccepts s` is the output of `eval`.** On input `x` and a full transcript
`tr`, the claimed statement and output oracle data are those of `(s x.1).eval x.2 tr`, whether or
not the checks hold. -/
theorem oracleAccepts_claim {In Out : OracleBundle} {StmtIn StmtOut : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Public .oracle (.base In) Out StmtOut p)
    (x : StmtIn × In.Data) (tr : OracleTranscript p) :
    (oracleAccepts s).claim x tr = (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) :=
  Prod.ext
    (congrArg Prod.snd ((s x.1).eval_compile tr (OracleMap.fst In _) (OracleMap.snd In _)
      (x.2, viewMessages p tr) rfl))
    ((s x.1).outputMap_f tr (OracleMap.fst In _) (OracleMap.snd In _) (x.2, viewMessages p tr) rfl)

/-- **The oracle verifier on a full transcript.** On input oracle data `inData` and full
transcript `tr`, `oracleVerifier s` accepts exactly when every check of `eval` holds, and then
outputs the statement of `eval`; its output oracle data is that of `eval`. -/
theorem oracleVerifier_verifyWith_eq {In Out : OracleBundle} {StmtIn StmtOut : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Public .oracle (.base In) Out StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : OracleTranscript p) :
    (oracleVerifier s).verifyWith stmt (toView p tr) (inData, viewMessages p tr) =
      (if ((s stmt).eval inData tr).1.all VerifierCheck.holds then
        some ((s stmt).eval inData tr).2.1
      else none) ∧
    ((oracleVerifier s).outputMap stmt (toView p tr)).f (inData, viewMessages p tr) =
      ((s stmt).eval inData tr).2.2 := by
  refine ⟨?_, (s stmt).outputMap_f tr (OracleMap.fst In _) (OracleMap.snd In _)
    (inData, viewMessages p tr) rfl⟩
  refine (VerifierComp.simulate_run (c := .base _) (OracleMap.id _) (inData, viewMessages p tr)
    ((s stmt).compile (toView p tr) (OracleMap.fst In _) (OracleMap.snd In _))).trans ?_
  exact congrArg (fun r => if r.1.all VerifierCheck.holds then some r.2 else none)
    ((s stmt).eval_compile tr (OracleMap.fst In _) (OracleMap.snd In _)
      (inData, viewMessages p tr) rfl)

/-- The decision of `oracleVerifier s` on a full transcript (`OracleVerifier.decisionOn`) is the
output statement and output oracle data of `eval` if every check holds, and `none` otherwise. -/
theorem oracleVerifier_decisionOn_eq {In Out : OracleBundle} {StmtIn StmtOut : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Public .oracle (.base In) Out StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : OracleTranscript p) :
    (oracleVerifier s).decisionOn (stmt, inData) tr =
      if ((s stmt).eval inData tr).1.all VerifierCheck.holds then
        some (((s stmt).eval inData tr).2.1, ((s stmt).eval inData tr).2.2)
      else none := by
  unfold OracleVerifier.decisionOn
  have hve := oracleVerifier_verifyWith_eq s stmt inData tr
  rw [hve.1, hve.2]
  cases ((s stmt).eval inData tr).1.all VerifierCheck.holds <;> rfl

/-- `oracleVerifier s` outputs `out` on a full transcript exactly when every check of `eval` holds
and the output statement of `eval` is `out`. This is the form soundness proofs use. -/
theorem oracleVerifier_verifyWith_eq_some_iff {In Out : OracleBundle} {StmtIn StmtOut : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Public .oracle (.base In) Out StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : OracleTranscript p) (out : StmtOut) :
    (oracleVerifier s).verifyWith stmt (toView p tr) (inData, viewMessages p tr) = some out ↔
      (∀ chk ∈ ((s stmt).eval inData tr).1, chk.holds = true) ∧
      ((s stmt).eval inData tr).2.1 = out := by
  rw [(oracleVerifier_verifyWith_eq s stmt inData tr).1]
  exact eval_checks_ite_eq_some_iff ((s stmt).eval inData tr) out

/-- `oracleVerifier s` accepts a full transcript validly into `outputLanguage` exactly when every
check of `eval` holds and the output statement and output oracle data of `eval` lie in
`outputLanguage`. Round-by-round soundness proofs use this form. -/
theorem oracleVerifier_validAcceptance_iff {In Out : OracleBundle} {StmtIn StmtOut : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Public .oracle (.base In) Out StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : OracleTranscript p)
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out)) :
    (oracleVerifier s).validAcceptance (stmt, inData) tr outputLanguage ↔
      (∀ chk ∈ ((s stmt).eval inData tr).1, chk.holds = true) ∧
      (((s stmt).eval inData tr).2.1, ((s stmt).eval inData tr).2.2) ∈ outputLanguage := by
  rw [OracleVerifier.validAcceptance_iff_verifyWith]
  have hve := oracleVerifier_verifyWith_eq s stmt inData tr
  constructor
  · rintro ⟨out, hsome, hout⟩
    rw [hve.1, eval_checks_ite_eq_some_iff] at hsome
    rw [hve.2, ← hsome.2] at hout
    exact ⟨hsome.1, hout⟩
  · rintro ⟨hall, hout⟩
    refine ⟨((s stmt).eval inData tr).2.1, ?_, ?_⟩
    · rw [hve.1, eval_checks_ite_eq_some_iff]
      exact ⟨hall, rfl⟩
    · rw [hve.2]
      exact hout

end Public

end Interactive.Choreo
