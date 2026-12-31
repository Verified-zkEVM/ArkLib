/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Public

/-!
# Choreographies for interactive proofs (`Choreo`)

A *choreography* is one script that describes every party of a protocol together. This module
defines `Choreo`, the choreographies of two-party interactive proofs and interactive oracle
reductions. A script says, in protocol order, what the prover sends and how it computes the
message, which challenges the verifier draws, and which checks and oracle queries the verifier
makes. *Endpoint projection* reads off each party's program from the script [CHY07, Mon23]:

* the verifier projections `Choreo.verifier` (plain mode) and `Choreo.oracleVerifier`
  (oracle mode), with the acceptance certificate `Choreo.oracleAccepts`, in this file;
* the prover projections `Choreo.prover`, `Choreo.oracleProver` and the reductions
  `Choreo.reduction`, `Choreo.oracleReduction`, in `ArkLib.Interactive.Choreo.Projection`.

Writing both parties in one script keeps them in step: the protocol spec, the order of messages
and the verifier's view are each written once, and the projections agree on them by construction.

A script `Choreo m c Out P Q StmtOut p` has these indices.

* `m : Mode` is `.plain` for a `ProtocolSpec` or `.oracle` for an `OracleProtocolSpec`, and
  `p : m.Tree` is the protocol spec that the script generates.
* `c : OracleScope` lists the oracles in the verifier's scope: the input oracles, then one slot
  per oracle message so far. The verifier queries them through `VerifierComp`.
* `P` and `Q` are the types of the honest prover's private state at the start and at the end.
  Private state appears only as these type indices, never as a value in public scope, so Lean's
  typing guarantees that no verifier check reads it.
* `StmtOut` and `Out` are the output statement type and the output oracle bundle.

Public messages, challenges, oracle handles and the results of verifier computations enter scope
as bound variables of the continuation. The rest of the protocol may depend on a public message,
but not on a challenge or an oracle message; the constructors' types enforce this.

`Choreo` has six constructors. Three are the moves of the protocol: `send` (a public message),
`sendOracle` (an oracle message, in oracle mode only) and `challenge`. Two are local steps that
send nothing: `proverUpdate`, which changes the prover's private state, and `verifierRun`, which
runs a verifier program and binds its result. The last is `finish`, the verifier's final
computation. A named check is a derived step: `Choreo.check name ok k` is
`verifierRun (VerifierComp.check name ok) fun _ => k`, since a check is a verifier program that
makes no query and returns no result.

`Choreo.toPublic` forgets the prover's message functions and private-state updates, and gives the
public part `Choreo.Public` (in `ArkLib.Interactive.Choreo.Public`). The verifier projections are
defined on the public part, so they do not depend on the honest prover.

## Main definitions

* `Choreo`: a choreography of a two-party interactive proof (plain mode) or interactive oracle
  reduction (oracle mode).
* `PlainChoreo`: a plain-mode choreography with no input or output oracles.
* `Choreo.check`: a named check of the verifier, derived from `verifierRun`.
* `Choreo.done`, `Choreo.plainDone`, `Choreo.sendDet`, `Choreo.plainSend`, `Choreo.plainSendDet`,
  `Choreo.sendOracleDet`, `Choreo.plainProverUpdate`: smart constructors for common steps.
* `Choreo.mapBundle`: move a script to a larger oracle scope along an `OracleMap`.
* `Choreo.eval`: the checks, output statement and output oracle data of a script on a full
  transcript, computed from the concrete oracle data.
* `Choreo.toPublic`: the public part of a script.
* `Choreo.verifier`: the plain `Interactive.Verifier` of a plain script.
* `Choreo.oracleVerifier`, `Choreo.oracleAccepts`: the `Interactive.OracleVerifier` of an oracle
  script and its `OracleVerifier.Accepts` certificate.

## Main statements

* `Choreo.eval_check`, `Choreo.mapBundle_check`, `Choreo.toPublic_check`: the rules of `eval`,
  `mapBundle` and `toPublic` for a check.
* `Choreo.eval_mapBundle`: `mapBundle` changes `eval` only by the oracle map.
* `Choreo.eval_toPublic`: the public part evaluates as the script does.
* `Choreo.verifier_verify_eq`, `Choreo.verifier_verify_eq_some_iff`,
  `Choreo.verifier_validAcceptance_iff`: the plain verifier accepts exactly when every check of
  `eval` holds, and then outputs the statement of `eval`.
* `Choreo.oracleVerifier_verifyWith_eq`, `Choreo.oracleVerifier_decisionOn_eq`,
  `Choreo.oracleVerifier_verifyWith_eq_some_iff`, `Choreo.oracleVerifier_validAcceptance_iff`:
  the same characterization for the oracle verifier, with the output oracle data.
* `Choreo.oracleAccepts_claim`: the claim of the acceptance certificate is the output of
  `eval`.

## Implementation notes

* `eval` is defined by its own recursion rather than as `toPublic` followed by `Public.eval`, so
  that `dsimp only [Choreo.eval]` unfolds it on a concrete script. `eval_toPublic` relates the
  two.
* `Choreo.check` is a `def`, not a constructor. The interpreters have no case for it: they
  interpret it through its `verifierRun` step. Each interpreter has a lemma for checks
  (`eval_check`, `toPublic_check` and the others), proved by `rfl` and tagged `@[simp]` except
  `jointRunAux_check`. `check` itself is neither `@[simp]` nor reducible, so that `simp` and
  `dsimp` rewrite with these lemmas and goals still read as checks. Proofs by `rfl` unfold it.
* `sendOracle` gives its continuation an abstract handle. Every interpreter passes
  `OracleMap.snd c.bundle (OracleBundle.of X I)`, the handle to the newest slot.
* The verifier projections are `abbrev`s for the projections of the public part. Their
  characterization theorems are stated with `Choreo.eval`, which proofs about concrete scripts
  unfold.

## References

* [Carbone, M., Honda, K., and Yoshida, N., *Structured Communication-Centred Programming for Web
  Services*][CHY07]
* [Montesi, F., *Introduction to Choreographies*][Mon23]
* [Cruz-Filipe, L., Montesi, F., and Peressotti, M., *Formalising a Turing-Complete Choreographic
  Language in Coq*][CMP21]
* Cslib Mech choreographic language formalization
  (https://github.com/leanprover/cslib, `Cslib/Languages/Mech/Choreography/`).
-/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

/-! ### Core `Choreo` type and smart constructors -/

/-- **A choreography of a two-party interactive reduction.** A script
`s : Choreo m c Out P Q StmtOut p` describes, in protocol order, the honest prover's messages and
private computation, the verifier's challenges, and the verifier's checks and oracle queries for
the protocol `p`. It ends with the output statement and output oracles.

The six constructors are the core of the language. A named check is not among them: it is the
derived step `Choreo.check`, a `verifierRun` of one `VerifierComp.check`.

* `m`: the protocol mode, `.plain` (`ProtocolSpec`) or `.oracle` (`OracleProtocolSpec`).
* `c`: the oracles the verifier can query so far: the input oracles, then one slot per oracle
  message. Each `sendOracle` adds a slot on the right.
* `Out`: the output oracle bundle.
* `P`, `Q`: the types of the honest prover's private state at the start and at the end. They are
  only type indices, so no verifier check can read a private value.
* `StmtOut`: the output statement type.
* `p`: the protocol (`ProtocolSpec` or `OracleProtocolSpec`) whose moves the script describes. -/
inductive Choreo :
    (m : Mode) → (c : OracleScope) → (Out : OracleBundle) → (P Q StmtOut : Type) →
    m.Tree → Type 1
  /-- The verifier's last step. It runs `decision`, a verifier computation that may query the
  oracles in scope and make named checks, and whose result is the output statement. Whether the
  verifier accepts depends on the checks of the whole script, not on that result: under
  `VerifierComp.eval`, `decision` returns an output statement even when a check fails. The output
  oracles are `outputOracles`, a map from the oracles in scope. The map takes no input from
  `decision`, and answering a query to an output oracle does not run `decision`. -/
  | finish {m : Mode} {c : OracleScope} {Out : OracleBundle} {Q StmtOut : Type}
      (outputOracles : OracleMap c.bundle Out) (decision : VerifierComp c StmtOut) :
      Choreo m c Out Q Q StmtOut (.pure ())
  /-- The prover sends the public message `x : X`. It computes `x` and its next private state with
  `msg`, from its private state and the data of the oracles in scope (the input oracles and every
  oracle message so far). The verifier reads `x`, and the rest of the protocol `rest x` and the
  next private-state type `P' x` may depend on it. -/
  | send {m : Mode} {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
      (X : Type) {P' : X → Type} {rest : X → m.Tree}
      (msg : P → c.bundle.Data → ProbComp ((x : X) × P' x))
      (k : (x : X) → Choreo m c Out (P' x) Q StmtOut (rest x)) :
      Choreo m c Out P Q StmtOut (m.message X rest)
  /-- The prover sends `x : X` as an oracle (oracle mode only). The verifier accesses `x` only
  through queries of the interface `I`. An interface whose answers determine `x`, such as
  `OracleInterface.instDefault`, reveals all of `x`. The prover computes `x` and its next private
  state with `msg`, as for `send`. The oracle scope gains a slot for `x`, and the rest of the script
  `k` receives a handle to that slot, through which the verifier queries `x`. The protocol spec
  `rest` of the rest of the protocol is fixed at this move and does not depend on `x`; later steps
  may still use query answers. Every interpreter passes
  `OracleMap.snd c.bundle (OracleBundle.of X I)`, the handle to the newest slot. -/
  | sendOracle {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
      (X : Type) (I : OracleInterface X) {P' : Type} {rest : OracleProtocolSpec}
      (msg : P → c.bundle.Data → ProbComp (X × P'))
      (k : OracleHandle (.extend c (OracleBundle.of X I)) ⟨X, I⟩ →
        Choreo .oracle (.extend c (OracleBundle.of X I)) Out P' Q StmtOut rest) :
      Choreo .oracle c Out P Q StmtOut (OracleProtocolSpec.oracle X I rest)
  /-- The verifier draws a public challenge `ch : C`. Later steps may use `ch`, but the protocol
  spec `rest` of the rest of the protocol is fixed at this move and does not depend on it. -/
  | challenge {m : Mode} {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
      (C : Type) {rest : m.Tree}
      (k : C → Choreo m c Out P Q StmtOut rest) :
      Choreo m c Out P Q StmtOut (m.challenge C rest)
  /-- The prover updates its private state with `step`, which may read the data of the oracles in
  scope. Nothing is sent, and the verifier does not see this step. -/
  | proverUpdate {m : Mode} {c : OracleScope} {Out : OracleBundle} {P P' Q StmtOut : Type}
      {p : m.Tree}
      (step : P → c.bundle.Data → ProbComp P')
      (k : Choreo m c Out P' Q StmtOut p) :
      Choreo m c Out P Q StmtOut p
  /-- The verifier runs `prog`, which may query the oracles in scope and make named checks, in the
  middle of the script. Nothing is sent: the result `a : α` is bound for the rest of the script
  `k`. The prover's projection computes the same `a` from the oracle data. -/
  | verifierRun {m : Mode} {c : OracleScope} {Out : OracleBundle} {P Q StmtOut α : Type}
      {p : m.Tree}
      (prog : VerifierComp c α)
      (k : α → Choreo m c Out P Q StmtOut p) :
      Choreo m c Out P Q StmtOut p

/-- A plain-mode choreography with no input or output oracles: a script for a plain interactive
proof. -/
abbrev PlainChoreo (P Q StmtOut : Type) (p : ProtocolSpec) : Type 1 :=
  Choreo .plain (.base .empty) .empty P Q StmtOut p

namespace Choreo

/-- The end of a script whose last step makes no queries or checks: the output statement is `out`
and the output oracles are `outputOracles`. -/
abbrev done {m : Mode} {c : OracleScope} {Out : OracleBundle} {Q StmtOut : Type}
    (out : StmtOut) (outputOracles : OracleMap c.bundle Out) :
    Choreo m c Out Q Q StmtOut (.pure ()) :=
  .finish outputOracles (.pure out)

/-- The end of a plain script with no output oracles whose last step makes no queries or checks:
the output statement is `out`. -/
abbrev plainDone {Q StmtOut : Type} (out : StmtOut) :
    PlainChoreo Q Q StmtOut ProtocolSpec.done :=
  .finish (OracleMap.id .empty) (.pure out)

/-- `send` with a deterministic message function: the prover computes the message and its next
private state without randomness. -/
abbrev sendDet {m : Mode} {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    (X : Type) {P' : X → Type} {rest : X → m.Tree}
    (msg : P → c.bundle.Data → (x : X) × P' x)
    (k : (x : X) → Choreo m c Out (P' x) Q StmtOut (rest x)) :
    Choreo m c Out P Q StmtOut (m.message X rest) :=
  .send X (fun p d => pure (msg p d)) k

/-- `send` in a plain script, with a message function that does not read the oracle data. -/
abbrev plainSend {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    (X : Type) {P' : X → Type} {rest : X → ProtocolSpec}
    (msg : P → ProbComp ((x : X) × P' x))
    (k : (x : X) → Choreo .plain c Out (P' x) Q StmtOut (rest x)) :
    Choreo .plain c Out P Q StmtOut (ProtocolSpec.message X rest) :=
  .send X (fun p _ => msg p) k

/-- `send` in a plain script, with a deterministic message function that does not read the
oracle data. -/
abbrev plainSendDet {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    (X : Type) {P' : X → Type} {rest : X → ProtocolSpec}
    (msg : P → (x : X) × P' x)
    (k : (x : X) → Choreo .plain c Out (P' x) Q StmtOut (rest x)) :
    Choreo .plain c Out P Q StmtOut (ProtocolSpec.message X rest) :=
  .send X (fun p _ => pure (msg p)) k

/-- `sendOracle` with a deterministic message function and the query interface found by
instance search. -/
abbrev sendOracleDet {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    (X : Type) [I : OracleInterface X] {P' : Type} {rest : OracleProtocolSpec}
    (msg : P → c.bundle.Data → X × P')
    (k : OracleHandle (.extend c (OracleBundle.of X I)) ⟨X, I⟩ →
      Choreo .oracle (.extend c (OracleBundle.of X I)) Out P' Q StmtOut rest) :
    Choreo .oracle c Out P Q StmtOut (OracleProtocolSpec.oracle X I rest) :=
  .sendOracle X I (fun p d => pure (msg p d)) k

/-- `proverUpdate` in a plain script, with an update that does not read the oracle data. -/
abbrev plainProverUpdate {c : OracleScope} {Out : OracleBundle} {P P' Q StmtOut : Type}
    {p : ProtocolSpec}
    (step : P → ProbComp P')
    (k : Choreo .plain c Out P' Q StmtOut p) :
    Choreo .plain c Out P Q StmtOut p :=
  .proverUpdate (fun p _ => step p) k

/-- **A named check.** The verifier checks the Boolean `ok`, computed from the values in its
scope, under the name `name`, and the script continues with `k`. The verifier rejects if any check
of the script fails, and the protocol spec does not change.

A check is a verifier program that makes no query and returns no result. The script therefore
writes it as the step `verifierRun` with the program `VerifierComp.check name ok`, and `Choreo`
needs no constructor for it. Every interpreter treats the check as it treats that program. `eval`
records it, the joint run `jointRunAux` folds `ok` into its verdict, and the oracle verifier
(`Choreo.Public.compile`, run by `VerifierComp.run`) makes no query after the first failed check.
The lemmas `eval_check`, `mapBundle_check`, `toPublic_check` and their siblings state the rule of
each interpreter. -/
def check {m : Mode} {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type} {p : m.Tree}
    (name : String) (ok : Bool) (k : Choreo m c Out P Q StmtOut p) :
    Choreo m c Out P Q StmtOut p :=
  .verifierRun (VerifierComp.check name ok) fun _ => k

/-! ### Context transport -/

/-- Translate a `Choreo` from oracle scope `c` to `c'` along `m : OracleMap c'.bundle c.bundle`.
Taking the script first lets Lean infer `c` before elaborating `m`. -/
def mapBundle : {mode : Mode} → {c c' : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : mode.Tree} →
    Choreo mode c Out P Q StmtOut p → OracleMap c'.bundle c.bundle →
    Choreo mode c' Out P Q StmtOut p
  | _, _, _, _, _, _, _, _, .finish outputOracles decision, m =>
      .finish (outputOracles.comp m) (decision.mapBundle m)
  | _, _, _, _, _, _, _, _, .send X msg k, m =>
      .send X (fun p d' => msg p (m.f d')) fun x => (k x).mapBundle m
  | .oracle, c, c', _, _, _, _, _, .sendOracle X I msg k, m =>
      .sendOracle X I (fun p d' => msg p (m.f d')) fun _ =>
        (k (OracleMap.snd c.bundle (OracleBundle.of X I))).mapBundle
          (c' := .extend c' (OracleBundle.of X I))
          (m.par (OracleMap.id (OracleBundle.of X I)))
  | _, _, _, _, _, _, _, _, .challenge C k, m =>
      .challenge C fun ch => (k ch).mapBundle m
  | _, _, _, _, _, _, _, _, .proverUpdate step k, m =>
      .proverUpdate (fun p d' => step p (m.f d')) (k.mapBundle m)
  | _, _, _, _, _, _, _, _, .verifierRun prog k, m =>
      .verifierRun (prog.mapBundle m) fun a => (k a).mapBundle m

/-- Moving a check to a larger oracle scope moves its continuation. -/
@[simp]
theorem mapBundle_check {mode : Mode} {c c' : OracleScope} {Out : OracleBundle}
    {P Q StmtOut : Type} {p : mode.Tree} (name : String) (ok : Bool)
    (k : Choreo mode c Out P Q StmtOut p) (m : OracleMap c'.bundle c.bundle) :
    (check name ok k).mapBundle m = check name ok (k.mapBundle m) :=
  rfl

/-! ### Pure computable evaluation (`eval`) -/

/-- Pure computable evaluation of checks, output statement, and output oracle data on a full
transcript. -/
def eval : {m : Mode} → {c : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → c.bundle.Data → Generic.Transcript m.roles p →
    List VerifierCheck × StmtOut × Out.Data
  | _, _, _, _, _, _, _, .finish outputOracles decision, d, _ =>
      let (cs, out) := decision.eval d
      (cs, out, outputOracles.f d)
  | .plain, _, _, _, _, _, _, .send _ _ k, d, ⟨x, tr⟩ => (k x).eval d tr
  | .oracle, _, _, _, _, _, _, .send _ _ k, d, ⟨x, tr⟩ => (k x).eval d tr
  | .oracle, c, _, _, _, _, _, .sendOracle X I _ k, d, ⟨x, tr⟩ =>
      (k (OracleMap.snd c.bundle (OracleBundle.of X I))).eval (d, x) tr
  | .plain, _, _, _, _, _, _, .challenge _ k, d, ⟨ch, tr⟩ => (k ch).eval d tr
  | .oracle, _, _, _, _, _, _, .challenge _ k, d, ⟨ch, tr⟩ => (k ch).eval d tr
  | _, _, _, _, _, _, _, .proverUpdate _ k, d, tr => k.eval d tr
  | _, _, _, _, _, _, _, .verifierRun prog k, d, tr =>
      let (cs₁, a) := prog.eval d
      let (cs₂, out, outD) := (k a).eval d tr
      (cs₁ ++ cs₂, out, outD)

/-- `eval` of a check: the check `⟨name, ok⟩` comes first, followed by the checks of the rest `k`,
and the output is that of `k`. -/
@[simp]
theorem eval_check {m : Mode} {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    {p : m.Tree} (name : String) (ok : Bool) (k : Choreo m c Out P Q StmtOut p)
    (d : c.bundle.Data) (tr : Generic.Transcript m.roles p) :
    (check name ok k).eval d tr =
      let (cs, out, outD) := k.eval d tr
      (⟨name, ok⟩ :: cs, out, outD) :=
  rfl

/-- `eval` of `s.mapBundle m` on `d'` equals `eval` of `s` on `m.f d'`. -/
theorem eval_mapBundle : {mode : Mode} → {c c' : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : mode.Tree} →
    (s : Choreo mode c Out P Q StmtOut p) → (m : OracleMap c'.bundle c.bundle) →
    (d' : c'.bundle.Data) → (tr : Generic.Transcript mode.roles p) →
    (s.mapBundle m).eval d' tr = s.eval (m.f d') tr
  | _, _, _, _, _, _, _, _, .finish _ _, _, _, ⟨⟩ => by
      simp only [mapBundle, eval, VerifierComp.eval_mapBundle, OracleMap.comp,
        Function.comp_apply]
  | .plain, _, _, _, _, _, _, _, .send _ _ k, m, d', ⟨x, tr⟩ =>
      eval_mapBundle (k x) m d' tr
  | .oracle, _, _, _, _, _, _, _, .send _ _ k, m, d', ⟨x, tr⟩ =>
      eval_mapBundle (k x) m d' tr
  | .oracle, c, c', _, _, _, _, _, .sendOracle X I _ k, m, d', ⟨x, tr⟩ => by
      have ih := eval_mapBundle (k (OracleMap.snd c.bundle (OracleBundle.of X I)))
        (c' := .extend c' (OracleBundle.of X I)) (m.par (OracleMap.id (OracleBundle.of X I)))
        (d', x) tr
      simpa [mapBundle, eval, OracleMap.par, OracleMap.id] using ih
  | .plain, _, _, _, _, _, _, _, .challenge _ k, m, d', ⟨ch, tr⟩ =>
      eval_mapBundle (k ch) m d' tr
  | .oracle, _, _, _, _, _, _, _, .challenge _ k, m, d', ⟨ch, tr⟩ =>
      eval_mapBundle (k ch) m d' tr
  | _, _, _, _, _, _, _, _, .proverUpdate _ k, m, d', tr => eval_mapBundle k m d' tr
  | _, _, _, _, _, _, _, _, .verifierRun _ k, m, d', tr => by
      simp only [mapBundle, eval, VerifierComp.eval_mapBundle, eval_mapBundle (k _) m d' tr]


/-! ### The public part -/

/-- **The public part of a choreography.** `s.toPublic` keeps the protocol spec, the
challenges, the oracle handles and the verifier's checks and computations of `s`, and drops the
prover's message functions and private-state updates (`proverUpdate`). The verifier projections of
`s` are those of `s.toPublic`. -/
def toPublic : {m : Mode} → {c : OracleScope} → {Out : OracleBundle} → {P Q StmtOut : Type} →
    {p : m.Tree} → Choreo m c Out P Q StmtOut p → Public m c Out StmtOut p
  | _, _, _, _, _, _, _, .finish outputOracles decision => .finish outputOracles decision
  | _, _, _, _, _, _, _, .send X _ k => .send X fun x => (k x).toPublic
  | _, _, _, _, _, _, _, .sendOracle X I _ k =>
      .sendOracle X I fun h => (k h).toPublic
  | _, _, _, _, _, _, _, .challenge C k => .challenge C fun ch => (k ch).toPublic
  | _, _, _, _, _, _, _, .proverUpdate _ k => k.toPublic
  | _, _, _, _, _, _, _, .verifierRun prog k => .verifierRun prog fun a => (k a).toPublic

/-- The public part of a check is the same check on the public part of the rest. -/
@[simp]
theorem toPublic_check {m : Mode} {c : OracleScope} {Out : OracleBundle} {P Q StmtOut : Type}
    {p : m.Tree} (name : String) (ok : Bool) (k : Choreo m c Out P Q StmtOut p) :
    (check name ok k).toPublic = Public.check name ok k.toPublic :=
  rfl

/-- The public part of a script evaluates as the script does. -/
@[simp]
theorem eval_toPublic : {m : Mode} → {c : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} → (s : Choreo m c Out P Q StmtOut p) →
    (d : c.bundle.Data) → (tr : Generic.Transcript m.roles p) →
    s.toPublic.eval d tr = s.eval d tr
  | _, _, _, _, _, _, _, .finish _ _, _, _ => rfl
  | .plain, _, _, _, _, _, _, .send _ _ k, d, ⟨x, tr⟩ => eval_toPublic (k x) d tr
  | .oracle, _, _, _, _, _, _, .send _ _ k, d, ⟨x, tr⟩ => eval_toPublic (k x) d tr
  | .oracle, c, _, _, _, _, _, .sendOracle X I _ k, d, ⟨x, tr⟩ =>
      eval_toPublic (k (OracleMap.snd c.bundle (OracleBundle.of X I))) (d, x) tr
  | .plain, _, _, _, _, _, _, .challenge _ k, d, ⟨ch, tr⟩ => eval_toPublic (k ch) d tr
  | .oracle, _, _, _, _, _, _, .challenge _ k, d, ⟨ch, tr⟩ => eval_toPublic (k ch) d tr
  | _, _, _, _, _, _, _, .proverUpdate _ k, d, tr => eval_toPublic k d tr
  | _, _, _, _, _, _, _, .verifierRun _ k, d, tr => by
      simp only [toPublic, Public.eval, eval, eval_toPublic (k _) d tr]

/-! ### The plain verifier -/

/-- **The verifier of a plain choreography**: the verifier of its public part
(`Choreo.Public.verifier`). On input statement `stmt` and transcript `tr` it accepts exactly when
every check of `(s stmt).eval () tr` holds, and then outputs the statement that `eval`
computes. -/
abbrev verifier {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p) :
    Verifier ([]ₒ : OracleSpec PEmpty.{1}) p StmtIn StmtOut :=
  Public.verifier fun stmt => (s stmt).toPublic

/-- The plain verifier's decision on `tr` is the check outcome and output statement of `eval`. -/
theorem verifier_verify_eq {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p) (stmt : StmtIn) (tr : Transcript p) :
    ((verifier s).verify stmt tr).run = pure (
      if ((s stmt).eval () tr).1.all VerifierCheck.holds then
        some ((s stmt).eval () tr).2.1
      else none) := by
  rw [← eval_toPublic]
  exact Public.verifier_verify_eq (fun stmt => (s stmt).toPublic) stmt tr

/-- The plain verifier outputs `out` on `tr` exactly when every check of `eval` holds and the
output statement of `eval` is `out`. This is the form soundness proofs use. -/
theorem verifier_verify_eq_some_iff {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p) (stmt : StmtIn) (tr : Transcript p)
    (out : StmtOut) :
    ((verifier s).verify stmt tr).run = pure (some out) ↔
      (∀ chk ∈ ((s stmt).eval () tr).1, chk.holds = true) ∧
      ((s stmt).eval () tr).2.1 = out := by
  rw [← eval_toPublic]
  exact Public.verifier_verify_eq_some_iff (fun stmt => (s stmt).toPublic) stmt tr out

/-- The plain verifier accepts `tr` validly into `outputLanguage` exactly when every check of
`eval` holds and the output statement of `eval` lies in `outputLanguage`. -/
theorem verifier_validAcceptance_iff {σ : Type} [Nonempty σ]
    {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p)
    (impl : QueryImpl ([]ₒ : OracleSpec PEmpty.{1}) (StateT σ ProbComp))
    (stmt : StmtIn) (tr : Transcript p) (outputLanguage : Set StmtOut) :
    (verifier s).validAcceptanceWithImpl impl stmt tr outputLanguage ↔
      (∀ chk ∈ ((s stmt).eval () tr).1, chk.holds = true) ∧
      ((s stmt).eval () tr).2.1 ∈ outputLanguage := by
  rw [← eval_toPublic]
  exact Public.verifier_validAcceptance_iff (fun stmt => (s stmt).toPublic) impl stmt tr
    outputLanguage

/-! ### The oracle verifier -/

/-- **The oracle verifier of an oracle choreography**: the oracle verifier of its public part
(`Choreo.Public.oracleVerifier`). Its decision runs the verifier's checks and queries over the
input oracles and the oracle messages, and its output oracles are the `outputOracles` of the
script's `finish` leaf. -/
abbrev oracleVerifier {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) :
    OracleVerifier p StmtIn StmtOut In Out :=
  Public.oracleVerifier fun stmt => (s stmt).toPublic

/-- **The acceptance certificate of `oracleVerifier s`** (`Choreo.Public.oracleAccepts` of the
public part). Stage chains use it to compose the verifier with later stages. -/
abbrev oracleAccepts {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) :
    (oracleVerifier s).Accepts :=
  Public.oracleAccepts fun stmt => (s stmt).toPublic

/-- **The oracle verifier on a full transcript.** On input oracle data `inData` and full
transcript `tr`, `oracleVerifier s` accepts exactly when every check of `eval` holds, and then
outputs the statement of `eval`; its output oracle data is that of `eval`. -/
theorem oracleVerifier_verifyWith_eq
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : OracleTranscript p) :
    (oracleVerifier s).verifyWith stmt (toView p tr) (inData, viewMessages p tr) =
      (if ((s stmt).eval inData tr).1.all VerifierCheck.holds then
        some ((s stmt).eval inData tr).2.1
      else none) ∧
    ((oracleVerifier s).outputMap stmt (toView p tr)).f (inData, viewMessages p tr) =
      ((s stmt).eval inData tr).2.2 := by
  rw [← eval_toPublic]
  exact Public.oracleVerifier_verifyWith_eq (fun stmt => (s stmt).toPublic) stmt inData tr

/-- The decision of `oracleVerifier s` on a full transcript (`OracleVerifier.decisionOn`) is the
output statement and output oracle data of `eval` if every check holds, and `none` otherwise. -/
theorem oracleVerifier_decisionOn_eq
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : OracleTranscript p) :
    (oracleVerifier s).decisionOn (stmt, inData) tr =
      if ((s stmt).eval inData tr).1.all VerifierCheck.holds then
        some (((s stmt).eval inData tr).2.1, ((s stmt).eval inData tr).2.2)
      else none := by
  rw [← eval_toPublic]
  exact Public.oracleVerifier_decisionOn_eq (fun stmt => (s stmt).toPublic) stmt inData tr

/-- `oracleVerifier s` outputs `out` on a full transcript exactly when every check of `eval` holds
and the output statement of `eval` is `out`. This is the form soundness proofs use. -/
theorem oracleVerifier_verifyWith_eq_some_iff
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : OracleTranscript p) (out : StmtOut) :
    (oracleVerifier s).verifyWith stmt (toView p tr) (inData, viewMessages p tr) = some out ↔
      (∀ chk ∈ ((s stmt).eval inData tr).1, chk.holds = true) ∧
      ((s stmt).eval inData tr).2.1 = out := by
  rw [← eval_toPublic]
  exact Public.oracleVerifier_verifyWith_eq_some_iff (fun stmt => (s stmt).toPublic) stmt inData
    tr out

/-- `oracleVerifier s` accepts a full transcript validly into `outputLanguage` exactly when every
check of `eval` holds and the output statement and output oracle data of `eval` lie in
`outputLanguage`. Round-by-round soundness proofs use this form. -/
theorem oracleVerifier_validAcceptance_iff
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (tr : OracleTranscript p)
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out)) :
    (oracleVerifier s).validAcceptance (stmt, inData) tr outputLanguage ↔
      (∀ chk ∈ ((s stmt).eval inData tr).1, chk.holds = true) ∧
      (((s stmt).eval inData tr).2.1, ((s stmt).eval inData tr).2.2) ∈ outputLanguage := by
  rw [← eval_toPublic]
  exact Public.oracleVerifier_validAcceptance_iff (fun stmt => (s stmt).toPublic) stmt inData tr
    outputLanguage

/-- **The claim of `oracleAccepts s` is the output of `eval`.** On input `x` and a full transcript
`tr`, the claimed statement and output oracle data are those of `(s x.1).eval x.2 tr`, whether or
not the checks hold. -/
theorem oracleAccepts_claim
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (x : StmtIn × In.Data) (tr : OracleTranscript p) :
    (oracleAccepts s).claim x tr = (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) := by
  rw [← eval_toPublic]
  exact Public.oracleAccepts_claim (fun stmt => (s stmt).toPublic) x tr

end Choreo

end Interactive
