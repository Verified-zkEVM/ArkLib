/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Choreo.Basic
public import ArkLib.Interactive.Security.Completeness

/-!
# Prover projections and joint execution of choreographies

This module reads off the honest prover of a `Choreo` script and relates the projected reduction
to the script.

**Prover projection.** `Choreo.toProverStrategy` keeps the prover's part of a script: it sends
each message computed by the script's message function, updates its private state at each
`proverUpdate`, receives each challenge, and skips the verifier's checks. It returns the output
statement and output oracles of `Choreo.eval` with its final private state. With the verifier
projections of `ArkLib.Interactive.Choreo.Basic`, this gives the reductions `Choreo.reduction`
(plain mode) and `Choreo.oracleReduction` (oracle mode).

**Joint execution.** `Choreo.jointRun` runs the whole script as one program, with no message
passing between two parties. The prover's coins and the challenges are queries to
`unifSpec + challengeSpec`, the same oracles that `Reduction.run` uses. At each message it
samples the message with the prover's coins; at each challenge it draws the challenge; at each
check it updates one Boolean verdict, the conjunction of the checks so far. It returns an
`Outcome`: the transcript, the prover's output and the verifier's verdict, which is the output
statement and output oracles when every check holds and `none` otherwise.

**Endpoint projection is correct.** Running the projected reduction gives the same distribution
of outcomes as the joint run: `Choreo.oracleReduction_runOutcome_eq_jointRun` and
`Choreo.reduction_run_eq_jointRun`. The two parties' projections compose back to the script, with
no condition on the script. So a statement about a projected reduction, such as completeness,
becomes a statement about `jointRun`, which a concrete script's proof unfolds one step at a time.

## Main definitions

* `Choreo.toProverStrategy`: the honest prover of a script, as a prover strategy with private
  coins `unifSpec`.
* `Choreo.prover`, `Choreo.oracleProver`: the honest prover of a plain or oracle script.
* `Choreo.reduction`, `Choreo.oracleReduction`: the projected prover and verifier together.
* `Choreo.jointRun`: the joint execution of a script.
* `Choreo.plainJointRun`: the joint execution of a plain script in the form `Reduction.run`
  returns.

## Main statements

* `Choreo.run_toProverStrategy_eq_jointRunAux`: running the prover projection against the
  challenge sampler, then evaluating the verifier on the transcript, equals the joint run (both
  modes).
* `Choreo.oracleReduction_runOutcome_eq_jointRun`: `(oracleReduction s).runOutcome` equals
  `jointRun s`.
* `Choreo.reduction_runOutcome_eq_jointRun`, `Choreo.reduction_run_eq_jointRun`: the same in plain
  mode, where the plain reduction's oracle spec has an extra empty summand.
* `Choreo.oracleReduction_completeness_of_jointRun`: perfect completeness of the projected oracle
  reduction from the possible outcomes of `jointRun`.
* `Choreo.toProverStrategy_check`: the honest prover skips a check.

## Implementation notes

* The prover's private state is a type index of `Choreo`, never a value that a verifier step can
  read. The correctness theorems therefore follow by structural induction on the script, with no
  parametricity argument.
* `jointRunAux` carries `okSoFar : Bool`, the conjunction of the checks so far; `jointRun` starts
  it at `true`. It keeps only this cumulative verdict, not the list of checks, and continues after
  a failed check. The decision program of `Choreo.Public.oracleVerifier` instead stops querying at
  the first failed check. The two give the same verdict, but not the same query trace.
* The query lifts `liftChalChild`, `liftChalMessage`, `liftChalOracle`, `liftChalChallenge`,
  `liftUnifImpl` and `liftUnif` move a computation over the challenges of a subtree to the
  challenges of the whole protocol. `drawRootChal` draws the challenge at the root.
* The equations `Choreo.jointRunAux_finish`, `Choreo.jointRunAux_send` and their siblings
  unfold `jointRunAux` one step at a time: one equation per constructor, and `jointRunAux_check`
  for the derived step `Choreo.check`. Those for `finish`, `proverUpdate`, `check` and
  `verifierRun` hold in both modes. Those for `send`, `sendOracle` and `challenge` are
  stated in oracle mode. They write the challenge specification for the oracle protocol
  (`oracleRoles`, `OracleProtocolSpec.challenge`) rather than through `Mode.roles`. This way they
  apply to a concrete script's joint run. They are not `@[simp]`: a proof names the ones it
  needs (`simp only [jointRunAux_finish, …]` or `rw`). The possible outcomes then follow from
  `support_bind` and `support_simulateQ_subset`.
-/
@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

namespace Choreo

/-! ### Prover and reduction projections -/

/-- **The honest prover of a script.** `s.toProverStrategy pState d` is the prover strategy that
starts in private state `pState` with oracle data `d`. It sends the messages computed by `s` with
private coins `unifSpec`, updates its state at each `proverUpdate`, receives each challenge, and
ignores the verifier's checks. At the end it returns the output statement and output oracles of
the script with its final private state. -/
def toProverStrategy : {m : Mode} → {c : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → P → c.bundle.Data →
    Generic.ProverStrategy m.roles unifSpec p (fun _ => (StmtOut × Out.Data) × Q)
  | _, _, _, _, _, _, _, .finish outputOracles decision, q, d =>
      pure (((decision.eval d).2, outputOracles.f d), q)
  | .plain, _, _, _, _, _, _, .send _ msg k, pState, d => do
      let ⟨x, p'⟩ ← msg pState d
      pure ⟨x, (k x).toProverStrategy p' d⟩
  | .oracle, _, _, _, _, _, _, .send _ msg k, pState, d => do
      let ⟨x, p'⟩ ← msg pState d
      pure ⟨x, (k x).toProverStrategy p' d⟩
  | .oracle, c, _, _, _, _, _, .sendOracle X I msg k, pState, d => do
      let (x, p') ← msg pState d
      pure ⟨x, (k (OracleMap.snd c.bundle (OracleBundle.of X I))).toProverStrategy p' (d, x)⟩
  | .plain, _, _, _, _, _, _, .challenge _ k, pState, d =>
      pure fun ch => (k ch).toProverStrategy pState d
  | .oracle, _, _, _, _, _, _, .challenge _ k, pState, d =>
      pure fun ch => (k ch).toProverStrategy pState d
  | _, _, _, _, _, _, _, .proverUpdate step k, pState, d =>
      Strategy.joinSlot do
        let p' ← step pState d
        pure (k.toProverStrategy p' d)
  | _, _, _, _, _, _, _, .verifierRun prog k, pState, d =>
      (k (prog.eval d).2).toProverStrategy pState d

/-- The honest prover skips a check: its strategy is that of the rest. -/
@[simp]
theorem toProverStrategy_check {m : Mode} {c : OracleScope} {Out : OracleBundle}
    {P Q StmtOut : Type} {p : m.Tree} (name : String) (ok : Bool)
    (k : Choreo m c Out P Q StmtOut p) (pState : P) (d : c.bundle.Data) :
    (check name ok k).toProverStrategy pState d = k.toProverStrategy pState d := by
  cases m <;> rfl

/-- The honest prover of a plain script family, as an `Interactive.Prover` with no shared
oracles (the ambient spec `[]ₒ`). It returns the output statement and its final private state,
and drops the output oracle data, which is empty in plain mode. -/
def prover {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p) :
    Prover ([]ₒ : OracleSpec PEmpty.{1}) p StmtIn P StmtOut Q :=
  fun stmt wit =>
    Strategy.mapOutput (fun _ x => (x.1.1, x.2))
      ((s stmt).toProverStrategy wit () |>.simulate
        (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + ([]ₒ : OracleSpec PEmpty.{1})))))

/-- The plain reduction of a script family: the honest prover `Choreo.prover s` with the
verifier `Choreo.verifier s`. -/
def reduction {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p) :
    Reduction ([]ₒ : OracleSpec PEmpty.{1}) p StmtIn P StmtOut Q where
  prover := prover s
  verifier := verifier s

/-- The honest prover of an oracle script family, as an `Interactive.OracleProver`. -/
def oracleProver {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) :
    OracleProver p StmtIn In P StmtOut Out Q :=
  fun stmt inData wit => (s stmt).toProverStrategy wit inData

/-- The oracle reduction of a script family: the honest prover `Choreo.oracleProver s` with the
oracle verifier `Choreo.oracleVerifier s`. -/
def oracleReduction {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p) :
    OracleReduction p StmtIn In P StmtOut Out Q where
  prover := oracleProver s
  verifier := oracleVerifier s

/-! ### Joint execution (`jointRun`) -/

/-- Run a computation over the coins and challenges of the subtree `next b` inside the protocol
`FreeM.liftBind a next`: coin queries stay coin queries, and a challenge of the subtree becomes
the same challenge below the move `b` (`ChallengeNode.child`). -/
def liftChalChild {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} {next : P.B a → FreeM P Unit} (b : P.B a) :
    QueryImpl (unifSpec + challengeSpec roles (next b))
      (OracleComp (unifSpec + challengeSpec roles (.liftBind a next))) :=
  ⟨fun
    | .inl q => liftM ((unifSpec + challengeSpec roles (.liftBind a next)).query (.inl q))
    | .inr ch => liftM ((unifSpec + challengeSpec roles (.liftBind a next)).query
        (.inr (ChallengeNode.child b ch)))⟩

/-- `liftChalChild` for the subtree after the public message `x`, in mode `m`. -/
def liftChalMessage : (m : Mode) → {X : Type} → {rest : X → m.Tree} → (x : X) →
    QueryImpl (unifSpec + challengeSpec m.roles (rest x))
      (OracleComp (unifSpec + challengeSpec m.roles (m.message X rest)))
  | .plain, X, _, x => liftChalChild plainRoles (a := .message X) x
  | .oracle, X, _, x => liftChalChild oracleRoles (a := .message X) x

/-- `liftChalChild` for the subtree after an oracle message. -/
def liftChalOracle {X : Type} {I : OracleInterface X} {rest : OracleProtocolSpec} :
    QueryImpl (unifSpec + challengeSpec oracleRoles rest)
      (OracleComp (unifSpec + challengeSpec oracleRoles (OracleProtocolSpec.oracle X I rest))) :=
  liftChalChild oracleRoles (a := .oracle X I) (next := fun _ => rest) ()

/-- `liftChalChild` for the subtree after a challenge, in mode `m`. -/
def liftChalChallenge : (m : Mode) → {C : Type} → {rest : m.Tree} →
    QueryImpl (unifSpec + challengeSpec m.roles rest)
      (OracleComp (unifSpec + challengeSpec m.roles (m.challenge C rest)))
  | .plain, C, rest => liftChalChild plainRoles (a := .challenge C) (next := fun _ => rest) ()
  | .oracle, C, rest => liftChalChild oracleRoles (a := .challenge C) (next := fun _ => rest) ()

/-- Answer coin queries (`unifSpec`) by the coin summand of `unifSpec + challengeSpec roles p`. -/
def liftUnifImpl {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    (p : FreeM P Unit) : QueryImpl unifSpec (OracleComp (unifSpec + challengeSpec roles p)) :=
  ⟨fun q => liftM ((unifSpec + challengeSpec roles p).query (.inl q))⟩

/-- Run a computation with private coins (`ProbComp`) in the joint run's oracles
`unifSpec + challengeSpec m.roles p`, by `liftUnifImpl`. -/
def liftUnif {m : Mode} {p : m.Tree} {α : Type} (comp : ProbComp α) :
    OracleComp (unifSpec + challengeSpec m.roles p) α :=
  simulateQ (liftUnifImpl m.roles p) comp

/-- Draw the challenge at the root of the protocol `m.challenge C rest`, by a query to
`challengeSpec` at the root node. -/
def drawRootChal : (m : Mode) → {C : Type} → {rest : m.Tree} →
    OracleComp (unifSpec + challengeSpec m.roles (m.challenge C rest)) C
  | .plain, C, rest =>
      rootDraw plainRoles (.challenge C) (fun _ => rest)
        (fun ch => liftM ((unifSpec + challengeSpec plainRoles
          (ProtocolSpec.challenge C rest)).query (.inr ch))) rfl
  | .oracle, C, rest =>
      rootDraw oracleRoles (.challenge C) (fun _ => rest)
        (fun ch => liftM ((unifSpec + challengeSpec oracleRoles
          (OracleProtocolSpec.challenge C rest)).query (.inr ch))) rfl

/-- **Joint execution from a point inside a script.** `s.jointRunAux pState d okSoFar` runs `s`
from private state `pState` with oracle data `d`, where `okSoFar` is the conjunction of the
checks made before `s`. It samples each message with the prover's coins and draws each challenge.
At each check it updates one cumulative Boolean verdict. A failed check sets the verdict to
false, and the rest of the interaction still runs. It returns the transcript of `s`, the
prover's output, and the verdict: the output statement and output oracles if `okSoFar` and every
check of `s` hold, and `none` otherwise. -/
def jointRunAux {Out : OracleBundle} {Q StmtOut : Type} :
    {m : Mode} → {c : OracleScope} → {P : Type} → {p : m.Tree} →
    Choreo m c Out P Q StmtOut p → P → c.bundle.Data → Bool →
    OracleComp (unifSpec + challengeSpec m.roles p)
      (Outcome m.roles p (fun _ => (StmtOut × Out.Data) × Q) (StmtOut × Out.Data))
  | _, _, _, _, .finish outputOracles decision, q, d, okSoFar =>
      let (cs, out) := decision.eval d
      let outPair : StmtOut × Out.Data := (out, outputOracles.f d)
      let verdict := if okSoFar && cs.all VerifierCheck.holds then some outPair else none
      pure ⟨⟨⟩, (outPair, q), verdict⟩
  | .plain, _, _, _, .send _ msg k, pState, d, okSoFar => do
      let ⟨x, p'⟩ ← liftUnif (msg pState d)
      let res ← simulateQ (liftChalMessage .plain x) ((k x).jointRunAux p' d okSoFar)
      pure ⟨⟨x, res.1⟩, res.2.1, res.2.2⟩
  | .oracle, _, _, _, .send _ msg k, pState, d, okSoFar => do
      let ⟨x, p'⟩ ← liftUnif (msg pState d)
      let res ← simulateQ (liftChalMessage .oracle x) ((k x).jointRunAux p' d okSoFar)
      pure ⟨⟨x, res.1⟩, res.2.1, res.2.2⟩
  | .oracle, c, _, _, .sendOracle X I msg k, pState, d, okSoFar => do
      let (x, p') ← liftUnif (msg pState d)
      let res ← simulateQ liftChalOracle
        ((k (OracleMap.snd c.bundle (OracleBundle.of X I))).jointRunAux p' (d, x) okSoFar)
      pure ⟨⟨x, res.1⟩, res.2.1, res.2.2⟩
  | .plain, _, _, _, .challenge _ k, pState, d, okSoFar => do
      let ch ← drawRootChal .plain
      let res ← simulateQ (liftChalChallenge .plain) ((k ch).jointRunAux pState d okSoFar)
      pure ⟨⟨ch, res.1⟩, res.2.1, res.2.2⟩
  | .oracle, _, _, _, .challenge _ k, pState, d, okSoFar => do
      let ch ← drawRootChal .oracle
      let res ← simulateQ (liftChalChallenge .oracle) ((k ch).jointRunAux pState d okSoFar)
      pure ⟨⟨ch, res.1⟩, res.2.1, res.2.2⟩
  | _, _, _, _, .proverUpdate step k, pState, d, okSoFar => do
      let p' ← liftUnif (step pState d)
      k.jointRunAux p' d okSoFar
  | _, _, _, _, .verifierRun prog k, pState, d, okSoFar =>
      let (cs, a) := prog.eval d
      (k a).jointRunAux pState d (okSoFar && cs.all VerifierCheck.holds)

/-- **Joint execution of a script.** `jointRun s stmt inData wit` runs the script `s stmt` as
one program, with the honest prover's private input `wit` and the input oracle data `inData`. The
prover's coins and the challenges are queries to `unifSpec + challengeSpec m.roles p`. The
result is the `Outcome` of the honest run: the transcript, the prover's output (output statement,
output oracles and final private state) and the verifier's verdict, which is the output
statement and output oracles when every check holds and `none` otherwise.
`Choreo.oracleReduction_runOutcome_eq_jointRun` shows that the projected oracle reduction runs
the same way. -/
def jointRun {m : Mode} {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : m.Tree}
    (s : StmtIn → Choreo m (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (wit : P) :
    OracleComp (unifSpec + challengeSpec m.roles p)
      (Outcome m.roles p (fun _ => (StmtOut × Out.Data) × Q) (StmtOut × Out.Data)) :=
  (s stmt).jointRunAux wit inData true

/-! ### Equations for joint execution -/

section jointRunAux

variable {Out : OracleBundle} {Q StmtOut : Type} {c : OracleScope}

/-- Joint execution of a leaf: the checks and output statement of `decision`, with the output
oracles given by `outputOracles`. The verdict is the output claim exactly when every check so far
and every check of `decision` holds. -/
theorem jointRunAux_finish {m : Mode} (outputOracles : OracleMap c.bundle Out)
    (decision : VerifierComp c StmtOut) (q : Q) (d : c.bundle.Data) (okSoFar : Bool) :
    (finish (m := m) outputOracles decision).jointRunAux q d okSoFar =
      pure ⟨⟨⟩, (((decision.eval d).2, outputOracles.f d), q),
        if okSoFar && (decision.eval d).1.all VerifierCheck.holds then
          some ((decision.eval d).2, outputOracles.f d) else none⟩ :=
  rfl

/-- Joint execution of a prover-only step: the prover updates its state with its coins. -/
theorem jointRunAux_proverUpdate {m : Mode} {P P' : Type} {p : m.Tree}
    (step : P → c.bundle.Data → ProbComp P') (k : Choreo m c Out P' Q StmtOut p) (pState : P)
    (d : c.bundle.Data) (okSoFar : Bool) :
    (proverUpdate step k).jointRunAux pState d okSoFar =
      (liftUnif (step pState d) >>= fun p' => k.jointRunAux p' d okSoFar) := by
  cases m <;> rfl

/-- Joint execution of a verifier step: its checks join the running verdict, and the continuation
receives its result under total evaluation. -/
theorem jointRunAux_verifierRun {m : Mode} {P α : Type} {p : m.Tree}
    (prog : VerifierComp c α) (k : α → Choreo m c Out P Q StmtOut p) (pState : P)
    (d : c.bundle.Data) (okSoFar : Bool) :
    (verifierRun prog k).jointRunAux pState d okSoFar =
      (k (prog.eval d).2).jointRunAux pState d
        (okSoFar && (prog.eval d).1.all VerifierCheck.holds) := by
  cases m <;> rfl

/-- Joint execution of a named check: the check joins the running verdict. The check is the step
`verifierRun (VerifierComp.check name ok)`, whose rule folds `ok && true` into the verdict;
`Bool.and_true` turns that into `ok`. -/
theorem jointRunAux_check {m : Mode} {P : Type} {p : m.Tree} (name : String) (ok : Bool)
    (k : Choreo m c Out P Q StmtOut p) (pState : P) (d : c.bundle.Data) (okSoFar : Bool) :
    (check name ok k).jointRunAux pState d okSoFar = k.jointRunAux pState d (okSoFar && ok) := by
  rw [check, jointRunAux_verifierRun]
  simp only [VerifierComp.eval_check, List.all_cons, List.all_nil, Bool.and_true]

/-- Joint execution of a public message in oracle mode: the prover samples the message, and the
rest runs with its challenge queries lifted into the message's child. -/
theorem jointRunAux_send {P : Type} {X : Type} {P' : X → Type}
    {rest : X → OracleProtocolSpec} (msg : P → c.bundle.Data → ProbComp ((x : X) × P' x))
    (k : (x : X) → Choreo .oracle c Out (P' x) Q StmtOut (rest x)) (pState : P)
    (d : c.bundle.Data) (okSoFar : Bool) :
    (send (m := .oracle) X msg k).jointRunAux pState d okSoFar =
      (do
        let ⟨x, p'⟩ ← liftUnif (m := .oracle) (p := OracleProtocolSpec.message X rest)
          (msg pState d)
        let res ← simulateQ (liftChalMessage .oracle x) ((k x).jointRunAux p' d okSoFar)
        pure ⟨⟨x, res.1⟩, res.2.1, res.2.2⟩ :
        OracleComp (unifSpec + challengeSpec oracleRoles (OracleProtocolSpec.message X rest)) _) :=
  rfl

/-- Joint execution of an oracle message: the prover samples the message, which joins the oracle
scope, and the rest runs with its challenge queries lifted into the message's child. -/
theorem jointRunAux_sendOracle {P : Type} (X : Type) (I : OracleInterface X)
    {P' : Type} {rest : OracleProtocolSpec} (msg : P → c.bundle.Data → ProbComp (X × P'))
    (k : OracleHandle (.extend c (OracleBundle.of X I)) ⟨X, I⟩ →
      Choreo .oracle (.extend c (OracleBundle.of X I)) Out P' Q StmtOut rest)
    (pState : P) (d : c.bundle.Data) (okSoFar : Bool) :
    (sendOracle X I msg k).jointRunAux pState d okSoFar =
      (do
        let (x, p') ← liftUnif (m := .oracle) (p := OracleProtocolSpec.oracle X I rest)
          (msg pState d)
        let res ← simulateQ liftChalOracle
          ((k (OracleMap.snd c.bundle (OracleBundle.of X I))).jointRunAux p' (d, x) okSoFar)
        pure ⟨⟨x, res.1⟩, res.2.1, res.2.2⟩ :
        OracleComp (unifSpec + challengeSpec oracleRoles (OracleProtocolSpec.oracle X I rest)) _) :=
  rfl

/-- Joint execution of a challenge in oracle mode: the root challenge is drawn, and the rest runs
with its challenge queries lifted into the node's child. -/
theorem jointRunAux_challenge {P : Type} {C : Type} {rest : OracleProtocolSpec}
    (k : C → Choreo .oracle c Out P Q StmtOut rest) (pState : P) (d : c.bundle.Data)
    (okSoFar : Bool) :
    (challenge (m := .oracle) C k).jointRunAux pState d okSoFar =
      (do
        let ch ← drawRootChal .oracle
        let res ← simulateQ (liftChalChallenge .oracle) ((k ch).jointRunAux pState d okSoFar)
        pure ⟨⟨ch, res.1⟩, res.2.1, res.2.2⟩ :
        OracleComp (unifSpec + challengeSpec oracleRoles (OracleProtocolSpec.challenge C rest))
          _) :=
  rfl

/-- Coins that make no random choice lift to the same value. -/
@[simp] theorem liftUnif_pure {m : Mode} {p : m.Tree} {α : Type} (a : α) :
    liftUnif (m := m) (p := p) (pure a : ProbComp α) = pure a :=
  simulateQ_pure _ _

end jointRunAux

/-- Answer the joint run's queries in the oracles of a plain `Reduction.run`, which have an
extra empty summand `[]ₒ` for the shared oracles. -/
def liftPlainSpec (p : ProtocolSpec) :
    QueryImpl (unifSpec + challengeSpec plainRoles p)
      (OracleComp (unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) + challengeSpec plainRoles p))) :=
  ⟨fun
    | .inl q => liftM ((unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) +
        challengeSpec plainRoles p)).query (.inl q))
    | .inr ch => liftM ((unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) +
        challengeSpec plainRoles p)).query (.inr (.inr ch)))⟩

/-- **Joint execution of a plain script** in the form `Reduction.run` returns: `some` of the
transcript, the prover's output statement and private state, and the verifier's output statement
when every check holds, and `none` otherwise. -/
def plainJointRun {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p) (stmt : StmtIn) (wit : P) :
    OptionT (OracleComp (unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) +
        challengeSpec plainRoles p)))
      (Transcript p × (StmtOut × Q) × StmtOut) :=
  OptionT.mk do
    let ⟨tr, out, verdict⟩ ← simulateQ (liftPlainSpec p) (jointRun s stmt () wit)
    pure (verdict.map fun t => (tr, (out.1.1, out.2), t.1))

/-! ### Unconditional endpoint-projection correctness -/

private theorem cast_choice_map_sender {m : Type → Type} [Monad m]
    {r : TwoParty.Role} (h : r = .sender)
    {M : Type} {A B : M → Type} (f : ∀ x, A x → B x) (p : m (Choice .focal r M A)) :
    cast (congrArg (fun r' => m (Choice .focal r' M B)) h)
      (Choice.map .focal r f <$> p) =
      (fun v => ⟨v.1, f v.1 v.2⟩) <$>
        cast (congrArg (fun r' => m (Choice .focal r' M A)) h) p := by
  subst h
  rfl

private theorem cast_choice_map_receiver {m : Type → Type} [Monad m]
    {r : TwoParty.Role} (h : r = .receiver)
    {M : Type} {A B : M → Type} (f : ∀ ch, A ch → B ch) (p : m (Choice .focal r M A)) :
    cast (congrArg (fun r' => m (Choice .focal r' M B)) h)
      (Choice.map .focal r f <$> p) =
      (fun g ch => f ch (g ch)) <$>
        cast (congrArg (fun r' => m (Choice .focal r' M A)) h) p := by
  subst h
  rfl

private theorem cast_simulateQ_choice {ι₁ ι₂ : Type} {s₁ : OracleSpec ι₁} {s₂ : OracleSpec ι₂}
    (impl : QueryImpl s₁ (OracleComp s₂)) {r₁ r₂ : TwoParty.Role} (h : r₁ = r₂)
    {M : Type} {A : M → Type} (p : OracleComp s₁ (Choice .focal r₁ M A)) :
    cast (congrArg (fun r => OracleComp s₂ (Choice .focal r M A)) h) (simulateQ impl p) =
      simulateQ impl (cast (congrArg (fun r => OracleComp s₁ (Choice .focal r M A)) h) p) := by
  subst h
  rfl

private theorem run_toProverStrategy_sender_step
    {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} (howner : owner roles a = .sender)
    {next : P.B a → FreeM P Unit} {P' : Move roles a → Type}
    {ProverOut : Type} {VerOut : Type} (okSoFar : Bool)
    (msg : ProbComp ((x : Move roles a) × P' x))
    (kStrat : (x : Move roles a) → P' x →
      Generic.ProverStrategy roles unifSpec (next (roles.toFunB a x)) (fun _ => ProverOut))
    (strat : Generic.ProverStrategy roles unifSpec (.liftBind a next) (fun _ => ProverOut))
    (hstrat : cast (congrArg (fun r => OracleComp unifSpec
      (Choice .focal r (Move roles a) (fun d =>
        Generic.ProverStrategy roles unifSpec (next (roles.toFunB a d)) (fun _ => ProverOut))))
      howner) strat = do
        let ⟨x, p'⟩ ← msg
        pure ⟨x, kStrat x p'⟩)
    (ev : Generic.Transcript roles (.liftBind a next) → List VerifierCheck × VerOut)
    (liftChal : (x : Move roles a) →
      QueryImpl (unifSpec + challengeSpec roles (next (roles.toFunB a x)))
        (OracleComp (unifSpec + challengeSpec roles (.liftBind a next))))
    (hlift : ∀ x, liftChal x = liftChalChild roles (roles.toFunB a x))
    (jointRunChild : (x : Move roles a) → P' x →
      OracleComp (unifSpec + challengeSpec roles (next (roles.toFunB a x)))
        (Outcome roles (next (roles.toFunB a x)) (fun _ => ProverOut) VerOut))
    (hih : ∀ x p',
      (do
        let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run (next (roles.toFunB a x))
          (Generic.ProverStrategy.simulate
            (liftUnifImpl roles (next (roles.toFunB a x))) (kStrat x p'))
          (sampler roles (next (roles.toFunB a x)) fun ch =>
            liftM ((unifSpec + challengeSpec roles (next (roles.toFunB a x))).query (.inr ch)))
        let e := ev ⟨x, tr⟩
        pure (⟨tr, out, if okSoFar && e.1.all VerifierCheck.holds then some e.2 else none⟩ :
          Outcome roles (next (roles.toFunB a x)) (fun _ => ProverOut) VerOut)) =
      jointRunChild x p') :
    (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run (.liftBind a next)
        (Generic.ProverStrategy.simulate (liftUnifImpl roles (.liftBind a next)) strat)
        (sampler roles (.liftBind a next) fun ch =>
          liftM ((unifSpec + challengeSpec roles (.liftBind a next)).query (.inr ch)))
      let e := ev tr
      pure (⟨tr, out, if okSoFar && e.1.all VerifierCheck.holds then some e.2 else none⟩ :
        Outcome roles (.liftBind a next) (fun _ => ProverOut) VerOut)) =
    (do
      let ⟨x, p'⟩ ← simulateQ (liftUnifImpl roles (.liftBind a next)) msg
      let res ← simulateQ (liftChal x) (jointRunChild x p')
      pure ⟨⟨x, res.1⟩, res.2.1, res.2.2⟩) := by
  erw [run_sampler_sender (roles := roles) (a := a) howner]
  rw [Generic.ProverStrategy.simulate_node]
  erw [cast_choice_map_sender howner, cast_simulateQ_choice _ howner, hstrat]
  rw [bind_map_left, simulateQ_bind, bind_assoc]
  refine bind_congr fun ⟨x, p'⟩ => ?_
  erw [simulateQ_pure, LawfulMonad.pure_bind]
  dsimp only
  rw [hlift x, ← hih x p', simulateQ_bind, simulateQ_run_simulate_sampler]
  simp only [liftUnifImpl, simulateQ_spec_query, simulateQ_pure, liftChalChild,
    ChallengeNode.child, bind_assoc, LawfulMonad.pure_bind]
  rfl

private theorem run_toProverStrategy_receiver_step
    {P : PFunctor.{1, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} (howner : owner roles a = .receiver)
    {next : P.B a → FreeM P Unit}
    {ProverOut : Type} {VerOut : Type} (okSoFar : Bool)
    (kStrat : (ch : Move roles a) →
      Generic.ProverStrategy roles unifSpec (next (roles.toFunB a ch)) (fun _ => ProverOut))
    (strat : Generic.ProverStrategy roles unifSpec (.liftBind a next) (fun _ => ProverOut))
    (hstrat : cast (congrArg (fun r => OracleComp unifSpec
      (Choice .focal r (Move roles a) (fun ch =>
        Generic.ProverStrategy roles unifSpec (next (roles.toFunB a ch)) (fun _ => ProverOut))))
      howner) strat = pure kStrat)
    (ev : Generic.Transcript roles (.liftBind a next) → List VerifierCheck × VerOut)
    (liftChal : (ch : Move roles a) →
      QueryImpl (unifSpec + challengeSpec roles (next (roles.toFunB a ch)))
        (OracleComp (unifSpec + challengeSpec roles (.liftBind a next))))
    (hlift : ∀ ch, liftChal ch = liftChalChild roles (roles.toFunB a ch))
    (jointRunChild : (ch : Move roles a) →
      OracleComp (unifSpec + challengeSpec roles (next (roles.toFunB a ch)))
        (Outcome roles (next (roles.toFunB a ch)) (fun _ => ProverOut) VerOut))
    (hih : ∀ ch,
      (do
        let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run (next (roles.toFunB a ch))
          (Generic.ProverStrategy.simulate
            (liftUnifImpl roles (next (roles.toFunB a ch))) (kStrat ch))
          (sampler roles (next (roles.toFunB a ch)) fun ch' =>
            liftM ((unifSpec + challengeSpec roles (next (roles.toFunB a ch))).query (.inr ch')))
        let e := ev ⟨ch, tr⟩
        pure (⟨tr, out, if okSoFar && e.1.all VerifierCheck.holds then some e.2 else none⟩ :
          Outcome roles (next (roles.toFunB a ch)) (fun _ => ProverOut) VerOut)) =
      jointRunChild ch) :
    (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run (.liftBind a next)
        (Generic.ProverStrategy.simulate (liftUnifImpl roles (.liftBind a next)) strat)
        (sampler roles (.liftBind a next) fun ch =>
          liftM ((unifSpec + challengeSpec roles (.liftBind a next)).query (.inr ch)))
      let e := ev tr
      pure (⟨tr, out, if okSoFar && e.1.all VerifierCheck.holds then some e.2 else none⟩ :
        Outcome roles (.liftBind a next) (fun _ => ProverOut) VerOut)) =
    (do
      let ch ← rootDraw roles a next
        (fun ch => liftM ((unifSpec + challengeSpec roles (.liftBind a next)).query (.inr ch)))
        howner
      let res ← simulateQ (liftChal ch) (jointRunChild ch)
      pure ⟨⟨ch, res.1⟩, res.2.1, res.2.2⟩) := by
  erw [run_sampler_receiver (roles := roles) (a := a) howner]
  rw [Generic.ProverStrategy.simulate_node]
  erw [cast_choice_map_receiver howner, cast_simulateQ_choice _ howner, hstrat]
  rw [simulateQ_pure, LawfulApplicative.map_pure, LawfulMonad.pure_bind]
  refine bind_congr fun ch => ?_
  rw [hlift ch, ← hih ch, simulateQ_bind, simulateQ_run_simulate_sampler]
  simp only [liftUnifImpl, simulateQ_spec_query, simulateQ_pure, liftChalChild,
    ChallengeNode.child, bind_assoc, LawfulMonad.pure_bind]
  rfl

/-- **The prover projection and the verifier evaluation compose to the joint run.** Running the
honest prover `s.toProverStrategy pState d` against the challenge sampler and then evaluating the
script's checks on the transcript (together with `okSoFar`) gives the same outcome as
`s.jointRunAux pState d okSoFar`. This holds in both modes, by induction on `s`. -/
theorem run_toProverStrategy_eq_jointRunAux :
    {m : Mode} → {c : OracleScope} → {Out : OracleBundle} →
    {P Q StmtOut : Type} → {p : m.Tree} →
    (s : Choreo m c Out P Q StmtOut p) →
    (pState : P) → (d : c.bundle.Data) → (okSoFar : Bool) →
    (do
      let ⟨tr, out, _⟩ ← Interaction.TwoParty.Lens.run p
        (Generic.ProverStrategy.simulate (liftUnifImpl m.roles p) (s.toProverStrategy pState d))
        (sampler m.roles p fun ch =>
          liftM ((unifSpec + challengeSpec m.roles p).query (.inr ch)))
      let ev := s.eval d tr
      pure (⟨tr, out,
        if okSoFar && ev.1.all VerifierCheck.holds then some (ev.2.1, ev.2.2) else none⟩ :
        Outcome m.roles p (fun _ => (StmtOut × Out.Data) × Q) (StmtOut × Out.Data))) =
    s.jointRunAux pState d okSoFar
  | _, _, _, _, _, _, _, .finish _ _, q, d, okSoFar => by
      simp only [toProverStrategy, jointRunAux, eval, Generic.ProverStrategy.simulate_done,
        simulateQ_pure]
      erw [run_done]
      simp [sampler, samplerEnd, PureEnd.toStrategy, PureEnd.mapOutput]
  | .plain, _, _, _, _, _, _, .send X msg k, pState, d, okSoFar => by
      have hstep := run_toProverStrategy_sender_step plainRoles (a := .message X) rfl okSoFar
        (msg pState d) (fun x p' => (k x).toProverStrategy p' d)
        ((send X msg k).toProverStrategy pState d) rfl
        (fun tr => let e := (send X msg k).eval d tr; (e.1, (e.2.1, e.2.2)))
        (liftChalMessage .plain) (fun _ => rfl)
        (fun x p' => (k x).jointRunAux p' d okSoFar)
        (fun x p' => run_toProverStrategy_eq_jointRunAux (k x) p' d okSoFar)
      dsimp only [jointRunAux, liftUnif, Mode.Poly, Mode.roles, Mode.message, ProtocolSpec.message]
      convert hstep; rfl
  | .oracle, _, _, _, _, _, _, .send X msg k, pState, d, okSoFar => by
      have hstep := run_toProverStrategy_sender_step oracleRoles (a := .message X) rfl okSoFar
        (msg pState d) (fun x p' => (k x).toProverStrategy p' d)
        ((send X msg k).toProverStrategy pState d) rfl
        (fun tr => let e := (send X msg k).eval d tr; (e.1, (e.2.1, e.2.2)))
        (liftChalMessage .oracle) (fun _ => rfl)
        (fun x p' => (k x).jointRunAux p' d okSoFar)
        (fun x p' => run_toProverStrategy_eq_jointRunAux (k x) p' d okSoFar)
      dsimp only [jointRunAux, liftUnif, Mode.Poly, Mode.roles, Mode.message,
        OracleProtocolSpec.message]
      convert hstep; rfl
  | .oracle, c, _, _, _, _, _, .sendOracle X I msg k, pState, d, okSoFar => by
      have hstep := run_toProverStrategy_sender_step oracleRoles (a := .oracle X I) rfl okSoFar
        ((fun (x, p') => ⟨x, p'⟩) <$> msg pState d)
        (fun x p' => (k (OracleMap.snd c.bundle (OracleBundle.of X I))).toProverStrategy p' (d, x))
        ((sendOracle X I msg k).toProverStrategy pState d)
        (by simp only [toProverStrategy, bind_map_left]; rfl)
        (fun tr =>
          let e := (sendOracle X I msg k).eval d tr
          (e.1, (e.2.1, e.2.2)))
        (fun _ => liftChalOracle) (fun _ => rfl)
        (fun x p' => (k (OracleMap.snd c.bundle (OracleBundle.of X I))).jointRunAux p' (d, x)
          okSoFar)
        (fun x p' => run_toProverStrategy_eq_jointRunAux
          (k (OracleMap.snd c.bundle (OracleBundle.of X I))) p' (d, x) okSoFar)
      rw [simulateQ_map, bind_map_left] at hstep
      dsimp only [jointRunAux, liftUnif, Mode.Poly, Mode.roles, OracleProtocolSpec.oracle]
      convert hstep
  | .plain, _, _, _, _, _, _, .challenge C k, pState, d, okSoFar => by
      have hstep := run_toProverStrategy_receiver_step plainRoles (a := .challenge C) rfl okSoFar
        (fun ch => (k ch).toProverStrategy pState d)
        ((challenge C k).toProverStrategy pState d) rfl
        (fun tr => let e := (challenge C k).eval d tr; (e.1, (e.2.1, e.2.2)))
        (fun _ => liftChalChallenge .plain) (fun _ => rfl)
        (fun ch => (k ch).jointRunAux pState d okSoFar)
        (fun ch => run_toProverStrategy_eq_jointRunAux (k ch) pState d okSoFar)
      dsimp only [jointRunAux, drawRootChal, Mode.Poly, Mode.roles, Mode.challenge,
        ProtocolSpec.challenge]
      convert hstep; rfl
  | .oracle, _, _, _, _, _, _, .challenge C k, pState, d, okSoFar => by
      have hstep := run_toProverStrategy_receiver_step oracleRoles (a := .challenge C) rfl okSoFar
        (fun ch => (k ch).toProverStrategy pState d)
        ((challenge C k).toProverStrategy pState d) rfl
        (fun tr => let e := (challenge C k).eval d tr; (e.1, (e.2.1, e.2.2)))
        (fun _ => liftChalChallenge .oracle) (fun _ => rfl)
        (fun ch => (k ch).jointRunAux pState d okSoFar)
        (fun ch => run_toProverStrategy_eq_jointRunAux (k ch) pState d okSoFar)
      dsimp only [jointRunAux, drawRootChal, Mode.Poly, Mode.roles, Mode.challenge,
        OracleProtocolSpec.challenge]
      convert hstep; rfl
  | m, _, _, _, _, _, p, .proverUpdate step k, pState, d, okSoFar => by
      simp only [toProverStrategy, jointRunAux, liftUnif, eval]
      rw [Generic.ProverStrategy.simulate_joinSlot, simulateQ_bind]
      have hjoin : ∀ (p' : OracleComp (unifSpec + challengeSpec m.roles p) _),
          Interaction.TwoParty.Lens.run p
            (Strategy.joinSlot (Generic.ProverStrategy.simulate (liftUnifImpl m.roles p) <$>
              (p' >>= fun v => pure (k.toProverStrategy v d))))
            (sampler m.roles p fun ch =>
              liftM ((unifSpec + challengeSpec m.roles p).query (.inr ch))) =
          p' >>= fun v =>
            Interaction.TwoParty.Lens.run p
              (Generic.ProverStrategy.simulate (liftUnifImpl m.roles p) (k.toProverStrategy v d))
              (sampler m.roles p fun ch =>
                liftM ((unifSpec + challengeSpec m.roles p).query (.inr ch))) := by
        intro p'
        simp only [_root_.map_bind, LawfulApplicative.map_pure]
        cases p with
        | pure u =>
            simp only [Strategy.joinSlot, bind_assoc]
            erw [run_done]
            simp only [bind_assoc, LawfulMonad.pure_bind, id_eq]
            refine bind_congr fun v => ?_
            erw [run_done]
        | liftBind a next =>
            simp only [Strategy.joinSlot, run_node, bind_assoc]
            cases m <;> cases a <;> exact bind_assoc p' _ _
      simp only [simulateQ_pure]
      rw [hjoin, bind_assoc]
      refine bind_congr fun p' => ?_
      exact run_toProverStrategy_eq_jointRunAux k p' d okSoFar
  | _, _, _, _, _, _, _, .verifierRun prog k, pState, d, okSoFar => by
      have ih := run_toProverStrategy_eq_jointRunAux (k (prog.eval d).2) pState d
        (okSoFar && (prog.eval d).1.all VerifierCheck.holds)
      simp only [toProverStrategy, jointRunAux, eval, List.all_append, Bool.and_assoc] at ih ⊢
      exact ih

/-- **Endpoint projection is correct (oracle mode).** For every oracle script family `s`, running
the projected oracle reduction gives the joint run: `(oracleReduction s).runOutcome` equals
`jointRun s`. -/
theorem oracleReduction_runOutcome_eq_jointRun
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (stmt : StmtIn) (inData : In.Data) (wit : P) :
    (oracleReduction s).runOutcome stmt inData wit = jointRun s stmt inData wit := by
  unfold OracleReduction.runOutcome oracleReduction oracleProver jointRun
  rw [OracleVerifier.run_eq]
  refine Eq.trans ?_ (run_toProverStrategy_eq_jointRunAux (s stmt) wit inData true)
  refine bind_congr fun ⟨tr, out, _⟩ => ?_
  dsimp only
  have hve := oracleVerifier_verifyWith_eq s stmt inData tr
  rw [hve.1, hve.2]
  cases ((s stmt).eval inData tr).1.all VerifierCheck.holds <;> simp

/-- **Perfect completeness from honest joint runs.** If, for every input in `relIn`, every possible
outcome of `jointRun` accepts the prover's output claim and that claim, with the prover's output
witness, lies in `relOut`, then the projected oracle reduction is complete with error `0` for
every challenge oracle. The hypothesis is about possible outcomes only, so a concrete script's
proof reads off the outcome of each honest run and never evaluates a challenge draw. -/
theorem oracleReduction_completeness_of_jointRun
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : Set ((StmtIn × In.Data) × P)) (relOut : Set ((StmtOut × Out.Data) × Q))
    (h : ∀ stmt w, (stmt, w) ∈ relIn → ∀ obs ∈ support (jointRun s stmt.1 stmt.2 w),
      obs.2.2 = some obs.2.1.1 ∧ obs.2.1 ∈ relOut)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles p)) :
    (oracleReduction s).completenessWithOracle oracle relIn relOut 0 := by
  let : MeasurableSpace (Outcome oracleRoles p (fun _ => OracleVerifier.Output StmtOut Out × Q)
    (OracleVerifier.Output StmtOut Out)) := ⊤
  intro stmt w hrel
  change 1 - 0 ≤ 𝒟[oracle.experiment ((oracleReduction s).runOutcome stmt.1 stmt.2 w)] _
  rw [oracleReduction_runOutcome_eq_jointRun, ← prEvent_eq_evalDist_of_discrete,
    prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    obtain ⟨hverdict, hout⟩ :=
      h stmt w hrel obs (StatefulOracle.support_experiment_subset _ _ hobs)
    exact OutputJudgement.ofPair_honest_iff.mpr ⟨_, hverdict, rfl, hout⟩

/-- **Endpoint projection is correct (plain mode, outcomes).** For every plain script family `s`,
`(reduction s).runOutcome` is the joint run with its queries moved into the plain reduction's
oracles (`liftPlainSpec`), its prover output and verdict reshaped to those of `Reduction`. -/
theorem reduction_runOutcome_eq_jointRun
    {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p) (stmt : StmtIn) (wit : P) :
    (reduction s).runOutcome stmt wit =
      (fun o => ⟨o.1, (o.2.1.1.1, o.2.1.2), o.2.2.map Prod.fst⟩) <$>
        simulateQ (liftPlainSpec p) (jointRun s stmt () wit) := by
  unfold Reduction.runOutcome reduction prover
  rw [Verifier.runWithCoins, Verifier.liftWorld_self]
  rw [Generic.ProverStrategy.simulate_mapOutput, Generic.ProverStrategy.simulate_simulate]
  rw [run_mapOutput_focal]
  simp only [bind_map_left]
  have hrun := congrArg (simulateQ (liftPlainSpec p))
    (run_toProverStrategy_eq_jointRunAux (s stmt) wit () true)
  dsimp only [jointRun]
  rw [← hrun, simulateQ_bind, _root_.map_bind, simulateQ_run_simulate_sampler]
  have hprover :
      (⟨fun q => simulateQ QueryImpl.proverWithCoins
        (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + ([]ₒ : OracleSpec PEmpty.{1}))) q)⟩ :
        QueryImpl unifSpec (OracleComp (unifSpec + (([]ₒ : OracleSpec PEmpty.{1}) +
          challengeSpec plainRoles p)))) =
      ⟨fun q => simulateQ (liftPlainSpec p)
        (liftM ((unifSpec + challengeSpec plainRoles p).query (.inl q)))⟩ := by
    ext q
    dsimp only
    rw [QueryImpl.ofLift_apply, OracleComp.liftM_eq_liftM_liftM,
      OracleQuery.liftM_add_left_query, simulateQ_spec_query, simulateQ_spec_query]
    rfl
  have hchal :
      ⇑(QueryImpl.challengeWithCoins (ambient := ([]ₒ : OracleSpec PEmpty.{1}))
        (chal := challengeSpec plainRoles p)) =
      fun (ch : ChallengeNode plainRoles p) =>
        simulateQ (liftPlainSpec p)
          (liftM ((unifSpec + challengeSpec plainRoles p).query (.inr ch))) := by
    funext ch
    rw [simulateQ_spec_query]
    rfl
  rw [hprover, hchal]
  refine bind_congr fun ⟨tr, out, _⟩ => ?_
  simp only [simulateQ_pure, LawfulApplicative.map_pure, LawfulMonad.pure_bind,
    verifier_verify_eq, Bool.true_and]
  cases ((s stmt).eval () tr).1.all VerifierCheck.holds <;> rfl

/-- **Endpoint projection is correct (plain mode).** For every plain script family `s`,
`(reduction s).run stmt wit` equals `plainJointRun s stmt wit`. -/
theorem reduction_run_eq_jointRun
    {StmtIn P Q StmtOut : Type} {p : ProtocolSpec}
    (s : StmtIn → PlainChoreo P Q StmtOut p) (stmt : StmtIn) (wit : P) :
    (reduction s).run stmt wit = plainJointRun s stmt wit := by
  unfold Reduction.run plainJointRun
  rw [reduction_runOutcome_eq_jointRun, bind_map_left]
  congr 2
  ext ⟨tr, out, verdict⟩
  cases verdict <;> rfl

end Choreo

end Interactive
