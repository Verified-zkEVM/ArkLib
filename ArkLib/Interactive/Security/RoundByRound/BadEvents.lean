/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Tree

/-!
# Round-by-round soundness from bad events (`BadEventTree`)

Many round-by-round soundness proofs name one *bad event* per challenge and take the state
function to be "the input is in the language, or a bad event has happened". The argument has three
parts:

* each challenge is bad with probability at most its error, given that no earlier challenge was
  bad;
* a prover message carries no bad event and keeps the state;
* a transcript on which no challenge was bad is not accepted.

FRI is the standard example. The bad event of a fold challenge is that the folded word agrees with
the folded code on a large set of positions while this agreement does not lift to the word before
folding. The bad event of the query challenge is that the final polynomial has degree below the
bound and every queried check passes. The fold bound holds for every earlier transcript, while the
query bound holds only when no fold was bad.

`BadEventTree roles p` names one bad event at each challenge node of the protocol `p`. The event is
a predicate on the challenge, and it may read every move before it as an ordinary bound variable.
`BadEventTree.Bounded` states the probability bounds and `BadEventTree.Occurs` says that some
challenge of a full transcript was bad.

`RBRSoundnessTree.ofBadEvents` turns the events and their bounds into an `RBRSoundnessTree` whose
state at a node is "the root state holds, or a bad event has happened". The round-by-round theorems
below go through it. `RBRSoundnessTree.toRbrSoundness` therefore stays the one route from a
certificate to `Interactive.rbrSoundness`.

## Main definitions

* `BadEventTree roles p`: one bad event at each challenge node of `p`.
* `BadEventTree.plainMessage`, `BadEventTree.plainChallenge`, `BadEventTree.message`,
  `BadEventTree.oracle`, `BadEventTree.oracleChallenge`: constructors for plain and oracle
  protocols.
* `BadEventTree.Occurs`: some challenge of a full transcript is bad.
* `BadEventTree.Bounded draw ε`: at every challenge node and every compatible transcript prefix
  with no bad event, the challenge drawn by `draw` is bad with probability at most its error `ε`.
* `RBRSoundnessTree.ofBadEvents`: the round-by-round soundness tree of a bounded bad-event tree.

## Main statements

* `rbrSoundness_of_badEvents`: bounded bad events, one of which happens on every accepted
  transcript, give `Interactive.rbrSoundness`.
* `Verifier.rbrSoundness_of_badEvents`, `OracleVerifier.rbrSoundness_of_badEvents`: the same for
  `Verifier.rbrSoundness` and `OracleVerifier.rbrSoundness`.

`ArkLib.Interactive.Security.Implications.BadEvents` derives ordinary soundness from bad events,
and states both results for the verifiers of `Choreo` scripts.

## Implementation notes

* The bound at a challenge node is required only on transcripts with no earlier bad event:
  `Bounded` recurses into the subtree after a challenge `ch` only when `ch` is not bad. A bound that
  holds on every earlier transcript, such as FRI's fold bound, meets this requirement without using
  it.
* A bad-event tree is data, separate from its bounds. The same tree serves the bounds, the terminal
  obligation and, later, other notions that charge errors to bad events.
-/
@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

universe uA

/-- **Bad events along a protocol.** A tree `BadEventTree roles p` names one bad event at each
challenge node of the protocol `p`: a predicate on the challenge drawn there, which may read the
moves before it. Prover moves carry no event. -/
inductive BadEventTree {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0) :
    FreeM P Unit → Type uA
  /-- The end of the protocol: no more events. -/
  | done : BadEventTree roles (.pure ())
  /-- A prover move (a message, public or oracle). The events below the move `x` are `k x`. -/
  | proverMove {a : P.A} {next : P.B a → FreeM P Unit}
      (hsender : owner roles a = .sender)
      (k : ∀ x : Move roles a, BadEventTree roles (next (roles.toFunB a x))) :
      BadEventTree roles (.liftBind a next)
  /-- A verifier challenge whose bad event is `bad`. The events below the challenge `ch` are
  `k ch`. -/
  | challenge {a : P.A} {next : P.B a → FreeM P Unit}
      (hrec : owner roles a = .receiver)
      (bad : Move roles a → Prop)
      (k : ∀ ch : Move roles a, BadEventTree roles (next (roles.toFunB a ch))) :
      BadEventTree roles (.liftBind a next)

namespace BadEventTree

/-! ### Constructors for `PlainPoly` and `OraclePoly` -/

/-- A prover message of a plain protocol (`PlainPoly`, `plainRoles`). -/
abbrev plainMessage {X : Type} {next : X → Protocol}
    (k : ∀ x : X, BadEventTree plainRoles (next x)) :
    BadEventTree plainRoles (Protocol.message X next) :=
  .proverMove rfl k

/-- A challenge of a plain protocol (`PlainPoly`, `plainRoles`) with bad event `bad`. -/
abbrev plainChallenge {C : Type} {rest : Protocol} (bad : C → Prop)
    (k : C → BadEventTree plainRoles rest) :
    BadEventTree plainRoles (Protocol.challenge C rest) :=
  .challenge rfl bad k

/-- A public prover message of an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev message {X : Type} {next : X → OracleProtocol}
    (k : ∀ x : X, BadEventTree oracleRoles (next x)) :
    BadEventTree oracleRoles (OracleProtocol.message X next) :=
  .proverMove rfl k

/-- An oracle message of an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev oracle {X : Type} {I : OracleInterface X} {rest : OracleProtocol}
    (k : X → BadEventTree oracleRoles rest) :
    BadEventTree oracleRoles (OracleProtocol.oracle X I rest) :=
  .proverMove rfl k

/-- A challenge of an oracle protocol (`OraclePoly`, `oracleRoles`) with bad event `bad`. -/
abbrev oracleChallenge {C : Type} {rest : OracleProtocol} (bad : C → Prop)
    (k : C → BadEventTree oracleRoles rest) :
    BadEventTree oracleRoles (OracleProtocol.challenge C rest) :=
  .challenge rfl bad k

/-! ### Occurrence and bounds -/

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- **A bad event occurs on a full transcript**: some challenge of the transcript satisfies the
bad event of its node. -/
def Occurs : {p : FreeM P Unit} → BadEventTree roles p → Generic.Transcript roles p → Prop
  | _, .done, _ => False
  | _, .proverMove _ k, ⟨x, tr⟩ => (k x).Occurs tr
  | _, .challenge _ bad k, ⟨ch, tr⟩ => bad ch ∨ (k ch).Occurs tr

/-- **The bad events are bounded by `ε`.** At every challenge node `c` and every transcript prefix
compatible with `c` on which no challenge was bad, the challenge drawn by `draw` at `c` is bad with
probability at most `ε c`. The bound is required at every such prefix, including prefixes that
`draw` produces with probability zero: `Bounded` quantifies over all prover moves and all
challenges that are not bad, not only over those in the support of `draw`. -/
def Bounded : {p : FreeM P Unit} → BadEventTree roles p →
    QueryImpl (challengeSpec roles p) ProbComp → (ChallengeNode roles p → ℝ≥0∞) → Prop
  | _, .done, _, _ => True
  | _, .proverMove _ k, draw, ε => ∀ x, (k x).Bounded (drawChild roles draw x) (errChild roles ε x)
  | .liftBind a next, .challenge hrec bad k, draw, ε =>
      Pr{let ch ← rootDraw roles a next draw hrec}[bad ch] ≤ ε ⟨.inl ⟨⟩, hrec⟩ ∧
        ∀ ch, ¬ bad ch → (k ch).Bounded (drawChild roles draw ch) (errChild roles ε ch)

/-- No bad event occurs on the empty transcript of a finished protocol. -/
@[simp] theorem occurs_done (tr : Generic.Transcript roles (.pure ())) :
    (BadEventTree.done : BadEventTree roles (.pure ())).Occurs tr ↔ False :=
  Iff.rfl

/-- Below a prover move `x`, a bad event occurs exactly when one occurs in the subtree `k x`. -/
@[simp] theorem occurs_proverMove {a : P.A} {next : P.B a → FreeM P Unit}
    (hsender : owner roles a = .sender)
    (k : ∀ x : Move roles a, BadEventTree roles (next (roles.toFunB a x)))
    (x : Move roles a) (tr : Generic.Transcript roles (next (roles.toFunB a x))) :
    (BadEventTree.proverMove hsender k).Occurs ⟨x, tr⟩ ↔ (k x).Occurs tr :=
  Iff.rfl

/-- Below a challenge `ch`, a bad event occurs exactly when `ch` is bad or one occurs in the
subtree `k ch`. -/
@[simp] theorem occurs_challenge {a : P.A} {next : P.B a → FreeM P Unit}
    (hrec : owner roles a = .receiver) (bad : Move roles a → Prop)
    (k : ∀ ch : Move roles a, BadEventTree roles (next (roles.toFunB a ch)))
    (ch : Move roles a) (tr : Generic.Transcript roles (next (roles.toFunB a ch))) :
    (BadEventTree.challenge hrec bad k).Occurs ⟨ch, tr⟩ ↔ bad ch ∨ (k ch).Occurs tr :=
  Iff.rfl

/-- The bad events of a finished protocol are bounded by any errors. -/
@[simp] theorem bounded_done (draw : QueryImpl (challengeSpec roles (.pure ())) ProbComp)
    (ε : ChallengeNode roles (.pure ()) → ℝ≥0∞) :
    (BadEventTree.done : BadEventTree roles (.pure ())).Bounded draw ε :=
  trivial

/-- The bad events below a prover move are bounded when those of every subtree are, with the
draws and errors of the subtree. -/
theorem bounded_proverMove {a : P.A} {next : P.B a → FreeM P Unit}
    (hsender : owner roles a = .sender)
    (k : ∀ x : Move roles a, BadEventTree roles (next (roles.toFunB a x)))
    (draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp)
    (ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞) :
    (BadEventTree.proverMove hsender k).Bounded draw ε ↔
      ∀ x, (k x).Bounded (drawChild roles draw x) (errChild roles ε x) :=
  Iff.rfl

/-- The bad events below a challenge are bounded when the challenge drawn at the root is bad with
probability at most the root error, and the events of the subtree after every challenge that is not
bad are bounded. -/
theorem bounded_challenge {a : P.A} {next : P.B a → FreeM P Unit}
    (hrec : owner roles a = .receiver) (bad : Move roles a → Prop)
    (k : ∀ ch : Move roles a, BadEventTree roles (next (roles.toFunB a ch)))
    (draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp)
    (ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞) :
    (BadEventTree.challenge hrec bad k).Bounded draw ε ↔
      Pr{let ch ← rootDraw roles a next draw hrec}[bad ch] ≤ ε ⟨.inl ⟨⟩, hrec⟩ ∧
        ∀ ch, ¬ bad ch → (k ch).Bounded (drawChild roles draw ch) (errChild roles ε ch) :=
  Iff.rfl

end BadEventTree

/-! ### Compilation to `RBRSoundnessTree` -/

namespace RBRSoundnessTree

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}

/-- **The round-by-round soundness tree of bad events.** Let `E` be a bad-event tree whose events
are bounded by `ε` whenever the root state `curState` is false, and such that every transcript that
satisfies `accepts` makes `curState` true or a bad event occur. Then the tree whose state at a node
is "`curState` holds, or a bad event has happened" certifies round-by-round soundness with errors
`ε`. A prover move keeps the state, and a challenge `ch` with bad event `bad` takes the state `s` to
`s ∨ bad ch`. -/
def ofBadEvents : {p : FreeM P Unit} → {curState : Prop} →
    {accepts : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} →
    (E : BadEventTree roles p) →
    (¬ curState → E.Bounded draw ε) →
    (∀ tr, accepts tr → curState ∨ E.Occurs tr) →
    RBRSoundnessTree roles p curState accepts draw ε
  | _, _, _, _, _, .done, _, hacc =>
      .done fun hcur ha => (hacc ⟨⟩ ha).elim hcur False.elim
  | _, curState, _, _, _, .proverMove hsender k, hbound, hacc =>
      .proverMove hsender (fun _ => curState) (fun hcur _ => hcur) fun x =>
        ofBadEvents (k x) (fun hcur => hbound hcur x) fun tr ha => hacc ⟨x, tr⟩ ha
  | .liftBind a next, curState, _, draw, _, .challenge hrec bad k, hbound, hacc =>
      .challenge hrec (fun ch => curState ∨ bad ch)
        (fun hcur => by
          have hiff : ∀ ch : Move roles a, (curState ∨ bad ch) ↔ bad ch :=
            fun _ => or_iff_right hcur
          rw [prEvent_congr _ _ _ hiff]
          exact (hbound hcur).1)
        fun ch =>
          ofBadEvents (k ch)
            (fun hnext => (hbound fun hcur => hnext (.inl hcur)).2 ch fun hbad =>
              hnext (.inr hbad))
            fun tr ha => (hacc ⟨ch, tr⟩ ha).elim (fun hcur => .inl (.inl hcur))
              fun hocc => hocc.elim (fun hbad => .inl (.inr hbad)) .inr

end RBRSoundnessTree

/-! ### Round-by-round soundness from bad events -/

/-- **Bad events give round-by-round soundness.** Suppose that, for every statement `stmt` outside
`language`, the bad events `bad stmt` are bounded by `ε` and a bad event occurs on every
transcript that `accepts stmt`. Then the protocol is round-by-round sound for `language` with
errors `ε`. -/
theorem rbrSoundness_of_badEvents {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {StmtIn : Type} {protocol : FreeM P Unit}
    (language : Set StmtIn)
    (accepts : StmtIn → Generic.Transcript roles protocol → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (bad : StmtIn → BadEventTree roles protocol)
    (hbound : ∀ stmt ∉ language, (bad stmt).Bounded draw ε)
    (hterminal : ∀ stmt ∉ language, ∀ tr, accepts stmt tr → (bad stmt).Occurs tr) :
    Interactive.rbrSoundness roles protocol language accepts draw ε :=
  RBRSoundnessTree.toRbrSoundness roles language accepts draw ε fun stmt hstmt =>
    .ofBadEvents (bad stmt) (fun _ => hbound stmt hstmt) fun tr ha =>
      .inr (hterminal stmt hstmt tr ha)

/-- **Bad events give round-by-round soundness of a plain verifier.** Suppose that, for every
statement outside `inputLanguage`, the bad events `bad stmt` are bounded by `ε` and a bad event
occurs on every transcript that `V` accepts with an output in `outputLanguage`. Then `V` is
round-by-round sound with errors `ε`. -/
theorem Verifier.rbrSoundness_of_badEvents {ι σ : Type} [Nonempty σ] {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : Protocol} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (bad : StmtIn → BadEventTree plainRoles protocol)
    (hbound : ∀ stmt ∉ inputLanguage, (bad stmt).Bounded draw ε)
    (hterminal : ∀ stmt ∉ inputLanguage, ∀ tr,
      V.validAcceptance impl stmt tr outputLanguage → (bad stmt).Occurs tr) :
    V.rbrSoundness impl inputLanguage outputLanguage draw ε :=
  Interactive.rbrSoundness_of_badEvents plainRoles inputLanguage _ draw ε bad hbound hterminal

/-- **Bad events give round-by-round soundness of an oracle verifier.** Suppose that, for every
input `x` (statement and input oracle data) outside `inputLanguage`, the bad events `bad x` are
bounded by `ε` and a bad event occurs on every transcript that `V` accepts with an output in
`outputLanguage`. Then `V` is round-by-round sound with errors `ε`. -/
theorem OracleVerifier.rbrSoundness_of_badEvents {protocol : OracleProtocol}
    {StmtIn StmtOut : Type} {In Out : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (inputLanguage : Set (StmtIn × In.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles protocol)
    (hbound : ∀ x ∉ inputLanguage, (bad x).Bounded draw ε)
    (hterminal : ∀ x ∉ inputLanguage, ∀ tr,
      V.validAcceptance x tr outputLanguage → (bad x).Occurs tr) :
    V.rbrSoundness inputLanguage outputLanguage draw ε := by
  rw [OracleVerifier.rbrSoundness_iff]
  exact Interactive.rbrSoundness_of_badEvents oracleRoles inputLanguage _ draw ε bad hbound
    hterminal

end Interactive
