/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Composition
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
below go through it. `RBRSoundnessTree.toRbrSoundnessUsing` therefore stays the one route from a
certificate to `Interactive.rbrSoundnessUsing`.

## Main definitions

* `BadEventTree roles p`: one bad event at each challenge node of `p`.
* `BadEventTree.plainMessage`, `BadEventTree.plainChallenge`, `BadEventTree.message`,
  `BadEventTree.oracle`, `BadEventTree.oracleChallenge`: constructors for plain and oracle
  protocols.
* `BadEventTree.Occurs`: some challenge of a full transcript is bad.
* `BadEventTree.Bounded draw ε`: at every challenge node and every compatible transcript prefix
  with no bad event, the challenge drawn by `draw` is bad with probability at most its error `ε`.
* `BadEventTree.none p`: the tree of `p` with no bad events.
* `BadEventTree.append b₁ b₂`: the bad events of `b₁` on a prefix protocol, followed by those of
  `b₂ tr₁` on the suffix after the prefix transcript `tr₁`.
* `RBRSoundnessTree.ofBadEvents`: the round-by-round soundness tree of a bounded bad-event tree.

## Main statements

* `BadEventTree.occurs_none`, `BadEventTree.bounded_none`: no event of `BadEventTree.none p`
  occurs, and its events are bounded by the error `0`.
* `BadEventTree.occurs_append`: an event of `b₁.append b₂` occurs on a joined transcript exactly
  when an event of `b₁` occurs on the prefix or an event of `b₂` occurs on the suffix.
* `BadEventTree.bounded_append`: bounds of `b₁` and of every `b₂ tr₁` give bounds of
  `b₁.append b₂` under the draw and the errors that `combineDraw` combines.

* `rbrSoundnessUsing_of_badEvents`: bounded bad events, one of which happens on every accepted
  transcript, give `Interactive.rbrSoundnessUsing`.
* `Verifier.rbrSoundnessUsing_of_badEvents`, `OracleVerifier.rbrSoundnessUsing_of_badEvents`: the
  same for `Verifier.rbrSoundnessUsing` and `OracleVerifier.rbrSoundnessUsing`.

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
abbrev plainMessage {X : Type} {next : X → ProtocolSpec}
    (k : ∀ x : X, BadEventTree plainRoles (next x)) :
    BadEventTree plainRoles (ProtocolSpec.message X next) :=
  .proverMove rfl k

/-- A challenge of a plain protocol (`PlainPoly`, `plainRoles`) with bad event `bad`. -/
abbrev plainChallenge {C : Type} {rest : ProtocolSpec} (bad : C → Prop)
    (k : C → BadEventTree plainRoles rest) :
    BadEventTree plainRoles (ProtocolSpec.challenge C rest) :=
  .challenge rfl bad k

/-- A public prover message of an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev message {X : Type} {next : X → OracleProtocolSpec}
    (k : ∀ x : X, BadEventTree oracleRoles (next x)) :
    BadEventTree oracleRoles (OracleProtocolSpec.message X next) :=
  .proverMove rfl k

/-- An oracle message of an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev oracle {X : Type} {I : OracleInterface X} {rest : OracleProtocolSpec}
    (k : X → BadEventTree oracleRoles rest) :
    BadEventTree oracleRoles (OracleProtocolSpec.oracle X I rest) :=
  .proverMove rfl k

/-- A challenge of an oracle protocol (`OraclePoly`, `oracleRoles`) with bad event `bad`. -/
abbrev oracleChallenge {C : Type} {rest : OracleProtocolSpec} (bad : C → Prop)
    (k : C → BadEventTree oracleRoles rest) :
    BadEventTree oracleRoles (OracleProtocolSpec.challenge C rest) :=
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

/-! ### No bad events, and appended bad events -/

/-- **No bad events.** The tree of the protocol `p` whose bad event at every challenge node is
`False`. -/
def none : (p : FreeM P Unit) → BadEventTree roles p
  | .pure () => .done
  | .liftBind a next =>
      match h : owner roles a with
      | .sender => .proverMove h fun x => none (next (roles.toFunB a x))
      | .receiver => .challenge h (fun _ => False) fun ch => none (next (roles.toFunB a ch))

/-- **Appended bad events.** The bad events of `b₁` on the prefix `p₁`, followed by the bad events
`b₂ tr₁` on the suffix `p₂ tr₁.path`. The suffix events may depend on the whole prefix transcript
`tr₁`, not only on its path of the protocol spec. Below each move of `b₁` the tree records the move
in the transcript that it passes to `b₂`. At a leaf of `b₁` it continues with `b₂` at the empty
transcript. -/
def append : {p₁ : FreeM P Unit} → {p₂ : Path p₁ → FreeM P Unit} →
    (b₁ : BadEventTree roles p₁) →
    (b₂ : (tr₁ : Generic.Transcript roles p₁) → BadEventTree roles (p₂ tr₁.path)) →
    BadEventTree roles (FreeM.append p₁ p₂)
  | _, _, .done, b₂ => b₂ ⟨⟩
  | _, _, .proverMove hsender k, b₂ =>
      .proverMove hsender fun x => (k x).append fun tr => b₂ ⟨x, tr⟩
  | _, _, .challenge hrec bad k, b₂ =>
      .challenge hrec bad fun ch => (k ch).append fun tr => b₂ ⟨ch, tr⟩

/-- No bad event of `BadEventTree.none p` occurs on any transcript. -/
theorem occurs_none : {p : FreeM P Unit} → (tr : Generic.Transcript roles p) →
    ¬ (BadEventTree.none p).Occurs tr
  | .pure (), _ => id
  | .liftBind a next, ⟨x, tr⟩ => by
      unfold BadEventTree.none
      split
      · exact occurs_none tr
      · rintro (hbad | hocc)
        · exact hbad
        · exact occurs_none tr hocc

/-- The bad events of `BadEventTree.none p` are bounded by the error `0`, for every draw. -/
theorem bounded_none : {p : FreeM P Unit} → (draw : QueryImpl (challengeSpec roles p) ProbComp) →
    (BadEventTree.none p).Bounded draw 0
  | .pure (), _ => trivial
  | .liftBind a next, draw => by
      unfold BadEventTree.none
      split
      · exact fun x => bounded_none _
      · refine ⟨?_, fun ch _ => bounded_none _⟩
        simp

/-- **Occurrence on an appended transcript.** A bad event of `b₁.append b₂` occurs on the joined
transcript of `tr₁` and `tr₂` exactly when one of `b₁` occurs on `tr₁` or one of `b₂ tr₁` occurs
on `tr₂`. -/
theorem occurs_append : {p₁ : FreeM P Unit} → {p₂ : Path p₁ → FreeM P Unit} →
    (b₁ : BadEventTree roles p₁) →
    (b₂ : (tr₁ : Generic.Transcript roles p₁) → BadEventTree roles (p₂ tr₁.path)) →
    (tr₁ : Generic.Transcript roles p₁) → (tr₂ : Generic.Transcript roles (p₂ tr₁.path)) →
    (b₁.append b₂).Occurs (Generic.Transcript.append p₁ p₂ tr₁ tr₂) ↔
      b₁.Occurs tr₁ ∨ (b₂ tr₁).Occurs tr₂
  | _, _, .done, _, ⟨⟩, _ => ⟨Or.inr, fun h => h.resolve_left id⟩
  | .liftBind a _, p₂, .proverMove _ k, b₂, ⟨x, tr₁⟩, tr₂ =>
      occurs_append (p₂ := fun path => p₂ ⟨roles.toFunB a x, path⟩) (k x)
        (fun tr => b₂ ⟨x, tr⟩) tr₁ tr₂
  | .liftBind a _, p₂, .challenge _ _ k, b₂, ⟨ch, tr₁⟩, tr₂ =>
      (or_congr_right (occurs_append (p₂ := fun path => p₂ ⟨roles.toFunB a ch, path⟩) (k ch)
        (fun tr => b₂ ⟨ch, tr⟩) tr₁ tr₂)).trans or_assoc.symm

/-- **Bounds of appended bad events.** Suppose the bad events of `b₁` are bounded by `ε₁` under
`draw₁`, and for every prefix transcript `tr₁` on which no event of `b₁` occurs, those of
`b₂ tr₁` are bounded by `ε₂ tr₁.path` under `draw₂ tr₁.path`. Then the bad events of
`b₁.append b₂` are bounded by the errors that `combineDraw` combines, under the combined draw.
The premise on `b₂` covers every such prefix, also those that `draw₁` produces with probability
zero, because `Bounded` quantifies over every prefix with no bad event. -/
theorem bounded_append : {p₁ : FreeM P Unit} → {p₂ : Path p₁ → FreeM P Unit} →
    (b₁ : BadEventTree roles p₁) →
    (b₂ : (tr₁ : Generic.Transcript roles p₁) → BadEventTree roles (p₂ tr₁.path)) →
    (draw₁ : QueryImpl (challengeSpec roles p₁) ProbComp) →
    (draw₂ : (path : Path p₁) → QueryImpl (challengeSpec roles (p₂ path)) ProbComp) →
    (ε₁ : ChallengeNode roles p₁ → ℝ≥0∞) →
    (ε₂ : (path : Path p₁) → ChallengeNode roles (p₂ path) → ℝ≥0∞) →
    b₁.Bounded draw₁ ε₁ →
    (∀ tr₁, ¬ b₁.Occurs tr₁ → (b₂ tr₁).Bounded (draw₂ tr₁.path) (ε₂ tr₁.path)) →
    (b₁.append b₂).Bounded ⟨combineDraw roles p₁ p₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles p₁ p₂ ε₁ ε₂)
  | _, _, .done, _, _, _, _, _, _, h₂ => h₂ ⟨⟩ id
  | .liftBind a _, p₂, .proverMove _ k, b₂, draw₁, draw₂, ε₁, ε₂, h₁, h₂ => fun x =>
      bounded_append (p₂ := fun path => p₂ ⟨roles.toFunB a x, path⟩) (k x)
        (fun tr => b₂ ⟨x, tr⟩) (drawChild roles draw₁ x)
        (fun path => draw₂ ⟨roles.toFunB a x, path⟩) (errChild roles ε₁ x)
        (fun path => ε₂ ⟨roles.toFunB a x, path⟩) (h₁ x) fun tr hocc => h₂ ⟨x, tr⟩ hocc
  | .liftBind a _, p₂, .challenge _ _ k, b₂, draw₁, draw₂, ε₁, ε₂, h₁, h₂ =>
      ⟨h₁.1, fun ch hch =>
        bounded_append (p₂ := fun path => p₂ ⟨roles.toFunB a ch, path⟩) (k ch)
          (fun tr => b₂ ⟨ch, tr⟩) (drawChild roles draw₁ ch)
          (fun path => draw₂ ⟨roles.toFunB a ch, path⟩) (errChild roles ε₁ ch)
          (fun path => ε₂ ⟨roles.toFunB a ch, path⟩) (h₁.2 ch hch) fun tr hocc =>
            h₂ ⟨ch, tr⟩ fun h => h.elim hch hocc⟩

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
theorem rbrSoundnessUsing_of_badEvents {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {StmtIn : Type} {protocol : FreeM P Unit}
    (language : Set StmtIn)
    (accepts : StmtIn → Generic.Transcript roles protocol → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (bad : StmtIn → BadEventTree roles protocol)
    (hbound : ∀ stmt ∉ language, (bad stmt).Bounded draw ε)
    (hterminal : ∀ stmt ∉ language, ∀ tr, accepts stmt tr → (bad stmt).Occurs tr) :
    Interactive.rbrSoundnessUsing roles protocol language accepts draw ε :=
  RBRSoundnessTree.toRbrSoundnessUsing roles language accepts draw ε fun stmt hstmt =>
    .ofBadEvents (bad stmt) (fun _ => hbound stmt hstmt) fun tr ha =>
      .inr (hterminal stmt hstmt tr ha)

/-- **Bad events give round-by-round soundness of a plain verifier.** Suppose that, for every
statement outside `inputLanguage`, the bad events `bad stmt` are bounded by `ε` and a bad event
occurs on every transcript that `V` accepts with an output in `outputLanguage`. Then `V` is
round-by-round sound with errors `ε`. -/
theorem Verifier.rbrSoundnessUsing_of_badEvents {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (bad : StmtIn → BadEventTree plainRoles protocol)
    (hbound : ∀ stmt ∉ inputLanguage, (bad stmt).Bounded draw ε)
    (hterminal : ∀ stmt ∉ inputLanguage, ∀ tr,
      V.validAcceptance world stmt tr outputLanguage → (bad stmt).Occurs tr) :
    V.rbrSoundnessUsing world draw inputLanguage outputLanguage ε :=
  Interactive.rbrSoundnessUsing_of_badEvents plainRoles inputLanguage _ draw ε bad hbound hterminal

/-- **Bad events give round-by-round soundness of an oracle verifier.** Suppose that, for every
input `x` (statement and input oracle data) outside `inputLanguage`, the bad events `bad x` are
bounded by `ε` and a bad event occurs on every transcript that `V` accepts with an output in
`outputLanguage`. Then `V` is round-by-round sound with errors `ε`. -/
theorem OracleVerifier.rbrSoundnessUsing_of_badEvents {protocol : OracleProtocolSpec}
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
    V.rbrSoundnessUsing draw inputLanguage outputLanguage ε := by
  rw [OracleVerifier.rbrSoundnessUsing_iff]
  exact Interactive.rbrSoundnessUsing_of_badEvents oracleRoles inputLanguage _ draw ε bad hbound
    hterminal

end Interactive
