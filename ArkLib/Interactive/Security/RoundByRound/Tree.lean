/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.RoundByRound.Soundness

/-!
# Round-by-round soundness, one move at a time (`RBRSoundnessTree`)

A protocol is *round-by-round sound* [CCHLRRW19] when there is a *state function*: a predicate on
partial transcripts with four properties. It is false at the start for every statement outside
the language. No prover message turns a false state true. A challenge turns a false state true
only with small probability. A full transcript whose state is false is not accepted, so every
accepted transcript ends in a true state. `Interactive.rbrSoundnessUsing` states this with a state
function indexed by a cursor into the protocol and a partial transcript at that cursor. For a
verifier with an output language, "accepted" means *valid acceptance*: the verifier accepts and
its output lies in the output language.

`RBRSoundnessTree` is a certificate of round-by-round soundness that follows the protocol one
move at a time. At each node it gives the current state `curState`, a proposition that may mention
the moves made so far as ordinary bound variables. The tree's three obligations are the last
three properties above:

* `done` (at the end): `hfull : ¬ curState → ¬ accepts ⟨⟩`, a false final state does not accept;
* `proverMove`: `hmove : ¬ curState → ∀ x, ¬ nextState x`, no prover message turns a false state
  true;
* `challenge`: `hbound : ¬ curState → Pr[nextState ch] ≤ ε node`, a challenge drawn by `draw`
  turns a false state true with probability at most the error `ε` at this node.

Together they say that a prover who starts from a false state reaches an accepted transcript only
if some challenge turns the state true.

`RBRSoundnessTree.toRbrSoundnessUsing` turns a tree for each statement outside the language into a
state function (`RBRSoundnessTree.stateAt`) and proves `Interactive.rbrSoundnessUsing`. Writing a
tree is easier than writing a state function: each state is stated where its moves are in scope,
with no cursor or partial-transcript indexing. This suits both protocols whose state depends only on
the last round, such as Sum-check, and protocols whose state depends on the whole history, such as
FRI.

The tree is generic over the move polynomial `P` and the role assignment `roles`, so it covers
plain protocols (`PlainPoly`, `plainRoles`) and oracle protocols (`OraclePoly`, `oracleRoles`).

## Main definitions

* `RBRSoundnessTree roles p curState accepts draw ε`: a round-by-round soundness certificate for
  the protocol `p` from the state `curState`, with acceptance predicate `accepts`, challenge draw
  `draw` and per-challenge errors `ε`.
* `RBRSoundnessTree.plainMessage`, `RBRSoundnessTree.plainMessageKeep`,
  `RBRSoundnessTree.plainChallenge`: constructors for plain protocols.
* `RBRSoundnessTree.message`, `RBRSoundnessTree.messageKeep`, `RBRSoundnessTree.oracle`,
  `RBRSoundnessTree.oracleKeep`, `RBRSoundnessTree.oracleChallenge`: constructors for oracle
  protocols.
* `RBRSoundnessTree.weaken`: weaken the root state or strengthen the acceptance predicate.
* `RBRSoundnessTree.stateAt`: the state function of a tree, at a cursor and partial transcript.

## Main statements

* `RBRSoundnessTree.toRbrSoundnessUsing`: a tree for each statement outside the language gives
  `Interactive.rbrSoundnessUsing`.
* `RBRSoundnessTree.verifier_rbrSoundnessUsing`,
  `RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing`: the same for `Verifier.rbrSoundnessUsing` and
  `OracleVerifier.rbrSoundnessUsing`.

## Implementation notes

* The constructors for plain and oracle protocols fix `P` and `roles` and discharge the role
  hypothesis (`hsender`, `hrec`) by `rfl`, so that elaboration does not have to solve for the move
  polynomial. The `Keep` variants keep the state unchanged across a prover message, which
  discharges `hmove`.
* In `plainChallenge` and `oracleChallenge`, `@id (ProbComp C)` ascribes the type `ProbComp C` to
  the root draw. As written, the draw returns the response type of `challengeSpec` at the root
  node, which equals `C` only by unfolding; the ascription gives `ch` the type `C`, so that
  `nextState ch` elaborates directly.
* `drawChild` and `errChild` restrict the draw and the errors to the subtree after a move; they
  appear in the types of the move constructors `proverMove` and `challenge`, and of their plain
  and oracle versions. The terminal constructor `done` has no subtree.

## References

* [Canetti, R., Chen, Y., Holmgren, J., Lombardi, A., Rothblum, G. N., Rothblum, R. D., and
    Wichs, D., *Fiat-Shamir: from practice to theory*][CCHLRRW19]
-/
@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

universe uA

/-! ### Child draws and child error bounds -/

/-- The challenge draw of the subtree after the move `x` at the root: the restriction of `draw` to
the challenge nodes below `x` (`childDraw`). -/
def drawChild {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} {next : P.B a → FreeM P Unit}
    (draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp)
    (x : Move roles a) :
    QueryImpl (challengeSpec roles (next (roles.toFunB a x))) ProbComp :=
  ⟨childDraw roles a next draw (roles.toFunB a x)⟩

/-- The per-challenge errors of the subtree after the move `x` at the root: the restriction of `ε`
to the challenge nodes below `x` (`ChallengeNode.child`). -/
def errChild {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {a : P.A} {next : P.B a → FreeM P Unit}
    (ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞)
    (x : Move roles a) :
    ChallengeNode roles (next (roles.toFunB a x)) → ℝ≥0∞ :=
  fun ch => ε (ChallengeNode.child (roles.toFunB a x) ch)

/-! ### Generic `RBRSoundnessTree` -/

/-- **A round-by-round soundness certificate, one move at a time.** A tree
`RBRSoundnessTree roles p curState accepts draw ε` gives a state at each node of the protocol `p`,
starting from `curState`, with three obligations: a false final state does not satisfy `accepts`
(`done`), no prover move turns a false state true (`proverMove`), and the challenge at node `c`,
drawn by `draw`, turns a false state true with probability at most `ε c` (`challenge`). So if
`curState` is false, a prover reaches a transcript that satisfies `accepts` only if some
challenge turns the state true. Each node states the next state as a function of the move. -/
inductive RBRSoundnessTree {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0) :
    (p : FreeM P Unit) →
    (curState : Prop) →
    (accepts : Generic.Transcript roles p → Prop) →
    (draw : QueryImpl (challengeSpec roles p) ProbComp) →
    (ε : ChallengeNode roles p → ℝ≥0∞) → Type uA
  /-- The end of the protocol: a false state does not accept the (empty) remaining
  transcript. -/
  | done {curState : Prop} {accepts : Generic.Transcript roles (.pure ()) → Prop}
      {draw : QueryImpl (challengeSpec roles (.pure ())) ProbComp}
      {ε : ChallengeNode roles (.pure ()) → ℝ≥0∞}
      (hfull : ¬ curState → ¬ accepts ⟨⟩) :
      RBRSoundnessTree roles (.pure ()) curState accepts draw ε
  /-- A prover move (a message, public or oracle): the next state after the move `x` is
  `nextState x`, and no move makes a false state true (`hmove`). -/
  | proverMove {a : P.A} {next : P.B a → FreeM P Unit}
      (hsender : owner roles a = .sender)
      {curState : Prop}
      {accepts : Generic.Transcript roles (.liftBind a next) → Prop}
      {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
      {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
      (nextState : Move roles a → Prop)
      (hmove : ¬ curState → ∀ x, ¬ nextState x)
      (k : ∀ x : Move roles a,
        RBRSoundnessTree roles (next (roles.toFunB a x)) (nextState x)
          (fun tr => accepts ⟨x, tr⟩) (drawChild roles draw x) (errChild roles ε x)) :
      RBRSoundnessTree roles (.liftBind a next) curState accepts draw ε
  /-- A verifier challenge: the next state after the challenge `ch` is `nextState ch`, and from a
  false state, a challenge drawn by the root draw `rootDraw roles a next draw hrec` makes the next
  state true with probability at most the error `ε` at the root (`hbound`). -/
  | challenge {a : P.A} {next : P.B a → FreeM P Unit}
      (hrec : owner roles a = .receiver)
      {curState : Prop}
      {accepts : Generic.Transcript roles (.liftBind a next) → Prop}
      {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
      {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
      (nextState : Move roles a → Prop)
      (hbound : ¬ curState →
        Pr{let ch ← rootDraw roles a next draw hrec}[nextState ch] ≤ ε ⟨.inl ⟨⟩, hrec⟩)
      (k : ∀ ch : Move roles a,
        RBRSoundnessTree roles (next (roles.toFunB a ch)) (nextState ch)
          (fun tr => accepts ⟨ch, tr⟩) (drawChild roles draw ch) (errChild roles ε ch)) :
      RBRSoundnessTree roles (.liftBind a next) curState accepts draw ε

namespace RBRSoundnessTree

/-! ### Smart constructors for `PlainPoly` and `OraclePoly` -/

/-- Prover message node for a plain protocol (`PlainPoly`, `plainRoles`). -/
abbrev plainMessage {X : Type} {next : X → ProtocolSpec} {curState : Prop}
    {accepts : Transcript (ProtocolSpec.message X next) → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (ProtocolSpec.message X next)) ProbComp}
    {ε : ChallengeNode plainRoles (ProtocolSpec.message X next) → ℝ≥0∞}
    (nextState : X → Prop)
    (hmove : ¬ curState → ∀ x, ¬ nextState x)
    (k : ∀ x : X,
      RBRSoundnessTree plainRoles (next x) (nextState x) (fun tr => accepts ⟨x, tr⟩)
        (drawChild plainRoles draw x) (errChild plainRoles ε x)) :
    RBRSoundnessTree plainRoles (ProtocolSpec.message X next) curState accepts draw ε :=
  .proverMove rfl nextState hmove k

/-- Prover message node for a plain protocol that preserves `curState`. -/
abbrev plainMessageKeep {X : Type} {next : X → ProtocolSpec} {curState : Prop}
    {accepts : Transcript (ProtocolSpec.message X next) → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (ProtocolSpec.message X next)) ProbComp}
    {ε : ChallengeNode plainRoles (ProtocolSpec.message X next) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRSoundnessTree plainRoles (next x) curState (fun tr => accepts ⟨x, tr⟩)
        (drawChild plainRoles draw x) (errChild plainRoles ε x)) :
    RBRSoundnessTree plainRoles (ProtocolSpec.message X next) curState accepts draw ε :=
  .proverMove rfl (fun _ => curState) (fun h _ => h) k

/-- Challenge node for a plain protocol (`PlainPoly`, `plainRoles`). -/
abbrev plainChallenge {C : Type} {rest : ProtocolSpec} {curState : Prop}
    {accepts : Transcript (ProtocolSpec.challenge C rest) → Prop}
    {draw : QueryImpl (challengeSpec plainRoles (ProtocolSpec.challenge C rest)) ProbComp}
    {ε : ChallengeNode plainRoles (ProtocolSpec.challenge C rest) → ℝ≥0∞}
    (nextState : C → Prop)
    (hbound : ¬ curState →
      Pr{let ch ← @id (ProbComp C) (draw ⟨.inl ⟨⟩, rfl⟩)}[nextState ch] ≤
        ε ⟨.inl ⟨⟩, rfl⟩)
    (k : ∀ ch : C,
      RBRSoundnessTree plainRoles rest (nextState ch) (fun tr => accepts ⟨ch, tr⟩)
        (drawChild plainRoles draw ch) (errChild plainRoles ε ch)) :
    RBRSoundnessTree plainRoles (ProtocolSpec.challenge C rest) curState accepts draw ε :=
  .challenge rfl nextState hbound k

/-- Public prover message node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev message {X : Type} {next : X → OracleProtocolSpec} {curState : Prop}
    {accepts : OracleTranscript (OracleProtocolSpec.message X next) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.message X next)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.message X next) → ℝ≥0∞}
    (nextState : X → Prop)
    (hmove : ¬ curState → ∀ x, ¬ nextState x)
    (k : ∀ x : X,
      RBRSoundnessTree oracleRoles (next x) (nextState x) (fun tr => accepts ⟨x, tr⟩)
        (drawChild oracleRoles draw x) (errChild oracleRoles ε x)) :
    RBRSoundnessTree oracleRoles (OracleProtocolSpec.message X next) curState accepts draw ε :=
  .proverMove rfl nextState hmove k

/-- Public prover message node for an oracle protocol that preserves `curState`. -/
abbrev messageKeep {X : Type} {next : X → OracleProtocolSpec} {curState : Prop}
    {accepts : OracleTranscript (OracleProtocolSpec.message X next) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.message X next)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.message X next) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRSoundnessTree oracleRoles (next x) curState (fun tr => accepts ⟨x, tr⟩)
        (drawChild oracleRoles draw x) (errChild oracleRoles ε x)) :
    RBRSoundnessTree oracleRoles (OracleProtocolSpec.message X next) curState accepts draw ε :=
  .proverMove rfl (fun _ => curState) (fun h _ => h) k

/-- Oracle message node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev oracle {X : Type} {I : OracleInterface X} {rest : OracleProtocolSpec} {curState : Prop}
    {accepts : OracleTranscript (OracleProtocolSpec.oracle X I rest) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle X I rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.oracle X I rest) → ℝ≥0∞}
    (nextState : X → Prop)
    (hmove : ¬ curState → ∀ x, ¬ nextState x)
    (k : ∀ x : X,
      RBRSoundnessTree oracleRoles rest (nextState x) (fun tr => accepts ⟨x, tr⟩)
        (drawChild oracleRoles draw x) (errChild oracleRoles ε x)) :
    RBRSoundnessTree oracleRoles (OracleProtocolSpec.oracle X I rest) curState accepts draw ε :=
  .proverMove rfl nextState hmove k

/-- Oracle message node for an oracle protocol that preserves `curState`. -/
abbrev oracleKeep {X : Type} {I : OracleInterface X} {rest : OracleProtocolSpec} {curState : Prop}
    {accepts : OracleTranscript (OracleProtocolSpec.oracle X I rest) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.oracle X I rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.oracle X I rest) → ℝ≥0∞}
    (k : ∀ x : X,
      RBRSoundnessTree oracleRoles rest curState (fun tr => accepts ⟨x, tr⟩)
        (drawChild oracleRoles draw x) (errChild oracleRoles ε x)) :
    RBRSoundnessTree oracleRoles (OracleProtocolSpec.oracle X I rest) curState accepts draw ε :=
  .proverMove rfl (fun _ => curState) (fun h _ => h) k

/-- Challenge node for an oracle protocol (`OraclePoly`, `oracleRoles`). -/
abbrev oracleChallenge {C : Type} {rest : OracleProtocolSpec} {curState : Prop}
    {accepts : OracleTranscript (OracleProtocolSpec.challenge C rest) → Prop}
    {draw : QueryImpl (challengeSpec oracleRoles (OracleProtocolSpec.challenge C rest)) ProbComp}
    {ε : ChallengeNode oracleRoles (OracleProtocolSpec.challenge C rest) → ℝ≥0∞}
    (nextState : C → Prop)
    (hbound : ¬ curState →
      Pr{let ch ← @id (ProbComp C) (draw ⟨.inl ⟨⟩, rfl⟩)}[nextState ch] ≤
        ε ⟨.inl ⟨⟩, rfl⟩)
    (k : ∀ ch : C,
      RBRSoundnessTree oracleRoles rest (nextState ch) (fun tr => accepts ⟨ch, tr⟩)
        (drawChild oracleRoles draw ch) (errChild oracleRoles ε ch)) :
    RBRSoundnessTree oracleRoles (OracleProtocolSpec.challenge C rest) curState accepts draw ε :=
  .challenge rfl nextState hbound k

/-! ### Structural transformations and cursor evaluation -/

/-- Weaken the root state (`¬ curState' → ¬ curState`) and strengthen the leaf acceptance
predicate (`∀ tr, accepts' tr → accepts tr`). -/
def weaken {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    {p : FreeM P Unit} → {curState curState' : Prop} →
    {accepts accepts' : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} →
    (¬ curState' → ¬ curState) →
    (∀ tr, accepts' tr → accepts tr) →
    RBRSoundnessTree roles p curState accepts draw ε →
    RBRSoundnessTree roles p curState' accepts' draw ε
  | _, _, _, _, _, _, _, hcur, hacc, .done hfull =>
      .done fun h' ha => hfull (hcur h') (hacc ⟨⟩ ha)
  | _, _, _, _, _, _, _, hcur, hacc, .proverMove hsender nextState hmove k =>
      .proverMove hsender nextState (fun h' => hmove (hcur h')) fun x =>
        (k x).weaken (fun h => h) (fun tr ha => hacc ⟨x, tr⟩ ha)
  | _, _, _, _, _, _, _, hcur, hacc, .challenge hrec nextState hbound k =>
      .challenge hrec nextState (fun h' => hbound (hcur h')) fun ch =>
        (k ch).weaken (fun h => h) (fun tr ha => hacc ⟨ch, tr⟩ ha)

/-- **The state function of a tree.** `T.stateAt pathPrefix history` is the state of `T` after the
moves in `history`, the partial transcript up to the cursor `pathPrefix`: it follows the moves of
`history` down the tree and returns the state at the node it reaches. `stateAt_root`,
`stateAt_proverMove_down` and `stateAt_challenge_down` compute it one step at a time. -/
def stateAt {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p t : FreeM P Unit} {curState : Prop}
    {accepts : Generic.Transcript roles p → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp}
    {ε : ChallengeNode roles p → ℝ≥0∞}
    (T : RBRSoundnessTree roles p curState accepts draw ε) :
    (pathPrefix : Cursor.Spine p t) → PartialTranscriptAt roles pathPrefix → Prop
  | .root _, _ => curState
  | .down _ tail, history =>
      match T with
      | .proverMove _ _ _ k =>
          let ⟨⟨x, hx⟩, rest⟩ := history
          (k x).stateAt (hx ▸ tail) (by cases hx; exact rest)
      | .challenge _ _ _ k =>
          let ⟨⟨ch, hch⟩, rest⟩ := history
          (k ch).stateAt (hch ▸ tail) (by cases hch; exact rest)

/-- At the root cursor, the state of a tree is its root state `curState`. -/
@[simp] theorem stateAt_root {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0}
    {p : FreeM P Unit} {curState : Prop}
    {accepts : Generic.Transcript roles p → Prop}
    {draw : QueryImpl (challengeSpec roles p) ProbComp}
    {ε : ChallengeNode roles p → ℝ≥0∞}
    (T : RBRSoundnessTree roles p curState accepts draw ε)
    (history : PartialTranscriptAt roles (.root p)) :
    T.stateAt (.root p) history = curState := by
  unfold stateAt
  rfl

/-- Below a prover move `x`, the state of a `proverMove` node is the state of its subtree `k x` on
the rest of the partial transcript. -/
@[simp] theorem stateAt_proverMove_down {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0}
    {a : P.A} {next : P.B a → FreeM P Unit} {t : FreeM P Unit}
    (hsender : owner roles a = .sender)
    {curState : Prop} {nextState : Move roles a → Prop}
    {accepts : Generic.Transcript roles (.liftBind a next) → Prop}
    {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
    (hmove : ¬ curState → ∀ x, ¬ nextState x)
    (k : ∀ x : Move roles a,
      RBRSoundnessTree roles (next (roles.toFunB a x)) (nextState x) (fun tr => accepts ⟨x, tr⟩)
        (drawChild roles draw x) (errChild roles ε x))
    (x : Move roles a) (tail : Cursor.Spine (next (roles.toFunB a x)) t)
    (rest : PartialTranscriptAt roles tail) :
    (RBRSoundnessTree.proverMove hsender nextState hmove k).stateAt
      (.down (roles.toFunB a x) tail) (⟨x, rfl⟩, rest) = (k x).stateAt tail rest := by
  conv_lhs => unfold stateAt
  rfl

/-- Below a challenge `ch`, the state of a `challenge` node is the state of its subtree `k ch` on
the rest of the partial transcript. -/
@[simp] theorem stateAt_challenge_down {P : PFunctor.{uA, 0}}
    {roles : PFunctor.Lens P rolePoly0}
    {a : P.A} {next : P.B a → FreeM P Unit} {t : FreeM P Unit}
    (hrec : owner roles a = .receiver)
    {curState : Prop} {nextState : Move roles a → Prop}
    {accepts : Generic.Transcript roles (.liftBind a next) → Prop}
    {draw : QueryImpl (challengeSpec roles (.liftBind a next)) ProbComp}
    {ε : ChallengeNode roles (.liftBind a next) → ℝ≥0∞}
    (hbound : ¬ curState →
      Pr{let ch ← rootDraw roles a next draw hrec}[nextState ch] ≤ ε ⟨.inl ⟨⟩, hrec⟩)
    (k : ∀ ch : Move roles a,
      RBRSoundnessTree roles (next (roles.toFunB a ch)) (nextState ch)
        (fun tr => accepts ⟨ch, tr⟩) (drawChild roles draw ch) (errChild roles ε ch))
    (ch : Move roles a) (tail : Cursor.Spine (next (roles.toFunB a ch)) t)
    (rest : PartialTranscriptAt roles tail) :
    (RBRSoundnessTree.challenge hrec nextState hbound k).stateAt
      (.down (roles.toFunB a ch) tail) (⟨ch, rfl⟩, rest) = (k ch).stateAt tail rest := by
  conv_lhs => unfold stateAt
  rfl

/-! ### Soundness obligations for `stateAt` -/

/-- Every prover move preserves falsity of `stateAt`. -/
theorem stateAt_proverMove {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    {p : FreeM P Unit} → {curState : Prop} →
    {accepts : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRSoundnessTree roles p curState accepts draw ε) →
    {a : P.A} → {next : P.B a → FreeM P Unit} →
    (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    (history : PartialTranscriptAt roles pathPrefix) →
    owner roles a = .sender →
    ¬ T.stateAt pathPrefix history →
    ∀ x, ¬ T.stateAt (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pathPrefix history x)
  | _, _, _, _, _, .done _, _, _, pathPrefix, _, _, _ => by
      cases pathPrefix
  | _, _, _, _, _, .proverMove _ _ hmove k, _, _, pathPrefix, history, hsender, hfalse => by
      cases pathPrefix with
      | root _ =>
          intro x
          change ¬ (RBRSoundnessTree.proverMove _ _ hmove k).stateAt
            (.down (roles.toFunB _ x) (.root _)) (⟨x, rfl⟩, ())
          rw [stateAt_proverMove_down, stateAt_root]
          erw [stateAt_root] at hfalse
          exact hmove hfalse x
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_proverMove (k y) tail rest hsender hfalse
  | _, _, _, _, _, .challenge hrec _ _ k, _, _, pathPrefix, history, hsender, hfalse => by
      cases pathPrefix with
      | root _ => exact absurd (hrec.symm.trans hsender) (by intro h; cases h)
      | down _ tail =>
          rcases history with ⟨⟨ch, hch⟩, rest⟩
          cases hch
          exact stateAt_proverMove (k ch) tail rest hsender hfalse

/-- A complete transcript with false `stateAt` cannot accept. -/
theorem stateAt_fullTranscript {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    {p : FreeM P Unit} → {curState : Prop} →
    {accepts : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRSoundnessTree roles p curState accepts draw ε) →
    (pathPrefix : Cursor.Spine p (.pure ⟨⟩)) →
    (history : PartialTranscriptAt roles pathPrefix) →
    ¬ T.stateAt pathPrefix history →
    ¬ accepts (PartialTranscriptAt.complete roles pathPrefix history)
  | _, _, _, _, _, .done hfull, pathPrefix, _, hfalse => by
      cases pathPrefix
      exact hfull hfalse
  | _, _, _, _, _, .proverMove _ _ _ k, pathPrefix, history, hfalse => by
      cases pathPrefix with
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_fullTranscript (k y) tail rest hfalse
  | _, _, _, _, _, .challenge _ _ _ k, pathPrefix, history, hfalse => by
      cases pathPrefix with
      | down _ tail =>
          rcases history with ⟨⟨ch, hch⟩, rest⟩
          cases hch
          exact stateAt_fullTranscript (k ch) tail rest hfalse

/-- Every receiver cursor satisfies its challenge probability bound. -/
theorem stateAt_challengeBound {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} :
    {p : FreeM P Unit} → {curState : Prop} →
    {accepts : Generic.Transcript roles p → Prop} →
    {draw : QueryImpl (challengeSpec roles p) ProbComp} →
    {ε : ChallengeNode roles p → ℝ≥0∞} →
    (T : RBRSoundnessTree roles p curState accepts draw ε) →
    {a : P.A} → {next : P.B a → FreeM P Unit} →
    (pathPrefix : Cursor.Spine p (.liftBind a next)) →
    (h : owner roles a = .receiver) →
    (history : PartialTranscriptAt roles pathPrefix) →
    Pr{let ch ← sampleAt roles draw pathPrefix h}[
      ¬ T.stateAt pathPrefix history ∧
        T.stateAt (pathPrefix.comp (.down (roles.toFunB a ch) (.root _)))
          (PartialTranscriptAt.snoc roles pathPrefix history ch)] ≤
      ε (spineChallenge roles pathPrefix h)
  | _, _, _, _, _, .done _, _, _, pathPrefix, _, _ => by
      cases pathPrefix
  | _, _, _, _, _, .proverMove hsender _ _ k, _, _, pathPrefix, h, history => by
      cases pathPrefix with
      | root _ => exact absurd (hsender.symm.trans h) (by intro heq; cases heq)
      | down _ tail =>
          rcases history with ⟨⟨y, hy⟩, rest⟩
          cases hy
          exact stateAt_challengeBound (k y) tail h rest
  | _, _, _, _, _, .challenge (a := a) (next := next) (curState := curState) (draw := draw)
      hrec nextState hbound k, _, _, pathPrefix, h, history => by
      cases pathPrefix with
      | root _ =>
          have hiff : ∀ ch : Move roles a,
              (¬ (RBRSoundnessTree.challenge hrec nextState hbound k).stateAt (.root _) history ∧
                (RBRSoundnessTree.challenge hrec nextState hbound k).stateAt
                  ((Cursor.Spine.root _).comp (.down (roles.toFunB _ ch) (.root _)))
                  (PartialTranscriptAt.snoc roles (.root _) history ch)) ↔
              (¬ curState ∧ nextState ch) := by
            intro ch
            change (¬ (RBRSoundnessTree.challenge hrec nextState hbound k).stateAt (.root _)
                history ∧
              (RBRSoundnessTree.challenge hrec nextState hbound k).stateAt
                (.down (roles.toFunB _ ch) (.root _)) (⟨ch, rfl⟩, ())) ↔
              (¬ curState ∧ nextState ch)
            rw [stateAt_root, stateAt_challenge_down, stateAt_root]
          rw [prEvent_congr _ _ _ hiff]
          by_cases hcur : curState
          · exact le_of_eq_of_le
              (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨hnot, _⟩ => hnot hcur) zero_le
          · have hiff' : ∀ ch : Move roles a, (¬ curState ∧ nextState ch) ↔ nextState ch :=
              fun ch => and_iff_right hcur
            rw [prEvent_congr _ _ _ hiff']
            have hsam : sampleAt roles draw (.root _) h = rootDraw roles a next draw hrec :=
              LawfulFunctor.id_map _
            rw [hsam]
            exact hbound hcur
      | down _ tail =>
          rcases history with ⟨⟨ch, hch⟩, rest⟩
          cases hch
          exact stateAt_challengeBound (k ch) tail h rest

/-! ### Compilation to `Interactive` RBR soundness -/

/-- **Trees give round-by-round soundness.** If every statement outside `language` has a tree from
the false state, then the protocol is round-by-round sound for `language` with errors `ε`. The
state function is `stateAt` of the tree of each statement outside the language, and `True` on the
language. -/
theorem toRbrSoundnessUsing {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)
    {StmtIn : Type} {protocol : FreeM P Unit}
    (language : Set StmtIn)
    (accepts : StmtIn → Generic.Transcript roles protocol → Prop)
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (ε : ChallengeNode roles protocol → ℝ≥0∞)
    (build : ∀ stmt ∉ language,
      RBRSoundnessTree roles protocol False (accepts stmt) draw ε) :
    Interactive.rbrSoundnessUsing roles protocol language accepts draw ε := by
  classical
  refine ⟨{
    toFun := fun pathPrefix history stmt =>
      if h : stmt ∈ language then True else (build stmt h).stateAt pathPrefix history
    emptyTranscript := fun stmt h => by
      by_cases hx : stmt ∈ language
      · exact hx
      · simp [hx] at h
    proverMove := fun pathPrefix history stmt hsender hfalse move => by
      by_cases hx : stmt ∈ language
      · simp [hx] at hfalse
      · simp only [hx, ↓reduceDIte] at hfalse ⊢
        exact (build stmt hx).stateAt_proverMove pathPrefix history hsender hfalse move
    fullTranscript := fun pathPrefix history stmt hfalse => by
      by_cases hx : stmt ∈ language
      · simp [hx] at hfalse
      · simp only [hx, ↓reduceDIte] at hfalse
        exact (build stmt hx).stateAt_fullTranscript pathPrefix history hfalse
  }, ?_⟩
  intro stmt hstmt a next pathPrefix hrec history
  simp only [hstmt, ↓reduceDIte]
  exact (build stmt hstmt).stateAt_challengeBound pathPrefix hrec history

/-- A plain verifier is round-by-round sound when every statement outside `inputLanguage` has a
tree from the false state for the predicate "the verifier accepts validly". -/
theorem verifier_rbrSoundnessUsing {ι : Type} {StmtIn : Type}
    {ambient : OracleSpec ι} {protocol : ProtocolSpec} {StmtOut : Type}
    (V : Verifier ambient protocol StmtIn StmtOut)
    (world : StatefulOracle unifSpec ambient) [Nonempty world.State]
    (inputLanguage : Set StmtIn) (outputLanguage : Set StmtOut)
    (draw : QueryImpl (challengeSpec plainRoles protocol) ProbComp)
    (ε : ChallengeNode plainRoles protocol → ℝ≥0∞)
    (build : ∀ stmt ∉ inputLanguage,
      RBRSoundnessTree plainRoles protocol False
        (fun tr => V.validAcceptance world stmt tr outputLanguage) draw ε) :
    V.rbrSoundnessUsing world draw inputLanguage outputLanguage ε :=
  toRbrSoundnessUsing plainRoles inputLanguage _ draw ε build

/-- An oracle verifier is round-by-round sound when every statement outside `inputLanguage` has a
tree from the false state for the predicate "the verifier accepts validly". -/
theorem oracleVerifier_rbrSoundnessUsing {protocol : OracleProtocolSpec} {StmtIn StmtOut : Type}
    {In Out : OracleBundle}
    (V : OracleVerifier protocol StmtIn StmtOut In Out)
    (inputLanguage : Set (StmtIn × In.Data))
    (outputLanguage : Set (OracleVerifier.Output StmtOut Out))
    (draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp)
    (ε : ChallengeNode oracleRoles protocol → ℝ≥0∞)
    (build : ∀ x ∉ inputLanguage,
      RBRSoundnessTree oracleRoles protocol False
        (fun tr => V.validAcceptance x tr outputLanguage) draw ε) :
    V.rbrSoundnessUsing draw inputLanguage outputLanguage ε := by
  rw [OracleVerifier.rbrSoundnessUsing_iff]
  exact toRbrSoundnessUsing oracleRoles inputLanguage _ draw ε build

end RBRSoundnessTree

end Interactive
