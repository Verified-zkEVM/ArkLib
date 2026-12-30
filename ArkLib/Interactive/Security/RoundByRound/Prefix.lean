/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Security.Model
public import PolyFun.PFunctor.Free.Cursor

/-!
# Prefixes

The round-by-round notions (`RoundByRound/Soundness.lean`, `RoundByRound/KnowledgeSoundness.lean`)
state a condition at every point of a run. In the papers that point is a partial transcript
`τ`, the moves so far. This file gives the Lean form.

* **Position.** A protocol may branch on the prover's messages, so a point of the run is a cursor
  `pathPrefix : Cursor.Spine protocol t`, a path from the root of the protocol `protocol` to a
  subtree `t`.
* **Partial transcript.** `PartialTranscriptAt roles pathPrefix` is the list of moves along
  `pathPrefix`, oracle messages included. `snoc` adds one move, and `complete` turns a partial
  transcript at a leaf into a `Transcript`.
* **Challenges.** `sampleAt` draws the challenge at a receiver cursor from a node-indexed draw.

## Universes

Moves, statements and witnesses lie in `Type`, as record D2
(`docs/design/interaction-rebuild/D2-ownership-and-universes.md`) requires. The position universe
`uA` of the move functor stays general. `sampleAt` draws in `ProbComp`.
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- The partial transcript at a round position `pathPrefix`: the full moves made so far along the
cursor, including the oracle messages the verifier's view erases. -/
@[implicit_reducible]
def PartialTranscriptAt : {protocol t : FreeM P Unit} → Cursor.Spine protocol t → Type
  | _, _, .root _ => PUnit
  | _, _, .down (a := a) b tail =>
    {x : Move roles a // roles.toFunB a x = b} × PartialTranscriptAt tail

/-- Extend a full prefix by one move using cursor composition. -/
def PartialTranscriptAt.snoc {a : P.A} {next : P.B a → FreeM P Unit} :
    {protocol : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol (.liftBind a next)) →
    PartialTranscriptAt roles pathPrefix → (x : Move roles a) →
    PartialTranscriptAt roles (pathPrefix.comp (.down (roles.toFunB a x) (.root _)))
  | _, .root _, _, x => ⟨⟨x, rfl⟩, ⟨⟩⟩
  | _, .down b tail, history, x => by
    rcases history with ⟨⟨y, h⟩, rest⟩
    exact ⟨⟨y, h⟩, PartialTranscriptAt.snoc tail rest x⟩

/-- A full prefix at a leaf is a completed transcript. -/
def PartialTranscriptAt.complete : {protocol : FreeM P Unit} →
    (pathPrefix : Cursor.Spine protocol (.pure PUnit.unit)) → PartialTranscriptAt roles pathPrefix
      → Generic.Transcript roles protocol
  | _, .root _, _ => ⟨⟩
  | _, .down b tail, history => by
    rcases history with ⟨⟨x, h⟩, rest⟩
    exact ⟨x, h.symm ▸ PartialTranscriptAt.complete tail rest⟩

/-- Case analysis of a nonempty full prefix at its first move. -/
def PartialTranscriptAt.downCases {a : P.A} {next : P.B a → FreeM P Unit}
    {t : FreeM P Unit}
    {motive : (b : P.B a) → (tail : Cursor.Spine (next b) t) →
      PartialTranscriptAt roles (.down b tail) → Sort*}
    (h : ∀ x tail history, motive (roles.toFunB a x) tail ⟨⟨x, rfl⟩, history⟩)
    (b : P.B a) (tail : Cursor.Spine (next b) t) (history : PartialTranscriptAt roles
      (.down b tail)) :
    motive b tail history := by
  rcases history with ⟨⟨x, rfl⟩, history⟩
  exact h x tail history

/-- Present every move of a full prefix through a move map into another role assignment, at the
same cursor. Each move keeps its source branch, so the cursor is unchanged.

This is the prefix counterpart of `Generic.Transcript.mapMoves`. It belongs next to PolyFun's cursor
and move-map operations (`PolyFun.PFunctor.Free.Cursor` and `PolyFun.PFunctor.Free.Path.MapMoves`)
and should move there with them. -/
def PartialTranscriptAt.mapMoves {roles' : PFunctor.Lens P rolePoly0}
    (g : PathAlong.MoveMap roles roles') :
    {protocol t : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol t) →
    PartialTranscriptAt roles pathPrefix → PartialTranscriptAt roles' pathPrefix
  | _, _, .root _, _ => ⟨⟩
  | _, _, .down (a := a) _ tail, history =>
    (⟨⟨g.map a history.1.val, (g.branch a history.1.val).trans history.1.property⟩,
      PartialTranscriptAt.mapMoves g tail history.2⟩ :
      {y : Move roles' a // roles'.toFunB a y = _} × PartialTranscriptAt roles' tail)

/-- The structural node reached by a cursor ending at an interaction node. -/
def spineNode {a : P.A} {next : P.B a → FreeM P Unit} :
    {protocol : FreeM P Unit} → Cursor.Spine protocol (.liftBind a next) → Node protocol
  | _, .root _ => .inl ⟨⟩
  | _, .down b tail => .inr ⟨b, spineNode tail⟩

/-- Node lookup preserves the position at the end of the cursor. -/
theorem spineNode_position {a : P.A} {next : P.B a → FreeM P Unit} :
    {protocol : FreeM P Unit} → (pathPrefix : Cursor.Spine protocol (.liftBind a next)) →
    Node.position _ (spineNode pathPrefix) = a
  | _, .root _ => rfl
  | _, .down _ tail => spineNode_position tail

/-- A receiver cursor identifies its challenge without using any full runtime move. -/
def spineChallenge {protocol : FreeM P Unit} {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver) :
      ChallengeNode roles protocol :=
  ⟨spineNode pathPrefix, (congrArg (owner roles) (spineNode_position pathPrefix)).trans h⟩

/-- Draw the challenge at the receiver cursor `pathPrefix` from the node-indexed draw `draw`. The
draw does not see the history. -/
def sampleAt {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly)
    {protocol : FreeM P Unit} {a : P.A} {next : P.B a → FreeM P Unit}
    (draw : QueryImpl (challengeSpec roles protocol) ProbComp)
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver) :
      ProbComp (Move roles a) :=
  (fun x => Eq.mp (congrArg (Move roles) (spineNode_position pathPrefix)) x) <$>
    draw (spineChallenge roles pathPrefix h)

section View

/-- The view role assignment gives every oracle position the owner it has in the oracle role
assignment. -/
@[simp] theorem owner_viewRoles (a : OraclePos) : owner viewRoles a = owner oracleRoles a := by
  cases a <;> rfl

/-- At a receiver position, the verifier's view records the whole move. -/
theorem move_viewRoles_of_receiver {a : OraclePos} (h : owner oracleRoles a = .receiver) :
    Move viewRoles a = Move oracleRoles a := by
  cases a with
  | challenge => rfl
  | message => nomatch h
  | oracle => nomatch h

end View

end Interactive
