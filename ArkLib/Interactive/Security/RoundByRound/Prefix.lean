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
  Two draws with the same distribution at every node give the same distribution at every cursor
  (`sampleAt_evalDistEq`), so every event has the same probability under them
  (`prEvent_eq_of_evalDistEq`).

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

/-! ### Draws with the same distributions -/

/-- Events have the same probability under computations with the same distribution. -/
theorem prEvent_eq_of_evalDistEq {α : Type} {mx my : ProbComp α} (h : mx =ᵈ my) (E : α → Prop) :
    Pr{let x ← mx}[E x] = Pr{let x ← my}[E x] := by
  simpa only [bind_pure_comp] using h.prEvent_eq E

/-- The challenge at a cursor has the same distribution under two draws with the same
distributions. -/
theorem sampleAt_evalDistEq {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}
    {protocol : FreeM P Unit} {draw draw' : QueryImpl (challengeSpec roles protocol) ProbComp}
    (hdraw : ∀ c, draw c =ᵈ draw' c) {a : P.A} {next : P.B a → FreeM P Unit}
    (pathPrefix : Cursor.Spine protocol (.liftBind a next)) (h : owner roles a = .receiver) :
    sampleAt roles draw pathPrefix h =ᵈ sampleAt roles draw' pathPrefix h := by
  unfold sampleAt
  exact (hdraw (spineChallenge roles pathPrefix h)).map
    (fun x => Eq.mp (congrArg (Move roles) (spineNode_position pathPrefix)) x)

end Interactive
