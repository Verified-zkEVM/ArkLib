/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Transcript

/-!
# Protocol trees and outcomes

A protocol is a tree with trivial leaves. Shape paths contain public branch choices, while
runtime transcripts additionally record challenges and oracle payloads. The verifier view is
the set of `viewSig` transcripts over a shape path (`TranscriptAt`). Node indices are structural
and never contain erased moves.
-/

@[expose] public section

universe u uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens

/-- A plain protocol: the order in which an interaction's moves happen and the type of each move.

A protocol is built from three cases:

* `Protocol.done` ends the interaction;
* `Protocol.message X rest`: the prover sends a message `x : X`, and the interaction continues
  as `rest x`;
* `Protocol.challenge C rest`: the verifier sends a challenge `c : C`, and the interaction
  continues as `rest`.

A message may decide the rest of the protocol. A challenge never does. A protocol fixes only the
shape of an interaction. `Prover` and `Verifier` say how the moves are computed.

For example, a round in which the prover sends a natural number and the verifier replies with a
bit is `Protocol.message ℕ fun _ => Protocol.challenge Bool Protocol.done`.

In Lean a protocol is PolyFun's free monad `FreeM PlainPoly Unit`: a tree whose nodes are
`PlainPos.message X` or `PlainPos.challenge C`. The three cases above are abbreviations for its
constructors, so they unfold by `rfl`, and PolyFun's generic transcripts, strategies and
composition apply to protocols unchanged. -/
abbrev Protocol := FreeM PlainPoly Unit

namespace Protocol

/-- The protocol with no moves. -/
@[match_pattern, reducible]
def done : Protocol := .pure ()

/-- The prover sends a message of type `X`, and the protocol continues as `rest x`. -/
@[match_pattern, reducible]
def message (X : Type) (rest : X → Protocol) : Protocol :=
  .liftBind (.message X) rest

/-- The verifier sends a challenge of type `C`, and the protocol continues as `rest`.

The rest of the protocol cannot depend on the challenge. Lean therefore stores `rest` under a
function of the unit type. For this reason the abbreviation is not a `match` pattern. In a
`match`, write the challenge case as `.liftBind (.challenge C) rest` with
`rest : Unit → Protocol`. -/
@[reducible]
def challenge (C : Type) (rest : Protocol) : Protocol :=
  .liftBind (.challenge C) fun _ => rest

end Protocol

/-! ### Transcripts of plain protocols

A transcript of a plain protocol lists its moves in order. The three equations below are `rfl`. -/

/-- The transcript of `done` is empty. -/
theorem Transcript.done_eq : Transcript plainSig Protocol.done = Unit := rfl

/-- A transcript of `message X rest` is a message `x : X` followed by a transcript of `rest x`. -/
theorem Transcript.message_eq (X : Type) (rest : X → Protocol) :
    Transcript plainSig (Protocol.message X rest) = ((x : X) × Transcript plainSig (rest x)) :=
  rfl

/-- A transcript of `challenge C rest` is a challenge `c : C` followed by a transcript of
`rest`. -/
theorem Transcript.challenge_eq (C : Type) (rest : Protocol) :
    Transcript plainSig (Protocol.challenge C rest) = ((_ : C) × Transcript plainSig rest) :=
  rfl

/-- An oracle tree with leaves of type `Result`. Protocols use the default `Unit` leaves;
explicit result types describe trees whose leaves retain authored return values. -/
abbrev OracleProtocol (Result : Type := Unit) := FreeM OraclePoly Result

/-- The oracle verifier's view of a run: the transcripts at `viewSig` that follow the shape
path `p`. -/
@[reducible]
def View (s : OracleProtocol) (p : Path s) : Type :=
  TranscriptAt viewSig s p

/-- Erase oracle payloads from a completed run, retaining its exact shape path. -/
def toView (s : OracleProtocol) (tr : Transcript oracleSig s) :
    View s tr.path :=
  ⟨Transcript.mapMoves eraseOracle tr, Transcript.path_mapMoves eraseOracle tr⟩

/-- All plain moves are visible, including the challenges erased from the shape: the transcripts
at `plainSig` that follow the shape path `p`. -/
def PlainView (s : Protocol) (p : Path s) : Type :=
  TranscriptAt plainSig s p

/-- The full plain transcript with its shape certificate. -/
def toPlainView (s : Protocol) (tr : Transcript plainSig s) :
    PlainView s tr.path := ⟨tr, rfl⟩

/-- A node occurrence selected by source branches, in the branch universe. -/
def Node {P : PFunctor.{uA, u}} : FreeM P PUnit.{u + 1} → Type u
  | .pure _ => PEmpty
  | .liftBind _ next => PUnit ⊕ ((b : _) × Node (next b))

/-- The source position at a node occurrence. -/
def Node.position {P : PFunctor.{uA, u}} :
    (s : FreeM P PUnit.{u + 1}) → Node s → P.A
  | .pure _, n => n.elim
  | .liftBind a _, .inl _ => a
  | .liftBind _ next, .inr ⟨b, n⟩ => Node.position (next b) n

/-- Challenge indices name receiver nodes using shape branches alone. -/
abbrev ChallengeNode {P : PFunctor.{uA, u}} (l : PFunctor.Lens P rolePoly.{u})
    (s : FreeM P PUnit.{u + 1}) := {n : Node s // owner l (n.position s) = .receiver}

/-- Each challenge query returns the move at its indexed receiver node. -/
def challengeSpec {P : PFunctor.{uA, u}} (l : PFunctor.Lens P rolePoly.{u})
    (s : FreeM P PUnit.{u + 1}) : OracleSpec (ChallengeNode l s) :=
  fun n => Move l (n.val.position s)

/-- Split a node occurrence of an appended protocol into a prefix node or a suffix node. -/
def Node.appendSplit {P : PFunctor.{uA, u}} :
    (s₁ : FreeM P PUnit.{u + 1}) → (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) →
    Node (s₁.append s₂) → Node s₁ ⊕ (p : Path s₁) × Node (s₂ p)
  | .pure _, _, n => .inr ⟨⟨⟩, n⟩
  | .liftBind _ _, _, .inl u => .inl (.inl u)
  | .liftBind _ next, s₂, .inr ⟨b, m⟩ =>
    match Node.appendSplit (next b) (fun p => s₂ ⟨b, p⟩) m with
    | .inl m' => .inl (.inr ⟨b, m'⟩)
    | .inr ⟨p, m'⟩ => .inr ⟨⟨b, p⟩, m'⟩

/-- Embed a prefix node or a suffix node into the appended protocol. -/
def Node.appendJoin {P : PFunctor.{uA, u}} :
    (s₁ : FreeM P PUnit.{u + 1}) → (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) →
    Node s₁ ⊕ (p : Path s₁) × Node (s₂ p) → Node (s₁.append s₂)
  | .pure _, _, .inl n => nomatch n
  | .pure _, _, .inr ⟨⟨⟩, n⟩ => n
  | .liftBind _ _, _, .inl (.inl u) => .inl u
  | .liftBind _ next, s₂, .inl (.inr ⟨b, m⟩) =>
    .inr ⟨b, Node.appendJoin (next b) (fun p => s₂ ⟨b, p⟩) (.inl m)⟩
  | .liftBind _ next, s₂, .inr ⟨⟨b, p⟩, m⟩ =>
    .inr ⟨b, Node.appendJoin (next b) (fun p => s₂ ⟨b, p⟩) (.inr ⟨p, m⟩)⟩

/-- Joining a split node returns it. -/
theorem Node.appendJoin_appendSplit {P : PFunctor.{uA, u}} :
    (s₁ : FreeM P PUnit.{u + 1}) → (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) →
    (n : Node (s₁.append s₂)) → Node.appendJoin s₁ s₂ (Node.appendSplit s₁ s₂ n) = n
  | .pure _, _, _ => rfl
  | .liftBind _ _, _, .inl _ => rfl
  | .liftBind _ next, s₂, .inr ⟨b, m⟩ => by
    have ih := Node.appendJoin_appendSplit (next b) (fun p => s₂ ⟨b, p⟩) m
    simp only [Node.appendSplit]
    split <;> rename_i h <;> rw [h] at ih <;> simp only [Node.appendJoin, ih] <;> rfl

/-- Splitting a joined node returns it. -/
theorem Node.appendSplit_appendJoin {P : PFunctor.{uA, u}} :
    (s₁ : FreeM P PUnit.{u + 1}) → (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) →
    (x : Node s₁ ⊕ (p : Path s₁) × Node (s₂ p)) →
      Node.appendSplit s₁ s₂ (Node.appendJoin s₁ s₂ x) = x
  | .pure _, _, .inl n => nomatch n
  | .pure _, _, .inr ⟨⟨⟩, _⟩ => rfl
  | .liftBind _ _, _, .inl (.inl _) => rfl
  | .liftBind _ next, s₂, .inl (.inr ⟨b, m⟩) => by
    simp only [Node.appendJoin, Node.appendSplit,
      Node.appendSplit_appendJoin (next b) (fun p => s₂ ⟨b, p⟩) (.inl m)]
  | .liftBind _ next, s₂, .inr ⟨⟨b, p⟩, m⟩ => by
    simp only [Node.appendJoin, Node.appendSplit,
      Node.appendSplit_appendJoin (next b) (fun p => s₂ ⟨b, p⟩) (.inr ⟨p, m⟩)]

/-- Node occurrences of an appended protocol are those of the prefix and those of the suffix
fibres. This is generic in the polynomial and is a candidate for PolyFun. -/
def Node.appendEquiv {P : PFunctor.{uA, u}} (s₁ : FreeM P PUnit.{u + 1})
    (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) :
    Node (s₁.append s₂) ≃ Node s₁ ⊕ (p : Path s₁) × Node (s₂ p) where
  toFun := Node.appendSplit s₁ s₂
  invFun := Node.appendJoin s₁ s₂
  left_inv := Node.appendJoin_appendSplit s₁ s₂
  right_inv := Node.appendSplit_appendJoin s₁ s₂

/-- A split node has the position of the node it came from. -/
theorem Node.position_appendSplit {P : PFunctor.{uA, u}} :
    (s₁ : FreeM P PUnit.{u + 1}) → (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) →
    (n : Node (s₁.append s₂)) →
    Node.position (s₁.append s₂) n = Sum.elim (Node.position s₁)
      (fun x => Node.position (s₂ x.1) x.2) (Node.appendSplit s₁ s₂ n)
  | .pure _, _, _ => rfl
  | .liftBind _ _, _, .inl _ => rfl
  | .liftBind _ next, s₂, .inr ⟨b, m⟩ => by
    have ih := Node.position_appendSplit (next b) (fun p => s₂ ⟨b, p⟩) m
    simp only [Node.appendSplit]
    split <;> rename_i h <;> rw [h] at ih <;> exact ih

/-- The node splitting preserves positions. -/
theorem Node.position_appendEquiv {P : PFunctor.{uA, u}} (s₁ : FreeM P PUnit.{u + 1})
    (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) (n : Node (s₁.append s₂)) :
    Node.position (s₁.append s₂) n = Sum.elim (Node.position s₁)
      (fun x => Node.position (s₂ x.1) x.2) (Node.appendEquiv s₁ s₂ n) :=
  Node.position_appendSplit s₁ s₂ n

/-- Challenge nodes of an appended protocol are those of the prefix and those of the suffix
fibres. This is generic in the polynomial and the lens and is a candidate for PolyFun. -/
def ChallengeNode.appendEquiv {P : PFunctor.{uA, u}} (l : PFunctor.Lens P rolePoly.{u})
    (s₁ : FreeM P PUnit.{u + 1}) (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) :
    ChallengeNode l (s₁.append s₂) ≃
      ChallengeNode l s₁ ⊕ (p : Path s₁) × ChallengeNode l (s₂ p) :=
  (Equiv.subtypeEquiv (q := Sum.elim (fun m : Node s₁ => owner l (m.position s₁) = .receiver)
      (fun x : (p : Path s₁) × Node (s₂ p) => owner l (x.2.position (s₂ x.1)) = .receiver))
    (Node.appendEquiv s₁ s₂) fun n => by
      rw [Node.position_appendEquiv]
      rcases Node.appendEquiv s₁ s₂ n with m | x <;> rfl).trans
  (Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _)
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }))

/-- A challenge value changes the transcript but not the projected branch. -/
theorem plain_challenge_shape (C : Type) (s : Protocol)
    (x y : C) (tr : Transcript plainSig s) :
    Transcript.path (l := plainSig) (s := (.liftBind (.challenge C) (fun _ => s))) ⟨x, tr⟩ =
      Transcript.path (l := plainSig) (s := (.liftBind (.challenge C) (fun _ => s))) ⟨y, tr⟩ := rfl

/-- An oracle payload likewise changes no branch of the source path. -/
theorem oracle_payload_shape (X : Type) (I : OracleInterface X)
    (s : OracleProtocol) (x y : X) (tr : Transcript oracleSig s) :
    Transcript.path (l := oracleSig) (s := (.liftBind (.oracle X I) (fun _ => s))) ⟨x, tr⟩ =
      Transcript.path (l := oracleSig) (s := (.liftBind (.oracle X I) (fun _ => s))) ⟨y, tr⟩ := rfl

end Interactive
