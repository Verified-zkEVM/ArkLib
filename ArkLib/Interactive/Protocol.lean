/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.Transcript

/-!
# Plain protocols

A plain protocol lists the moves of an interaction in order: prover messages and verifier
challenges. `Protocol.done`, `Protocol.message` and `Protocol.challenge` build one, and the
`Transcript.*_eq` theorems unfold its transcripts. Oracle protocols, which also have oracle
messages, are in `ArkLib.Interactive.Oracle.Protocol`.

In the papers a `k`-round public-coin protocol is a fixed list of message and challenge types.
Here a protocol is a tree, and a prover message may choose the rest of the protocol. The number
of rounds and the later message types may therefore depend on it. A challenge never changes the
rest of the protocol. A protocol with a fixed list is the special case whose messages never
branch.

A run has a shape path, which records only the prover's public messages and so fixes which
branch was taken, and a transcript, which also records the challenges. The plain verifier sees
the whole transcript (`PlainView`).

The file also defines the node indices of any protocol tree (`Node`, `ChallengeNode`). They are
structural and never contain erased moves.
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

/-! ### Readable transcripts

`Readable.Transcript s` writes the transcripts of a plain protocol from scratch, by recursion on
the protocol. A move of type `X` is stored as a value of `X` itself. The library's
`Transcript plainSig s` gives the same move PolyFun's type `Move plainSig (.message X)`. Lean
unfolds that type to `X` only on demand, so a numeral or an `if` on a challenge bit needs a type
annotation there. `Readable.Transcript.equiv` identifies the two types. -/

namespace Readable

/-- The transcript of a run of the plain protocol `s`, defined from scratch. This is the
definition to read first.

* At `done` the transcript is empty.
* At `message X rest` it is a message `x : X` followed by a transcript of `rest x`.
* At `challenge C rest` it is a challenge `c : C` followed by a transcript of `rest`.

The challenge case is written with PolyFun's constructor, since `Protocol.challenge` is not a
`match` pattern. -/
def Transcript : Protocol → Type
  | Protocol.done => Unit
  | Protocol.message X rest => (x : X) × Transcript (rest x)
  | .liftBind (.challenge C) rest => (_ : C) × Transcript (rest ())

namespace Transcript

/-- The library form of a readable transcript. Both forms list the same moves. -/
def toTranscript : {s : Protocol} → Transcript s → Interactive.Transcript plainSig s
  | Protocol.done, _ => ⟨⟩
  | Protocol.message _ _, ⟨x, tr⟩ => ⟨x, toTranscript tr⟩
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => ⟨c, toTranscript tr⟩

/-- The readable form of a library transcript. -/
def ofTranscript : {s : Protocol} → Interactive.Transcript plainSig s → Transcript s
  | Protocol.done, _ => ⟨⟩
  | Protocol.message _ _, ⟨x, tr⟩ => ⟨x, ofTranscript tr⟩
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => ⟨c, ofTranscript tr⟩

@[simp]
theorem ofTranscript_toTranscript : {s : Protocol} → (tr : Transcript s) →
    ofTranscript (toTranscript tr) = tr
  | Protocol.done, ⟨⟩ => rfl
  | Protocol.message _ _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (ofTranscript_toTranscript tr)
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => congrArg (Sigma.mk c) (ofTranscript_toTranscript tr)

@[simp]
theorem toTranscript_ofTranscript : {s : Protocol} → (tr : Interactive.Transcript plainSig s) →
    toTranscript (ofTranscript tr) = tr
  | Protocol.done, ⟨⟩ => rfl
  | Protocol.message _ _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (toTranscript_ofTranscript tr)
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => congrArg (Sigma.mk c) (toTranscript_ofTranscript tr)

/-- The readable transcripts are the library's transcripts. -/
def equiv {s : Protocol} : Transcript s ≃ Interactive.Transcript plainSig s where
  toFun := toTranscript
  invFun := ofTranscript
  left_inv := ofTranscript_toTranscript
  right_inv := toTranscript_ofTranscript

/-- The shape path of a readable transcript: the prover's messages, without the challenges. -/
@[reducible]
def path {s : Protocol} (tr : Transcript s) : Path s := (toTranscript tr).path

/-- Converting a library transcript to the readable form keeps its shape path. -/
@[simp]
theorem path_ofTranscript {s : Protocol} (tr : Interactive.Transcript plainSig s) :
    (ofTranscript tr).path = tr.path :=
  congrArg Interactive.Transcript.path (toTranscript_ofTranscript tr)

end Transcript

end Readable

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

end Interactive
