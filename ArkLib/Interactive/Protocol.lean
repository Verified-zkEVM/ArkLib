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
challenges. Oracle protocols, which also have oracle messages, are in
`ArkLib.Interactive.Oracle.Protocol`.

In the papers a `k`-round public-coin protocol is a fixed list of message and challenge types. Here
a protocol is a tree, and a prover message may choose the rest of the protocol. The number of rounds
and the later message types may therefore depend on it. A challenge never changes the rest of the
protocol. A protocol with a fixed list is the special case whose messages never branch.

A run has a *shape path*, which records only the prover's messages and so fixes which branch was
taken, and a *transcript*, which also records the challenges. A plain verifier sees the whole
transcript (`PlainView`).

The nodes of a protocol tree (`Node`) are reached from the root by branches alone, so they never
record a challenge value. The challenge nodes index the queries of the challenge oracle
`challengeSpec`, from which a run draws its challenges.

## Main definitions

* `Protocol`: a plain protocol, built with `Protocol.done`, `Protocol.message` and
  `Protocol.challenge`.
* `Readable.Transcript`: the transcripts of a plain protocol, defined by recursion on it.
  `Readable.Transcript.equiv` identifies them with the library's `Transcript plainRoles s`.
* `PlainView s p`: what a plain verifier sees of a run with shape path `p`, namely its transcript.
* `Node`, `ChallengeNode`: the nodes and the challenge nodes of a protocol tree.
* `challengeSpec`: the challenge oracle of a protocol, with one query per challenge node.
* `Node.appendEquiv`, `ChallengeNode.appendEquiv`: the nodes of an appended protocol are those of
  the prefix and those of the suffix after each prefix path.

## Main statements

* `Transcript.done_eq`, `Transcript.message_eq`, `Transcript.challenge_eq`: the transcripts of the
  three kinds of protocol, by `rfl`.
* `plain_challenge_shape`: a challenge value does not change the shape path.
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
theorem Transcript.done_eq : Transcript plainRoles Protocol.done = Unit := rfl

/-- A transcript of `message X rest` is a message `x : X` followed by a transcript of `rest x`. -/
theorem Transcript.message_eq (X : Type) (rest : X → Protocol) :
    Transcript plainRoles (Protocol.message X rest) = ((x : X) × Transcript plainRoles (rest x)) :=
  rfl

/-- A transcript of `challenge C rest` is a challenge `c : C` followed by a transcript of
`rest`. -/
theorem Transcript.challenge_eq (C : Type) (rest : Protocol) :
    Transcript plainRoles (Protocol.challenge C rest) = ((_ : C) × Transcript plainRoles rest) :=
  rfl

/-! ### Readable transcripts

`Readable.Transcript s` writes the transcripts of a plain protocol by recursion on
the protocol. A move of type `X` is stored as a value of `X` itself. The library's
`Transcript plainRoles s` gives the same move PolyFun's type `Move plainRoles (.message X)`. Lean
unfolds that type to `X` only on demand, so a numeral or an `if` on a challenge bit needs a type
annotation there. `Readable.Transcript.equiv` identifies the two types. -/

namespace Readable

/-- The transcript of a run of the plain protocol `s`, defined by recursion on `s`.
`Readable.Transcript.equiv` identifies it with the library's `Transcript plainRoles s`.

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
def toTranscript : {s : Protocol} → Transcript s → Interactive.Transcript plainRoles s
  | Protocol.done, _ => ⟨⟩
  | Protocol.message _ _, ⟨x, tr⟩ => ⟨x, toTranscript tr⟩
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => ⟨c, toTranscript tr⟩

/-- The readable form of a library transcript. -/
def ofTranscript : {s : Protocol} → Interactive.Transcript plainRoles s → Transcript s
  | Protocol.done, _ => ⟨⟩
  | Protocol.message _ _, ⟨x, tr⟩ => ⟨x, ofTranscript tr⟩
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => ⟨c, ofTranscript tr⟩

/-- Converting a readable transcript to the library form and back returns it. -/
@[simp]
theorem ofTranscript_toTranscript : {s : Protocol} → (tr : Transcript s) →
    ofTranscript (toTranscript tr) = tr
  | Protocol.done, ⟨⟩ => rfl
  | Protocol.message _ _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (ofTranscript_toTranscript tr)
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => congrArg (Sigma.mk c) (ofTranscript_toTranscript tr)

/-- Converting a library transcript to the readable form and back returns it. -/
@[simp]
theorem toTranscript_ofTranscript : {s : Protocol} → (tr : Interactive.Transcript plainRoles s) →
    toTranscript (ofTranscript tr) = tr
  | Protocol.done, ⟨⟩ => rfl
  | Protocol.message _ _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (toTranscript_ofTranscript tr)
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => congrArg (Sigma.mk c) (toTranscript_ofTranscript tr)

/-- The readable transcripts are the library's transcripts. -/
def equiv {s : Protocol} : Transcript s ≃ Interactive.Transcript plainRoles s where
  toFun := toTranscript
  invFun := ofTranscript
  left_inv := ofTranscript_toTranscript
  right_inv := toTranscript_ofTranscript

/-- The shape path of a readable transcript: the prover's messages, without the challenges. -/
@[reducible]
def path {s : Protocol} (tr : Transcript s) : Path s := (toTranscript tr).path

/-- Converting a library transcript to the readable form keeps its shape path. -/
@[simp]
theorem path_ofTranscript {s : Protocol} (tr : Interactive.Transcript plainRoles s) :
    (ofTranscript tr).path = tr.path :=
  congrArg Interactive.Transcript.path (toTranscript_ofTranscript tr)

end Transcript

end Readable

/-- The plain verifier's view of a run with shape path `p`: a transcript of `s` whose shape path is
`p`. A plain verifier sees every message and every challenge. -/
def PlainView (s : Protocol) (p : Path s) : Type :=
  TranscriptAt plainRoles s p

/-- A transcript as a view at its own shape path. -/
def toPlainView (s : Protocol) (tr : Transcript plainRoles s) :
    PlainView s tr.path := ⟨tr, rfl⟩

/-- The nodes of a protocol tree. A node is the root or a node of the subtree after one branch of
the root. Branches are the directions of the polynomial functor, so a challenge has one branch and a
node records no challenge value. A finished protocol has no nodes. -/
def Node {P : PFunctor.{uA, u}} : FreeM P PUnit.{u + 1} → Type u
  | .pure _ => PEmpty
  | .liftBind _ next => PUnit ⊕ ((b : _) × Node (next b))

/-- The move at a node. -/
def Node.position {P : PFunctor.{uA, u}} :
    (s : FreeM P PUnit.{u + 1}) → Node s → P.A
  | .pure _, n => n.elim
  | .liftBind a _, .inl _ => a
  | .liftBind _ next, .inr ⟨b, n⟩ => Node.position (next b) n

/-- The challenge nodes of a protocol: the nodes whose move the receiver makes. In a plain or oracle
protocol the receiver is the sampler that draws the challenges. -/
abbrev ChallengeNode {P : PFunctor.{uA, u}} (l : PFunctor.Lens P rolePoly.{u})
    (s : FreeM P PUnit.{u + 1}) := {n : Node s // owner l (n.position s) = .receiver}

/-- Embed the challenge nodes of the subtree after branch `b` into the full protocol. -/
def ChallengeNode.child {P : PFunctor.{uA, u}} {l : PFunctor.Lens P rolePoly.{u}}
    {a : P.A} {next : P.B a → FreeM P PUnit.{u + 1}} (b : P.B a) :
    ChallengeNode l (next b) ↪ ChallengeNode l (.liftBind a next) where
  toFun c := ⟨.inr ⟨b, c.val⟩, c.property⟩
  inj' := by
    intro c d h
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val h))).2

/-- A challenge node in a child subtree differs from the root challenge node. -/
theorem ChallengeNode.child_ne_root {P : PFunctor.{uA, u}} {l : PFunctor.Lens P rolePoly.{u}}
    {a : P.A} {next : P.B a → FreeM P PUnit.{u + 1}}
    (b : P.B a) (c : ChallengeNode l (next b)) (h : owner l a = .receiver) :
    ChallengeNode.child b c ≠ ⟨.inl ⟨⟩, h⟩ := by
  intro heq
  have hnodes := congrArg Subtype.val heq
  change Sum.inr _ = Sum.inl _ at hnodes
  exact nomatch hnodes

/-- The challenge oracle of a protocol. It has one query per challenge node, answered with a value
of that challenge's type. A run draws each challenge by querying this oracle, and the security
experiment decides how the queries are answered. -/
def challengeSpec {P : PFunctor.{uA, u}} (l : PFunctor.Lens P rolePoly.{u})
    (s : FreeM P PUnit.{u + 1}) : OracleSpec (ChallengeNode l s) :=
  fun n => Move l (n.val.position s)

/-- Send a node of the appended protocol `s₁.append s₂` to the node of the prefix `s₁` it is, or
else to a prefix path `p` and a node of the suffix `s₂ p`. -/
def Node.appendSplit {P : PFunctor.{uA, u}} :
    (s₁ : FreeM P PUnit.{u + 1}) → (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) →
    Node (s₁.append s₂) → Node s₁ ⊕ (p : Path s₁) × Node (s₂ p)
  | .pure _, _, n => .inr ⟨⟨⟩, n⟩
  | .liftBind _ _, _, .inl u => .inl (.inl u)
  | .liftBind _ next, s₂, .inr ⟨b, m⟩ =>
    match Node.appendSplit (next b) (fun p => s₂ ⟨b, p⟩) m with
    | .inl m' => .inl (.inr ⟨b, m'⟩)
    | .inr ⟨p, m'⟩ => .inr ⟨⟨b, p⟩, m'⟩

/-- The inverse of `Node.appendSplit`: a node of the prefix, or a node of the suffix after a prefix
path, as a node of the appended protocol. -/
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

/-- The nodes of an appended protocol are the nodes of the prefix and, for each prefix path `p`, the
nodes of the suffix `s₂ p`. This holds for any polynomial functor and could move to PolyFun. -/
def Node.appendEquiv {P : PFunctor.{uA, u}} (s₁ : FreeM P PUnit.{u + 1})
    (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) :
    Node (s₁.append s₂) ≃ Node s₁ ⊕ (p : Path s₁) × Node (s₂ p) where
  toFun := Node.appendSplit s₁ s₂
  invFun := Node.appendJoin s₁ s₂
  left_inv := Node.appendJoin_appendSplit s₁ s₂
  right_inv := Node.appendSplit_appendJoin s₁ s₂

/-- `Node.appendSplit` keeps the move at each node. -/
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

/-- `Node.appendEquiv` keeps the move at each node. -/
theorem Node.position_appendEquiv {P : PFunctor.{uA, u}} (s₁ : FreeM P PUnit.{u + 1})
    (s₂ : Path s₁ → FreeM P PUnit.{u + 1}) (n : Node (s₁.append s₂)) :
    Node.position (s₁.append s₂) n = Sum.elim (Node.position s₁)
      (fun x => Node.position (s₂ x.1) x.2) (Node.appendEquiv s₁ s₂ n) :=
  Node.position_appendSplit s₁ s₂ n

/-- The challenge nodes of an appended protocol are those of the prefix and, for each prefix path
`p`, those of the suffix `s₂ p`. This holds for any polynomial functor and role assignment and
could move
to PolyFun. -/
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

/-- Two transcripts that differ only in the first challenge have the same shape path. -/
theorem plain_challenge_shape (C : Type) (s : Protocol)
    (x y : C) (tr : Transcript plainRoles s) :
    Transcript.path (l := plainRoles) (s := (.liftBind (.challenge C) (fun _ => s))) ⟨x, tr⟩ =
      Transcript.path (l := plainRoles) (s := (.liftBind (.challenge C) (fun _ => s))) ⟨y,
        tr⟩ := rfl

end Interactive
