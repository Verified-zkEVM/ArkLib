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
  `Readable.Transcript.equiv` identifies them with the library's `Transcript protocol`.
* `PlainView protocol path`: what a plain verifier sees of a run with shape path `path`, namely its
  transcript.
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

/-! ### Transcripts of plain protocols -/

/-- A transcript of a run of the plain protocol `protocol`: every prover message and every
challenge, in order. Its public messages are `tr.publicMessages`.

This is the generic transcript `Generic.Transcript` at the plain role assignment `plainRoles`. -/
@[reducible]
def Transcript (protocol : Protocol) : Type :=
  Generic.Transcript plainRoles protocol

/-! A transcript of a plain protocol lists its moves in order. The three equations below are `rfl`. -/

/-- The transcript of `done` is empty. -/
theorem Transcript.done_eq : Transcript Protocol.done = Unit := rfl

/-- A transcript of `message X rest` is a message `x : X` followed by a transcript of `rest x`. -/
theorem Transcript.message_eq (X : Type) (rest : X → Protocol) :
    Transcript (Protocol.message X rest) = ((x : X) × Transcript (rest x)) :=
  rfl

/-- A transcript of `challenge C rest` is a challenge `c : C` followed by a transcript of
`rest`. -/
theorem Transcript.challenge_eq (C : Type) (rest : Protocol) :
    Transcript (Protocol.challenge C rest) = ((_ : C) × Transcript rest) :=
  rfl

/-! ### Readable transcripts

`Readable.Transcript protocol` writes the transcripts of a plain protocol by recursion on the
protocol. A move of type `X` is stored as a value of `X` itself. The library's
`Transcript protocol` gives the same move PolyFun's type `Move plainRoles (.message X)`.
Lean unfolds that type to `X` only on demand, so a numeral or an `if` on a challenge bit needs a
type annotation there. `Readable.Transcript.equiv` identifies the two types. -/

namespace Readable

/-- The transcript of a run of the plain protocol `protocol`, defined by recursion on `protocol`.
`Readable.Transcript.equiv` identifies it with the library's `Transcript protocol`.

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
def toTranscript : {protocol : Protocol} → Transcript protocol → Interactive.Transcript
    protocol
  | Protocol.done, _ => ⟨⟩
  | Protocol.message _ _, ⟨x, tr⟩ => ⟨x, toTranscript tr⟩
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => ⟨c, toTranscript tr⟩

/-- The readable form of a library transcript. -/
def ofTranscript : {protocol : Protocol} → Interactive.Transcript protocol → Transcript
    protocol
  | Protocol.done, _ => ⟨⟩
  | Protocol.message _ _, ⟨x, tr⟩ => ⟨x, ofTranscript tr⟩
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => ⟨c, ofTranscript tr⟩

/-- Converting a readable transcript to the library form and back returns it. -/
@[simp]
theorem ofTranscript_toTranscript : {protocol : Protocol} → (tr : Transcript protocol) →
    ofTranscript (toTranscript tr) = tr
  | Protocol.done, ⟨⟩ => rfl
  | Protocol.message _ _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (ofTranscript_toTranscript tr)
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => congrArg (Sigma.mk c) (ofTranscript_toTranscript tr)

/-- Converting a library transcript to the readable form and back returns it. -/
@[simp]
theorem toTranscript_ofTranscript : {protocol : Protocol} → (tr : Interactive.Transcript
    protocol) →
    toTranscript (ofTranscript tr) = tr
  | Protocol.done, ⟨⟩ => rfl
  | Protocol.message _ _, ⟨x, tr⟩ => congrArg (Sigma.mk x) (toTranscript_ofTranscript tr)
  | .liftBind (.challenge _) _, ⟨c, tr⟩ => congrArg (Sigma.mk c) (toTranscript_ofTranscript tr)

/-- The readable transcripts are the library's transcripts. -/
def equiv {protocol : Protocol} : Transcript protocol ≃ Interactive.Transcript
    protocol where
  toFun := toTranscript
  invFun := ofTranscript
  left_inv := ofTranscript_toTranscript
  right_inv := toTranscript_ofTranscript

/-- The shape path of a readable transcript: the prover's messages, without the challenges. -/
@[reducible]
def path {protocol : Protocol} (tr : Transcript protocol) : Path protocol := (toTranscript tr).path

/-- The public messages of a readable transcript: its prover messages without the challenges. -/
abbrev publicMessages {protocol : Protocol} (tr : Transcript protocol) : PublicMessages protocol :=
  tr.path

/-- Converting a library transcript to the readable form keeps its shape path. -/
@[simp]
theorem path_ofTranscript {protocol : Protocol} (tr : Interactive.Transcript protocol) :
    (ofTranscript tr).path = tr.path :=
  congrArg Interactive.Generic.Transcript.path (toTranscript_ofTranscript tr)

end Transcript

end Readable

/-- The plain verifier's view of a run with shape path `path`: a transcript of `protocol` whose
shape path is `path`. A plain verifier sees every message and every challenge. -/
def PlainView (protocol : Protocol) (path' : Path protocol) : Type :=
  TranscriptAt plainRoles protocol path'

/-- A transcript as a view at its own shape path. -/
def toPlainView (protocol' : Protocol) (tr : Transcript protocol') :
    PlainView protocol' tr.path := ⟨tr, rfl⟩

/-- The nodes of a protocol tree. A node is the root or a node of the subtree after one branch of
the root. Branches are the directions of the polynomial functor, so a challenge has one branch and a
node records no challenge value. A finished protocol has no nodes. -/
def Node {P : PFunctor.{uA, u}} : FreeM P PUnit.{u + 1} → Type u
  | .pure _ => PEmpty
  | .liftBind _ next => PUnit ⊕ ((b : _) × Node (next b))

/-- The move at a node. -/
def Node.position {P : PFunctor.{uA, u}} :
    (protocol' : FreeM P PUnit.{u + 1}) → Node protocol' → P.A
  | .pure _, n => n.elim
  | .liftBind a _, .inl _ => a
  | .liftBind _ next, .inr ⟨b, n⟩ => Node.position (next b) n

/-- The challenge nodes of a protocol: the nodes whose move the receiver makes. In a plain or oracle
protocol the receiver is the sampler that draws the challenges. -/
abbrev ChallengeNode {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})
    (protocol' : FreeM P PUnit.{u + 1}) := {n : Node protocol' // owner roles
      (n.position protocol') = .receiver}

/-- Embed the challenge nodes of the subtree after branch `b` into the full protocol. -/
def ChallengeNode.child {P : PFunctor.{uA, u}} {roles : PFunctor.Lens P rolePoly.{u}}
    {a : P.A} {next : P.B a → FreeM P PUnit.{u + 1}} (b : P.B a) :
    ChallengeNode roles (next b) ↪ ChallengeNode roles (.liftBind a next) where
  toFun c := ⟨.inr ⟨b, c.val⟩, c.property⟩
  inj' := by
    intro c d h
    apply Subtype.ext
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (congrArg Subtype.val h))).2

/-- A challenge node in a child subtree differs from the root challenge node. -/
theorem ChallengeNode.child_ne_root {P : PFunctor.{uA, u}} {roles : PFunctor.Lens P rolePoly.{u}}
    {a : P.A} {next : P.B a → FreeM P PUnit.{u + 1}}
    (b : P.B a) (c : ChallengeNode roles (next b)) (h : owner roles a = .receiver) :
    ChallengeNode.child b c ≠ ⟨.inl ⟨⟩, h⟩ := by
  intro heq
  have hnodes := congrArg Subtype.val heq
  change Sum.inr _ = Sum.inl _ at hnodes
  exact nomatch hnodes

/-- The challenge oracle of a protocol. It has one query per challenge node, answered with a value
of that challenge's type. A run draws each challenge by querying this oracle, and the security
experiment decides how the queries are answered. -/
def challengeSpec {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})
    (protocol' : FreeM P PUnit.{u + 1}) : OracleSpec (ChallengeNode roles protocol') :=
  fun n => Move roles (n.val.position protocol')

/-- Send a node of the appended protocol `protocol₁.append protocol₂` to the node of the prefix
`protocol₁` it is, or else to a prefix path `path` and a node of the suffix `protocol₂ path`. -/
def Node.appendSplit {P : PFunctor.{uA, u}} :
    (protocol₁ : FreeM P PUnit.{u + 1}) → (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}) →
    Node (protocol₁.append protocol₂) → Node protocol₁ ⊕ (path' : Path protocol₁) × Node
      (protocol₂ path')
  | .pure _, _, n => .inr ⟨⟨⟩, n⟩
  | .liftBind _ _, _, .inl u => .inl (.inl u)
  | .liftBind _ next, protocol₂, .inr ⟨b, m⟩ =>
    match Node.appendSplit (next b) (fun path' => protocol₂ ⟨b, path'⟩) m with
    | .inl m' => .inl (.inr ⟨b, m'⟩)
    | .inr ⟨path', m'⟩ => .inr ⟨⟨b, path'⟩, m'⟩

/-- The inverse of `Node.appendSplit`: a node of the prefix, or a node of the suffix after a prefix
path, as a node of the appended protocol. -/
def Node.appendJoin {P : PFunctor.{uA, u}} :
    (protocol₁ : FreeM P PUnit.{u + 1}) → (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}) →
    Node protocol₁ ⊕ (path : Path protocol₁) × Node (protocol₂ path) → Node (protocol₁.append
      protocol₂)
  | .pure _, _, .inl n => nomatch n
  | .pure _, _, .inr ⟨⟨⟩, n⟩ => n
  | .liftBind _ _, _, .inl (.inl u) => .inl u
  | .liftBind _ next, protocol₂, .inl (.inr ⟨b, m⟩) =>
    .inr ⟨b, Node.appendJoin (next b) (fun path => protocol₂ ⟨b, path⟩) (.inl m)⟩
  | .liftBind _ next, protocol₂, .inr ⟨⟨b, path⟩, m⟩ =>
    .inr ⟨b, Node.appendJoin (next b) (fun path => protocol₂ ⟨b, path⟩) (.inr ⟨path, m⟩)⟩

/-- Joining a split node returns it. -/
theorem Node.appendJoin_appendSplit {P : PFunctor.{uA, u}} :
    (protocol₁ : FreeM P PUnit.{u + 1}) → (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}) →
    (n : Node (protocol₁.append protocol₂)) → Node.appendJoin protocol₁ protocol₂ (Node.appendSplit
      protocol₁ protocol₂ n) = n
  | .pure _, _, _ => rfl
  | .liftBind _ _, _, .inl _ => rfl
  | .liftBind _ next, protocol₂, .inr ⟨b, m⟩ => by
    have ih := Node.appendJoin_appendSplit (next b) (fun path => protocol₂ ⟨b, path⟩) m
    simp only [Node.appendSplit]
    split <;> rename_i h <;> rw [h] at ih <;> simp only [Node.appendJoin, ih] <;> rfl

/-- Splitting a joined node returns it. -/
theorem Node.appendSplit_appendJoin {P : PFunctor.{uA, u}} :
    (protocol₁ : FreeM P PUnit.{u + 1}) → (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}) →
    (x : Node protocol₁ ⊕ (path' : Path protocol₁) × Node (protocol₂ path')) →
      Node.appendSplit protocol₁ protocol₂ (Node.appendJoin protocol₁ protocol₂ x) = x
  | .pure _, _, .inl n => nomatch n
  | .pure _, _, .inr ⟨⟨⟩, _⟩ => rfl
  | .liftBind _ _, _, .inl (.inl _) => rfl
  | .liftBind _ next, protocol₂, .inl (.inr ⟨b, m⟩) => by
    simp only [Node.appendJoin, Node.appendSplit,
      Node.appendSplit_appendJoin (next b) (fun path' => protocol₂ ⟨b, path'⟩) (.inl m)]
  | .liftBind _ next, protocol₂, .inr ⟨⟨b, path'⟩, m⟩ => by
    simp only [Node.appendJoin, Node.appendSplit,
      Node.appendSplit_appendJoin (next b) (fun path' => protocol₂ ⟨b, path'⟩) (.inr ⟨path', m⟩)]

/-- The nodes of an appended protocol are the nodes of the prefix and, for each prefix path `path`,
the nodes of the suffix `protocol₂ path`. This holds for any polynomial functor and could move to
PolyFun. -/
def Node.appendEquiv {P : PFunctor.{uA, u}} (protocol₁ : FreeM P PUnit.{u + 1})
    (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}) :
    Node (protocol₁.append protocol₂) ≃ Node protocol₁ ⊕ (path : Path protocol₁) × Node
      (protocol₂ path) where
  toFun := Node.appendSplit protocol₁ protocol₂
  invFun := Node.appendJoin protocol₁ protocol₂
  left_inv := Node.appendJoin_appendSplit protocol₁ protocol₂
  right_inv := Node.appendSplit_appendJoin protocol₁ protocol₂

/-- `Node.appendSplit` keeps the move at each node. -/
theorem Node.position_appendSplit {P : PFunctor.{uA, u}} :
    (protocol₁ : FreeM P PUnit.{u + 1}) → (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}) →
    (n : Node (protocol₁.append protocol₂)) →
    Node.position (protocol₁.append protocol₂) n = Sum.elim (Node.position protocol₁)
      (fun x => Node.position (protocol₂ x.1) x.2) (Node.appendSplit protocol₁ protocol₂ n)
  | .pure _, _, _ => rfl
  | .liftBind _ _, _, .inl _ => rfl
  | .liftBind _ next, protocol₂, .inr ⟨b, m⟩ => by
    have ih := Node.position_appendSplit (next b) (fun path => protocol₂ ⟨b, path⟩) m
    simp only [Node.appendSplit]
    split <;> rename_i h <;> rw [h] at ih <;> exact ih

/-- `Node.appendEquiv` keeps the move at each node. -/
theorem Node.position_appendEquiv {P : PFunctor.{uA, u}} (protocol₁ : FreeM P PUnit.{u + 1})
    (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}) (n : Node (protocol₁.append protocol₂)) :
    Node.position (protocol₁.append protocol₂) n = Sum.elim (Node.position protocol₁)
      (fun x => Node.position (protocol₂ x.1) x.2) (Node.appendEquiv protocol₁ protocol₂ n) :=
  Node.position_appendSplit protocol₁ protocol₂ n

/-- The challenge nodes of an appended protocol are those of the prefix and, for each prefix path
`path`, those of the suffix `protocol₂ path`. This holds for any polynomial functor and role
assignment and could move to PolyFun. -/
def ChallengeNode.appendEquiv {P : PFunctor.{uA, u}} (roles : PFunctor.Lens P rolePoly.{u})
    (protocol₁ : FreeM P PUnit.{u + 1}) (protocol₂ : Path protocol₁ → FreeM P PUnit.{u + 1}) :
    ChallengeNode roles (protocol₁.append protocol₂) ≃
      ChallengeNode roles protocol₁ ⊕ (path' : Path protocol₁) × ChallengeNode roles
        (protocol₂ path') :=
  (Equiv.subtypeEquiv (q := Sum.elim (fun m : Node protocol₁ => owner roles (m.position protocol₁)
    = .receiver)
      (fun x : (path' : Path protocol₁) × Node (protocol₂ path') => owner roles (x.2.position
        (protocol₂ x.1)) = .receiver))
    (Node.appendEquiv protocol₁ protocol₂) fun n => by
      rw [Node.position_appendEquiv]
      rcases Node.appendEquiv protocol₁ protocol₂ n with m | x <;> rfl).trans
  (Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.refl _)
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }))

/-- Two transcripts that differ only in the first challenge have the same shape path. -/
theorem plain_challenge_shape (C : Type) (protocol : Protocol)
    (x y : C) (tr : Transcript protocol) :
    Generic.Transcript.path (roles := plainRoles) (s := (.liftBind (.challenge C) (fun _ => protocol))) ⟨x,
      tr⟩ =
      Generic.Transcript.path (roles := plainRoles) (s := (.liftBind (.challenge C) (fun _ => protocol)))
        ⟨y,
        tr⟩ := rfl

end Interactive
