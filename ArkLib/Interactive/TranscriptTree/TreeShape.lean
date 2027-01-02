/-
Copyright (c) 2027 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Interactive.TranscriptTree.NodeShape
public import ArkLib.Interactive.Security.RoundByRound.Prefix

/-!
# Tree shapes

A tree of transcripts for special soundness has, at every challenge node of the protocol, the
number of children and the families of challenges that the node's shape prescribes
(`ArkLib.Interactive.TranscriptTree.NodeShape`). A *tree shape* assigns a node shape to every
challenge node of a protocol. [ACK21] (Definition 9) and [AFK22] fix one threshold per round.
`TreeShape.threshold k` is the tree shape of `(k₁, …, k_μ)`-special soundness ([ACK21],
Definition 10) when `k n` depends only on the round of `n`, is positive, and is at most the
number of challenges at `n`.

Here the protocol tree may branch, and a shape is attached to a branch path. The shape at a
challenge node may depend on every earlier move that selects a branch of the protocol tree, as
round-by-round errors do. Which moves select branches depends on the role assignment. For
`plainRoles` and `oracleRoles` these are the earlier public prover messages, so a shape cannot
depend on earlier challenges or on the contents of oracle messages. Under a role assignment in
which a receiver move selects a branch, a shape may depend on that earlier challenge.

## Main definitions

* `MoveShape r C`: the shape datum of a move owned by `r`, nothing at a prover move and a
  `NodeShape C` at a challenge. `MoveShape.toNodeShape` reads it as a node shape, `single` at a
  prover move.
* `TreeShape roles protocol`: a move shape at every node, by recursion on the protocol, with the
  accessors `TreeShape.move`, `TreeShape.rootShape` and `TreeShape.child`.
* `TreeShape.at`: the shape of the subprotocol below a cursor.
* `TreeShape.ofNodes`: the tree shape of a function from challenge nodes to node shapes.
* `TreeShape.path`: `single` at every challenge node.
* `TreeShape.threshold k`: `k n` pairwise distinct challenges at each challenge node `n`.
* `TreeShape.append`: the shape of an appended protocol.
* `TreeShape.HasLeaf`: every challenge shape that a tree can reach has a child.
* `TreeShape.done`, `TreeShape.node`, `TreeShape.message`, `TreeShape.challenge`: constructors
  that follow the constructors of protocols and protocol specs.

## Main statements

* `TreeShape.at_comp`: the shape below a composite cursor.
* `TreeShape.hasLeaf_append`: an appended shape has leaves when its parts do.
* `TreeShape.eq_path_of_isEmpty`: a protocol without challenge nodes has only the path shape.
* `TreeShape.at_ofNodes_rootShape`: the shape of `ofNodes f` at a challenge cursor `sp` is
  `f (spineChallenge roles sp h)`, transported along the type of the challenge.

## Implementation notes

`TreeShape` is a recursive decoration of the protocol, not a function on `ChallengeNode`, so that
`TranscriptTree` and `TreeShape.at` are structural. `TreeShape.ofNodes` is the constructor from the
function form, as `PrefixError.ofNodes` is for round-by-round errors.

## References

* [Attema, T., Cramer, R., and Kohl, L., *A Compressed Σ-Protocol Theory for Lattices*, CRYPTO
    2021, ePrint 2021/307][ACK21]
* [Attema, T., Fehr, S., and Klooß, M., *Fiat–Shamir Transformation of Multi-Round Interactive
    Proofs*, TCC 2022, ePrint 2021/1377][AFK22]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

/-! ### Move shapes -/

/-- **The shape datum of a move owned by `r`**: nothing at a prover move (`sender`), and a node
shape at a challenge (`receiver`). -/
def MoveShape : TwoParty.Role → Type → Type 1
  | .sender, _ => PUnit
  | .receiver, C => NodeShape C

namespace MoveShape

variable {C : Type}

/-- The node shape of a move: `single` at a prover move, which always has one child, and the
given shape at a challenge. -/
def toNodeShape : {r : TwoParty.Role} → MoveShape r C → NodeShape C
  | .sender, _ => NodeShape.single C
  | .receiver, Γ => Γ

/-- The move shape of a move owned by `r`, from a node shape that is asked for only when `r` is
the receiver. -/
def ofReceiver : (r : TwoParty.Role) → (r = .receiver → NodeShape C) → MoveShape r C
  | .sender, _ => PUnit.unit
  | .receiver, Γ => Γ rfl

/-- At a challenge, the node shape of `ofReceiver r Γ` is `Γ`. -/
theorem toNodeShape_ofReceiver : (r : TwoParty.Role) → (Γ : r = .receiver → NodeShape C) →
    (h : r = .receiver) → (ofReceiver r Γ).toNodeShape = Γ h
  | .sender, _, h => nomatch h
  | .receiver, _, _ => rfl

/-- At a prover move the node shape is `single`. -/
theorem toNodeShape_of_sender : {r : TwoParty.Role} → (γ : MoveShape r C) → r = .sender →
    γ.toNodeShape = NodeShape.single C
  | .sender, _, _ => rfl
  | .receiver, _, h => nomatch h

/-- At a prover move every family of moves is good. -/
theorem good_of_sender : {r : TwoParty.Role} → (γ : MoveShape r C) → r = .sender →
    (c : γ.toNodeShape.Index → C) → γ.toNodeShape.good c
  | .sender, _, _, _ => trivial
  | .receiver, _, h, _ => nomatch h

/-- A prover move has only one move shape. -/
theorem eq_of_sender : {r : TwoParty.Role} → r = .sender → (γ γ' : MoveShape r C) → γ = γ'
  | .sender, _, _, _ => rfl
  | .receiver, h, _, _ => nomatch h

/-- A move shape built from `single` accepts every family. -/
theorem good_ofReceiver_single : (r : TwoParty.Role) →
    (c : (ofReceiver r fun _ => NodeShape.single C).toNodeShape.Index → C) →
    (ofReceiver r fun _ => NodeShape.single C).toNodeShape.good c
  | .sender, _ => trivial
  | .receiver, _ => trivial

/-- A move shape built from `single` has exactly one index. -/
@[instance_reducible]
def uniqueIndexOfReceiverSingle : (r : TwoParty.Role) →
    Unique (ofReceiver r fun _ => NodeShape.single C).toNodeShape.Index
  | .sender => inferInstanceAs (Unique PUnit)
  | .receiver => inferInstanceAs (Unique PUnit)

end MoveShape

/-! ### Tree shapes -/

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- **A tree shape** of `protocol`: a move shape at every node, so a node shape at every challenge
node. The shape of a challenge node may depend on the earlier moves that select a branch of the
protocol tree, and on nothing else. For `plainRoles` and `oracleRoles` these are the earlier
public prover messages. -/
def TreeShape : FreeM P Unit → Type 1
  | .pure _ => PUnit
  | .liftBind a next =>
      MoveShape (owner roles a) (Move roles a) × ((b : P.B a) → TreeShape (next b))

namespace TreeShape

variable {roles}

/-- The tree shape of a finished protocol. -/
def done {u : Unit} : TreeShape roles (.pure u) := PUnit.unit

/-- The tree shape of a protocol that starts with the move `a`: the move shape `move` at the root,
and the shape `child b` after the branch `b`. -/
def node {a : P.A} {next : P.B a → FreeM P Unit} (move : MoveShape (owner roles a) (Move roles a))
    (child : (b : P.B a) → TreeShape roles (next b)) : TreeShape roles (.liftBind a next) :=
  (move, child)

section Accessors

variable {a : P.A} {next : P.B a → FreeM P Unit}

/-- The move shape at the root. -/
def move (S : TreeShape roles (.liftBind a next)) : MoveShape (owner roles a) (Move roles a) :=
  S.1

/-- The node shape at the root: `single` at a prover move. -/
abbrev rootShape (S : TreeShape roles (.liftBind a next)) : NodeShape (Move roles a) :=
  S.move.toNodeShape

/-- The shape of the subprotocol after the branch `b` at the root. -/
def child (S : TreeShape roles (.liftBind a next)) (b : P.B a) : TreeShape roles (next b) :=
  S.2 b

/-- The root move shape of `node move child` is `move`. -/
@[simp]
theorem move_node (move : MoveShape (owner roles a) (Move roles a))
    (child : (b : P.B a) → TreeShape roles (next b)) :
    (node move child).move = move := rfl

/-- The shape after the branch `b` of `node move child` is `child b`. -/
@[simp]
theorem child_node (move : MoveShape (owner roles a) (Move roles a))
    (child : (b : P.B a) → TreeShape roles (next b)) (b : P.B a) :
    (node move child).child b = child b := rfl

/-- A tree shape of a protocol that starts with a move is its root move shape and its children. -/
theorem node_move_child (S : TreeShape roles (.liftBind a next)) : node S.move S.child = S := rfl

end Accessors

/-! ### The shape below a cursor -/

/-- **The shape of the subprotocol below the cursor `sp`.** -/
def «at» : {s t : FreeM P Unit} → Cursor.Spine s t → TreeShape roles s → TreeShape roles t
  | _, _, .root _, S => S
  | _, _, .down b tail, S => «at» tail (S.child b)

/-- The shape at the root cursor is the shape itself. -/
@[simp]
theorem at_root {s : FreeM P Unit} (S : TreeShape roles s) : S.at (.root s) = S := rfl

/-- The shape below `down b tail` is the shape of the child `b` below `tail`. -/
@[simp]
theorem at_down {a : P.A} {next : P.B a → FreeM P Unit} {t : FreeM P Unit} (b : P.B a)
    (tail : Cursor.Spine (next b) t) (S : TreeShape roles (.liftBind a next)) :
    S.at (.down b tail) = (S.child b).at tail := rfl

/-- **The shape below a composite cursor** is the shape below the second cursor of the shape
below the first. -/
theorem at_comp : {s t r : FreeM P Unit} → (sp : Cursor.Spine s t) → (sp' : Cursor.Spine t r) →
    (S : TreeShape roles s) → S.at (sp.comp sp') = (S.at sp).at sp'
  | _, _, _, .root _, _, _ => rfl
  | _, _, _, .down b tail, sp', S => at_comp tail sp' (S.child b)

/-! ### Shapes from functions on challenge nodes -/

/-- **The tree shape of a function on challenge nodes**: the node shape `f n` at each challenge
node `n`. -/
def ofNodes : {protocol : FreeM P Unit} →
    ((n : ChallengeNode roles protocol) → NodeShape (challengeSpec roles protocol n)) →
    TreeShape roles protocol
  | .pure _, _ => PUnit.unit
  | .liftBind a _, f =>
      node (MoveShape.ofReceiver (owner roles a) fun h => f ⟨.inl ⟨⟩, h⟩)
        fun b => ofNodes fun n => f (ChallengeNode.child b n)

/-- The shape after the branch `b` of `ofNodes f` is `ofNodes` of `f` on the child's nodes. -/
@[simp]
theorem child_ofNodes {a : P.A} {next : P.B a → FreeM P Unit}
    (f : (n : ChallengeNode roles (.liftBind a next)) →
      NodeShape (challengeSpec roles (.liftBind a next) n)) (b : P.B a) :
    (ofNodes f).child b = ofNodes fun n => f (ChallengeNode.child b n) := rfl

/-- At a challenge, the root shape of `ofNodes f` is `f` at the root node. -/
theorem rootShape_ofNodes {a : P.A} {next : P.B a → FreeM P Unit}
    (f : (n : ChallengeNode roles (.liftBind a next)) →
      NodeShape (challengeSpec roles (.liftBind a next) n)) (h : owner roles a = .receiver) :
    (ofNodes f).rootShape = f ⟨.inl ⟨⟩, h⟩ :=
  MoveShape.toNodeShape_ofReceiver _ _ h

/-- **Read-back of `ofNodes`.** The node shape of `ofNodes f` at the challenge cursor `sp` is
`f` at the challenge node `spineChallenge roles sp h` of the cursor, transported to the move type
at the end of the cursor. -/
theorem at_ofNodes_rootShape : {protocol : FreeM P Unit} →
    (f : (n : ChallengeNode roles protocol) → NodeShape (challengeSpec roles protocol n)) →
    {a : P.A} → {next : P.B a → FreeM P Unit} → (sp : Cursor.Spine protocol (.liftBind a next)) →
    (h : owner roles a = .receiver) →
    ((ofNodes f).at sp).rootShape =
      (f (spineChallenge roles sp h)).map
        (Equiv.cast (congrArg (Move roles) (spineNode_position sp)))
  | _, f, _, _, .root _, h => rootShape_ofNodes f h
  | _, f, _, _, .down b tail, h =>
      at_ofNodes_rootShape (fun n => f (ChallengeNode.child b n)) tail h

/-- **One child at every challenge node**: a tree of this shape is one transcript. -/
def path {protocol : FreeM P Unit} : TreeShape roles protocol :=
  ofNodes fun _ => NodeShape.single _

/-- **`k n` pairwise distinct challenges at each challenge node `n`.** It is the tree shape of
`(k₁, …, k_μ)`-special soundness when `k n` depends only on the round of `n`, is positive, and is
at most the number of challenges at `n`. -/
def threshold {protocol : FreeM P Unit} (k : ChallengeNode roles protocol → ℕ) :
    TreeShape roles protocol :=
  ofNodes fun n => NodeShape.threshold _ (k n)

/-- The root shape of `path` accepts every family. -/
theorem path_good {a : P.A} {next : P.B a → FreeM P Unit}
    (c : (path (roles := roles) (protocol := .liftBind a next)).rootShape.Index → Move roles a) :
    (path (roles := roles) (protocol := .liftBind a next)).rootShape.good c :=
  MoveShape.good_ofReceiver_single (owner roles a) c

/-- The root of `path` has exactly one index. -/
instance uniquePathIndex {a : P.A} {next : P.B a → FreeM P Unit} :
    Unique (path (roles := roles) (protocol := .liftBind a next)).rootShape.Index :=
  MoveShape.uniqueIndexOfReceiverSingle (owner roles a)

/-- The shape after a branch of `path` is `path`. -/
@[simp]
theorem child_path {a : P.A} {next : P.B a → FreeM P Unit} (b : P.B a) :
    (path (roles := roles) (protocol := .liftBind a next)).child b = path := rfl

/-- At a challenge, the root shape of `threshold k` has `k` at the root node. -/
theorem rootShape_threshold {a : P.A} {next : P.B a → FreeM P Unit}
    (k : ChallengeNode roles (.liftBind a next) → ℕ) (h : owner roles a = .receiver) :
    (threshold k).rootShape = NodeShape.threshold (Move roles a) (k ⟨.inl ⟨⟩, h⟩) :=
  rootShape_ofNodes _ h

/-! ### Appended protocols -/

/-- **The shape of an appended protocol**: `S₁` on the prefix `protocol₁`, and `S₂ path` on the
suffix after the prefix path `path`. -/
def append : {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    TreeShape roles protocol₁ → ((path : Path protocol₁) → TreeShape roles (protocol₂ path)) →
    TreeShape roles (protocol₁.append protocol₂)
  | .pure _, _, _, S₂ => S₂ ⟨⟩
  | .liftBind _ _, protocol₂, S₁, S₂ =>
      node S₁.move fun b => append (protocol₂ := fun path => protocol₂ ⟨b, path⟩) (S₁.child b)
        fun path => S₂ ⟨b, path⟩

/-- The appended shape of a finished prefix is the suffix shape. -/
@[simp]
theorem append_pure {u : Unit} {protocol₂ : Path (FreeM.pure (P := P) u) → FreeM P Unit}
    (S₁ : TreeShape roles (.pure u)) (S₂ : (path : Path (FreeM.pure u)) → TreeShape roles
      (protocol₂ path)) :
    S₁.append S₂ = S₂ ⟨⟩ := rfl

/-- The root move shape of an appended shape is that of the prefix. -/
@[simp]
theorem move_append {a : P.A} {next : P.B a → FreeM P Unit}
    {protocol₂ : Path (FreeM.liftBind a next) → FreeM P Unit}
    (S₁ : TreeShape roles (.liftBind a next))
    (S₂ : (path : Path (FreeM.liftBind a next)) → TreeShape roles (protocol₂ path)) :
    (S₁.append S₂).move = S₁.move := rfl

/-- The shape after a branch of an appended shape is the appended shape of the child. -/
@[simp]
theorem child_append {a : P.A} {next : P.B a → FreeM P Unit}
    {protocol₂ : Path (FreeM.liftBind a next) → FreeM P Unit}
    (S₁ : TreeShape roles (.liftBind a next))
    (S₂ : (path : Path (FreeM.liftBind a next)) → TreeShape roles (protocol₂ path)) (b : P.B a) :
    (S₁.append S₂).child b = (S₁.child b).append fun path => S₂ ⟨b, path⟩ := rfl

/-! ### Shapes with leaves -/

/-- **Every challenge shape that a tree can reach has a child**, so every tree of the shape has a
leaf (`TranscriptTree.exists_leaf_of_allLeaves`). A prover move always has one child. -/
def HasLeaf : {protocol : FreeM P Unit} → TreeShape roles protocol → Prop
  | .pure _, _ => True
  | .liftBind a _, S =>
      Nonempty S.rootShape.Index ∧ ∀ x : Move roles a, HasLeaf (S.child (roles.toFunB a x))

/-- `HasLeaf` at a protocol that starts with a move. -/
theorem hasLeaf_node_iff {a : P.A} {next : P.B a → FreeM P Unit}
    (S : TreeShape roles (.liftBind a next)) :
    S.HasLeaf ↔
      Nonempty S.rootShape.Index ∧ ∀ x : Move roles a, (S.child (roles.toFunB a x)).HasLeaf :=
  Iff.rfl

/-- The path shape has leaves. -/
theorem hasLeaf_path : {protocol : FreeM P Unit} →
    (path (roles := roles) (protocol := protocol)).HasLeaf
  | .pure _ => trivial
  | .liftBind _ _ => ⟨⟨default⟩, fun _ => hasLeaf_path⟩

/-- A threshold shape with positive thresholds has leaves. -/
theorem hasLeaf_threshold : {protocol : FreeM P Unit} → (k : ChallengeNode roles protocol → ℕ) →
    (∀ n, 0 < k n) → (threshold k).HasLeaf
  | .pure _, _, _ => trivial
  | .liftBind a _, k, hk =>
      ⟨match hr : owner roles a with
        | .sender => ⟨cast (congrArg NodeShape.Index (MoveShape.toNodeShape_of_sender _ hr)).symm
            PUnit.unit⟩
        | .receiver => ⟨cast (congrArg NodeShape.Index (rootShape_threshold k hr)).symm
            ⟨0, hk _⟩⟩,
        fun x => hasLeaf_threshold (fun n => k (ChallengeNode.child (roles.toFunB a x) n))
          fun _ => hk _⟩

/-- **An appended shape has leaves** when the prefix shape and every suffix shape have leaves. -/
theorem hasLeaf_append : {protocol₁ : FreeM P Unit} → {protocol₂ : Path protocol₁ → FreeM P Unit} →
    {S₁ : TreeShape roles protocol₁} →
    {S₂ : (path : Path protocol₁) → TreeShape roles (protocol₂ path)} → S₁.HasLeaf →
    (∀ path, (S₂ path).HasLeaf) → (S₁.append S₂).HasLeaf
  | .pure _, _, _, _, _, h₂ => h₂ ⟨⟩
  | .liftBind a _, protocol₂, _, S₂, h₁, h₂ =>
      ⟨h₁.1, fun x => hasLeaf_append (protocol₂ := fun path => protocol₂ ⟨roles.toFunB a x, path⟩)
        (S₂ := fun path => S₂ ⟨roles.toFunB a x, path⟩) (h₁.2 x) fun _ => h₂ _⟩

/-! ### Protocols without challenges -/

/-- **A protocol without challenge nodes has one tree shape**, the path shape: every move of such a
protocol is a prover move, whose move shape is `PUnit`. -/
theorem eq_path_of_isEmpty : {protocol : FreeM P Unit} → IsEmpty (ChallengeNode roles protocol) →
    (S : TreeShape roles protocol) → S = path
  | .pure _, _, _ => rfl
  | .liftBind a next, h, S => by
      have hr : owner roles a = .sender := by
        cases hr : owner roles a with
        | sender => rfl
        | receiver => exact (h.false ⟨.inl ⟨⟩, hr⟩).elim
      refine Prod.ext (MoveShape.eq_of_sender hr _ _) (funext fun b => ?_)
      exact eq_path_of_isEmpty ⟨fun n => h.false (ChallengeNode.child b n)⟩ (S.2 b)

/-! ### Shapes of protocol specs -/

section Plain

variable {X C : Type}

/-- The tree shape of `message X rest` from a shape of each continuation `rest x`. -/
def message {rest : X → ProtocolSpec} (S : (x : X) → TreeShape plainRoles (rest x)) :
    TreeShape plainRoles (ProtocolSpec.message X rest) :=
  node PUnit.unit S

/-- The tree shape of `challenge C rest`: the node shape `Γ` at the challenge and `S` after it. -/
def challenge {rest : ProtocolSpec} (Γ : NodeShape C) (S : TreeShape plainRoles rest) :
    TreeShape plainRoles (ProtocolSpec.challenge C rest) :=
  node Γ fun _ => S

/-- The shape after the message `x` of `message S` is `S x`. -/
@[simp]
theorem child_message {rest : X → ProtocolSpec} (S : (x : X) → TreeShape plainRoles (rest x))
    (x : X) : (message S).child x = S x := rfl

/-- The root shape of `challenge Γ S` is `Γ`. -/
@[simp]
theorem rootShape_challenge {rest : ProtocolSpec} (Γ : NodeShape C)
    (S : TreeShape plainRoles rest) :
    (challenge Γ S).rootShape = Γ := rfl

/-- The shape after the challenge of `challenge Γ S` is `S`. -/
@[simp]
theorem child_challenge {rest : ProtocolSpec} (Γ : NodeShape C) (S : TreeShape plainRoles rest)
    (u : Unit) : (challenge Γ S).child u = S := rfl

end Plain

end TreeShape

end Interactive
