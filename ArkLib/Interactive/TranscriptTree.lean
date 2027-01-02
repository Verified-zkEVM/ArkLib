/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Rothmann, Quang Dao
-/
module

public import ArkLib.Interactive.TranscriptTree.TreeShape

/-!
# Transcript trees

A *tree of transcripts* of a public-coin protocol ([ACK21], Definition 9) has the prover's
messages at its nodes and the verifier's challenges on its edges. Each path from the root to a
leaf is one transcript. Special soundness asks for an extractor that computes a witness from
such a tree when every leaf transcript is accepting.

`TranscriptTree roles protocol S Leaf` is that tree for a native protocol spec and a tree shape
`S` (`ArkLib.Interactive.TranscriptTree.TreeShape`), defined by recursion on the spec:

* at a node whose node shape has index type `Index` (`single`, so `PUnit`, at a prover move), it
  stores a family `moves : Index → Move roles a` of moves and, for each index `i`, a subtree of
  the protocol that `moves i` selects;
* at the end of the protocol it stores a leaf value of type `Leaf tr`, where `tr` is the
  transcript from the root to the leaf.

For a Σ-protocol `message A; challenge C; message Z` with the shape `threshold 2` at the
challenge, a tree is a first message, two challenges indexed by `Fin 2`, a response to each, and
a leaf value below each response. Children are indexed as in the papers, by the index type of the
node's shape, and not by a list. Whether a tree has the shape's *good* families of challenges is
the separate predicate `TranscriptTree.Conforms`.

## Main definitions

* `TranscriptTree roles protocol S Leaf`: the transcript trees of `protocol` of shape `S`, with
  the constructor `TranscriptTree.node` and the accessors `moves` and `child`.
* `TranscriptTree.Conforms`: the moves at every node form a good family for the node's shape.
* `TranscriptTree.AllLeaves`: every leaf value satisfies a predicate of its transcript.
* `TranscriptTree.leaves`, `TranscriptTree.leafCount`: the leaves with their transcripts, in index
  order, and their number.
* `TranscriptTree.map`: map the leaf values.
* `TranscriptTree.pmap`: map the leaf values with a function that uses a property of every leaf.
* `TranscriptTree.ofTranscript`: the tree whose every child repeats one transcript.
* `TranscriptTree.pathEquiv`: a tree of the path shape is one transcript with its leaf value.
* `TranscriptTree.appendEquiv`: a tree of `protocol₁.append protocol₂` of shape `S₁.append S₂` is
  a tree of `protocol₁` whose leaves hold trees of the suffixes.

## Main statements

* `TranscriptTree.allLeaves_iff_forall_mem_leaves`: `AllLeaves` is a statement about `leaves`.
* `TranscriptTree.conforms_map`, `TranscriptTree.allLeaves_map`: mapping the leaf values.
* `TranscriptTree.conforms_pmap`, `TranscriptTree.allLeaves_pmap`: the same for `pmap`.
* `TranscriptTree.conforms_ofTranscript_path`, `TranscriptTree.allLeaves_ofTranscript_path`.
* `TranscriptTree.conforms_appendEquiv_iff`, `TranscriptTree.allLeaves_appendEquiv_iff`: a tree of
  an appended protocol conforms, or has every leaf satisfying a predicate, exactly when the prefix
  tree and the suffix trees at its leaves do.
* `TranscriptTree.exists_leaf_of_allLeaves`, `TranscriptTree.leaves_ne_nil`: a tree of a shape
  with `HasLeaf` has a leaf in `leaves`.
* The unfolding lemmas of each operation at `FreeM.pure` and `FreeM.liftBind`, and at
  `ProtocolSpec.message` and `ProtocolSpec.challenge` for `plainRoles`.

## Implementation notes

The type is a function on the spec, not an inductive family indexed by it, so it stays in `Type`
for every role assignment into `rolePoly0`. An inductive family indexed by a plain or oracle spec
would live in `Type 1`, while VCVio's rewinding library and the probability semantics of
`ProbComp` are stated at `Type`.

Every index type of a node shape has a `FinEnum` instance, so every tree is finite and `leaves`
lists its leaves computably, children in the order of `FinEnum.toList`. "The first leaf where an
extractor fails" is therefore well defined, and it is computable when the failure test at a leaf
is decidable: `leaves` supplies the traversal, and the test decides each leaf.

## References

* [Attema, T., Cramer, R., and Kohl, L., *A Compressed Σ-Protocol Theory for Lattices*, CRYPTO
    2021, ePrint 2021/307][ACK21]

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

universe uA

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

/-- **A transcript tree** of `protocol` with shape `S` and a value of type `Leaf tr` at the leaf
whose transcript is `tr`. A node whose node shape has index type `Index` has a family of moves
indexed by `Index` and one subtree for each index, in the subprotocol that its move selects. A
prover move has the node shape `single`, so one child. Each path from the root to a leaf is a
transcript. -/
@[reducible]
def TranscriptTree :
    (protocol : FreeM P Unit) → TreeShape roles protocol →
      (Generic.Transcript roles protocol → Type) → Type
  | .pure _, _, Leaf => Leaf ⟨⟩
  | .liftBind a next, S, Leaf =>
      (moves : S.rootShape.Index → Move roles a) × ((i : S.rootShape.Index) →
        TranscriptTree (next (roles.toFunB a (moves i))) (S.child (roles.toFunB a (moves i)))
          fun tr => Leaf ⟨moves i, tr⟩)

namespace TranscriptTree

variable {roles}

section Node

variable {a : P.A} {next : P.B a → FreeM P Unit} {S : TreeShape roles (.liftBind a next)}
  {Leaf : Generic.Transcript roles (.liftBind a next) → Type}

/-- The tree with the moves `moves` at the root and the subtree `children i` below `moves i`. -/
def node (moves : S.rootShape.Index → Move roles a)
    (children : (i : S.rootShape.Index) →
      TranscriptTree roles (next (roles.toFunB a (moves i))) (S.child (roles.toFunB a (moves i)))
        fun tr => Leaf ⟨moves i, tr⟩) :
    TranscriptTree roles (.liftBind a next) S Leaf :=
  ⟨moves, children⟩

/-- The moves of the children of the root. -/
def moves (t : TranscriptTree roles (.liftBind a next) S Leaf) :
    S.rootShape.Index → Move roles a :=
  t.1

/-- The subtree of the root's child with index `i`. -/
def child (t : TranscriptTree roles (.liftBind a next) S Leaf) (i : S.rootShape.Index) :
    TranscriptTree roles (next (roles.toFunB a (t.moves i))) (S.child (roles.toFunB a (t.moves i)))
      fun tr => Leaf ⟨t.moves i, tr⟩ :=
  t.2 i

/-- The moves of `node moves children` are `moves`. -/
@[simp]
theorem moves_node (moves : S.rootShape.Index → Move roles a)
    (children : (i : S.rootShape.Index) →
      TranscriptTree roles (next (roles.toFunB a (moves i))) (S.child (roles.toFunB a (moves i)))
        fun tr => Leaf ⟨moves i, tr⟩) :
    (node moves children).moves = moves := rfl

/-- The children of `node moves children` are `children`. -/
@[simp]
theorem child_node (moves : S.rootShape.Index → Move roles a)
    (children : (i : S.rootShape.Index) →
      TranscriptTree roles (next (roles.toFunB a (moves i))) (S.child (roles.toFunB a (moves i)))
        fun tr => Leaf ⟨moves i, tr⟩) (i : S.rootShape.Index) :
    (node moves children).child i = children i := rfl

/-- A tree below a move is the node of its moves and children. -/
theorem node_moves_child (t : TranscriptTree roles (.liftBind a next) S Leaf) :
    node t.moves t.child = t := rfl

/-- At a node with one index, a tree is the node of its one move and its one child. -/
theorem eq_node_default [Unique S.rootShape.Index]
    (t : TranscriptTree roles (.liftBind a next) S Leaf) :
    t = node (fun _ => t.moves default) fun _ => t.child default := by
  obtain ⟨m, c⟩ := t
  refine Sigma.ext (funext fun i => congrArg m (Unique.eq_default i))
    (Function.hfunext rfl fun i j _ => ?_)
  obtain rfl := Unique.eq_default i
  exact HEq.rfl

end Node

/-! ### Predicates and maps -/

/-- **The tree has its shape**: at every node, the moves of the children form a good family for
the node's shape. At a prover move every family is good. -/
def Conforms : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf : Generic.Transcript roles protocol → Type} → TranscriptTree roles protocol S Leaf →
    Prop
  | .pure _, _, _, _ => True
  | .liftBind _ _, S, _, t => S.rootShape.good t.moves ∧ ∀ i, Conforms (t.child i)

/-- Every leaf value satisfies `p` at the transcript of its leaf. -/
def AllLeaves : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf : Generic.Transcript roles protocol → Type} →
    (p : (tr : Generic.Transcript roles protocol) → Leaf tr → Prop) →
    TranscriptTree roles protocol S Leaf → Prop
  | .pure _, _, _, p, t => p ⟨⟩ t
  | .liftBind _ _, _, _, p, t => ∀ i, AllLeaves (fun tr w => p ⟨t.moves i, tr⟩ w) (t.child i)

/-- The leaves of the tree with their transcripts, children in the order of `FinEnum.toList`. -/
def leaves : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf : Generic.Transcript roles protocol → Type} → TranscriptTree roles protocol S Leaf →
    List ((tr : Generic.Transcript roles protocol) × Leaf tr)
  | .pure _, _, _, t => [⟨⟨⟩, t⟩]
  | .liftBind _ _, S, _, t =>
      (FinEnum.toList S.rootShape.Index).flatMap fun i =>
        (leaves (t.child i)).map fun l => ⟨⟨t.moves i, l.1⟩, l.2⟩

/-- The number of leaves of the tree. -/
def leafCount {protocol : FreeM P Unit} {S : TreeShape roles protocol}
    {Leaf : Generic.Transcript roles protocol → Type}
    (tree : TranscriptTree roles protocol S Leaf) : ℕ :=
  tree.leaves.length

/-- Map the leaf values. -/
def map : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf Leaf' : Generic.Transcript roles protocol → Type} →
    (f : (tr : Generic.Transcript roles protocol) → Leaf tr → Leaf' tr) →
    TranscriptTree roles protocol S Leaf → TranscriptTree roles protocol S Leaf'
  | .pure _, _, _, _, f, t => f ⟨⟩ t
  | .liftBind _ _, _, _, _, f, t => node t.moves fun i => map (fun tr w => f ⟨t.moves i, tr⟩ w)
      (t.child i)

/-- **Map the leaf values with a function that uses a property of every leaf.** When every leaf
value `w` at the transcript `tr` satisfies `p tr w` (`h`), `pmap f tree h` replaces it with
`f tr w hw`. It is `List.pmap` for trees: the extractor with breaks uses it to read the left value
of every leaf once it knows that no leaf holds a break. -/
def pmap : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf Leaf' : Generic.Transcript roles protocol → Type} →
    {p : (tr : Generic.Transcript roles protocol) → Leaf tr → Prop} →
    (f : (tr : Generic.Transcript roles protocol) → (w : Leaf tr) → p tr w → Leaf' tr) →
    (tree : TranscriptTree roles protocol S Leaf) → tree.AllLeaves p →
    TranscriptTree roles protocol S Leaf'
  | .pure _, _, _, _, _, f, t, h => f ⟨⟩ t h
  | .liftBind _ _, _, _, _, p, f, t, h => node t.moves fun i =>
      pmap (p := fun tr w => p ⟨t.moves i, tr⟩ w) (fun tr w hw => f ⟨t.moves i, tr⟩ w hw)
        (t.child i) (h i)

/-- **The tree of one transcript**: every child of every node repeats the move of `tr`, and every
leaf holds `w`. For the path shape it is the tree with the single leaf `tr`
(`TranscriptTree.pathEquiv`). -/
def ofTranscript : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf : Generic.Transcript roles protocol → Type} →
    (tr : Generic.Transcript roles protocol) → Leaf tr → TranscriptTree roles protocol S Leaf
  | .pure _, _, _, _, w => w
  | .liftBind _ _, _, _, ⟨x, tr⟩, w => node (fun _ => x) fun _ => ofTranscript tr w

/-! ### Unfolding lemmas -/

section Unfold

variable {u : Unit}

/-- Every tree of a finished protocol conforms. -/
@[simp]
theorem conforms_pure {S : TreeShape roles (FreeM.pure (P := P) u)}
    {Leaf : Generic.Transcript roles (FreeM.pure (P := P) u) → Type}
    (t : TranscriptTree roles (.pure u) S Leaf) : t.Conforms := trivial

/-- A tree below a move conforms exactly when its moves are good and every child conforms. -/
theorem conforms_node_iff {a : P.A} {next : P.B a → FreeM P Unit}
    {S : TreeShape roles (.liftBind a next)}
    {Leaf : Generic.Transcript roles (.liftBind a next) → Type}
    (t : TranscriptTree roles (.liftBind a next) S Leaf) :
    t.Conforms ↔ S.rootShape.good t.moves ∧ ∀ i, (t.child i).Conforms := Iff.rfl

/-- A predicate holds at every leaf of a finished protocol when it holds at the one leaf. -/
@[simp]
theorem allLeaves_pure {S : TreeShape roles (FreeM.pure (P := P) u)}
    {Leaf : Generic.Transcript roles (FreeM.pure (P := P) u) → Type}
    (p : (tr : Generic.Transcript roles (FreeM.pure (P := P) u)) → Leaf tr → Prop)
    (t : TranscriptTree roles (.pure u) S Leaf) : t.AllLeaves p ↔ p ⟨⟩ t := Iff.rfl

/-- A predicate holds at every leaf below a move exactly when it holds at every leaf of every
child. -/
theorem allLeaves_node_iff {a : P.A} {next : P.B a → FreeM P Unit}
    {S : TreeShape roles (.liftBind a next)}
    {Leaf : Generic.Transcript roles (.liftBind a next) → Type}
    (p : (tr : Generic.Transcript roles (.liftBind a next)) → Leaf tr → Prop)
    (t : TranscriptTree roles (.liftBind a next) S Leaf) :
    t.AllLeaves p ↔ ∀ i, (t.child i).AllLeaves fun tr w => p ⟨t.moves i, tr⟩ w := Iff.rfl

/-- The single leaf of a finished protocol. -/
@[simp]
theorem leaves_pure {S : TreeShape roles (FreeM.pure (P := P) u)}
    {Leaf : Generic.Transcript roles (FreeM.pure (P := P) u) → Type}
    (t : TranscriptTree roles (.pure u) S Leaf) : t.leaves = [⟨⟨⟩, t⟩] := rfl

/-- The leaves below a move are the leaves of the children in index order, each transcript
starting with the child's move. -/
theorem leaves_node {a : P.A} {next : P.B a → FreeM P Unit}
    {S : TreeShape roles (.liftBind a next)}
    {Leaf : Generic.Transcript roles (.liftBind a next) → Type}
    (t : TranscriptTree roles (.liftBind a next) S Leaf) :
    t.leaves = (FinEnum.toList S.rootShape.Index).flatMap fun i =>
      (t.child i).leaves.map fun l => ⟨⟨t.moves i, l.1⟩, l.2⟩ := rfl

/-- Mapping a tree of a finished protocol applies the function to the leaf value. -/
@[simp]
theorem map_pure {S : TreeShape roles (FreeM.pure (P := P) u)}
    {Leaf Leaf' : Generic.Transcript roles (FreeM.pure (P := P) u) → Type}
    (f : (tr : Generic.Transcript roles (FreeM.pure (P := P) u)) → Leaf tr → Leaf' tr)
    (t : TranscriptTree roles (.pure u) S Leaf) : t.map f = f ⟨⟩ t := rfl

/-- Mapping a tree below a move keeps the moves and maps every child. -/
theorem map_node {a : P.A} {next : P.B a → FreeM P Unit}
    {S : TreeShape roles (.liftBind a next)}
    {Leaf Leaf' : Generic.Transcript roles (.liftBind a next) → Type}
    (f : (tr : Generic.Transcript roles (.liftBind a next)) → Leaf tr → Leaf' tr)
    (t : TranscriptTree roles (.liftBind a next) S Leaf) :
    t.map f = node t.moves fun i => (t.child i).map fun tr w => f ⟨t.moves i, tr⟩ w := rfl

/-- The tree of the transcript of a finished protocol is the leaf value. -/
@[simp]
theorem ofTranscript_pure {S : TreeShape roles (FreeM.pure (P := P) u)}
    {Leaf : Generic.Transcript roles (FreeM.pure (P := P) u) → Type}
    (tr : Generic.Transcript roles (FreeM.pure (P := P) u)) (w : Leaf tr) :
    ofTranscript (S := S) tr w = (show Leaf ⟨⟩ from w) := rfl

/-- The tree of a transcript below a move repeats the move at every child. -/
theorem ofTranscript_node {a : P.A} {next : P.B a → FreeM P Unit}
    {S : TreeShape roles (.liftBind a next)}
    {Leaf : Generic.Transcript roles (.liftBind a next) → Type}
    (x : Move roles a) (tr : Generic.Transcript roles (next (roles.toFunB a x)))
    (w : Leaf ⟨x, tr⟩) :
    ofTranscript (S := S) (Leaf := Leaf) ⟨x, tr⟩ w =
      node (fun _ => x) fun _ => ofTranscript (Leaf := fun tr => Leaf ⟨x, tr⟩) tr w := rfl

end Unfold

/-! ### Leaves -/

/-- **`AllLeaves p` holds exactly when `p` holds at every leaf in `leaves`.** -/
theorem allLeaves_iff_forall_mem_leaves : {protocol : FreeM P Unit} →
    {S : TreeShape roles protocol} → {Leaf : Generic.Transcript roles protocol → Type} →
    (p : (tr : Generic.Transcript roles protocol) → Leaf tr → Prop) →
    (tree : TranscriptTree roles protocol S Leaf) →
    (tree.AllLeaves p ↔ ∀ l ∈ tree.leaves, p l.1 l.2)
  | .pure _, _, _, p, t => by simp
  | .liftBind _ _, _, _, p, t => by
      rw [allLeaves_node_iff, leaves_node]
      simp only [List.mem_flatMap, List.mem_map]
      constructor
      · rintro h _ ⟨i, -, l, hl, rfl⟩
        exact (allLeaves_iff_forall_mem_leaves _ (t.child i)).mp (h i) l hl
      · intro h i
        exact (allLeaves_iff_forall_mem_leaves _ (t.child i)).mpr fun l hl =>
          h _ ⟨i, FinEnum.mem_toList i, l, hl, rfl⟩

/-- A predicate at every leaf implies every weaker predicate at every leaf. -/
theorem AllLeaves.imp : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf : Generic.Transcript roles protocol → Type} →
    {p q : (tr : Generic.Transcript roles protocol) → Leaf tr → Prop} →
    (∀ tr w, p tr w → q tr w) → {tree : TranscriptTree roles protocol S Leaf} →
    tree.AllLeaves p → tree.AllLeaves q
  | .pure _, _, _, _, _, h, _, hp => h _ _ hp
  | .liftBind _ _, _, _, _, _, h, t, hp => fun i =>
      AllLeaves.imp (fun tr w => h ⟨t.moves i, tr⟩ w) (hp i)

/-- Two predicates at every leaf give their conjunction at every leaf. -/
theorem AllLeaves.and : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf : Generic.Transcript roles protocol → Type} →
    {p q : (tr : Generic.Transcript roles protocol) → Leaf tr → Prop} →
    {tree : TranscriptTree roles protocol S Leaf} → tree.AllLeaves p → tree.AllLeaves q →
    tree.AllLeaves fun tr w => p tr w ∧ q tr w
  | .pure _, _, _, _, _, _, hp, hq => ⟨hp, hq⟩
  | .liftBind _ _, _, _, _, _, _, hp, hq => fun i => AllLeaves.and (hp i) (hq i)

/-- A tree of a shape with `HasLeaf` has a leaf. -/
theorem leaves_ne_nil : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf : Generic.Transcript roles protocol → Type} → S.HasLeaf →
    (tree : TranscriptTree roles protocol S Leaf) → tree.leaves ≠ []
  | .pure _, _, _, _, _ => List.cons_ne_nil _ _
  | .liftBind _ _, _, _, ⟨⟨i⟩, hS⟩, t => by
      obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (leaves_ne_nil (hS (t.moves i)) (t.child i))
      rw [leaves_node]
      exact List.ne_nil_of_mem
        (List.mem_flatMap.mpr ⟨i, FinEnum.mem_toList i, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)

/-- **A tree of a shape with `HasLeaf` whose leaves all satisfy `p` has a leaf in `leaves` that
satisfies `p`.** -/
theorem exists_leaf_of_allLeaves {protocol : FreeM P Unit} {S : TreeShape roles protocol}
    {Leaf : Generic.Transcript roles protocol → Type} (hS : S.HasLeaf)
    {p : (tr : Generic.Transcript roles protocol) → Leaf tr → Prop}
    (tree : TranscriptTree roles protocol S Leaf) (h : tree.AllLeaves p) :
    ∃ l ∈ tree.leaves, p l.1 l.2 :=
  let ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (leaves_ne_nil hS tree)
  ⟨l, hl, (allLeaves_iff_forall_mem_leaves p tree).mp h l hl⟩

/-- Mapping the leaf values keeps the moves, so it keeps `Conforms`. -/
theorem conforms_map : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf Leaf' : Generic.Transcript roles protocol → Type} →
    (f : (tr : Generic.Transcript roles protocol) → Leaf tr → Leaf' tr) →
    (tree : TranscriptTree roles protocol S Leaf) → ((tree.map f).Conforms ↔ tree.Conforms)
  | .pure _, _, _, _, _, _ => Iff.rfl
  | .liftBind _ _, _, _, _, f, t =>
      and_congr Iff.rfl (forall_congr' fun i => conforms_map (fun tr w => f ⟨t.moves i, tr⟩ w)
        (t.child i))

/-- Every leaf of a mapped tree satisfies `p` exactly when every leaf of the tree satisfies `p`
after the map. -/
theorem allLeaves_map : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf Leaf' : Generic.Transcript roles protocol → Type} →
    (f : (tr : Generic.Transcript roles protocol) → Leaf tr → Leaf' tr) →
    (p : (tr : Generic.Transcript roles protocol) → Leaf' tr → Prop) →
    (tree : TranscriptTree roles protocol S Leaf) →
    ((tree.map f).AllLeaves p ↔ tree.AllLeaves fun tr w => p tr (f tr w))
  | .pure _, _, _, _, _, _, _ => Iff.rfl
  | .liftBind _ _, _, _, _, f, p, t =>
      forall_congr' fun i => allLeaves_map (fun tr w => f ⟨t.moves i, tr⟩ w)
        (fun tr w => p ⟨t.moves i, tr⟩ w) (t.child i)

/-- `pmap` keeps the moves, so it keeps `Conforms`. -/
theorem conforms_pmap : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf Leaf' : Generic.Transcript roles protocol → Type} →
    {p : (tr : Generic.Transcript roles protocol) → Leaf tr → Prop} →
    (f : (tr : Generic.Transcript roles protocol) → (w : Leaf tr) → p tr w → Leaf' tr) →
    (tree : TranscriptTree roles protocol S Leaf) → (h : tree.AllLeaves p) →
    ((tree.pmap f h).Conforms ↔ tree.Conforms)
  | .pure _, _, _, _, _, _, _, _ => Iff.rfl
  | .liftBind _ _, _, _, _, p, f, t, h =>
      and_congr Iff.rfl (forall_congr' fun i =>
        conforms_pmap (p := fun tr w => p ⟨t.moves i, tr⟩ w)
          (fun tr w hw => f ⟨t.moves i, tr⟩ w hw) (t.child i) (h i))

/-- Every leaf of `tree.pmap f h` satisfies `q` exactly when every leaf value `w` of `tree` at the
transcript `tr` satisfies `q tr (f tr w hw)` for every proof `hw` of `p tr w`. -/
theorem allLeaves_pmap : {protocol : FreeM P Unit} → {S : TreeShape roles protocol} →
    {Leaf Leaf' : Generic.Transcript roles protocol → Type} →
    {p : (tr : Generic.Transcript roles protocol) → Leaf tr → Prop} →
    (f : (tr : Generic.Transcript roles protocol) → (w : Leaf tr) → p tr w → Leaf' tr) →
    (q : (tr : Generic.Transcript roles protocol) → Leaf' tr → Prop) →
    (tree : TranscriptTree roles protocol S Leaf) → (h : tree.AllLeaves p) →
    ((tree.pmap f h).AllLeaves q ↔ tree.AllLeaves fun tr w => ∀ hw : p tr w, q tr (f tr w hw))
  | .pure _, _, _, _, _, _, _, _, h => ⟨fun hq _ => hq, fun hq => hq h⟩
  | .liftBind _ _, _, _, _, p, f, q, t, h =>
      forall_congr' fun i => allLeaves_pmap (p := fun tr w => p ⟨t.moves i, tr⟩ w)
        (fun tr w hw => f ⟨t.moves i, tr⟩ w hw) (fun tr w => q ⟨t.moves i, tr⟩ w) (t.child i) (h i)

/-! ### Trees of the path shape -/

/-- **The tree of one transcript has the path shape.** -/
theorem conforms_ofTranscript_path : {protocol : FreeM P Unit} →
    {Leaf : Generic.Transcript roles protocol → Type} →
    (tr : Generic.Transcript roles protocol) → (w : Leaf tr) →
    (ofTranscript (S := TreeShape.path) tr w).Conforms
  | .pure _, _, _, _ => trivial
  | .liftBind _ _, Leaf, ⟨x, tr⟩, w =>
      ⟨TreeShape.path_good _, fun _ => conforms_ofTranscript_path (Leaf := fun tr => Leaf ⟨x, tr⟩)
        tr w⟩

/-- Every leaf of the path tree of one transcript satisfies `p` exactly when `p` holds at that
transcript. -/
theorem allLeaves_ofTranscript_path : {protocol : FreeM P Unit} →
    {Leaf : Generic.Transcript roles protocol → Type} →
    (p : (tr : Generic.Transcript roles protocol) → Leaf tr → Prop) →
    (tr : Generic.Transcript roles protocol) → (w : Leaf tr) →
    ((ofTranscript (S := TreeShape.path) tr w).AllLeaves p ↔ p tr w)
  | .pure _, _, _, _, _ => Iff.rfl
  | .liftBind _ _, Leaf, p, ⟨x, tr⟩, w =>
      have ih := allLeaves_ofTranscript_path (Leaf := fun tr => Leaf ⟨x, tr⟩)
        (fun tr w => p ⟨x, tr⟩ w) tr w
      ⟨fun h => ih.mp (h default), fun h _ => ih.mpr h⟩

/-- The transcript and the leaf value of a tree of the path shape: follow the one child of every
node. -/
def toTranscriptOfPath : {protocol : FreeM P Unit} →
    {Leaf : Generic.Transcript roles protocol → Type} →
    TranscriptTree roles protocol TreeShape.path Leaf →
    (tr : Generic.Transcript roles protocol) × Leaf tr
  | .pure _, _, t => ⟨⟨⟩, t⟩
  | .liftBind _ _, _, t =>
      let rest := toTranscriptOfPath (t.child default)
      ⟨⟨t.moves default, rest.1⟩, rest.2⟩

/-- Reading back the path tree of one transcript gives that transcript and its leaf value. -/
theorem toTranscriptOfPath_ofTranscript : {protocol : FreeM P Unit} →
    {Leaf : Generic.Transcript roles protocol → Type} →
    (tr : Generic.Transcript roles protocol) → (w : Leaf tr) →
    toTranscriptOfPath (ofTranscript (S := TreeShape.path) tr w) = ⟨tr, w⟩
  | .pure _, _, _, _ => rfl
  | .liftBind a next, Leaf, ⟨x, tr⟩, w =>
      congrArg (fun rest : (tr : Generic.Transcript roles (next (roles.toFunB a x))) ×
          Leaf ⟨x, tr⟩ =>
        (⟨⟨x, rest.1⟩, rest.2⟩ : (tr : Generic.Transcript roles (.liftBind a next)) × Leaf tr))
        (toTranscriptOfPath_ofTranscript (Leaf := fun tr => Leaf ⟨x, tr⟩) tr w)

/-- A tree of the path shape is the path tree of its transcript. -/
theorem ofTranscript_toTranscriptOfPath : {protocol : FreeM P Unit} →
    {Leaf : Generic.Transcript roles protocol → Type} →
    (tree : TranscriptTree roles protocol TreeShape.path Leaf) →
    ofTranscript (toTranscriptOfPath tree).1 (toTranscriptOfPath tree).2 = tree
  | .pure _, _, _ => rfl
  | .liftBind _ _, _, t => by
      refine Eq.trans ?_ (eq_node_default t).symm
      exact congrArg (node fun _ => t.moves default)
        (funext fun _ => ofTranscript_toTranscriptOfPath (t.child default))

/-- **A tree of the path shape is one transcript with its leaf value.** The inverse is
`ofTranscript`. -/
def pathEquiv {protocol : FreeM P Unit} (Leaf : Generic.Transcript roles protocol → Type) :
    TranscriptTree roles protocol TreeShape.path Leaf ≃
      (tr : Generic.Transcript roles protocol) × Leaf tr where
  toFun := toTranscriptOfPath
  invFun p := ofTranscript p.1 p.2
  left_inv := ofTranscript_toTranscriptOfPath
  right_inv p := toTranscriptOfPath_ofTranscript p.1 p.2

/-- The inverse of `pathEquiv` is `ofTranscript`. -/
@[simp]
theorem pathEquiv_symm_apply {protocol : FreeM P Unit}
    {Leaf : Generic.Transcript roles protocol → Type}
    (p : (tr : Generic.Transcript roles protocol) × Leaf tr) :
    (pathEquiv Leaf).symm p = ofTranscript p.1 p.2 := rfl

/-! ### Appended protocols -/

section Append

/-- **A tree of an appended protocol is a tree of the prefix whose leaves hold trees of the
suffix.** The suffix tree at the prefix leaf with transcript `tr₁` is a tree of
`protocol₂ tr₁.path` of shape `S₂ tr₁.path`, and its leaf with transcript `tr₂` is the leaf of the
appended tree with transcript `Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂`. -/
def appendEquiv : (protocol₁ : FreeM P Unit) → (protocol₂ : Path protocol₁ → FreeM P Unit) →
    (S₁ : TreeShape roles protocol₁) →
    (S₂ : (path : Path protocol₁) → TreeShape roles (protocol₂ path)) →
    (Leaf : Generic.Transcript roles (protocol₁.append protocol₂) → Type) →
    TranscriptTree roles (protocol₁.append protocol₂) (S₁.append S₂) Leaf ≃
      TranscriptTree roles protocol₁ S₁ fun tr₁ =>
        TranscriptTree roles (protocol₂ tr₁.path) (S₂ tr₁.path) fun tr₂ =>
          Leaf (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂)
  | .pure _, _, _, _, _ => Equiv.refl _
  | .liftBind a next, protocol₂, S₁, S₂, Leaf =>
      Equiv.sigmaCongrRight fun moves => Equiv.piCongrRight fun i =>
        appendEquiv (next (roles.toFunB a (moves i)))
          (fun path => protocol₂ ⟨roles.toFunB a (moves i), path⟩)
          (S₁.child (roles.toFunB a (moves i)))
          (fun path => S₂ ⟨roles.toFunB a (moves i), path⟩) (fun tr => Leaf ⟨moves i, tr⟩)

/-- **A tree of an appended protocol conforms** exactly when its prefix tree conforms and the
suffix tree at every leaf of the prefix tree conforms. -/
theorem conforms_appendEquiv_iff : (protocol₁ : FreeM P Unit) →
    (protocol₂ : Path protocol₁ → FreeM P Unit) → (S₁ : TreeShape roles protocol₁) →
    (S₂ : (path : Path protocol₁) → TreeShape roles (protocol₂ path)) →
    {Leaf : Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    (tree : TranscriptTree roles (protocol₁.append protocol₂) (S₁.append S₂) Leaf) →
    (tree.Conforms ↔ (appendEquiv protocol₁ protocol₂ S₁ S₂ Leaf tree).Conforms ∧
      (appendEquiv protocol₁ protocol₂ S₁ S₂ Leaf tree).AllLeaves fun _ sub => sub.Conforms)
  | .pure _, _, _, _, _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | .liftBind a next, protocol₂, S₁, S₂, Leaf, t => by
      have ih := fun i => conforms_appendEquiv_iff (next (roles.toFunB a (t.moves i)))
        (fun path => protocol₂ ⟨roles.toFunB a (t.moves i), path⟩)
        (S₁.child (roles.toFunB a (t.moves i)))
        (fun path => S₂ ⟨roles.toFunB a (t.moves i), path⟩) (t.child i)
      constructor
      · rintro ⟨hc, h⟩
        exact ⟨⟨hc, fun i => ((ih i).mp (h i)).1⟩, fun i => ((ih i).mp (h i)).2⟩
      · rintro ⟨⟨hc, h₁⟩, h₂⟩
        exact ⟨hc, fun i => (ih i).mpr ⟨h₁ i, h₂ i⟩⟩

/-- **Every leaf of a tree of an appended protocol satisfies `p`** exactly when, at every leaf of
the prefix tree, every leaf of the suffix tree satisfies `p` at the joined transcript. -/
theorem allLeaves_appendEquiv_iff : (protocol₁ : FreeM P Unit) →
    (protocol₂ : Path protocol₁ → FreeM P Unit) → (S₁ : TreeShape roles protocol₁) →
    (S₂ : (path : Path protocol₁) → TreeShape roles (protocol₂ path)) →
    {Leaf : Generic.Transcript roles (protocol₁.append protocol₂) → Type} →
    (p : (tr : Generic.Transcript roles (protocol₁.append protocol₂)) → Leaf tr → Prop) →
    (tree : TranscriptTree roles (protocol₁.append protocol₂) (S₁.append S₂) Leaf) →
    (tree.AllLeaves p ↔ (appendEquiv protocol₁ protocol₂ S₁ S₂ Leaf tree).AllLeaves fun tr₁ sub =>
      sub.AllLeaves fun tr₂ w => p (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)
  | .pure _, _, _, _, _, _, _ => Iff.rfl
  | .liftBind a next, protocol₂, S₁, S₂, _, p, t =>
      forall_congr' fun i => allLeaves_appendEquiv_iff (next (roles.toFunB a (t.moves i)))
        (fun path => protocol₂ ⟨roles.toFunB a (t.moves i), path⟩)
        (S₁.child (roles.toFunB a (t.moves i)))
        (fun path => S₂ ⟨roles.toFunB a (t.moves i), path⟩) (fun tr w => p ⟨t.moves i, tr⟩ w)
        (t.child i)

end Append

/-! ### Unfolding lemmas for plain protocol specs -/

section Plain

variable {X C : Type}

/-- A tree of `message X rest` is one message, indexed by `PUnit`, with a tree of the
continuation that the message selects. -/
theorem eq_message {rest : X → ProtocolSpec}
    (S : TreeShape plainRoles (ProtocolSpec.message X rest))
    (Leaf : Transcript (ProtocolSpec.message X rest) → Type) :
    TranscriptTree plainRoles (ProtocolSpec.message X rest) S Leaf =
      ((moves : PUnit.{1} → X) × ((i : PUnit.{1}) →
        TranscriptTree plainRoles (rest (moves i)) (S.child (moves i))
          fun tr => Leaf ⟨moves i, tr⟩)) := rfl

/-- A tree of `challenge C rest` is a family of challenges indexed by the root shape's index
type, each with a tree of `rest`. -/
theorem eq_challenge {rest : ProtocolSpec}
    (S : TreeShape plainRoles (ProtocolSpec.challenge C rest))
    (Leaf : Transcript (ProtocolSpec.challenge C rest) → Type) :
    TranscriptTree plainRoles (ProtocolSpec.challenge C rest) S Leaf =
      ((moves : S.rootShape.Index → C) × ((i : S.rootShape.Index) →
        TranscriptTree plainRoles rest (S.child ⟨⟩) fun tr => Leaf ⟨moves i, tr⟩)) := rfl

/-- At a prover message a tree conforms exactly when its child does. -/
@[simp]
theorem conforms_message_iff {rest : X → ProtocolSpec}
    {S : TreeShape plainRoles (ProtocolSpec.message X rest)}
    {Leaf : Transcript (ProtocolSpec.message X rest) → Type}
    (t : TranscriptTree plainRoles (ProtocolSpec.message X rest) S Leaf) :
    t.Conforms ↔ (t.child ⟨⟩).Conforms :=
  ⟨fun h => h.2 ⟨⟩, fun h => ⟨trivial, fun ⟨⟩ => h⟩⟩

/-- At a challenge a tree conforms exactly when its challenges are good for the root shape and
every child conforms. -/
@[simp]
theorem conforms_challenge_iff {rest : ProtocolSpec}
    {S : TreeShape plainRoles (ProtocolSpec.challenge C rest)}
    {Leaf : Transcript (ProtocolSpec.challenge C rest) → Type}
    (t : TranscriptTree plainRoles (ProtocolSpec.challenge C rest) S Leaf) :
    t.Conforms ↔ S.rootShape.good t.moves ∧ ∀ i, (t.child i).Conforms := Iff.rfl

/-- A predicate holds at every leaf below a prover message when it holds at every leaf of the
child. -/
@[simp]
theorem allLeaves_message_iff {rest : X → ProtocolSpec}
    {S : TreeShape plainRoles (ProtocolSpec.message X rest)}
    {Leaf : Transcript (ProtocolSpec.message X rest) → Type}
    (p : (tr : Transcript (ProtocolSpec.message X rest)) → Leaf tr → Prop)
    (t : TranscriptTree plainRoles (ProtocolSpec.message X rest) S Leaf) :
    t.AllLeaves p ↔ (t.child ⟨⟩).AllLeaves fun tr w => p ⟨t.moves ⟨⟩, tr⟩ w :=
  ⟨fun h => h ⟨⟩, fun h ⟨⟩ => h⟩

/-- A predicate holds at every leaf below a challenge when it holds at every leaf of every
child. -/
@[simp]
theorem allLeaves_challenge_iff {rest : ProtocolSpec}
    {S : TreeShape plainRoles (ProtocolSpec.challenge C rest)}
    {Leaf : Transcript (ProtocolSpec.challenge C rest) → Type}
    (p : (tr : Transcript (ProtocolSpec.challenge C rest)) → Leaf tr → Prop)
    (t : TranscriptTree plainRoles (ProtocolSpec.challenge C rest) S Leaf) :
    t.AllLeaves p ↔ ∀ i, (t.child i).AllLeaves fun tr w => p ⟨t.moves i, tr⟩ w := Iff.rfl

/-- Mapping a tree below a prover message maps its child. -/
theorem map_message {rest : X → ProtocolSpec}
    {S : TreeShape plainRoles (ProtocolSpec.message X rest)}
    {Leaf Leaf' : Transcript (ProtocolSpec.message X rest) → Type}
    (f : (tr : Transcript (ProtocolSpec.message X rest)) → Leaf tr → Leaf' tr)
    (t : TranscriptTree plainRoles (ProtocolSpec.message X rest) S Leaf) :
    t.map f = node t.moves fun i => (t.child i).map fun tr w => f ⟨t.moves i, tr⟩ w := rfl

/-- Mapping a tree below a challenge maps every child. -/
theorem map_challenge {rest : ProtocolSpec}
    {S : TreeShape plainRoles (ProtocolSpec.challenge C rest)}
    {Leaf Leaf' : Transcript (ProtocolSpec.challenge C rest) → Type}
    (f : (tr : Transcript (ProtocolSpec.challenge C rest)) → Leaf tr → Leaf' tr)
    (t : TranscriptTree plainRoles (ProtocolSpec.challenge C rest) S Leaf) :
    t.map f = node t.moves fun i => (t.child i).map fun tr w => f ⟨t.moves i, tr⟩ w := rfl

/-- The tree of a transcript below a prover message has the message as its one move. -/
theorem ofTranscript_message {rest : X → ProtocolSpec}
    {S : TreeShape plainRoles (ProtocolSpec.message X rest)}
    {Leaf : Transcript (ProtocolSpec.message X rest) → Type} (x : X) (tr : Transcript (rest x))
    (w : Leaf ⟨x, tr⟩) :
    ofTranscript (S := S) (Leaf := Leaf) ⟨x, tr⟩ w =
      node (S := S) (fun _ => x) fun _ => ofTranscript (Leaf := fun tr => Leaf ⟨x, tr⟩) tr w := rfl

/-- The tree of a transcript below a challenge repeats the challenge at every child. -/
theorem ofTranscript_challenge {rest : ProtocolSpec}
    {S : TreeShape plainRoles (ProtocolSpec.challenge C rest)}
    {Leaf : Transcript (ProtocolSpec.challenge C rest) → Type} (c : C) (tr : Transcript rest)
    (w : Leaf ⟨c, tr⟩) :
    ofTranscript (S := S) (Leaf := Leaf) ⟨c, tr⟩ w =
      node (S := S) (fun _ => c) fun _ => ofTranscript (Leaf := fun tr => Leaf ⟨c, tr⟩) tr w := rfl

end Plain

end TranscriptTree

end Interactive
