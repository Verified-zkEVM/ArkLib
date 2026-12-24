/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import ArkLib.Interactive.BCS.Transform
public import VCVio.CryptoFoundations.MerkleTree.Salted.Defs

/-!
# Merkle commitments for the interactive BCS transform

This file instantiates a slot of the interactive BCS transform with VCVio's salted Merkle
commitment `SaltedMerkle.scheme` at length `2 ^ d`, with a sampleable leaf salt.
Use `Salt = Unit` for the deterministic instance.

`Schemes.merkle` assigns consecutive natural numbers to oracle slots in schedule order.
Public messages and challenges consume no tags.

All slots share one hash oracle with domain `HashQuery Tag Tag L Y`, VCVio's role-tagged hash
input. Each slot has a tag. A leaf query hashes the symbol and salt.
The injective `code` maps the pair to the common leaf type `L`. A node query
`HashQuery.node tag l r` hashes two child digests. Leaf and node queries never coincide, and
queries of slots with different tags never coincide (`slotEncoding_leaf_ne_node`,
`slotEncoding_leaf_ne_leaf`, `slotEncoding_node_ne_node`). The caller chooses the tags and must
assign distinct tags to obtain this separation across slots. Distinct inputs may yield equal
digests. These lemmas alone give no guarantee that a copied opening will fail verification.

A leaf digest is the hash of the tagged symbol and salt. Hiding requires a separate argument.

## Interface for soundness

A Merkle slot is a `SlotCommitment` whose fields are definitionally the parts of
`SaltedMerkle.scheme`. The commitment of the slot is the root `Y`. The checked positions of a
batch are the domain of its partial vector. The batch proof is a `SaltedMerkle.Pf Y Salt d`, with
one `PathProof` at each checked position. The check is `SaltedMerkle.scheme (slotEncoding tag
code) d` (`merkleSlot_vc`).

## Main definitions

* `BCS.slotEncoding`: the tagged `QueryEncoding` of a slot.
* `BCS.merkleSlot`: the salted Merkle commitment of a slot at length `2 ^ d`.
* `BCS.MerkleParams` and `BCS.Schedule.MerkleData`: depths and leaf encodings.
* `BCS.Schemes.merkle`: build a tagged commitment for every slot.

## Main statements

* `BCS.Schemes.perfectlyComplete_merkle`: all the generated commitments are complete.
* `BCS.merkleSlot_perfectlyComplete`: a Merkle slot is perfectly complete.
* `BCS.isTotalQueryBound_merkleSlot_check`: a Merkle check makes at most `d + 1` hash queries per
  checked position: one leaf query and `d` node queries.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

namespace Interactive

namespace BCS

open OracleComp OracleSpec MerkleTreeHashing

variable {Tag L Y Sym Salt : Type}

/-- The query encoding of the slot `tag`. A leaf query carries the tag and the encoded entry, and
a node query carries the tag and the two child digests. -/
def slotEncoding (tag : Tag) (code : Sym × Salt ↪ L) :
    QueryEncoding (HashQuery Tag Tag L Y) Unit Unit (Sym × Salt) Y where
  leaf _ p := .leaf tag (code p)
  node _ c := .node tag c.1 c.2
  leaf_injective _ := fun _ _ h => code.injective (HashQuery.leaf.inj h).2
  node_injective _ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    obtain ⟨-, rfl, rfl⟩ := HashQuery.node.inj h
    rfl

/-- A leaf query never equals a node query. -/
theorem slotEncoding_leaf_ne_node {Sym' Salt' : Type} (tag tag' : Tag)
    (code : Sym × Salt ↪ L) (code' : Sym' × Salt' ↪ L)
    (p : Sym × Salt) (c : Y × Y) :
    (slotEncoding tag code).leaf () p ≠ (slotEncoding tag' code').node () c := by
  simp [slotEncoding]

/-- Leaf queries of slots with different tags differ. -/
theorem slotEncoding_leaf_ne_leaf {Sym' Salt' : Type} {tag tag' : Tag} (htag : tag ≠ tag')
    (code : Sym × Salt ↪ L) (code' : Sym' × Salt' ↪ L)
    (p : Sym × Salt) (p' : Sym' × Salt') :
    (slotEncoding (Y := Y) tag code).leaf () p ≠
      (slotEncoding (Y := Y) tag' code').leaf () p' :=
  fun h => htag (HashQuery.leaf.inj h).1

/-- Node queries of slots with different tags differ. -/
theorem slotEncoding_node_ne_node {Sym' Salt' : Type} {tag tag' : Tag} (htag : tag ≠ tag')
    (code : Sym × Salt ↪ L) (code' : Sym' × Salt' ↪ L) (c c' : Y × Y) :
    (slotEncoding tag code).node () c ≠ (slotEncoding tag' code').node () c' :=
  fun h => htag (HashQuery.node.inj h).1

variable [SampleableType Salt] [DecidableEq Tag] [DecidableEq L] [DecidableEq Y]

/-- The salted Merkle commitment of the slot `tag` at length `2 ^ d`, with leaf salts in `Salt`. Its
commitment is the root, its trapdoor the salts and the labelled tree, and its batch proof one
path per checked position. Its check costs `d + 1` hash queries per checked position. -/
def merkleSlot (tag : Tag) (d : ℕ) (code : Sym × Salt ↪ L) :
    SlotCommitment (HashQuery Tag Tag L Y) Y (2 ^ d) Sym :=
  SlotCommitment.ofNonadaptiveCheck (SaltedMerkle.scheme (slotEncoding tag code) d)
    (SaltedMerkle.nonadaptiveCheck (slotEncoding tag code) d)

/-- The vector commitment of a Merkle slot is `SaltedMerkle.scheme` with the slot's encoding. -/
theorem merkleSlot_vc (tag : Tag) (d : ℕ) (code : Sym × Salt ↪ L) :
    (merkleSlot (Y := Y) tag d code).vc =
      SaltedMerkle.scheme (slotEncoding tag code) d :=
  rfl

/-- A Merkle slot is perfectly complete against every fixed hash function. -/
theorem merkleSlot_perfectlyComplete (tag : Tag) (d : ℕ) (code : Sym × Salt ↪ L) :
    (merkleSlot (Y := Y) tag d code).vc.PerfectlyComplete :=
  SaltedMerkle.perfectlyComplete _ _

/-- A Merkle check makes at most `d + 1` hash queries per checked position: the leaf query and
one node query per level. -/
theorem isTotalQueryBound_merkleSlot_check (tag : Tag) (d : ℕ) (code : Sym × Salt ↪ L)
    (rt : Y) (ans : PartialVec (2 ^ d) Sym)
    (pf : SaltedMerkle.Pf Y Salt d) :
    IsTotalQueryBound ((merkleSlot tag d code).vc.check rt ans pf)
      (ans.dom.card * (d + 1)) :=
  (merkleSlot tag d code).isTotalQueryBound_check rt ans pf

/-! ### A Merkle commitment for every slot -/

/-- A slot of length `len` has a perfect binary tree and an encoding into the common leaf type. -/
structure MerkleParams (L Salt : Type) (len : ℕ) (Sym : Type) where
  /-- Depth of the perfect binary tree. -/
  depth : ℕ
  /-- The vector has one position per leaf. -/
  length_eq : len = 2 ^ depth
  /-- A lossless encoding of this slot's symbol and salt. -/
  code : Sym × Salt ↪ L

/-- One tree depth and alphabet encoding per oracle slot, in order. -/
def Schedule.MerkleData (L Salt : Type) : Schedule → Type
  | .done => Unit
  | .message _ tail | .challenge _ tail => tail.MerkleData L Salt
  | .oracle len A tail => MerkleParams L Salt len A × tail.MerkleData L Salt

/-- Use the slot's position as its tag, starting at `start`. The public moves leave the
index unchanged and every oracle slot advances it by one. -/
def Schemes.merkle (Y : Type) [DecidableEq Y] :
    (s : Schedule) → s.MerkleData L Salt → ℕ → Schemes (HashQuery ℕ ℕ L Y) Y s
  | .done, _, _ => PUnit.unit
  | .message _ tail, rest, start | .challenge _ tail, rest, start =>
      merkle Y tail rest start
  | .oracle _ _ tail, (⟨d, rfl, code⟩, rest), start =>
      (merkleSlot start d code, merkle Y tail rest (start + 1))

/-- The slots built by `Schemes.merkle` satisfy the commitment premise of
`reduction_completeness`. -/
theorem Schemes.perfectlyComplete_merkle (Y : Type) [DecidableEq Y] :
    ∀ (s : Schedule) (data : s.MerkleData L Salt) (start : ℕ),
      Schemes.PerfectlyComplete s (merkle Y s data start)
  | .done, _, _ => trivial
  | .message _ tail, rest, start | .challenge _ tail, rest, start =>
      perfectlyComplete_merkle Y tail rest start
  | .oracle _ _ tail, (⟨d, rfl, code⟩, rest), start =>
      ⟨merkleSlot_perfectlyComplete start d code,
        perfectlyComplete_merkle Y tail rest (start + 1)⟩

end BCS

end Interactive
