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
commitment `SaltedMerkle.scheme` at length `2 ^ d`, with trivial leaf salts (`Salt = Unit`).

All slots share one hash oracle with domain `HashQuery Tag Tag L Y`, VCVio's role-tagged hash
input. Each slot has a tag. A leaf query `HashQuery.leaf tag (code a)` hashes the entry `a` of the
slot, encoded in the common leaf type `L` by an injective `code`. A node query
`HashQuery.node tag l r` hashes two child digests. Leaf and node queries never coincide, and
queries of slots with different tags never coincide (`slotEncoding_leaf_ne_node`,
`slotEncoding_leaf_ne_leaf`, `slotEncoding_node_ne_node`). The caller chooses the tags and must
assign distinct tags to obtain this separation across slots. Distinct inputs may yield equal
digests. These lemmas alone give no guarantee that a copied opening will fail verification.

The tree hashes its leaves: a leaf digest is the hash of the tagged entry, not the entry itself.

## Interface for soundness

A Merkle slot is a `SlotCommitment` whose fields are definitionally the parts of
`SaltedMerkle.scheme`. The commitment of the slot is the root `Y`. The checked positions of a
batch are the domain of its partial vector. The batch proof is a `SaltedMerkle.Pf Y Unit d`, with
one `PathProof` at each checked position. The check is `SaltedMerkle.scheme (slotEncoding tag
code hcode) d` (`merkleSlot_vc`).

## Main definitions

* `BCS.slotEncoding`: the tagged `QueryEncoding` of a slot.
* `BCS.merkleSlot`: the salted Merkle commitment of a slot at length `2 ^ d`.

## Main statements

* `BCS.merkleSlot_perfectlyComplete`: a Merkle slot is perfectly complete.
* `BCS.isTotalQueryBound_merkleSlot_check`: a Merkle check makes at most `d + 1` hash queries per
  checked position: one leaf query and `d` node queries.

Parts of this file were produced with Claude (Anthropic).
-/

@[expose] public section

namespace Interactive

namespace BCS

open OracleComp OracleSpec MerkleTreeHashing

variable {Tag L Y Sym : Type}

/-- The query encoding of the slot `tag`. A leaf query carries the tag and the encoded entry, and
a node query carries the tag and the two child digests. The leaf salt is `Unit`. -/
def slotEncoding (tag : Tag) (code : Sym → L) (hcode : Function.Injective code) :
    QueryEncoding (HashQuery Tag Tag L Y) Unit Unit (Sym × Unit) Y where
  leaf _ p := .leaf tag (code p.1)
  node _ c := .node tag c.1 c.2
  leaf_injective _ := by
    rintro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩ h
    exact congrArg (·, ()) (hcode (HashQuery.leaf.inj h).2)
  node_injective _ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    obtain ⟨-, rfl, rfl⟩ := HashQuery.node.inj h
    rfl

/-- A leaf query never equals a node query. -/
theorem slotEncoding_leaf_ne_node {Sym' : Type} (tag tag' : Tag) (code : Sym → L)
    (hcode : Function.Injective code) (code' : Sym' → L) (hcode' : Function.Injective code')
    (p : Sym × Unit) (c : Y × Y) :
    (slotEncoding tag code hcode).leaf () p ≠ (slotEncoding tag' code' hcode').node () c := by
  simp [slotEncoding]

/-- Leaf queries of slots with different tags differ. -/
theorem slotEncoding_leaf_ne_leaf {Sym' : Type} {tag tag' : Tag} (htag : tag ≠ tag')
    (code : Sym → L) (hcode : Function.Injective code) (code' : Sym' → L)
    (hcode' : Function.Injective code') (p : Sym × Unit) (p' : Sym' × Unit) :
    (slotEncoding (Y := Y) tag code hcode).leaf () p ≠
      (slotEncoding (Y := Y) tag' code' hcode').leaf () p' :=
  fun h => htag (HashQuery.leaf.inj h).1

/-- Node queries of slots with different tags differ. -/
theorem slotEncoding_node_ne_node {Sym' : Type} {tag tag' : Tag} (htag : tag ≠ tag')
    (code : Sym → L) (hcode : Function.Injective code) (code' : Sym' → L)
    (hcode' : Function.Injective code') (c c' : Y × Y) :
    (slotEncoding tag code hcode).node () c ≠ (slotEncoding tag' code' hcode').node () c' :=
  fun h => htag (HashQuery.node.inj h).1

/-- `QueryLog.recheck` makes one query per logged entry. -/
theorem isTotalQueryBound_recheck {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [∀ t, DecidableEq (spec.Range t)] (log : QueryLog spec) :
    IsTotalQueryBound (QueryLog.recheck log) log.length := by
  rw [QueryLog.recheck]
  generalize true = acc
  induction log generalizing acc with
  | nil => exact isQueryBound_pure _ _ _ _
  | cons p log ih =>
      rw [List.foldlM_cons, List.length_cons, Nat.add_comm]
      refine isTotalQueryBound_bind ?_ ih
      rw [QueryLog.recheckStep]
      exact (isTotalQueryBound_query_bind_iff).2 ⟨Nat.one_pos, fun _ => isQueryBound_pure _ _ _ _⟩

variable [DecidableEq Tag] [DecidableEq L] [DecidableEq Y]

/-- The salted Merkle commitment of the slot `tag` at length `2 ^ d`, with trivial leaf salts. Its
commitment is the root, its trapdoor the salts and the labelled tree, and its batch proof one
path per checked position. Its check costs `d + 1` hash queries per checked position. -/
def merkleSlot (tag : Tag) (d : ℕ) (code : Sym → L) (hcode : Function.Injective code) :
    SlotCommitment (HashQuery Tag Tag L Y) Y (2 ^ d) Sym where
  Cm := Y
  Td := SaltedMerkle.Td Y Unit d
  Pf := SaltedMerkle.Pf Y Unit d
  vc := SaltedMerkle.scheme (slotEncoding tag code hcode) d
  checkCost k := k * (d + 1)
  isTotalQueryBound_check rt ans pf := by
    change IsTotalQueryBound ((SaltedMerkle.pairs (slotEncoding tag code hcode) d rt ans pf).elim
      (pure false) QueryLog.recheck) _
    cases h : SaltedMerkle.pairs (slotEncoding tag code hcode) d rt ans pf with
    | none => exact isQueryBound_pure _ _ _ _
    | some log =>
        exact (isTotalQueryBound_recheck log).mono
          (SaltedMerkle.length_pairs_le (slotEncoding tag code hcode) rt ans pf log h)

/-- The vector commitment of a Merkle slot is `SaltedMerkle.scheme` with the slot's encoding. -/
theorem merkleSlot_vc (tag : Tag) (d : ℕ) (code : Sym → L) (hcode : Function.Injective code) :
    (merkleSlot (Y := Y) tag d code hcode).vc =
      SaltedMerkle.scheme (slotEncoding tag code hcode) d :=
  rfl

/-- A Merkle slot is perfectly complete against every fixed hash function. -/
theorem merkleSlot_perfectlyComplete (tag : Tag) (d : ℕ) (code : Sym → L)
    (hcode : Function.Injective code) :
    (merkleSlot (Y := Y) tag d code hcode).vc.PerfectlyComplete :=
  SaltedMerkle.perfectlyComplete _ _

/-- A Merkle check makes at most `d + 1` hash queries per checked position: the leaf query and
one node query per level. -/
theorem isTotalQueryBound_merkleSlot_check (tag : Tag) (d : ℕ) (code : Sym → L)
    (hcode : Function.Injective code) (rt : Y) (ans : PartialVec (2 ^ d) Sym)
    (pf : SaltedMerkle.Pf Y Unit d) :
    IsTotalQueryBound ((merkleSlot tag d code hcode).vc.check rt ans pf)
      (ans.dom.card * (d + 1)) :=
  (merkleSlot tag d code hcode).isTotalQueryBound_check rt ans pf

end BCS

end Interactive
