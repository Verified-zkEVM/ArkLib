/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import VCVio.CryptoFoundations.MerkleTree.Inductive.Extractability
public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.Game

/-!
# One authentication path as a pruned batch opening

VCVio states its Merkle extraction bound for pruned batch openings, which select a nonempty set
of leaves and store the root of each unselected subtree. ArkLib's Merkle commitment opens one
leaf at a time and sends its authentication path. This file rewrites such a path as the batch
opening that selects a single leaf.

## Main definitions

* `InductiveMerkleTree.singleLeafOpening` is the batch opening with one selected leaf.

## Main statements

* `InductiveMerkleTree.getPutativeBatchRoot_singleLeafOpening`: the path and the batch opening
  recompute the same root.
* `InductiveMerkleTree.queryCount_singleLeafOpening`: both make one hash query per level.
* `InductiveMerkleTree.get_eq_some_of_extractedOpening_eq`: if the opening extracted from a
  checkpoint equals the claimed one, the extracted leaf is the claimed leaf.

## Implementation notes

A path and a pruned opening store the same siblings. They differ only in their types: a path is
a vector indexed by the leaf, and a pruned opening is a tree indexed by the set of selected
leaves. The definition recurses on the leaf index and uses the head of the path at each node.

## References

* VCVio, `VCVio.CryptoFoundations.MerkleTree.MultiExtractability.MoveBound` (VCVio#1670)

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open BinaryTree OracleComp OracleSpec

namespace InductiveMerkleTree

variable {α : Type}

/-- The selector that selects no leaf. -/
def noLeaf : (s : Skeleton) → LeafData Bool s
  | .leaf => .leaf false
  | .internal l r => .internal (noLeaf l) (noLeaf r)

/-- The empty selector selects nothing. -/
theorem anySelected_noLeaf : (s : Skeleton) → (noLeaf s).anySelected = false
  | .leaf => rfl
  | .internal l r => by
    simp only [noLeaf, LeafData.anySelected, anySelected_noLeaf l, anySelected_noLeaf r,
      Bool.or_self]

/-- The empty family of claimed values. -/
def noValues : (s : Skeleton) → SelectedValues α (noLeaf s)
  | .leaf => ⟨⟩
  | .internal l r => (noValues l, noValues r)

/-- The batch opening that selects the leaf `idx`, claims `value` there, and stores the
siblings in `path` as the roots of the unselected subtrees. -/
def singleLeafOpening : {s : Skeleton} → (idx : SkeletonLeafIndex s) → α →
    List.Vector α idx.depth → BatchOpening α s
  | _, .ofLeaf, value, _ => ⟨.leaf true, value, .leaf⟩
  | .internal _ r, .ofLeft idx, value, path =>
    let inner := singleLeafOpening idx value path.tail
    ⟨.internal inner.selector (noLeaf r), (inner.values, noValues r),
      .pruneRight (anySelected_noLeaf r) path.head inner.proof⟩
  | .internal l _, .ofRight idx, value, path =>
    let inner := singleLeafOpening idx value path.tail
    ⟨.internal (noLeaf l) inner.selector, (noValues l, inner.values),
      .pruneLeft (anySelected_noLeaf l) path.head inner.proof⟩

/-- A path and its batch opening recompute the same root under every hash function. -/
theorem getPutativeBatchRoot_singleLeafOpening (hash : α → α → α) {s : Skeleton}
    (idx : SkeletonLeafIndex s) (value : α) (path : List.Vector α idx.depth) :
    getPutativeBatchRootWithHash hash (singleLeafOpening idx value path).values
        (singleLeafOpening idx value path).proof =
      getPutativeRootWithHash idx value path hash := by
  induction idx with
  | ofLeaf => rfl
  | ofLeft idx ih => exact congrArg (hash · path.head) (ih path.tail)
  | ofRight idx ih => exact congrArg (hash path.head) (ih path.tail)

/-- Checking the batch opening makes one hash query for each level above the leaf. -/
theorem queryCount_singleLeafOpening {s : Skeleton} (idx : SkeletonLeafIndex s) (value : α)
    (path : List.Vector α idx.depth) :
    (singleLeafOpening idx value path).proof.queryCount = idx.depth := by
  induction idx with
  | ofLeaf => rfl
  | ofLeft idx ih => exact congrArg (· + 1) (ih path.tail)
  | ofRight idx ih => exact congrArg (· + 1) (ih path.tail)

/-- Reading the selected leaf off a tree and comparing it with the claimed value determines
the leaf at `idx`. -/
theorem get_eq_some_of_selectedValues_eq {s : Skeleton} (idx : SkeletonLeafIndex s) (value : α)
    (path : List.Vector α idx.depth) (leaves : LeafData (Option α) s)
    (h : selectedValues leaves (singleLeafOpening idx value path).selector =
      (singleLeafOpening idx value path).values.map some) :
    leaves.get idx = some value := by
  induction idx with
  | ofLeaf => cases leaves; exact h
  | ofLeft idx ih => cases leaves; exact ih path.tail _ (congrArg Prod.fst h)
  | ofRight idx ih => cases leaves; exact ih path.tail _ (congrArg Prod.snd h)

variable [DecidableEq α]

/-- If the opening extracted from a checkpoint equals the claimed single-leaf opening, the
extracted tree contains the claimed value at that leaf. -/
theorem get_eq_some_of_extractedOpening_eq {Query Address Cfg : Type} [DecidableEq Address]
    (view : MerkleTreeExtractor.QueryView Query Address α)
    {config : MerkleTreeMultiExtractability.Configuration Cfg Address} {tag : Cfg}
    (checkpoint : MerkleTreeMultiExtractability.Checkpoint Query α config tag)
    (idx : SkeletonLeafIndex (config.skeleton tag)) (value : α) (path : List.Vector α idx.depth)
    (h : checkpoint.extractedOpening view (singleLeafOpening idx value path) =
      (singleLeafOpening idx value path).map some) :
    (checkpoint.extractedTree view).toLeafData.get idx = some value := by
  refine get_eq_some_of_selectedValues_eq idx value path _ ?_
  unfold MerkleTreeMultiExtractability.Checkpoint.extractedOpening BatchOpening.map at h
  injection h with _ hvalues _

/-- With a fixed hash table, VCVio's check of the batch opening and the check of the
authentication path give the same verdict. -/
theorem simulateQ_verifyOpening_singleLeafOpening (table : QueryImpl (spec α) Id)
    {s : Skeleton} (idx : SkeletonLeafIndex s) (value root : α) (path : List.Vector α idx.depth) :
    simulateQ table (MerkleTreeBatchExtractability.verifyOpening unitAddressQueryModel
        (fun _ => ()) root (singleLeafOpening idx value path)) =
      simulateQ table (verifyProof (m := OracleComp (spec α)) idx value root path) := by
  unfold MerkleTreeBatchExtractability.verifyOpening AddressedMerkleTree.verifyBatchProofAddressedM
    verifyProof
  rw [simulateQ_bind, simulateQ_bind, simulateQ_getPutativeRoot,
    AddressedMerkleTree.simulateQ_getPutativeBatchRootAddressedM]
  rw [← getPutativeBatchRoot_singleLeafOpening,
    ← AddressedMerkleTree.getPutativeBatchRootAddressedWithHash_const]
  simp only [simulateQ_spec_query, unitAddressQueryModel]
  rfl

end InductiveMerkleTree
