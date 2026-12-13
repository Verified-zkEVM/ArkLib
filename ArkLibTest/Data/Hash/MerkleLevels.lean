/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Data.Hash.MerkleLevels
import VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed

/-!
# Acceptance tests for the level equations of Merkle trees

This file tests the results of `ArkLib.Data.Hash.MerkleLevels`, ported from leanVM.

The leaves are natural numbers, `leafHash` prints a leaf, and `pairHash` writes the two children in
parentheses, so every digest shows the shape of its subtree. The tests check

* height zero, where the root is the leaf hash and the path is empty;
* left and right siblings at each level of a height-three tree;
* the path order against VCVio's inductive tree: on the perfect skeleton, `MerkleTree.path` is the
  reverse of `InductiveMerkleTree.generateProof` at `SkeletonLeafIndex.ofNat k i`, and it equals
  `PerfectMerkleTree.authPath` with a position-independent node hash. The roots agree as well.

## References

* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/Merkle.lean` at commit `273ee9794`, the source
  of the tested results.
* VCVio, `VCVio.CryptoFoundations.MerkleTree.Inductive.Defs`, for `InductiveMerkleTree`.
* VCVio, `VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed`, for `PerfectMerkleTree`.
-/

namespace MerkleLevelsTest

open MerkleTree BinaryTree InductiveMerkleTree

/-- A leaf hash that prints the leaf. -/
def leafHash (n : ℕ) : String := toString n

/-- An ordered pair hash that keeps the shape of the subtree visible. -/
def pairHash (a b : String) : String := "(" ++ a ++ " " ++ b ++ ")"

/-- The leaves `0, 1, …, 2 ^ k - 1`. -/
def leaves (k : ℕ) : Vector ℕ (2 ^ k) := Vector.ofFn (·.val)

/-! ### Height zero -/

/-- info: "0" -/
#guard_msgs in
#eval root leafHash pairHash (leaves 0)

/-- info: [] -/
#guard_msgs in
#eval path leafHash pairHash (leaves 0) 0

/-! ### Roots and siblings -/

/-- info: "(((0 1) (2 3)) ((4 5) (6 7)))" -/
#guard_msgs in
#eval root leafHash pairHash (leaves 3)

/-- info: true -/
#guard_msgs in
#eval sibling 4 = 5 && sibling 5 = 4 && sibling 0 = 1

-- Leaf `2` is a left child and its parent `1` is a right child.
/-- info: ["3", "(0 1)", "((4 5) (6 7))"] -/
#guard_msgs in
#eval path leafHash pairHash (leaves 3) 2

-- Leaf `5` is a right child and its parent `2` is a left child.
/-- info: ["4", "(6 7)", "((0 1) (2 3))"] -/
#guard_msgs in
#eval path leafHash pairHash (leaves 3) 5

-- Node `2` at height `1` and node `1` at height `2` lie above leaves `4` and `5`.
/-- info: ["(4 5)", "((4 5) (6 7))"] -/
#guard_msgs in
#eval [nodeOfLevel pairHash 1 3 ((leaves 3).map leafHash) 2,
  nodeOfLevel pairHash 2 3 ((leaves 3).map leafHash) 1]

-- Height `1` has four nodes and height `4` lies above the root, so both give `default`.
/-- info: ["", ""] -/
#guard_msgs in
#eval [nodeOfLevel pairHash 1 3 ((leaves 3).map leafHash) 4,
  nodeOfLevel pairHash 4 3 ((leaves 3).map leafHash) 0]

/-! ### Comparison with VCVio's inductive tree -/

/-- The leaf function of the comparison: the hashed leaf `j`, and the empty digest past the end. -/
def leafAt (k j : ℕ) : String := ((leaves k).map leafHash).toList.getD j default

/-- VCVio's full tree over the hashed leaves of height `k`. -/
def inductiveTree (k : ℕ) : FullData String (Skeleton.perfect k) :=
  buildMerkleTreeWithHash (PerfectMerkleTree.leafData (leafAt k) k 0) pairHash

/-- VCVio's proof for leaf `i`, read from the leaf level up. -/
def inductivePath (k i : ℕ) : List String :=
  (generateProof (inductiveTree k) (SkeletonLeafIndex.ofNat k i)).toList.reverse

/-- info: ["2", "(0 1)", "((4 5) (6 7))"] -/
#guard_msgs in
#eval (generateProof (inductiveTree 3) (SkeletonLeafIndex.ofNat 3 3)).toList.reverse

/-- info: true -/
#guard_msgs in
#eval (List.range 6).all fun k ↦
  root leafHash pairHash (leaves k) = (inductiveTree k).getRootValue

/-- info: true -/
#guard_msgs in
#eval (List.range 6).all fun k ↦
  root leafHash pairHash (leaves k) =
    PerfectMerkleTree.merkleRoot (leafAt k) (fun _ _ ↦ pairHash) k 0

/-- info: true -/
#guard_msgs in
#eval (List.range 6).all fun k ↦ (List.finRange (2 ^ k)).all fun i ↦
  path leafHash pairHash (leaves k) i = inductivePath k i.val

/-- info: true -/
#guard_msgs in
#eval (List.range 6).all fun k ↦ (List.finRange (2 ^ k)).all fun i ↦
  path leafHash pairHash (leaves k) i =
    PerfectMerkleTree.authPath (leafAt k) (fun _ _ ↦ pairHash) i.val k

/-! ### The level equations on a height-three tree -/

example (level : Vector String (2 ^ 3)) :
    nodeOfLevel pairHash 3 3 level 0 = rootOfLevel pairHash 3 level :=
  nodeOfLevel_top pairHash 3 level

example (level : Vector String (2 ^ 3)) :
    nodeOfLevel pairHash 2 3 level 1 =
      pairHash (nodeOfLevel pairHash 1 3 level 2) (nodeOfLevel pairHash 1 3 level 3) :=
  nodeOfLevel_succ pairHash 1 3 level 1 (by decide) (by decide)

example (level : Vector String (2 ^ 3)) (i : Fin (2 ^ 3)) :
    pathOfLevel pairHash 3 level i =
      [nodeOfLevel pairHash 0 3 level (sibling (i.val / 2 ^ 0)),
        nodeOfLevel pairHash 1 3 level (sibling (i.val / 2 ^ 1)),
        nodeOfLevel pairHash 2 3 level (sibling (i.val / 2 ^ 2))] := by
  rw [pathOfLevel_eq]
  rfl

end MerkleLevelsTest
