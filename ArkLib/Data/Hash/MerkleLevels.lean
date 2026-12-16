/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans, Quang Dao

Derived-source notice:
Copyright (c) 2026 leanEthereum
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Wambsgans
Modified for ArkLib: namespace `MerkleTree`, universe-polymorphic types, rewritten docstrings.
Source: https://github.com/leanEthereum/leanVM/tree/273ee9794677b73d2051d8882ae478e30afbd937
formal/lean_vm/LeanVM/Protocol/ToArkLib/Merkle.lean
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# Level equations for Merkle trees

This file computes the root and the authentication paths of a binary Merkle tree over `2 ^ k`
leaves, one level at a time, with pure functions on vectors. The hash is split into a leaf hash
`hashLeaf : L → D` and an ordered pair hash `hashPair : D → D → D`. The leaves are hashed by
`hashLeaf`, and each parent is `hashPair` of its two children, left child first. Node `j` of a
level has children `2 * j` and `2 * j + 1` in the level below.

## Main definitions

* `MerkleTree.parents`: the level of `2 ^ k` parents of a level of `2 ^ (k + 1)` nodes.
* `MerkleTree.rootOfLevel`, `MerkleTree.root`: the root above a level of digests, and the root of
  a vector of leaves.
* `MerkleTree.sibling`: the index of the other child of the parent of node `i`.
* `MerkleTree.pathOfLevel`, `MerkleTree.path`: the authentication path of a node or of a leaf,
  as a list of sibling digests with the leaf level first.
* `MerkleTree.nodeOfLevel`: node `i` at height `l` above a level, as a total function that
  returns `default` outside the tree.

## Main statements

* `MerkleTree.getElem_parents`: parent `j` is the hash of nodes `2 * j` and `2 * j + 1`.
* `MerkleTree.nodeOfLevel_zero`, `MerkleTree.nodeOfLevel_succ`: height `0` is the level itself,
  and every node above it is the hash of its two children.
* `MerkleTree.nodeOfLevel_top`: the single node at height `k` is the root.
* `MerkleTree.pathOfLevel_eq`: entry `l` of the path of node `i` is node `sibling (i / 2 ^ l)` at
  height `l`, for `l < k`.

## Implementation notes

VCVio's `InductiveMerkleTree.generateProof` lists the siblings of a leaf from the root down, so on
the perfect skeleton `BinaryTree.Skeleton.perfect k` with leaf `BinaryTree.SkeletonLeafIndex.ofNat
k i`, `MerkleTree.path` is the reverse of that list. The acceptance tests check this order and
compare `MerkleTree.path` with VCVio's `PerfectMerkleTree.authPath`, which uses the same order and
the same `sibling`. This file needs only Mathlib, so it does not import either.

## References

* leanVM, `formal/lean_vm/LeanVM/Protocol/ToArkLib/Merkle.lean` at commit `273ee9794`, the source
  of this file.
* VCVio, `VCVio.CryptoFoundations.MerkleTree.Inductive.Defs`, for `InductiveMerkleTree`.
* VCVio, `VCVio.CryptoFoundations.MerkleTree.Addressed.NatIndexed`, for `PerfectMerkleTree` and
  its `sibling`.
-/

@[expose] public section

namespace MerkleTree

variable {L D : Type*} (hashLeaf : L → D) (hashPair : D → D → D)

/-! ### The tree -/

/-- The parents of a level of `2 ^ (k + 1)` nodes: parent `j` is `hashPair` of nodes `2 * j` and
`2 * j + 1`, left child first. -/
def parents {k : ℕ} (level : Vector D (2 ^ (k + 1))) : Vector D (2 ^ k) :=
  Vector.ofFn fun j ↦
    hashPair (level[2 * j.val]'(by have := j.isLt; rw [Nat.pow_succ]; omega))
      (level[2 * j.val + 1]'(by have := j.isLt; rw [Nat.pow_succ]; omega))

/-- The root above a level of `2 ^ k` digests, obtained by taking `parents` `k` times. -/
def rootOfLevel : (k : ℕ) → Vector D (2 ^ k) → D
  | 0, level => level[0]
  | k + 1, level => rootOfLevel k (parents hashPair level)

/-- The Merkle root of `2 ^ k` leaves: the root above the level of leaf hashes. -/
def root {k : ℕ} (leaves : Vector L (2 ^ k)) : D :=
  rootOfLevel hashPair k (leaves.map hashLeaf)

/-- The index of the node that shares a parent with node `i`: `i + 1` if `i` is even and `i - 1`
if `i` is odd. -/
def sibling (i : ℕ) : ℕ := if i % 2 = 0 then i + 1 else i - 1

/-- The sibling of a node in a level of `2 ^ (k + 1)` nodes lies in the same level. -/
theorem sibling_lt {k i : ℕ} (hi : i < 2 ^ (k + 1)) : sibling i < 2 ^ (k + 1) := by
  unfold sibling; rw [Nat.pow_succ] at *; split <;> omega

/-- The parent of a node in a level of `2 ^ (k + 1)` nodes lies in the level of `2 ^ k` parents. -/
theorem div_two_lt {k i : ℕ} (hi : i < 2 ^ (k + 1)) : i / 2 < 2 ^ k := by
  rw [Nat.pow_succ] at hi; omega

/-- The authentication path of node `i` of a level of `2 ^ k` nodes. For `k = 0` the level has a
single node, which has no sibling, and the path is `[]`. For `k > 0` the path is the sibling of
`i` in this level, followed by the path of its parent `i / 2` in the level of parents. -/
def pathOfLevel : (k : ℕ) → Vector D (2 ^ k) → Fin (2 ^ k) → List D
  | 0, _, _ => []
  | k + 1, level, i =>
    level[sibling i.val]'(sibling_lt i.isLt) ::
      pathOfLevel k (parents hashPair level) ⟨i.val / 2, div_two_lt i.isLt⟩

/-- The authentication path of leaf `i` of `2 ^ k` leaves: the sibling digests from the leaf
level up to the children of the root. -/
def path {k : ℕ} (leaves : Vector L (2 ^ k)) (i : Fin (2 ^ k)) : List D :=
  pathOfLevel hashPair k (leaves.map hashLeaf) i

/-! ### The parents -/

/-- Parent `j` is the hash of nodes `2 * j` and `2 * j + 1` of the level below. -/
@[simp]
theorem getElem_parents {k : ℕ} (level : Vector D (2 ^ (k + 1))) (j : ℕ) (hj : j < 2 ^ k) :
    (parents hashPair level)[j] =
      hashPair (level[2 * j]'(by rw [Nat.pow_succ]; omega))
        (level[2 * j + 1]'(by rw [Nat.pow_succ]; omega)) := by
  simp [parents]

/-! ### The nodes of the tree -/

section Nodes

variable [Inhabited D]

/-- Node `i` at height `l` above a level of `2 ^ k` nodes, where height `0` is the level itself.
The value is `default` when `l > k` or when `i` is not below the number of nodes at height `l`. -/
def nodeOfLevel : ℕ → (k : ℕ) → Vector D (2 ^ k) → ℕ → D
  | 0, k, level, i => if h : i < 2 ^ k then level[i] else default
  | _ + 1, 0, _, _ => default
  | l + 1, k + 1, level, i => nodeOfLevel l k (parents hashPair level) i

/-- At height `0`, node `i` is entry `i` of the level. -/
theorem nodeOfLevel_zero {k : ℕ} (level : Vector D (2 ^ k)) {i : ℕ} (hi : i < 2 ^ k) :
    nodeOfLevel hashPair 0 k level i = level[i] := by
  simp only [nodeOfLevel, hi, ↓reduceDIte]

/-- Node `p` at height `l + 1` is the hash of nodes `2 * p` and `2 * p + 1` at height `l`. -/
theorem nodeOfLevel_succ (l k : ℕ) (level : Vector D (2 ^ k)) (p : ℕ) (hl : l < k)
    (hp : p < 2 ^ (k - (l + 1))) :
    nodeOfLevel hashPair (l + 1) k level p =
      hashPair (nodeOfLevel hashPair l k level (2 * p))
        (nodeOfLevel hashPair l k level (2 * p + 1)) := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    cases l with
    | zero =>
      have hp' : p < 2 ^ k := by simpa using hp
      change nodeOfLevel hashPair 0 k (parents hashPair level) p = _
      rw [nodeOfLevel_zero _ _ hp', getElem_parents,
        nodeOfLevel_zero _ _ (by rw [Nat.pow_succ]; omega),
        nodeOfLevel_zero _ _ (by rw [Nat.pow_succ]; omega)]
    | succ l =>
      exact ih l (parents hashPair level) (by omega) (by simpa using hp)

/-- The single node at height `k` above a level of `2 ^ k` nodes is the root. -/
theorem nodeOfLevel_top (k : ℕ) (level : Vector D (2 ^ k)) :
    nodeOfLevel hashPair k k level 0 = rootOfLevel hashPair k level := by
  induction k with
  | zero => exact nodeOfLevel_zero _ _ (Nat.two_pow_pos 0)
  | succ k ih => exact ih (parents hashPair level)

/-- Entry `l` of the authentication path of node `i` is node `sibling (i / 2 ^ l)` at height `l`:
the path lists the siblings of the ancestors of `i`, one per level, from the bottom. -/
theorem pathOfLevel_eq (k : ℕ) (level : Vector D (2 ^ k)) (i : Fin (2 ^ k)) :
    pathOfLevel hashPair k level i =
      (List.range k).map fun l ↦ nodeOfLevel hashPair l k level (sibling (i.val / 2 ^ l)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pathOfLevel, ih, List.range_succ_eq_map, List.map_cons, List.map_map,
      Nat.pow_zero, Nat.div_one, nodeOfLevel_zero _ _ (sibling_lt i.isLt)]
    refine congrArg _ (List.map_congr_left fun l _ ↦ ?_)
    change nodeOfLevel hashPair l k (parents hashPair level) (sibling (i.val / 2 / 2 ^ l)) =
      nodeOfLevel hashPair l k (parents hashPair level) (sibling (i.val / 2 ^ (l + 1)))
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']

end Nodes

end MerkleTree
