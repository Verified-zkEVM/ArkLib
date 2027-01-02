/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: cgmello
-/

import ArkLib.Commitments.FunctionalCommitment.MerkleKeyed
import VCVio.OracleComp.RunIO

/-!
# Keyed Merkle binding checks

These checks use the depth-one Merkle tree over `ℕ` with two leaves and a single key.

The pairing hash `Nat.pair` is injective, so no adversary finds a collision and the keyed
collision-resistance advantage is `0`. `FunctionalCommitment.KeyedMerkle.functionBinding` then
gives function binding with error `0` against every joint adversary. Under this hash the verifier
accepts the honest opening of the left leaf and rejects a different value with the same path.

The sum hash `(l, r) ↦ l + r` has collisions. An adversary claims both `1` and `2` at the left
leaf, with the paths `[2]` and `[1]`, under the root `3`. Both openings accept, so it wins the
plain game. The executable check runs `FunctionalCommitment.KeyedMerkle.reduction` on it, and the
reduction returns the collision `(1, 2)`, `(2, 1)`. On claims that agree, the search finds
nothing.
-/

open OracleComp OracleSpec Interactive Interaction FunctionalCommitment BinaryTree
  InductiveMerkleTree CollisionResistance

namespace FunctionalCommitmentMerkleKeyedTest

/-- The depth-one tree shape with two leaves. -/
private abbrev s : Skeleton := .internal .leaf .leaf

/-- The left leaf of `s`. -/
private def left : SkeletonLeafIndex s := .ofLeft .ofLeaf

/-- The right leaf of `s`. -/
private def right : SkeletonLeafIndex s := .ofRight .ofLeaf

/-- The pairing hash with a single key. It is injective. -/
private def pairHash : KeyedHashFamily Unit (ℕ × ℕ) ℕ := ⟨pure (), fun _ x => Nat.pair x.1 x.2⟩

/-- The sum hash with a single key. The inputs `(1, 2)` and `(2, 1)` collide. -/
private def sumHash : KeyedHashFamily Unit (ℕ × ℕ) ℕ := ⟨pure (), fun _ x => x.1 + x.2⟩

/-! ### An injective hash -/

/-- No adversary finds a collision for the injective pairing hash. -/
private theorem keyedCRAdvantage_pairHash (B : KeyedCRAdversary Unit (ℕ × ℕ)) :
    keyedCRAdvantage pairHash B = 0 := by
  rw [keyedCRAdvantage]
  by_contra hne
  have hmem := (mem_support_iff_evalDist_singleton_pos (keyedCRExperiment pairHash B) true).2
    (pos_iff_ne_zero.2 hne)
  simp [keyedCRExperiment, pairHash, Nat.pair_eq_pair, Prod.ext_iff] at hmem

/-- Under the pairing hash, every joint adversary against the keyed Merkle commitment has
function binding advantage `0`. -/
example {σ : Type} (init : ProbComp σ) (impl : QueryImpl emptySpec0 (StateT σ ProbComp))
    (chal : (KeyedMerkle.functionalCommitment pairHash s).ChallengeSampler) (L : ℕ) :
    (KeyedMerkle.functionalCommitment pairHash s).FunctionBinding init impl chal L Set.univ 0 :=
  KeyedMerkle.functionBinding pairHash s init impl chal L Set.univ Set.univ 0
    (fun B _ => (keyedCRAdvantage_pairHash B).le) fun _ _ => Set.mem_univ _

/-- The honest root of the leaves `1` and `2` under the pairing hash. -/
private def pairRoot : ℕ := Nat.pair 1 2

/-- The verifier accepts the honest opening `1` of the left leaf, with the path `[2]`. -/
example : getPutativeRootWithHash left 1 ⟨[2], rfl⟩ (KeyedMerkle.hashFn pairHash ()) =
    pairRoot := by
  decide

/-- The verifier rejects the value `3` at the left leaf with the same path. -/
example : getPutativeRootWithHash left 3 ⟨[2], rfl⟩ (KeyedMerkle.hashFn pairHash ()) ≠
    pairRoot := by
  decide

/-! ### A hash with collisions -/

/-- The plain adversary: root `3`, and the claims `1` and `2` at the left leaf, with the paths
`[2]` and `[1]`. -/
private def plain : PlainAdversary emptySpec0 Unit ℕ (I := Merkle.leafInterface ℕ s)
    (fun idx => List.Vector ℕ idx.depth) 2 :=
  fun _ => pure (3, ![⟨left, (1 : ℕ), ⟨[2], rfl⟩⟩, ⟨left, (2 : ℕ), ⟨[1], rfl⟩⟩])

-- The reduction finds the collision `(1, 2)`, `(2, 1)` of the sum hash.
/-- info: ((1, 2), 2, 1) -/
#guard_msgs in
#eval OracleComp.runIO (KeyedMerkle.reduction sumHash s plain ())

-- Two claims at different leaves, or two equal claims, give no collision.
/-- info: [none, none] -/
#guard_msgs in
#eval [KeyedMerkle.findPairCollision s (KeyedMerkle.hashFn sumHash ())
    ![⟨left, 1, ⟨[2], rfl⟩⟩, ⟨right, 2, ⟨[1], rfl⟩⟩],
  KeyedMerkle.findPairCollision s (KeyedMerkle.hashFn sumHash ())
    ![⟨left, 1, ⟨[2], rfl⟩⟩, ⟨left, 1, ⟨[2], rfl⟩⟩]]

end FunctionalCommitmentMerkleKeyedTest
