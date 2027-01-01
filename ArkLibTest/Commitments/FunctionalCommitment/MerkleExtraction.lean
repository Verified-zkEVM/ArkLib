/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Commitments.FunctionalCommitment.MerkleExtraction
import ToMathlib.Data.IndexedBinaryTree.Perfect

/-!
# Running the Merkle online extractor

The first tests run the extractor on logs of a toy hash and compare its output with the committed
data. The toy hash `l + 2 * r + 1` on `ℕ` is not collision resistant, but the inputs below do not
collide. The other tests evaluate the extraction error and check that the theorem applies to raw
leaves. `ArkLibTest/Interactive/BCS/Merkle.lean` applies it to encoded data, through the security
theorems of the BCS compiler.

## Main definitions

* `commitLog` commits to a word and returns the root with the hash log.
* `extracted` runs the extractor on the first entries of that log.

## Implementation notes

The commitment hashes the two lower nodes first and the root last. If the last entry of the log is
missing, no leaf is determined. If the first is missing, only the left half of the word is lost.

Parts of this file were produced with Claude (Anthropic).
-/

open BinaryTree OracleComp OracleSpec FunctionalCommitment FunctionalCommitment.Merkle
open scoped ENNReal

namespace MerkleExtractionTest

/-- A perfect tree with four leaves. -/
abbrev shape : Skeleton := .perfect 2

/-- Store bit `b` as the leaf `b.toNat + 1`. The leaf `0` encodes no bit and decodes to `false`. -/
def encoding : LeafEncoding (OracleInterface.instFunction (α := Fin 4) (β := Bool)) ℕ shape :=
  LeafEncoding.function (SkeletonLeafIndex.perfectEquiv 2) (fun b => b.toNat + 1) (· == 2)
    (by rintro (_ | _) <;> rfl)

/-- Answer hash queries by the toy hash and record them. Coins are zero. -/
def toyHash : QueryImpl (unifSpec + InductiveMerkleTree.spec ℕ)
    (StateM (InductiveMerkleTree.spec ℕ).QueryLog) := ⟨fun
  | .inl n => pure (0 : Fin (n + 1))
  | .inr q => do
    let digest : ℕ := q.1 + 2 * q.2 + 1
    modify (· ++ [⟨q, digest⟩])
    pure digest⟩

/-- The root and the hash log of an honest commitment. -/
def commitLog (word : Fin 4 → Bool) : ℕ × (InductiveMerkleTree.spec ℕ).QueryLog :=
  let ((root, _), log) := (simulateQ toyHash ((encodedCommitment encoding).commit ⟨⟩ word)).run []
  (root, log)

/-- Extract the word after the first `start` log entries have been dropped and the next `count`
kept. -/
def extracted (word : Fin 4 → Bool) (fill start count : ℕ) : List Bool :=
  let (root, log) := commitLog word
  List.ofFn ((onlineExtractor encoding fill).extract ⟨⟩ root ((log.drop start).take count))

/-- An honest commitment makes one hash query per internal node. -/
example : (commitLog ![true, false, false, true]).2.length = 3 := rfl

-- From the full log the extractor recovers the word.
/-- info: [[true, false, false, true], [false, true, true, true]] -/
#guard_msgs in
#eval [extracted ![true, false, false, true] 0 0 3, extracted ![false, true, true, true] 0 0 3]

-- Without the root query all leaves take the value `fill`, which is `2` or `0` here.
/-- info: [[true, true, true, true], [false, false, false, false]] -/
#guard_msgs in
#eval [extracted ![true, false, false, true] 2 0 2, extracted ![true, false, false, true] 0 0 2]

-- Without the query for one lower node only the two leaves below it are lost.
/-- info: [true, true, false, true] -/
#guard_msgs in
#eval extracted ![true, false, false, true] 2 1 2

/-- With 10 adversary queries, 4 verifier queries, one commitment to four leaves and 256 digests,
the error is `(45 + 7 * 14) / 256`. -/
example : onlineExtractionError (Fin 256) 4 10 4 1 = 143 / 256 := by
  simp [onlineExtractionError, Nat.choose]

/-- Without a commitment only the collision term is left. -/
example (q V : ℕ) : onlineExtractionError (Fin 256) 4 q V 0 = (q.choose 2 : ℕ) / 256 := by
  simp [onlineExtractionError]

/-- The theorem applies to the leaf commitment of `Merkle.functionalCommitment`. -/
example (chal : (functionalCommitment (Fin 256) shape).sequentialBatch.ChallengeSampler) :
    (functionalCommitment (Fin 256) shape).sequentialBatch.OnlineExtractability (pure ∅)
      (InductiveMerkleTree.spec (Fin 256)).randomOracle chal (onlineExtractor (.raw _ shape) 0)
      (onlineExtractionError (Fin 256) shape.leafCount) :=
  onlineExtractability_functionalCommitment 0 chal

/-- `ReturnsAfterAtLeast` is about outputs that the program can return: `pure false` never returns
`true`, even if no query counts. -/
example : ¬ ReturnsAfterAtLeast (spec := unifSpec) (fun _ => False) (pure false) true 0 := by
  rintro ⟨_, returned, _⟩
  exact Bool.false_ne_true returned

end MerkleExtractionTest
