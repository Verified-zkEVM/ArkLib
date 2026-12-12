/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Commitments.FunctionalCommitment.MerkleBinding
import VCVio.OracleComp.RunIO

/-!
# Merkle birthday bound checks

These checks instantiate `FunctionalCommitment.Merkle.fixedClaimBindingAdvantage_le_birthday` at a
concrete adversary against the depth-one Merkle tree over `Bool`.

The adversary claims both `false` and `true` at the left leaf, with the root `false`. Both proofs
are the authentication path `[false]`, which it returns without a hash query. The left opening of
`x` accepts when `H (x, false) = false`. Both openings accept exactly when
`H (false, false) = false` and `H (true, false) = false`. That holds for 4 of the 16 hash tables
`Bool × Bool → Bool`. The true success probability is therefore `1 / 4`, which these checks do not
prove. Since the adversary makes no hash query, the bound has `b = 0` and `q = 0 + 2 * 1 = 2`, and
it evaluates to `(2).choose 2 / 2 = 1 / 2`.

A variant adversary runs one hash query in the terminal action of its first opening prover. The
query bound must count that query. The bound holds with `b = 1`, and the query bound with `b = 0`
is false.

A kernel check shows that the plain game with the constant hash `false` ends in a win. The
executable check runs the plain game with two fixed hash tables and prints the outcome.
-/

open OracleComp OracleSpec Interactive Interaction FunctionalCommitment BinaryTree
  InductiveMerkleTree

namespace FunctionalCommitmentMerkleBindingTest

/-- The depth-one tree shape with two leaves. -/
private abbrev s : Skeleton := .internal .leaf .leaf

private abbrev merkle := Merkle.functionalCommitment Bool s

/-- The left leaf of `s`. -/
private def left : SkeletonLeafIndex s := .ofLeft .ofLeaf

/-- The authentication path of the left leaf: its right sibling `false`. -/
private def path : List.Vector Bool left.depth := ⟨[false], rfl⟩

/-- The plain adversary: root `false`, and the claims `false` and `true` at the left leaf, both
with the path `[false]`. -/
private def plain : PlainAdversary (spec Bool) PUnit Bool (I := Merkle.leafInterface Bool s)
    (fun idx => List.Vector Bool idx.depth) 2 :=
  fun _ => pure (false, ![⟨left, false, path⟩, ⟨left, true, path⟩])

/-- The fixed-claim adversary whose opening provers send the proofs of `plain`. -/
private def forgery : merkle.FixedClaimAdversary 2 := ofPlainAdversary plain

/-- The adversary makes no hash query. -/
private theorem forgery_queryBound :
    IsQueryBoundP (toPlainAdversary forgery ⟨⟩) (fun t => t.isRight = true) 0 := by
  rw [forgery, toPlainAdversary_ofPlainAdversary]
  exact isQueryBoundP_pure _ _ _

/-- The birthday bound at `b = 0`, `L = 2` and depth one: `(0 + 2 * 1).choose 2 / 2 = 1 / 2`. The
true advantage is `1 / 4`. -/
example : merkle.fixedClaimBindingAdvantage (pure ∅) (spec Bool).randomOracle
      (ChallengeSampler.uniform merkle) 2 forgery ≤ 1 / 2 := by
  refine (Merkle.fixedClaimBindingAdvantage_le_birthday Bool s 2 0 _ forgery
    forgery_queryBound).trans_eq ?_
  simp

/-- The plain game against `plain` with the constant hash `false`. The handler answers coin
queries with `0`. The game makes no coin query. -/
private def constFalseOutcome : BindingOutcome (Merkle.leafInterface Bool s) 2 :=
  simulateQ (⟨fun | .inl n => (0 : Fin (n + 1)) | .inr _ => false⟩ :
      QueryImpl (unifSpec + spec Bool) Id)
    (plainFixedClaimBindingGame (pure ⟨⟩) (Merkle.check Bool s) 2 plain)

/-- With the constant hash `false`, `plain` wins: both openings accept, and no leaf data gives
the left leaf both values `false` and `true`. -/
example : constFalseOutcome.Wins := by
  refine ⟨rfl, ?_⟩
  rintro ⟨d, h⟩
  have h0 : d.get left = false := h 0
  have h1 : d.get left = true := h 1
  exact Bool.false_ne_true (h0.symm.trans h1)

/-! ### A hash query in a terminal action -/

/-- A hash query of `(false, false)` whose answer is discarded. -/
private def hashCall : OracleComp (unifSpec + spec Bool) PUnit :=
  liftM ((unifSpec + spec Bool).query (Sum.inr (false, false))) >>= fun _ => pure ⟨⟩

/-- The prover that sends `path` and then makes one hash query in its terminal action. -/
private def queryingProver :
    ProverStrategy (unifSpec + spec Bool) (oneMessageProtocolSpec (List.Vector Bool left.depth))
      (fun _ => PUnit) :=
  (pure ⟨path, hashCall⟩ :
    OracleComp (unifSpec + spec Bool) ((_ : List.Vector Bool left.depth) ×
      OracleComp (unifSpec + spec Bool) PUnit))

/-- The adversary of `forgery`, except that the first opening prover makes one hash query after
it sends its proof. -/
private def queryingForgery : merkle.FixedClaimAdversary 2 := fun _ =>
  pure (false, ![⟨left, false, queryingProver⟩, ⟨left, true, oneMessageProver (pure path)⟩])

/-- The plain adversary of `queryingForgery` runs the terminal hash query and returns the proofs. -/
private theorem toPlainAdversary_queryingForgery :
    toPlainAdversary queryingForgery ⟨⟩ =
      hashCall >>= fun _ => pure (false, ![⟨left, false, path⟩, ⟨left, true, path⟩]) := by
  have hproof : oneMessageProof queryingProver = hashCall >>= fun _ => pure path := by
    rfl
  simp only [toPlainAdversary, queryingForgery, LawfulMonad.pure_bind, piMOfFn, bind_assoc,
    Matrix.cons_val_zero, hproof]
  refine bind_congr (m := OracleComp (unifSpec + spec Bool)) fun _ => ?_
  erw [oneMessageProof_oneMessageProver, LawfulMonad.pure_bind]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- The terminal hash query counts: the plain adversary makes one hash query. -/
private theorem queryingForgery_queryBound :
    IsQueryBoundP (toPlainAdversary queryingForgery ⟨⟩) (fun t => t.isRight = true) 1 := by
  rw [toPlainAdversary_queryingForgery, hashCall, bind_assoc]
  exact (isQueryBoundP_query_bind_iff _ _ _ _).2 ⟨Or.inr Nat.one_pos, fun _ => trivial⟩

/-- A bound of zero hash queries is false for `queryingForgery`. -/
example : ¬ IsQueryBoundP (toPlainAdversary queryingForgery ⟨⟩) (fun t => t.isRight = true) 0 := by
  rw [toPlainAdversary_queryingForgery, hashCall, bind_assoc, isQueryBoundP_query_bind_iff]
  simp

/-- The birthday bound at `b = 1`: `(1 + 2 * 1).choose 2 / 2 = 3 / 2`. -/
example : merkle.fixedClaimBindingAdvantage (pure ∅) (spec Bool).randomOracle
      (ChallengeSampler.uniform merkle) 2 queryingForgery ≤ 3 / 2 := by
  refine (Merkle.fixedClaimBindingAdvantage_le_birthday Bool s 2 1 _ queryingForgery
    queryingForgery_queryBound).trans_eq ?_
  simp

/-! ### Running the plain game -/

/-- Run the plain fixed-claim game against `plain` with the fixed hash table `H`, and return the
claimed values and whether both openings were accepted. -/
private def runPlain (H : QueryImpl (spec Bool) Id) : ProbComp (List Bool × Bool) :=
  (fun o => ([(o.claims 0).2, (o.claims 1).2], o.accepted)) <$>
    simulateQ (unifFwdAnswerImpl H)
      (plainFixedClaimBindingGame (pure ⟨⟩) (Merkle.check Bool s) 2 plain)

-- The constant hash `false` accepts both openings. The claims `false` and `true` at the same leaf
-- are then a win. The hash `H (l, r) = l && !r` sends `(true, false)` to `true` and rejects.
/-- info: [([false, true], true), ([false, true], false)] -/
#guard_msgs in
#eval do
  let constFalse ← OracleComp.runIO (runPlain ⟨fun _ => false⟩)
  let asymmetric ← OracleComp.runIO (runPlain ⟨fun x => x.1 && !x.2⟩)
  return [constFalse, asymmetric]

end FunctionalCommitmentMerkleBindingTest
