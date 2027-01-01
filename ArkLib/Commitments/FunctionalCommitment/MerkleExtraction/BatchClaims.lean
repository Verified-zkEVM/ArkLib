/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.MerkleExtraction.SingleLeafOpening
public import ArkLib.Commitments.FunctionalCommitment.MerkleExtraction.VerificationCount
public import ArkLib.Commitments.FunctionalCommitment.Batch

/-!
# Batches of Merkle openings

ArkLib's batch verifier checks the authentication paths of a batch one after the other and stops
at the first path that it rejects. VCVio's multi-opening game receives a list of claims and
attaches a verdict to each. This file translates a batch into such a list. It shows that the two
verifiers agree under every fixed hash table, and that a query bound for ArkLib's verifier also
bounds the total length of the paths, which is what VCVio charges.

## Main definitions

* `FunctionalCommitment.Merkle.batchOpenings` lists the openings of a batch, one leaf each.
* `FunctionalCommitment.Merkle.acceptedUnder` is the verdict on one opening under a fixed hash
  table.

## Main statements

* `FunctionalCommitment.Merkle.simulateQ_decision`: under a fixed hash table, the batch verifier
  accepts exactly when it accepts every path.
* `FunctionalCommitment.Merkle.returnsAfterAtLeast_decision`: for suitable hash answers, the batch
  verifier makes at least as many queries as its paths have levels in total. A bound on its queries
  therefore also bounds the total length of the paths.
* `FunctionalCommitment.Merkle.exists_opening_of_answer_ne`: if the claimed answers differ from the
  answers of the data decoded from some leaves, then one path of the batch opens a different leaf.

## Implementation notes

The third statement turns an event about data into an event about leaves. Online extraction for
functional commitments compares the claimed answers with the extracted data, while VCVio compares
the opened leaves with the extracted tree. The field `LeafEncoding.answer_decode` connects the two.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* VCVio, `VCVio.CryptoFoundations.MerkleTree.MultiExtractability.Game` (VCVio#1670)

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open BinaryTree OracleComp OracleSpec InductiveMerkleTree Interactive Interaction

namespace FunctionalCommitment.Merkle

variable {α Data : Type} {I : OracleInterface Data} {s : Skeleton} [DecidableEq α]
  (enc : LeafEncoding I α s)

/-- The single-leaf openings in a batch, in the order of the queries. -/
def batchOpenings : (queries : List I.Query) → I.batch.spec queries →
    Transcript (Batch.protocol (encodedCommitment enc) queries) → List (BatchOpening α s)
  | [], _, _ => []
  | q :: rest, answers, tr =>
    singleLeafOpening (enc.position q) (enc.encode q (answers 0)) tr.1 ::
      batchOpenings rest (fun i => answers i.succ) tr.2

/-- Whether an opening verifies against `root` when all hashes come from `table`. -/
def acceptedUnder (table : QueryImpl (InductiveMerkleTree.spec α) Id) (root : α)
    (opening : BatchOpening α s) : Bool :=
  simulateQ table (MerkleTreeBatchExtractability.verifyOpening unitAddressQueryModel
    (fun _ => ()) root opening)

/-- The checks that `Batch.verifier` runs on a transcript of the batch. -/
private abbrev batchRun (root : α) (queries : List I.Query) (answers : I.batch.spec queries)
    (tr : Transcript (Batch.protocol (encodedCommitment enc) queries)) :
    OracleComp (InductiveMerkleTree.spec α) (Option PUnit) :=
  ((Batch.verifier (encodedCommitment enc) ⟨⟩ root queries answers).verify ⟨⟩ tr).run

/-- The batch verifier checks the first path, and continues only if it is valid. -/
private theorem batchRun_cons (root : α) (q : I.Query) (rest : List I.Query)
    (answers : I.batch.spec (q :: rest))
    (tr : Transcript (Batch.protocol (encodedCommitment enc) (q :: rest))) :
    batchRun enc root (q :: rest) answers tr =
      (encodedCheck enc ⟨⟩ root q (answers 0) tr.1 >>= fun ok =>
        if ok then batchRun enc root rest (fun i => answers i.succ) tr.2 else pure none) := by
  refine (OptionT.run_bind _).trans ?_
  change ((fun ok => if ok then some PUnit.unit else none) <$>
    encodedCheck enc ⟨⟩ root q (answers 0) tr.1) >>= _ = _
  rw [bind_map_left]
  refine bind_congr fun ok => ?_
  cases ok <;> rfl

private theorem simulateQ_batchRun (table : QueryImpl (InductiveMerkleTree.spec α) Id) (root : α)
    (queries : List I.Query) (answers : I.batch.spec queries)
    (tr : Transcript (Batch.protocol (encodedCommitment enc) queries)) :
    Option.isSome (α := PUnit) (simulateQ table (batchRun enc root queries answers tr)) =
      (batchOpenings enc queries answers tr).all (acceptedUnder table root) := by
  induction queries with
  | nil => rfl
  | cons q rest ih =>
    rw [batchRun_cons, simulateQ_bind]
    have head : acceptedUnder table root
        (singleLeafOpening (enc.position q) (enc.encode q (answers 0)) tr.1) =
          simulateQ table (encodedCheck enc ⟨⟩ root q (answers 0) tr.1) :=
      simulateQ_verifyOpening_singleLeafOpening table _ _ _ _
    change _ = (acceptedUnder table root _ && (batchOpenings enc rest _ tr.2).all _)
    rw [← ih, head]
    have step (ok : Bool) : Option.isSome (α := PUnit) (simulateQ table
        (if ok then batchRun enc root rest (fun i => answers i.succ) tr.2 else pure none)) =
          (ok && Option.isSome (α := PUnit)
            (simulateQ table (batchRun enc root rest (fun i => answers i.succ) tr.2))) := by
      cases ok <;> rfl
    exact step _

/-- Under a fixed hash table a batch is accepted exactly when each of its paths is. -/
theorem simulateQ_decision (table : QueryImpl (InductiveMerkleTree.spec α) Id) (root : α)
    (opening : JointBinding.Opening (encodedCommitment enc).sequentialBatch) :
    simulateQ (unifFwdAnswerImpl table)
        (JointBinding.decision (encodedCommitment enc).sequentialBatch ⟨⟩ root opening) =
      pure ((batchOpenings enc opening.1.1 opening.1.2 opening.2).all
        (acceptedUnder table root)) := by
  change simulateQ _ (Option.isSome <$> liftComp (batchRun enc root opening.1.1 opening.1.2
    opening.2) (unifSpec + InductiveMerkleTree.spec α)) = _
  rw [simulateQ_map, simulateQ_unifFwdAnswerImpl_liftComp, LawfulApplicative.map_pure]
  exact congrArg pure (simulateQ_batchRun enc table root _ _ _)

private theorem returnsAfterAtLeast_batchRun (root : α) (queries : List I.Query)
    (answers : I.batch.spec queries)
    (tr : Transcript (Batch.protocol (encodedCommitment enc) queries)) :
    ∃ verdict, ReturnsAfterAtLeast (publicQuerySelector (fun _ => True))
      (liftComp (batchRun enc root queries answers tr)
        (unifSpec + InductiveMerkleTree.spec α)) verdict
      ((batchOpenings enc queries answers tr).map fun o => o.proof.queryCount).sum := by
  cases s with
  | leaf =>
    have empty : ((batchOpenings enc queries answers tr).map fun o => o.proof.queryCount).sum =
        0 := by
      induction queries with
      | nil => rfl
      | cons q rest ih =>
        refine (congrArg₂ (· + ·) (queryCount_singleLeafOpening (enc.position q) _ tr.1)
          (ih (fun i => answers i.succ) tr.2)).trans ?_
        cases enc.position q
        rfl
    rw [empty]
    have : ∀ t, Nonempty ((unifSpec + InductiveMerkleTree.spec α) t) := by
      rintro (n | t)
      · exact ⟨(0 : Fin (n + 1))⟩
      · exact ⟨root⟩
    exact exists_returnsAfterAtLeast_zero _
  | internal l r =>
    refine ⟨some ⟨⟩, ?_⟩
    induction queries with
    | nil => exact returnsAfterAtLeast_pure _
    | cons q rest ih =>
      rw [batchRun_cons, liftComp_bind]
      refine ReturnsAfterAtLeast.bind (x := true) (m := (singleLeafOpening (enc.position q)
        (enc.encode q (answers 0)) tr.1).proof.queryCount) ?_ (ih (fun i => answers i.succ) tr.2)
      rw [queryCount_singleLeafOpening]
      exact returnsAfterAtLeast_verifyProof (enc.position q) _ root tr.1

/-- For suitable hash answers, the decision on a batch comes after at least as many queries as its
authentication paths have levels in total. -/
theorem returnsAfterAtLeast_decision (root : α)
    (opening : JointBinding.Opening (encodedCommitment enc).sequentialBatch) :
    ∃ verdict, ReturnsAfterAtLeast (publicQuerySelector (fun _ => True))
      (JointBinding.decision (encodedCommitment enc).sequentialBatch ⟨⟩ root opening) verdict
      ((batchOpenings enc opening.1.1 opening.1.2 opening.2).map
        fun o => o.proof.queryCount).sum := by
  obtain ⟨verdict, h⟩ := returnsAfterAtLeast_batchRun enc root opening.1.1 opening.1.2 opening.2
  exact ⟨verdict.isSome, h.map _⟩

/-- If all paths of a batch verify and the data decoded from a tree of leaves gives some other
answer, then one of the paths opens a leaf that differs from the tree. -/
theorem exists_opening_of_answer_ne (leaves : LeafData α s) (queries : List I.Query)
    (answers : I.batch.spec queries)
    (tr : Transcript (Batch.protocol (encodedCommitment enc) queries))
    (wrong : answers ≠ I.batch.answer (enc.decode leaves) queries) :
    ∃ (idx : SkeletonLeafIndex s) (value : α) (path : List.Vector α idx.depth),
      singleLeafOpening idx value path ∈ batchOpenings enc queries answers tr ∧
        leaves.get idx ≠ value := by
  induction queries with
  | nil => exact absurd (funext fun i => i.elim0) wrong
  | cons q rest ih =>
    by_cases head : leaves.get (enc.position q) = enc.encode q (answers 0)
    · have tail : (fun i : Fin rest.length => answers i.succ) ≠
          I.batch.answer (enc.decode leaves) rest := by
        intro h
        refine wrong (funext fun i => ?_)
        refine Fin.cases ?_ (fun i => ?_) i
        · exact (enc.answer_decode leaves q _ head).symm
        · exact congrFun h i
      obtain ⟨idx, value, path, hmem, hne⟩ := ih _ tr.2 tail
      exact ⟨idx, value, path, List.mem_cons_of_mem _ hmem, hne⟩
    · exact ⟨_, _, tr.1, List.mem_cons_self, head⟩

end FunctionalCommitment.Merkle
