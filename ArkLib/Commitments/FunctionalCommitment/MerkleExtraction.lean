/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.MerkleExtraction.BatchClaims
public import ArkLib.Commitments.FunctionalCommitment.MerkleExtraction.FixedTable
public import ArkLib.Commitments.FunctionalCommitment.MerkleExtraction.MoveGame

/-!
# Online extraction for Merkle commitments

When an adversary publishes a Merkle root, an extractor reads the tree below the root off the hash
queries made so far. This file proves a guarantee for batches of openings in the lazy random oracle
model. Except with small probability, every accepted opening agrees with the data extracted at
publication, and extraction from the adversary's final log still gives the same data. The adversary
may publish several roots, choose them adaptively and open any number of positions of each.

The adversary need not know a whole tree, or any tree at all, below a root that it publishes. The
tree in the log may be incomplete, and the extractor gives each missing leaf the default value
`fill`. The guarantee then says that the adversary cannot open a missing leaf to an answer that
differs from the one obtained by decoding the tree after its missing leaves are filled, except with
the same small probability.

For `q` hash queries of the adversary, `V` hash queries of the verifier, `c` commitments, trees with
`ℓ` leaves and digests in `α`, the probability that an accepted answer differs from the data
extracted at publication, or that the extracted data changes after publication, is at most

`(q.choose 2 + min (c * (2 * ℓ - 1)) (2 * q + c) * (q + V)) / |α|`.

The first term bounds hash collisions among the adversary's queries. The second bounds the
probability that a later hash output hits one of the labels in the extracted trees. There are at
most `c * (2 * ℓ - 1)` nodes in the trees and at most `2 * q + c` labels in the log and the roots.

## Main definitions

* `FunctionalCommitment.Merkle.onlineExtractor` rebuilds the leaves that the hash log determines and
  fills the others with a default.
* `FunctionalCommitment.Merkle.onlineExtractionError` is the error above.
* `FunctionalCommitment.Merkle.toMoveAdversary` turns an adversary against online extraction into an
  adversary of VCVio's multi-opening game.

## Main statements

* `FunctionalCommitment.Merkle.onlineExtractability`: batch openings of a Merkle commitment to
  encoded data are online extractable with this error.
* `FunctionalCommitment.Merkle.onlineExtractability_functionalCommitment`: the same for
  `functionalCommitment`, where the data is the tree of leaves.

## Implementation notes

The bound comes from `MoveAdversary.rom_bound_closed` of VCVio#1670. Four translations connect it to
ArkLib's game `OnlineExtractability`. Each has its own file in `MerkleExtraction/`.

* *Single leaves.* ArkLib opens one leaf by its authentication path, and VCVio opens a set of leaves
  by a pruned tree. `SingleLeafOpening` rewrites a path as a pruned tree with one selected leaf.
* *Moves.* ArkLib's adversary publishes through an oracle, and VCVio's returns its roots at the end
  of each move. `MoveGame` cuts a program at its publications.
* *Budgets.* ArkLib bounds the queries that the verifier makes, and VCVio charges the full length of
  every claimed path. `VerificationCount` shows that the verifier's bound `V` also bounds the
  total length.
* *Verdicts.* ArkLib's batch verifier stops at the first rejected path, and VCVio's checks all
  paths. The two thus make different queries after the adversary has finished. `BatchClaims`
  compares them under a fixed hash table, and `FixedTable` carries the comparison to the lazy
  random oracle.

Extraction for single openings does not imply extraction for batches in a stateful world. The test
`ArkLibTest.Interactive.BCS.BatchCounterexample` has a counterexample. The proof therefore uses the
bound for many openings directly.

The random oracle starts empty. With entries already in the cache, an adversary could know the
preimage of a root that never appears in its log.

## References

* [Ben-Sasson, E., Chiesa, A., and Spooner, N., *Interactive Oracle Proofs*][BCS16]
* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]
* VCVio, `VCVio.CryptoFoundations.MerkleTree.MultiExtractability.MoveBound` (VCVio#1670)

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open BinaryTree OracleComp OracleSpec InductiveMerkleTree MerkleTreeMultiExtractability
open OracleComp.RandomizedPrefix
open scoped ENNReal

namespace FunctionalCommitment.Merkle

variable {α Data : Type} {I : OracleInterface Data} {s : Skeleton} [DecidableEq α]
  (enc : LeafEncoding I α s)

/-- The online extractor of the Merkle commitment. It rebuilds the tree below the committed root
from the hash log: the children of a label are the input of the first logged query that returned
it. Then it decodes the leaves. A leaf that the log does not determine gets the value `fill`. -/
def onlineExtractor (fill : α) : (encodedCommitment enc).sequentialBatch.OnlineExtractor where
  extract _ root log :=
    enc.decode ((Extractor.tree (α := α) s log root).toLeafData.map fun leaf => leaf.getD fill)

/-- The online extraction error of a Merkle commitment with `leafCount` leaves and digests in `α`,
`(q.choose 2 + min (c * (2 * leafCount - 1)) (2 * q + c) * (q + V)) / |α|`, for `q` hash queries of
the adversary, `V` hash queries of the verifier and `c` commitments. -/
noncomputable def onlineExtractionError (α : Type) (leafCount q V c : ℕ) : ℝ≥0∞ :=
  ((q.choose 2 + min (c * (2 * leafCount - 1)) (2 * q + c) * (q + V) : ℕ) : ℝ≥0∞) / Nat.card α

section Claims

/-- The batch openings that VCVio's game checks. Each position of each batch gives one claim
against the checkpoint of its target. A batch with no published target gives none. -/
def openingClaims (points : List (AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s)))
    (claims : OnlineAdversary.Claims (encodedCommitment enc).sequentialBatch) :
    List (OpeningClaim (α × α) α (unaddressedShape s)) :=
  (List.ofFn fun i =>
    match points[claims.target i]? with
    | none => []
    | some point => (batchOpenings enc (claims.opening i).1.1 (claims.opening i).1.2
        (claims.opening i).2).map fun opening =>
          (⟨point.1, point.2, opening⟩ : OpeningClaim (α × α) α (unaddressedShape s))).flatten

/-- The sum of all path lengths is at most the verifier's query budget. -/
private theorem claimsQueryCount_openingClaims_le
    (points : List (encodedCommitment enc).sequentialBatch.OnlineCheckpoint)
    (claims : OnlineAdversary.Claims (encodedCommitment enc).sequentialBatch) (V : ℕ)
    (bounded : IsQueryBoundP (Fin.mOfFn claims.L (OnlineAdversary.check
      (encodedCommitment enc).sequentialBatch ⟨⟩ points claims))
      (publicQuerySelector (fun _ => True)) V) :
    claimsQueryCount (openingClaims enc
      (points.map (toCheckpoint (encodedCommitment enc).sequentialBatch id s)) claims) ≤ V := by
  let count (i : Fin claims.L) : ℕ :=
    match points[claims.target i]? with
    | none => 0
    | some _ => ((batchOpenings enc (claims.opening i).1.1 (claims.opening i).1.2
        (claims.opening i).2).map fun o => o.proof.queryCount).sum
  have total : claimsQueryCount (openingClaims enc
      (points.map (toCheckpoint (encodedCommitment enc).sequentialBatch id s)) claims) =
        ∑ i, count i := by
    rw [claimsQueryCount, openingClaims, List.map_flatten, List.sum_flatten, List.map_map,
      List.map_ofFn, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, List.getElem?_map, count]
    cases points[claims.target i]? with
    | none => rfl
    | some point =>
      simp only [Option.map_some]
      exact congrArg List.sum List.map_map
  rw [total]
  obtain ⟨_, run⟩ := ReturnsAfterAtLeast.mOfFn
    (counted := publicQuerySelector (fun _ => True)) claims.L
    (OnlineAdversary.check (encodedCommitment enc).sequentialBatch ⟨⟩ points claims) count
    fun i => by
      simp only [OnlineAdversary.check, count]
      cases points[claims.target i]? with
      | none => exact ⟨false, returnsAfterAtLeast_pure false⟩
      | some point => exact returnsAfterAtLeast_decision enc point.cm (claims.opening i)
  exact run.le bounded

end Claims

section FixedTable

variable (table : QueryImpl (InductiveMerkleTree.spec α) Id)

/-- Under a fixed hash table VCVio's verifier attaches the verdict of each claim. -/
private theorem simulateQ_verifyOpeningClaims
    (claims : List (OpeningClaim (α × α) α (unaddressedShape s))) :
    simulateQ table (verifyOpeningClaims unitAddressQueryModel claims) =
      (claims.map fun claim => ⟨claim.tag, claim.checkpoint, claim.opening,
        acceptedUnder (s := s) table claim.checkpoint.root claim.opening⟩ :
        List (AnyEvaluatedOpeningClaim Unit (α × α) Unit α (unaddressedShape s))) := by
  induction claims with
  | nil => rfl
  | cons claim claims ih =>
    rw [verifyOpeningClaims, simulateQ_bind]
    change simulateQ table (_ >>= _) = _
    rw [simulateQ_bind, ih]
    rfl

/-- The verdict of ArkLib's verifier on a claim under a fixed hash table. -/
private def verdict (points : List (encodedCommitment enc).sequentialBatch.OnlineCheckpoint)
    (claims : OnlineAdversary.Claims (encodedCommitment enc).sequentialBatch)
    (i : Fin claims.L) : Bool :=
  match points[claims.target i]? with
  | none => false
  | some point => (batchOpenings enc (claims.opening i).1.1 (claims.opening i).1.2
      (claims.opening i).2).all (acceptedUnder table point.cm)

private theorem simulateQ_checks
    (points : List (encodedCommitment enc).sequentialBatch.OnlineCheckpoint)
    (claims : OnlineAdversary.Claims (encodedCommitment enc).sequentialBatch) :
    simulateQ (unifFwdAnswerImpl table) (Fin.mOfFn claims.L (OnlineAdversary.check
      (encodedCommitment enc).sequentialBatch ⟨⟩ points claims)) =
        pure (verdict enc table points claims) := by
  refine simulateQ_fin_mOfFn_pure _ _ _ fun i => ?_
  simp only [OnlineAdversary.check, verdict]
  cases points[claims.target i]? with
  | none => rfl
  | some point => exact simulateQ_decision enc table point.cm (claims.opening i)

end FixedTable

private theorem get_map_leafData {A B : Type} (f : A → B) {t : Skeleton} (leaves : LeafData A t)
    (idx : SkeletonLeafIndex t) : (leaves.map f).get idx = f (leaves.get idx) := by
  induction idx with
  | ofLeaf => cases leaves; rfl
  | ofLeft idx ih => cases leaves; exact ih _
  | ofRight idx ih => cases leaves; exact ih _

section Translation

variable (chal : (encodedCommitment enc).sequentialBatch.ChallengeSampler)
  (A : (encodedCommitment enc).sequentialBatch.OnlineAdversary)

/-- The adversary of VCVio's move game that runs an online adversary against the Merkle
commitment. A move ends at each publication, and the last move finishes the opening chain. -/
def toMoveAdversary : MoveAdversary (α × α) α (unaddressedShape s) :=
  moveAdversary (encodedCommitment enc).sequentialBatch id s
    (OnlineAdversary.play (encodedCommitment enc).sequentialBatch chal A ⟨⟩) (openingClaims enc)

/-- The checkpoints of VCVio's game, read off the log of ArkLib's game. -/
private abbrev movePoints
    (log : QueryLog (unifSpec + InductiveMerkleTree.spec α +
      ((encodedCommitment enc).sequentialBatch.Cm →ₒ Unit))) :
    List (AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s)) :=
  (OnlineAdversary.checkpoints (encodedCommitment enc).sequentialBatch [] log).map
    (toCheckpoint (encodedCommitment enc).sequentialBatch id s)

/-- The online adversary publishes at most as often as its first phase does. -/
private theorem play_publications (c : ℕ)
    (h : IsQueryBoundP (A ⟨⟩) (publicQuerySelector (fun _ => True)) c) :
    IsQueryBoundP (OnlineAdversary.play (encodedCommitment enc).sequentialBatch chal A ⟨⟩)
      (publicQuerySelector (fun _ => True)) c := by
  refine isQueryBoundP_bind_le (m := 0) h (fun plan _ => ?_) (Nat.add_zero c).le
  refine isQueryBoundP_bind_le (n := 0) (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _)
    (Nat.add_zero 0).le
  unfold liftCompLeft
  rw [liftComp_def]
  apply isQueryBoundP_simulateQ_zero
  intro q
  exact (isQueryBoundP_query_iff (spec := unifSpec + InductiveMerkleTree.spec α +
    ((encodedCommitment enc).sequentialBatch.Cm →ₒ Unit)) _ (.inl q) _).mpr fun h => h.elim

/-- One more round than publications lets every run of the move game finish by itself. -/
private theorem play_toMoveAdversary {R : Type} (c : ℕ)
    (h : IsQueryBoundP (A ⟨⟩) (publicQuerySelector (fun _ => True)) c)
    (finish : PublishingProgram (encodedCommitment enc).sequentialBatch
        (OnlineAdversary.Claims (encodedCommitment enc).sequentialBatch) →
      ExtractorState Unit (α × α) Unit α (unaddressedShape s) → Program (α × α) α R) :
    (toMoveAdversary enc chal A).play finish (c + 1) 0 (toMoveAdversary enc chal A).initial .empty =
      (simulateQ (OnlineAdversary.publishImpl (encodedCommitment enc).sequentialBatch)
        (OnlineAdversary.play (encodedCommitment enc).sequentialBatch chal A ⟨⟩).withQueryLog >>=
          fun z => finish (pure z.1) ⟨z.2.fst.snd, movePoints enc z.2⟩) :=
  (play_moveAdversary (encodedCommitment enc).sequentialBatch id s
      (OnlineAdversary.play _ chal A ⟨⟩) (openingClaims enc) finish c 0 _ .empty
      (play_publications enc chal A c h)).trans
    (runRecorded_eq (encodedCommitment enc).sequentialBatch id s
      (fun x log points => finish (pure x) ⟨log, points⟩)
      (OnlineAdversary.play _ chal A ⟨⟩) [] [])

/-- The budgets of the online game are budgets of the move game. Each publication contributes
one tree with `2 * s.leafCount - 1` nodes. -/
private theorem bounded_toMoveAdversary {q V c : ℕ} (h : OnlineAdversary.Bounded chal A q V c) :
    (toMoveAdversary enc chal A).Bounded (c + 1) (c * (2 * s.leafCount - 1)) c V q := by
  obtain ⟨queries, verification, commitments⟩ := h ⟨⟩
  have run := play_toMoveAdversary enc chal A c commitments (toMoveAdversary enc chal A).account
  have flat : (toMoveAdversary enc chal A).play (toMoveAdversary enc chal A).account (c + 1) 0
      (toMoveAdversary enc chal A).initial .empty =
        (fun z => (⟨z.2.fst.snd, movePoints enc z.2⟩,
          openingClaims enc (movePoints enc z.2) z.1)) <$>
        simulateQ (OnlineAdversary.publishImpl (encodedCommitment enc).sequentialBatch)
          (OnlineAdversary.play (encodedCommitment enc).sequentialBatch chal A ⟨⟩).withQueryLog :=
    run.trans (bind_pure_comp ..)
  rw [MoveAdversary.Bounded, flat]
  constructor
  · rw [isQueryBoundP_map_iff]
    have logged := (isQueryBoundP_iff_of_map_eq (p := publicQuerySelector (fun _ => True)) (n := q)
      (OnlineAdversary.play_worldLog _ chal A ⟨⟩)).mp
        ((isQueryBoundP_withQueryLog_iff _ _ _).mpr queries)
    rw [isQueryBoundP_map_iff] at logged
    refine (isQueryBoundP_congr_pred ?_).mp logged
    rintro (n | t) <;> simp [publicQuerySelector]
  · rintro _ hz
    rw [support_map] at hz
    obtain ⟨⟨claims, log⟩, hz, rfl⟩ := hz
    have count := length_checkpoints_le _ _ c (play_publications enc chal A c commitments) [] hz
    refine ⟨?_, ?_, ?_⟩
    · change nodeBudgetOfCheckpoints (movePoints enc log) ≤ _
      rw [nodeBudgetOfCheckpoints, List.map_map]
      change (List.map (fun _ => 2 * s.leafCount - 1) _).sum ≤ _
      rw [List.map_const', List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul_right _ count
    · change (movePoints enc log).length ≤ c
      rw [List.length_map]
      exact count
    · exact claimsQueryCount_openingClaims_le enc _ claims V (verification claims log hz)

/-- The transcript of the move game for given claims and logs under a fixed hash table. -/
private def moveTranscript (table : QueryImpl (InductiveMerkleTree.spec α) Id)
    (z : OnlineAdversary.Claims (encodedCommitment enc).sequentialBatch ×
      QueryLog (unifSpec + InductiveMerkleTree.spec α +
        ((encodedCommitment enc).sequentialBatch.Cm →ₒ Unit))) :
    Transcript Unit (α × α) Unit α (unaddressedShape s) :=
  ⟨⟨z.2.fst.snd, movePoints enc z.2⟩,
    (openingClaims enc (movePoints enc z.2) z.1).map fun claim => ⟨claim.tag, claim.checkpoint,
      claim.opening, acceptedUnder (s := s) table claim.checkpoint.root claim.opening⟩, []⟩

/-- If the online adversary wins under a fixed hash table, then the move game sees an extraction
disagreement. A wrong accepted answer gives an accepted path whose leaf is not the extracted
one, and a change in the extracted data gives a change in the extracted tree. -/
private theorem disagreement_of_wins (fill : α) (table : QueryImpl (InductiveMerkleTree.spec α) Id)
    (z : OnlineAdversary.Claims (encodedCommitment enc).sequentialBatch ×
      QueryLog (unifSpec + InductiveMerkleTree.spec α +
        ((encodedCommitment enc).sequentialBatch.Cm →ₒ Unit)))
    (wins : Wins (onlineExtractor enc fill)
      ⟨⟨⟩, OnlineAdversary.checkpoints _ [] z.2, z.2.fst.snd, OnlineAdversary.attempts _ z.1
        (verdict enc table (OnlineAdversary.checkpoints _ [] z.2) z.1)⟩) :
    (moveTranscript enc table z).HasAnyCheckpointExtractionDisagreement unitAddressQueryModel := by
  obtain ⟨claims, log⟩ := z
  rcases wins with ⟨attempt, hattempt, accepted, point, target, wrong⟩ | ⟨point, hpoint, drift⟩
  · refine AnyCheckpointExtractionDisagreement.ofAcceptedOpeningDisagreement _ _ _ _ ?_
    rw [OnlineAdversary.attempts, List.mem_ofFn] at hattempt
    obtain ⟨i, rfl⟩ := hattempt
    change verdict enc table _ claims i = true at accepted
    change (OnlineAdversary.checkpoints _ [] log)[claims.target i]? = some point at target
    rw [verdict, target] at accepted
    obtain ⟨idx, value, path, opened, differs⟩ := exists_opening_of_answer_ne enc
      ((Extractor.tree (α := α) s point.log point.cm).toLeafData.map fun leaf => leaf.getD fill)
      _ _ (claims.opening i).2 wrong
    have published : (movePoints enc log)[claims.target i]? =
        some (toCheckpoint (encodedCommitment enc).sequentialBatch id s point) := by
      rw [List.getElem?_map, target]
      rfl
    refine ⟨(), ⟨⟨point.cm, point.log⟩, singleLeafOpening idx value path,
      acceptedUnder (s := s) table point.cm (singleLeafOpening idx value path)⟩, ?_,
      List.mem_of_getElem? published, List.all_eq_true.mp accepted _ opened, fun same => ?_⟩
    · refine List.mem_map.mpr
        ⟨⟨(), ⟨point.cm, point.log⟩, singleLeafOpening idx value path⟩, ?_, rfl⟩
      refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
      rw [published]
      exact List.mem_map.mpr ⟨_, opened, rfl⟩
    · have leaf := get_eq_some_of_extractedOpening_eq (α := α) (config := unaddressedShape s)
        (tag := ()) unitAddressQueryModel.view ⟨point.cm, point.log⟩ idx value path same
      refine differs ((get_map_leafData _ _ idx).trans ?_)
      exact congrArg (fun leaf : Option α => leaf.getD fill) leaf
  · refine AnyCheckpointExtractionDisagreement.ofCheckpointTerminalExtractionDisagreement
      _ _ _ _ ?_
    refine ⟨(), ⟨point.cm, point.log⟩, List.mem_map.mpr ⟨point, hpoint, rfl⟩, fun same => drift ?_⟩
    have final : (ExtractorState.terminalLog (config := unaddressedShape s)
        ⟨log.fst.snd, movePoints enc log⟩ []) = log.fst.snd := List.append_nil _
    change Extractor.tree (α := α) s point.log point.cm =
      Extractor.tree (α := α) s _ point.cm at same
    change enc.decode _ = enc.decode _
    rw [same]
    exact congrArg (fun final => enc.decode
      ((Extractor.tree (α := α) s final point.cm).toLeafData.map fun leaf => leaf.getD fill)) final

end Translation

/-- **Online extraction for Merkle commitments.** Consider a batch adversary in the random oracle
model that makes at most `q` hash queries and publishes at most `c` roots, and whose openings the
verifier checks with at most `V` hash queries. The probability that an accepted answer contradicts
the data extracted at publication, or that the extracted data changes by the end of the run, is at
most `onlineExtractionError α s.leafCount q V c`. This holds for every value `fill` of the missing
leaves and every challenge sampler `chal`. The sampler has no effect, since openings have no
challenges. -/
theorem onlineExtractability [SampleableType α] (fill : α)
    (chal : (encodedCommitment enc).sequentialBatch.ChallengeSampler) :
    (encodedCommitment enc).sequentialBatch.OnlineExtractability (pure ∅)
      (InductiveMerkleTree.spec α).randomOracle chal (onlineExtractor enc fill)
      (onlineExtractionError α s.leafCount) := by
  intro q V c A bounded
  have moves := (toMoveAdversary enc chal A).rom_bound_closed unitAddressQueryModel
    (c * (2 * s.leafCount - 1)) c V (c + 1) q (bounded_toMoveAdversary enc chal A bounded)
  have inner := play_toMoveAdversary enc chal A c (bounded ⟨⟩).2.2
    ((toMoveAdversary enc chal A).finish unitAddressQueryModel)
  rw [MoveAdversary.inner, inner] at moves
  rw [onlineExtractionError, div_eq_mul_inv]
  refine le_trans ?_ moves
  have step := prEvent_romImpl_bind_le_of_forall_tables
    (simulateQ (OnlineAdversary.publishImpl (encodedCommitment enc).sequentialBatch)
      (OnlineAdversary.play (encodedCommitment enc).sequentialBatch chal A ⟨⟩).withQueryLog)
    (fun z => do
      let verdicts ← Fin.mOfFn z.1.L (OnlineAdversary.check
        (encodedCommitment enc).sequentialBatch ⟨⟩
        (OnlineAdversary.checkpoints _ [] z.2) z.1)
      return (⟨⟨⟩, OnlineAdversary.checkpoints _ [] z.2, z.2.fst.snd,
        OnlineAdversary.attempts _ z.1 verdicts⟩ :
          (encodedCommitment enc).sequentialBatch.OnlineExtractionTranscript))
    (fun z => (toMoveAdversary enc chal A).finish unitAddressQueryModel (pure z.1)
      ⟨z.2.fst.snd, movePoints enc z.2⟩)
    (fun table z => ⟨⟨⟩, OnlineAdversary.checkpoints _ [] z.2, z.2.fst.snd,
      OnlineAdversary.attempts _ z.1
        (verdict enc table (OnlineAdversary.checkpoints _ [] z.2) z.1)⟩)
    (moveTranscript enc) (fun table z => ?_) (fun table z => ?_)
    (Wins (onlineExtractor enc fill))
    (Transcript.HasAnyCheckpointExtractionDisagreement unitAddressQueryModel)
    (disagreement_of_wins enc fill) ∅
  · refine le_trans (le_of_eq ?_) step
    simp only [onlineExtractionAdvantage, runGame_eq, LawfulMonad.pure_bind]
    rfl
  · rw [simulateQ_bind, simulateQ_checks, LawfulMonad.pure_bind, simulateQ_pure]
  · change simulateQ _ (liftComp (_ >>= fun attempts => pure _) _) = _
    rw [simulateQ_unifFwdAnswerImpl_liftComp, simulateQ_bind]
    erw [simulateQ_verifyOpeningClaims]
    rfl

/-- **Online extraction for Merkle commitments to leaf data.** Batch openings of
`functionalCommitment α s` are online extractable with error `onlineExtractionError α s.leafCount`.
The extractor returns the leaves found in the hash log and puts `fill` in place of the others. -/
theorem onlineExtractability_functionalCommitment [SampleableType α] (fill : α)
    (chal : (functionalCommitment α s).sequentialBatch.ChallengeSampler) :
    (functionalCommitment α s).sequentialBatch.OnlineExtractability (pure ∅)
      (InductiveMerkleTree.spec α).randomOracle chal (onlineExtractor (.raw α s) fill)
      (onlineExtractionError α s.leafCount) :=
  onlineExtractability (.raw α s) fill chal

end FunctionalCommitment.Merkle
