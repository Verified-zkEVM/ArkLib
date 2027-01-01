/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.Extraction
public import VCVio.CryptoFoundations.MerkleTree.Inductive.Extractability
public import VCVio.CryptoFoundations.MerkleTree.MultiExtractability.MoveBound

/-!
# Online extraction adversaries as adversaries in moves

In ArkLib's online extraction game the adversary is one program that hashes, flips private coins
and publishes commitments through an extra oracle. In VCVio's multi-opening game the adversary
plays in moves, and each move returns the roots that it publishes. This file cuts a publishing
program at its publications and shows that both games then make the same queries and record the
same checkpoints and hash log.

## Main definitions

* `FunctionalCommitment.Merkle.PublishingProgram` is the type of programs in ArkLib's game.
* `FunctionalCommitment.Merkle.toCheckpoint` translates a recorded publication.
* `FunctionalCommitment.Merkle.nextMove` runs a program up to its next publication.
* `FunctionalCommitment.Merkle.moveAdversary` is the resulting adversary in VCVio's game.
* `FunctionalCommitment.Merkle.runRecorded` runs a program while it accumulates the hash log and
  the checkpoints.

## Main statements

* `FunctionalCommitment.Merkle.play_moveAdversary`: playing in moves is the recorded run.
* `FunctionalCommitment.Merkle.runRecorded_eq`: the recorded run is ArkLib's logged run.
* `FunctionalCommitment.Merkle.length_checkpoints_le`: a program that publishes at most `n` times
  leaves at most `n` checkpoints.

## Implementation notes

The move adversary keeps the rest of the program as its private state. A program with at most `n`
publications needs `n + 1` rounds: the last move finishes the program and carries the signal to
stop. All queries then happen in moves. VCVio's opening phase only returns the claims, and its log
suffix is empty.

`runRecorded` sits between the two games because each side is a simple recursion on the program
compared with it, while a direct proof would compare two different ways to log queries.

## References

* VCVio, `VCVio.CryptoFoundations.MerkleTree.MultiExtractability.Moves` (VCVio#1670)

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open BinaryTree OracleComp OracleSpec InductiveMerkleTree MerkleTreeMultiExtractability
open OracleComp.RandomizedPrefix

namespace FunctionalCommitment.Merkle

variable {α Data : Type} {I : OracleInterface Data}
  (FC : FunctionalCommitment (InductiveMerkleTree.spec α) Data I) (root : FC.Cm → α)
  (s : Skeleton) {X R : Type}

/-- A program that hashes, flips private coins and publishes commitments. -/
abbrev PublishingProgram (X : Type) :=
  OracleComp (unifSpec + InductiveMerkleTree.spec α + (FC.Cm →ₒ Unit)) X

/-- All commitments use one tree shape, and hash inputs carry no address. -/
def unaddressedShape : Configuration Unit Unit := ⟨fun _ => s, fun _ _ => ()⟩

/-- The checkpoint that VCVio's game records for a publication. -/
def toCheckpoint (point : FC.OnlineCheckpoint) :
    AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s) :=
  ⟨(), ⟨root point.cm, point.log⟩⟩

/-- Run a program up to its next publication, and return the published root with the rest of
the program. If the program ends first, signal that no publication is left. -/
def nextMove : PublishingProgram FC X →
    Program (α × α) α (Move Unit α (PublishingProgram FC X))
  | .pure x => pure ⟨[], pure x, true⟩
  | .liftBind (.inl t) k =>
    liftM ((Spec (α × α) α).query t) >>= fun b => nextMove (k b)
  | .liftBind (.inr cm) k => pure ⟨[((), root cm)], k (), false⟩

/-- The adversary in moves that runs a publishing program and then states its claims. Its
private state is the part of the program that has not run yet. -/
def moveAdversary (P : PublishingProgram FC X)
    (claims : List (AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s)) → X →
      List (OpeningClaim (α × α) α (unaddressedShape s))) :
    MoveAdversary (α × α) α (unaddressedShape s) where
  State := PublishingProgram FC X
  initial := P
  move _ rest _ := nextMove FC root rest
  opening rest state := claims state.checkpoints <$>
    simulateQ (OnlineAdversary.publishImpl FC) rest

/-- Run a publishing program and continue with its output, the hash log and the checkpoints,
which all three accumulate during the run. -/
def runRecorded
    (next : X → Log (α × α) α →
      List (AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s)) → Program (α × α) α R) :
    PublishingProgram FC X → Log (α × α) α →
      List (AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s)) → Program (α × α) α R
  | .pure x, log, points => next x log points
  | .liftBind (.inl (.inl n)) k, log, points =>
    liftM ((Spec (α × α) α).query (.inl n)) >>= fun b => runRecorded next (k b) log points
  | .liftBind (.inl (.inr t)) k, log, points =>
    liftM ((Spec (α × α) α).query (.inr t)) >>= fun b =>
      runRecorded next (k b) (log ++ [⟨t, b⟩]) points
  | .liftBind (.inr cm) k, log, points =>
    runRecorded next (k ()) log (points ++ [⟨(), ⟨root cm, log⟩⟩])

/-- One move of the recorded run. The hypotheses describe the continuation after the program
ends and after it publishes. A program with publication bound `0` never publishes. -/
private theorem logged_nextMove (next : X → Log (α × α) α →
      List (AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s)) → Program (α × α) α R)
    (continue' : Move Unit α (PublishingProgram FC X) → Log (α × α) α → Program (α × α) α R)
    (points : List (AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s))) (n : ℕ)
    (ended : ∀ x log, continue' ⟨[], pure x, true⟩ log = next x log points)
    (published : ∀ cm rest log, 0 < n →
      IsQueryBoundP rest (publicQuerySelector (fun _ => True)) (n - 1) →
      continue' ⟨[((), root cm)], rest, false⟩ log =
        runRecorded FC root s next rest log (points ++ [⟨(), ⟨root cm, log⟩⟩]))
    (P : PublishingProgram FC X) (log : Log (α × α) α)
    (bounded : IsQueryBoundP P (publicQuerySelector (fun _ => True)) n) :
    logged (nextMove FC root P) continue' log = runRecorded FC root s next P log points := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure x => exact ended x log
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    rcases t with (m | t) | cm
    · exact bind_congr fun b => ih b log (bounded.2 b)
    · refine bind_congr fun b => ?_
      have step := ih b (log ++ [(⟨t, b⟩ : (_ : α × α) × α)]) (bounded.2 b)
      exact step
    · exact published cm (k ()) log (bounded.1.resolve_left fun h => h trivial) (bounded.2 ())

/-- With one more round than publications, playing in moves is the recorded run. The extra
round carries the signal that no publication is left, so the opening phase makes no query. -/
theorem play_moveAdversary (P₀ : PublishingProgram FC X)
    (claims : List (AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s)) → X →
      List (OpeningClaim (α × α) α (unaddressedShape s)))
    (finish : PublishingProgram FC X → ExtractorState Unit (α × α) Unit α (unaddressedShape s) →
      Program (α × α) α R)
    (n i : ℕ) (P : PublishingProgram FC X)
    (state : ExtractorState Unit (α × α) Unit α (unaddressedShape s))
    (bounded : IsQueryBoundP P (publicQuerySelector (fun _ => True)) n) :
    (moveAdversary FC root s P₀ claims).play finish (n + 1) i P state =
      runRecorded FC root s (fun x log points => finish (pure x) ⟨log, points⟩) P
        state.cumulativeLog state.checkpoints := by
  induction n generalizing i P state with
  | zero =>
    refine logged_nextMove FC root s _ _ _ 0 (fun x log => ?_) (fun _ _ _ h => ?_) P _ bounded
    · exact congrArg (fun points => finish (pure x) ⟨log, points⟩) (List.append_nil _)
    · exact absurd h (Nat.lt_irrefl 0)
  | succ n ih =>
    refine logged_nextMove FC root s _ _ _ (n + 1) (fun x log => ?_) (fun cm rest log _ h => ?_)
      P _ bounded
    · exact congrArg (fun points => finish (pure x) ⟨log, points⟩) (List.append_nil _)
    · exact ih (i + 1) rest (state.freeze log [((), root cm)]) h

/-- The recorded run is ArkLib's logged run: the checkpoints and the hash log are read off the
log of the source program. -/
theorem runRecorded_eq
    (next : X → Log (α × α) α →
      List (AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s)) → Program (α × α) α R)
    (P : PublishingProgram FC X) (seen : Log (α × α) α)
    (points : List (AnyCheckpoint Unit (α × α) Unit α (unaddressedShape s))) :
    runRecorded FC root s next P seen.reverse points =
      (simulateQ (OnlineAdversary.publishImpl FC) P.withQueryLog >>= fun z =>
        next z.1 (seen.reverse ++ z.2.fst.snd)
          (points ++ (OnlineAdversary.checkpoints FC seen z.2).map (toCheckpoint FC root s))) := by
  induction P using OracleComp.inductionOn generalizing seen points with
  | pure x =>
    rw [withQueryLog_pure, simulateQ_pure, LawfulMonad.pure_bind]
    simp only [OnlineAdversary.checkpoints, List.map_nil, List.append_nil]
    exact congrArg (next x · points) (List.append_nil _).symm
  | query_bind t k ih =>
    rw [withQueryLog_bind, withQueryLog_query]
    simp only [bind_assoc, LawfulMonad.pure_bind, simulateQ_bind, simulateQ_map, bind_map_left,
      simulateQ_spec_query]
    rcases t with (n | t) | cm
    · refine bind_congr fun b => ?_
      exact ih b seen points
    · refine bind_congr fun b => ?_
      refine ((congrArg (runRecorded FC root s next (k b) · points)
        (List.reverse_cons ..).symm).trans (ih b (⟨t, b⟩ :: seen) points)).trans ?_
      refine bind_congr fun z => ?_
      simp only [Prod.map, id, List.reverse_cons, List.append_assoc]
      rfl
    · refine Eq.trans ?_ (LawfulMonad.pure_bind _ _).symm
      refine (ih () seen (points ++ [⟨(), ⟨root cm, seen.reverse⟩⟩])).trans ?_
      refine bind_congr fun z => ?_
      simp only [Prod.map, id, List.append_assoc]
      rfl

/-- The number of checkpoints is at most the publication budget. -/
theorem length_checkpoints_le (P : PublishingProgram FC X) (n : ℕ)
    (bounded : IsQueryBoundP P (publicQuerySelector (fun _ => True)) n) (seen : Log (α × α) α)
    {z : X × QueryLog (unifSpec + InductiveMerkleTree.spec α + (FC.Cm →ₒ Unit))}
    (hz : z ∈ support (simulateQ (OnlineAdversary.publishImpl FC) P.withQueryLog)) :
    (OnlineAdversary.checkpoints FC seen z.2).length ≤ n := by
  induction P using OracleComp.inductionOn generalizing seen n z with
  | pure x =>
    rw [withQueryLog_pure, simulateQ_pure, mem_support_pure_iff] at hz
    subst hz
    exact Nat.zero_le _
  | query_bind t k ih =>
    rw [withQueryLog_bind, withQueryLog_query] at hz
    simp only [bind_assoc, LawfulMonad.pure_bind, simulateQ_bind, simulateQ_map,
      simulateQ_spec_query, mem_support_bind_iff, support_map] at hz
    obtain ⟨b, -, z, hz, rfl⟩ := hz
    rw [isQueryBoundP_query_bind_iff] at bounded
    rcases t with (m | t) | cm
    · have rest := ih b n (bounded.2 b) seen hz
      exact rest
    · have rest := ih b n (bounded.2 b) (⟨t, b⟩ :: seen) hz
      exact rest
    · have hpos : 0 < n := bounded.1.resolve_left fun h => h trivial
      have := ih b (n - 1) (bounded.2 b) seen hz
      change (OnlineAdversary.checkpoints FC seen z.2).length + 1 ≤ n
      omega

end FunctionalCommitment.Merkle
