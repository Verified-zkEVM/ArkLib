/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Commitments.FunctionalCommitment.Clear
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Sequential batch extraction in a stateful world

An opening of `c` can certify a false bit only after the exact prefix `a` or `a, b`. A hidden
fair bit selects the prefix. With zero adversary queries, fixing the prover's private coins
fixes the entire list of single openings before verification. The verifier skips invalid targets.
Deleting them therefore leaves a fixed list of checks. At most one initial state can make this
list win. Drift is impossible because the extractor is constant. When the adversary cannot
query the world, the single-opening error is therefore at most one half for all verification
and publication budgets.

In contrast, the batch verifier stops checking `[a, b]` when `a` rejects. The game still checks
the next batch `[c]`. This produces exactly the required prefix for either value of the hidden
bit, and a false answer wins in both cases. The proposed transfer of single-opening extraction
to sequential batches therefore fails for general stateful worlds.

## Main definitions

* `transition` implements the stateful world used by each opening verifier.
* `batchAdversary` publishes one commitment and submits two batch claims.

## Main statements

* `singleChecks_exclusive` checks every fixed list of valid single openings.
* `randomized_singles_le_half` allows an arbitrary private distribution on these lists.
* `batch_bounded` verifies the adversary, verification and publication budgets of the batch run.
* `batch_wins` checks the online extraction game's winning event for both initial states.

## Implementation notes

The opening protocol is empty. This example concerns extraction alone and assumes no correctness
hypothesis. The test runs the actual online extraction game with a deterministic interpreter
for each initial state. Lean bounds independent random lists, proves `Bounded 0 3 1`
and proves probability one for the batch game mixed over the initial bit. The reduction
from a zero-query adversary to an independent list and the resulting single-opening
`OnlineExtractability` bound are paper arguments. We also identify the mixture with the
stateful `onlineExtractionAdvantage` only in prose.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Lemma 24.3.2.

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

open OracleComp OracleSpec FunctionalCommitment

namespace BatchCounterexample

/-- Each valid single opening triggers one world query of the same name. -/
inductive Letter where
  | a | b | c
  deriving Repr

open Letter

/-- The world allows just one attempt to follow its chosen word. -/
inductive Stage where
  | start (long : Bool)
  | needB | needC | dead
  deriving Repr

open Stage

/-- Only the final letter of the chosen word gets an affirmative reply to `c`. -/
def transition : Letter → Stage → Bool × Stage
  | a, start true => (true, needB)
  | a, start false => (false, needC)
  | b, needB => (true, needC)
  | c, needC => (true, dead)
  | _, _ => (false, dead)

/-- The committed data answers every query with `false`. -/
abbrev bitInterface : OracleInterface Unit where
  Query := Letter
  spec := Letter →ₒ Bool
  answer _ _ := false

/-- Every opening response is a Boolean. -/
local instance (q : bitInterface.Query) : DecidableEq (bitInterface.spec q) :=
  inferInstanceAs (DecidableEq Bool)

/-- The opening checks share the same stateful oracle. -/
abbrev world : OracleSpec Letter := Letter →ₒ Bool

/-- Only a check of `c` can accept a false claim. -/
def scheme : FunctionalCommitment world Unit bitInterface :=
  { clear bitInterface with
    verifier := fun q => ⟨fun stmt _ => OptionT.mk do
      let reply ← QueryImpl.id' world q
      return if reply && (match q with | a | b => !stmt.2.2 | c => true)
        then some PUnit.unit else none⟩ }

/-- Each opening is empty. -/
def noChallenges : scheme.ChallengeSampler := fun _ => ⟨fun node => PEmpty.elim node.val⟩

/-- Fix the unused private draws to zero and process each world query in sequence. -/
def interpreter : QueryImpl (unifSpec + world) (StateM Stage) where
  toFun
    | .inl n => fun s => ((0 : Fin (n + 1)), s)
    | .inr q => transition q

/-- Check one opening against the unique commitment. -/
def checkSingle (q : Letter) (claim : Bool) : StateM Stage Bool :=
  simulateQ interpreter (JointBinding.decision scheme () () ⟨⟨q, claim⟩, ⟨⟩⟩)

/-- A fixed list wins if some accepted claim differs from the constant extracted bit. -/
def singleChecks : List (Letter × Bool) → Stage → Bool
  | [], _ => false
  | (q, claim) :: rest, s =>
    let result := (checkSingle q claim).run s
    (claim && result.1) || singleChecks rest result.2

/-- No later check can win after the world stops responding affirmatively. -/
private theorem singleChecks_dead (xs : List (Letter × Bool)) : singleChecks xs dead = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨q, claim⟩ := x
    cases q <;> cases claim <;> exact ih

/-- No fixed list of single openings can win on both choices of the hidden bit. -/
theorem singleChecks_exclusive (xs : List (Letter × Bool)) :
    (singleChecks xs (start false) && singleChecks xs (start true)) = false := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨q, claim⟩ := x
    cases q with
    | a =>
      suffices h : (singleChecks xs needC && singleChecks xs needB) = false by
        cases claim <;> exact h
      cases xs with
      | nil => rfl
      | cons y ys =>
        obtain ⟨q', claim'⟩ := y
        cases q' <;> cases claim' <;> first
          | exact Bool.and_eq_false_iff.mpr (.inl (singleChecks_dead ys))
          | exact Bool.and_eq_false_iff.mpr (.inr (singleChecks_dead ys))
    | b | c =>
      cases claim <;> exact Bool.and_eq_false_iff.mpr (.inl (singleChecks_dead xs))

/-- Any random list drawn independently of the hidden bit wins with probability at most half. -/
theorem randomized_singles_le_half (draw : ProbComp (List (Letter × Bool))) :
    Pr{let ok ← draw >>= fun xs => (fun b => singleChecks xs (start b)) <$> ($ᵗ Bool)}[ok] ≤
      1 / 2 := by
  refine prEvent_bind_le_of_forall_le _ _ _ fun xs => ?_
  rw [prEvent_map]
  refine (prEvent_mono _ _ (fun b => b = singleChecks xs (start true)) ?_).trans ?_
  · intro b h
    cases b
    · have ex := singleChecks_exclusive xs
      rw [h, Bool.true_and] at ex
      exact ex.symm
    · exact h.symm
  · rw [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_bool, Nat.cast_ofNat,
      one_div]

/-- The first batch answers honestly. The second claims the wrong bit at `c`. -/
def batchAdversary : scheme.sequentialBatch.OnlineAdversary := fun _ => do
  let _ ← QueryImpl.id' (unifSpec + world + (scheme.sequentialBatch.Cm →ₒ Unit)) (.inr ())
  return ⟨2, fun _ => 0, JointBinding.fixedProver scheme.sequentialBatch 2 fun i =>
    if i.val = 0 then ⟨[a, b], fun _ => false, pure ⟨⟩⟩
    else ⟨[c], fun _ => true, pure ⟨⟩⟩⟩

open OnlineAdversary

/-- The two claims have empty opening transcripts. -/
def batchClaims : Claims scheme.sequentialBatch where
  L := 2
  target _ := 0
  opening := Fin.cons ⟨⟨[a, b], fun _ => false⟩, ⟨⟩⟩
    (Fin.cons ⟨⟨[c], fun _ => true⟩, ⟨⟩⟩ Fin.elim0)

/-- The sole publication is the only query before verification. -/
def publication : QueryLog (unifSpec + world + (scheme.sequentialBatch.Cm →ₒ Unit)) :=
  [⟨.inr (), ()⟩]

/-- The two claims cost at most three verification queries on every path. -/
theorem batch_bounded :
    Bounded (scheme.sequentialBatchSampler noChallenges) batchAdversary 0 3 1 := by
  have logged : simulateQ (publishImpl scheme.sequentialBatch)
      (play scheme.sequentialBatch (scheme.sequentialBatchSampler noChallenges)
        batchAdversary ()).withQueryLog = pure (batchClaims, publication) := rfl
  intro pp
  cases pp
  refine ⟨?_, ?_, ?_⟩
  · change IsQueryBoundP (pure batchClaims : OracleComp (unifSpec + world) _) _ 0
    exact isQueryBoundP_pure _ _ _
  · intro claims log hrun
    rw [logged, mem_support_pure_iff, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨by decide, fun reply => ?_⟩
    change Bool at reply
    cases reply
    · refine ⟨by decide, fun reply => ?_⟩
      change Bool at reply
      cases reply <;> exact Nat.le_succ 2
    · refine ⟨by decide, fun reply => ?_⟩
      change Bool at reply
      cases reply <;> refine ⟨by decide, fun last => ?_⟩ <;>
        change Bool at last <;> cases last <;> exact Nat.le_refl 3
  · simp [batchAdversary]

/-- Run the two batches from one of the two possible initial states. -/
def runBatch (long : Bool) : scheme.sequentialBatch.OnlineExtractionTranscript :=
  (simulateQ interpreter (scheme.sequentialBatch.onlineExtractionGame
    (scheme.sequentialBatchSampler noChallenges) batchAdversary)).run' (start long)

/-- Extraction always returns the unique data value. -/
def extractor : scheme.sequentialBatch.OnlineExtractor := ⟨fun _ _ _ => ()⟩

/-- Regardless of the first verdict, the second batch wins by an accepted false answer. -/
theorem batch_wins (long : Bool) : Wins extractor (runBatch long) := by
  refine Or.inl ⟨⟨0, ⟨[c], fun _ => true⟩, true⟩, ?_, rfl, ⟨(), []⟩, ?_, ?_⟩
  · cases long <;> exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · cases long <;> rfl
  · intro heq
    have impossible : true = false := congrFun heq 0
    contradiction

/-- With the same fair hidden bit, sequential verification lets the two batches win surely. -/
theorem batch_probability :
    Pr{let b ← ($ᵗ Bool : ProbComp Bool)}[Wins extractor (runBatch b)] = 1 := by
  exact (prEvent_eq_one_iff _ _).mpr fun b _ => batch_wins b

-- Each displayed list wins in exactly one initial state.
/-- info: [[true, false], [false, true]] -/
#guard_msgs in
#eval [[(a, false), (c, true)], [(a, false), (b, false), (c, true)]].map fun xs =>
  [false, true].map fun long => singleChecks xs (start long)

-- Each row gives the verdicts on the first and second batches. The second always accepts.
/-- info: [[false, true], [true, true]] -/
#guard_msgs in
#eval [false, true].map fun long => (runBatch long).openings.map (·.accepted)

end BatchCounterexample
