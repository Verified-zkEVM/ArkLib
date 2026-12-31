/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Commitments.FunctionalCommitment.Batch
import ArkLib.Commitments.FunctionalCommitment.Clear
import VCVio.OracleComp.SimSemantics.Batch

/-!
# Examples of batched queries and online extraction

The clear verifier checks the claimed bit of a four-bit function. A two-position batch
distinguishes the order of the answers and tests rejection at the second position. We run
the game with two claims against one publication. A second verifier queries the world once,
which costs one verification query and leaves the adversary's log empty.

The transcript examples isolate the two ways to win the game used for
[ChiesaYogev2024, Lemma 24.3.2]. A deliberately incorrect acceptance bit
tests the disagreement event independently of the clear verifier. A toy extractor changes its
output when the terminal log grows, as in the checkpoint comparison in VCVio's
`MerkleTreeMultiExtractability` game. No accepted opening is needed for drift.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

open OracleComp OracleSpec FunctionalCommitment

namespace FunctionalCommitmentExtractionTest

/-- Four bits, indexed by position. -/
abbrev Bits := Fin 4 → Bool

/-- The function interface reads one bit at a time. -/
abbrev bitsInterface : OracleInterface Bits := OracleInterface.instFunction

/-- Each position returns a Boolean, so the verifier can compare answers directly. -/
local instance (query : bitsInterface.Query) : DecidableEq (bitsInterface.spec query) :=
  inferInstanceAs (DecidableEq Bool)

/-- A single Boolean query suffices to exhibit drift. -/
abbrev world : OracleSpec Unit := Unit →ₒ Bool

/-- The clear scheme for this interface and world. -/
abbrev scheme := clear (ambient := world) bitsInterface

/-- Only the bit at position one is set. -/
def bits : Bits := fun i => decide (i = 1)

/-- The clear verifier accepts the set bit without making any queries. -/
example : ((scheme.verifier (1 : Fin 4)).verify ((), bits, true) ⟨⟩).run = pure (some ⟨⟩) := rfl

/-- Flipping just the answer makes the same verifier reject. -/
example : ((scheme.verifier (1 : Fin 4)).verify ((), bits, false) ⟨⟩).run = pure none := rfl

/-- A batch reads the set bit first, then an unset bit. -/
example : bitsInterface.batch.answer bits ([1, 3] : List (Fin 4)) 0 = true ∧
    bitsInterface.batch.answer bits ([1, 3] : List (Fin 4)) 1 = false := ⟨rfl, rfl⟩

/-- Clients importing VCVio's parallel queries see the same dependent response family. -/
example {Data : Type} (I : OracleInterface Data) : I.batch.spec = I.spec.batch := rfl

/-- Run the sequential verifier on positions one and three with a variable second answer.
Both clear openings have empty transcripts. -/
def verifyPair (second : Bool) : OracleComp world (Option PUnit) :=
  ((scheme.sequentialBatch.verifier ([1, 3] : List (Fin 4))).verify
    ((), bits, fun i => if i.val = 0 then true else second) ⟨⟩).run

/-- Both answers agree with the committed bits. -/
example : verifyPair false = pure (some ⟨⟩) := rfl

/-- The second verifier rejects even though the first answer was correct. -/
example : verifyPair true = pure none := rfl

/-- There is nothing to check in an empty batch. -/
example : ((scheme.sequentialBatch.verifier []).verify ((), bits, Fin.elim0) ⟨⟩).run =
    pure (some ⟨⟩) := rfl

/-- One commitment receives two openings. Vary the second answer and the verifier's verdict
independently to distinguish a false claim from an accepted false claim. -/
def twice (answer accepted : Bool) : scheme.OnlineExtractionTranscript where
  pp := ()
  checkpoints := [⟨bits, []⟩]
  finalLog := []
  openings := [⟨0, ⟨(1 : Fin 4), true⟩, true⟩, ⟨0, ⟨(3 : Fin 4), answer⟩, accepted⟩]

/-- An accepted false claim suffices even if the first claim was correct. -/
example : Wins (clearExtractor (ambient := world) bitsInterface) (twice true true) := by
  refine Or.inl ⟨⟨0, ⟨(3 : Fin 4), true⟩, true⟩, ?_, rfl, ⟨bits, []⟩, rfl, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · decide

/-- Two correct answers and a stable extractor leave no winning event. -/
example : ¬ Wins (clearExtractor (ambient := world) bitsInterface) (twice false true) := by
  simp +decide [Wins, OpeningDisagreement, ExtractionDrift]

/-- A rejected false claim does not count. -/
example : ¬ Wins (clearExtractor (ambient := world) bitsInterface) (twice true false) := by
  simp +decide [Wins, OpeningDisagreement, ExtractionDrift]

/-- The toy extractor reads whether the world has been queried, ignoring the commitment. -/
def logExtractor : scheme.OnlineExtractor where
  extract _ _ log := fun _ => log.isEmpty

/-- One world reply follows publication. There are no openings. -/
def changed : scheme.OnlineExtractionTranscript where
  pp := ()
  checkpoints := [⟨bits, []⟩]
  finalLog := [⟨(), true⟩]
  openings := []

/-- Publish once, then use the terminal action of the empty chain to call the world. -/
def terminalQuery : scheme.OnlineAdversary := fun _ => do
  let _ ← QueryImpl.id' (unifSpec + world + (Bits →ₒ Unit)) (.inr bits)
  return ⟨0, Fin.elim0, do
    let _ ← QueryImpl.id' (unifSpec + world) (.inr ())
    pure ⟨⟩⟩

/-- The clear protocol has no challenge nodes. -/
def noChallenges : scheme.ChallengeSampler := fun _ => ⟨fun node => PEmpty.elim node.val⟩

/-- Answer the world query affirmatively and fix any private draws to zero. -/
def replies : QueryImpl (unifSpec + world) Id where
  toFun
  | .inl bound => (0 : Fin (bound + 1))
  | .inr _ => true

/-- Publish the four bits once. The two claims target that same publication and both say
`true`, which is correct only for the first position. -/
def openTwice : scheme.OnlineAdversary := fun _ => do
  let _ ← QueryImpl.id' (unifSpec + world + (Bits →ₒ Unit)) (.inr bits)
  return ⟨2, fun _ => 0, JointBinding.fixedProver scheme 2 fun i =>
    ⟨(if i.val = 0 then (1 : Fin 4) else (3 : Fin 4)), true, pure ⟨⟩⟩⟩

/-- The game records both claims in order and computes the verdicts `true` and `false`. -/
example : evalWithAnswerFn replies (scheme.onlineExtractionGame noChallenges openTwice) =
    twice true false := rfl

/-- The batched clear scheme is correct against all adaptive choosers. -/
example (cache : world.QueryCache) :
    scheme.sequentialBatch.Correctness (pure cache) world.randomOracle
      (scheme.sequentialBatchSampler noChallenges) Set.univ 0 :=
  clear_sequentialBatch_correctness bitsInterface cache noChallenges Set.univ

/-- The terminal query appears only in the final log of this actual game run. -/
example : evalWithAnswerFn replies (scheme.onlineExtractionGame noChallenges terminalQuery) =
    changed := rfl

/-- The change at position zero witnesses drift. -/
example : ExtractionDrift logExtractor changed := by
  refine ⟨⟨bits, []⟩, by simp [changed], fun heq => ?_⟩
  have impossible : true = false := congrFun heq 0
  contradiction

/-- Publishing twice around a world query records different prefixes for the same data. -/
example : OnlineAdversary.checkpoints scheme []
    [⟨.inr bits, ()⟩, ⟨.inl (.inr ()), true⟩, ⟨.inr bits, ()⟩] =
      [⟨bits, []⟩, ⟨bits, [⟨(), true⟩]⟩] := rfl

/-- Even a true acceptance flag cannot witness a disagreement against a missing index. -/
example : ¬ Wins (clearExtractor (ambient := world) bitsInterface)
    { twice true true with checkpoints := [] } := by
  simp [Wins, OpeningDisagreement, ExtractionDrift]

/-! ### A world query during verification -/

/-- This verifier accepts exactly when the world replies `true`. Its sole query provides a
test of the verification budget independent of the opening prover. -/
def askingScheme : FunctionalCommitment world Bits bitsInterface :=
  { scheme with
    verifier := fun _ => ⟨fun _ _ => OptionT.mk do
      let answer ← QueryImpl.id' world ()
      return if answer then some PUnit.unit else none⟩ }

/-- The modified scheme retains the empty opening protocol. -/
def askingSampler : askingScheme.ChallengeSampler := noChallenges

/-- Publish once and make one claim without querying the world. -/
def openOnce : askingScheme.OnlineAdversary := fun _ => do
  let _ ← QueryImpl.id' (unifSpec + world + (askingScheme.Cm →ₒ Unit)) (.inr bits)
  return ⟨1, fun _ => 0, JointBinding.fixedProver askingScheme 1 fun _ =>
    ⟨(1 : Fin 4), true, pure ⟨⟩⟩⟩

/-- The verifier receives a positive reply, but its query is absent from the final log. -/
example : evalWithAnswerFn replies (askingScheme.onlineExtractionGame askingSampler openOnce) =
    ⟨(), [⟨bits, []⟩], [], [⟨0, ⟨(1 : Fin 4), true⟩, true⟩]⟩ := rfl

open OnlineAdversary

/-- The only claim and the empty opening transcript that the verifier receives. -/
def singleClaim : Claims askingScheme where
  L := 1
  target _ := 0
  opening := JointBinding.openings askingScheme 1 ⟨⟨(1 : Fin 4), true⟩, ⟨⟩⟩

/-- The sole entry before verification is the publication, with its unit reply. -/
def publication : QueryLog (unifSpec + world + (askingScheme.Cm →ₒ Unit)) :=
  [⟨.inr bits, ()⟩]

/-- Computing the sole verdict costs exactly one world query for every reply. -/
private theorem verification_cost (limit : ℕ) :
    IsQueryBoundP (Fin.mOfFn singleClaim.L
      (check askingScheme () (checkpoints askingScheme [] publication) singleClaim))
      (publicQuerySelector (fun _ => True)) limit ↔ 0 < limit := by
  change IsQueryBoundP ((fun reply : Bool =>
    (Fin.cons (if reply then some PUnit.unit else none).isSome Fin.elim0 : Fin 1 → Bool)) <$>
      QueryImpl.id' (unifSpec + world) (.inr ())) _ limit ↔ _
  simp [publicQuerySelector]

/-- At zero adversary queries and one publication the exact verification cost is one. -/
theorem openOnce_bounded_iff (limit : ℕ) :
    Bounded askingSampler openOnce 0 limit 1 ↔ 0 < limit := by
  have logged : simulateQ (publishImpl askingScheme)
      (play askingScheme askingSampler openOnce ()).withQueryLog =
        pure (singleClaim, publication) := rfl
  constructor
  · intro bounded
    apply (verification_cost limit).mp
    exact (bounded ()).2.1 singleClaim publication (by rw [logged, mem_support_pure_iff])
  · intro positive pp
    cases pp
    refine ⟨?_, ?_, ?_⟩
    · change IsQueryBoundP (pure singleClaim : OracleComp (unifSpec + world) _) _ 0
      exact isQueryBoundP_pure _ _ _
    · intro claims log hrun
      rw [logged, mem_support_pure_iff, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact (verification_cost limit).mpr positive
    · simp [openOnce]

/-- One verification query suffices without charging any queries to the adversary. -/
example : Bounded askingSampler openOnce 0 1 1 := (openOnce_bounded_iff 1).mpr (by decide)

/-- A zero verification budget excludes this same adversary. -/
example : ¬ Bounded askingSampler openOnce 0 0 1 := by
  simp [openOnce_bounded_iff]

end FunctionalCommitmentExtractionTest
