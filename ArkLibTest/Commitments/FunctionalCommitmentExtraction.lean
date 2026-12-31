/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import ArkLib.Commitments.FunctionalCommitment.Batch
import ArkLib.Commitments.FunctionalCommitment.Clear

/-!
# Examples of batched queries and online extraction

The clear verifier checks the claimed bit of a four-bit function. A two-position batch
distinguishes the order of the answers. The transcript examples isolate the two ways to win
the game used for [ChiesaYogev2024, Lemma 24.3.2]. A deliberately incorrect acceptance bit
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

end FunctionalCommitmentExtractionTest
