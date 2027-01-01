/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Commitments.FunctionalCommitment.Batch
public import ArkLib.Commitments.FunctionalCommitment.Extraction
import VCVio.EvalDist.ProbabilityBounds

/-!
# Functional commitments in the clear

The clear scheme publishes the data itself. A verifier can evaluate each query directly on the
commitment, so the opening protocol has no messages or challenges. The scheme provides no hiding
or compression. It lets a compiler use the same opening and extraction interfaces for data sent
in the clear as for data represented by a Merkle root.

* `clear_correctness` proves that every honest answer passes, even when a chooser selects its
  query after seeing the data.
* `clear_fixedOracleCorrectness` proves acceptance under every fixed answer table.
  `clear_sequentialBatch_correctness` transfers this guarantee to sequential batches under
  the lazy random oracle.
* `clear_onlineExtractability` proves zero error for every choice of adversary query,
  verification query and publication budgets. The verifier checks each answer against
  exactly the data that `clearExtractor` returns.

In the reduction of [ChiesaYogev2024, Lemma 24.3.2], the prover needs the extracted data as soon
as it sees a commitment. Here it can just read the commitment. Unlike the Merkle extractor of
Chapter 18, this extractor ignores every query. In the terminology of VCVio's
`MerkleTreeMultiExtractability` game, extraction at each checkpoint therefore agrees with
extraction after the terminal query segment.

## References

* [Chiesa, A., and Yogev, E., *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024]

Parts of this file were produced with Claude (Anthropic) and Codex (OpenAI).
-/

@[expose] public section

open OracleComp OracleSpec Interactive Interaction PFunctor FreeM

namespace FunctionalCommitment

variable {ι : Type} {ambient : OracleSpec.{0, 0} ι} {Data : Type} (I : OracleInterface Data)
variable [∀ q, DecidableEq (I.spec q)]

/-- Commit by publishing the data and open by sending nothing. The verifier checks the answer
by equality in the response type of the query. Neither party uses the shared oracle. -/
abbrev clear : FunctionalCommitment ambient Data I where
  PP := Unit
  Cm := Data
  Aux := Unit
  setup := pure ()
  commit _ data := pure (data, ())
  openProtocolSpec _ := .pure ()
  prover _ _ _ _ _ _ := pure ⟨⟩
  verifier query := {
    verify stmt _ := OptionT.mk (pure
      (if I.answer stmt.2.1 query = stmt.2.2 then some PUnit.unit else none)) }

/-- The published commitment already contains the full data, regardless of the log prefix. -/
def clearExtractor : (clear (ambient := ambient) I).OnlineExtractor where
  extract _ cm _ := cm

/-- The decision in the game's oracle environment is a pure comparison. -/
theorem clear_decision (pp : Unit) (cm : Data) (query : I.Query) (response : I.spec query)
    (tr : Transcript ((clear (ambient := ambient) I).openProtocolSpec query)) :
    JointBinding.decision (clear (ambient := ambient) I) pp cm ⟨⟨query, response⟩, tr⟩ =
      pure (decide (I.answer cm query = response)) := by
  change Option.isSome <$> liftComp
    (pure (if I.answer cm query = response then some PUnit.unit else none) :
      OracleComp ambient (Option PUnit)) (unifSpec + ambient) = _
  rw [liftComp_pure, LawfulApplicative.map_pure]
  by_cases heq : I.answer cm query = response <;> simp [heq]

/-- Every adaptive chooser in any class obtains acceptance with probability one, for every
initial state distribution, ambient implementation and opening sampler. -/
theorem clear_correctness {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (chal : (clear (ambient := ambient) I).ChallengeSampler)
    (Adv : Set (clear (ambient := ambient) I).DataChooser) :
    (clear I).Correctness init impl chal Adv 0 := by
  intro chooser _
  rw [tsub_zero]
  refine le_of_eq ((prEvent_eq_one_iff _ _).2 fun verdict hverdict => ?_).symm
  have hgame := support_runGame_subset init impl ((clear I).correctnessGame chal chooser) hverdict
  simp only [correctnessGame, interact, bind_map_left, mem_support_bind_iff] at hgame
  obtain ⟨pp, -, ⟨data, _⟩, -, pair, hpair, query, -, run, -, hdecision⟩ := hgame
  change pair ∈ support
    (pure (data, ()) : OracleComp (unifSpec + ambient) (Data × Unit)) at hpair
  rw [mem_support_pure_iff] at hpair
  subst pair
  change verdict ∈ support (JointBinding.decision (clear (ambient := ambient) I) pp data
    ⟨⟨query, I.answer data query⟩, run.1⟩) at hdecision
  simpa [clear_decision, mem_support_pure_iff] using hdecision

/-- For every fixed answer table, committing in the clear returns the data itself, so the
verifier accepts its honest answer for every query. -/
theorem clear_fixedOracleCorrectness (chal : (clear (ambient := ambient) I).ChallengeSampler) :
    (clear (ambient := ambient) I).FixedOracleCorrectness chal := by
  intro _ _ _ data committed hcommitted query
  change committed ∈ support (pure (data, ()) : ProbComp (Data × Unit)) at hcommitted
  rw [mem_support_pure_iff] at hcommitted
  subst committed
  intro _ _
  change (if I.answer data query = I.answer data query then some PUnit.unit else none) =
    some PUnit.unit
  exact ite_eq_left rfl

/-- The sequential clear verifier accepts every honest batch with probability one under the
lazy random oracle, from any initial cache and for every class of adaptive choosers. -/
theorem clear_sequentialBatch_correctness [DecidableEq ι]
    [∀ query, SampleableType (ambient query)] (cache : ambient.QueryCache)
    (chal : (clear (ambient := ambient) I).ChallengeSampler)
    (choosers : Set (clear (ambient := ambient) I).sequentialBatch.DataChooser) :
    (clear I).sequentialBatch.Correctness (pure cache) ambient.randomOracle
      ((clear (ambient := ambient) I).sequentialBatchSampler chal) choosers 0 :=
  (clear_fixedOracleCorrectness (ambient := ambient) I chal).sequentialBatch.correctness
    cache choosers

/-- Every adversary has zero advantage for all budgets on adversary queries, verification
queries and publications. An accepted claim must match the commitment, and extending the
adversary's log cannot change extraction. -/
theorem clear_onlineExtractability {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl ambient (StateT σ ProbComp))
    (chal : (clear (ambient := ambient) I).ChallengeSampler) :
    (clear I).OnlineExtractability init impl chal (clearExtractor I) (fun _ _ _ => 0) := by
  intro queries verification commitments adversary _
  unfold onlineExtractionAdvantage
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun outcome houtcome hwin => ?_)
  rcases hwin with hdisagree | ⟨checkpoint, _, hdrift⟩
  · have hgame := support_runGame_subset init impl
      ((clear I).onlineExtractionGame chal adversary) houtcome
    obtain ⟨cm, _, ⟨⟨query, response⟩, tr⟩, haccepted, hwrong⟩ :=
      exists_accepted_opening_of_mem_support hgame hdisagree
    rw [clear_decision, mem_support_pure_iff] at haccepted
    exact hwrong (of_decide_eq_true haccepted.symm).symm
  · exact hdrift rfl

end FunctionalCommitment
