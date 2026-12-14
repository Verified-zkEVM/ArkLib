/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Security.Batch
public import ArkLib.ProofSystem.Whir.Security.Candidates
public import ArkLib.ProofSystem.Whir.Security.Commit
public import ArkLib.ProofSystem.Whir.Security.Final
public import ArkLib.ProofSystem.Whir.Security.Fold
public import ArkLib.ProofSystem.Whir.Security.LinearSolve
public import ArkLib.ProofSystem.Whir.Security.Positions
public import ArkLib.ProofSystem.Whir.Security.Read
public import ArkLib.ProofSystem.Whir.Security.Sample

/-!
# Security of the WHIR stages

Round-by-round knowledge soundness of the stages of a WHIR level, with a candidate-list invariant
between the stages. This module imports the security statements of the stages.

## Main definitions

* `Whir.candidates`, `Whir.CandidateRel`, `Whir.MultiCandidate` (`Security/Candidates.lean`):
  the candidate list of a word and the relations between the stages.
* `Whir.solveLinearMulti`, `Whir.solveLinearMultiBudgetedProgram` (`Security/LinearSolve.lean`):
  simultaneous Gaussian elimination and its arithmetic budget.
* `Whir.foldRoundKnowledgeStateFunction`, `Whir.foldRoundBadEvents`, `Whir.foldRoundExtract`
  (`Security/Fold.lean`): the state function, the bad events and the extractor of a folding round.
* `Whir.commitKnowledgeStateFunction`, `Whir.commitOverflowKnowledgeStateFunction`
  (`Security/Commit.lean`): the state functions of the commitment stages.
* `Whir.oodInRel`, `Whir.oodOutRel`, `Whir.oodStepKnowledgeStateFunction`,
  `Whir.oodBlockKnowledgeStateFunction` (`Security/Sample.lean`): the relations and the state
  functions of the out-of-domain samples.
* `Whir.positionsKnowledgeStateFunction`, `Whir.replyKnowledgeStateFunction`
  (`Security/Positions.lean`): the state functions of the position sample and the reply.
* `Whir.readInRel`, `Whir.readOutRel`, `Whir.readColumnsKnowledgeStateFunction`
  (`Security/Read.lean`): the relations and the state function of the read stage.
* `Whir.batchSeedKnowledgeStateFunction` and its `OfList` and `For` variants
  (`Security/Batch.lean`): the state functions of the batching seed.
* `Whir.finalMessageKnowledgeStateFunction`, `Whir.finalCheckKnowledgeStateFunction`,
  `Whir.finalCheckBatchedKnowledgeStateFunction`, `Whir.terminalKnowledgeStateFunction`
  (`Security/Final.lean`): the state functions of the closing stages.

## Main statements

* `Whir.card_candidates_le_johnson`: the Johnson bound for the candidate list.
* `Whir.solveLinearMulti_spec`, `Whir.mem_decodeTrials`: recovery from sufficiently many correct
  columns in the folded agreement set.
* `Whir.foldRound_rbrKnowledgeSoundness`, `Whir.foldLoop_rbrKnowledgeSoundness`: the folding round
  and the folding loop.
* `Whir.commit_rbrKnowledgeSoundness`, `Whir.commitOverflow_rbrKnowledgeSoundness`: the
  commitment stages.
* `Whir.oodStep_rbrKnowledgeSoundness`, `Whir.oodBlock_rbrKnowledgeSoundness`,
  `Whir.oodSeq_rbrKnowledgeSoundness`: the out-of-domain samples.
* `Whir.positions_rbrKnowledgeSoundness`, `Whir.reply_rbrKnowledgeSoundness`: the position sample
  and the reply.
* `Whir.readColumns_rbrKnowledgeSoundness`: the read of the columns, and
  `Whir.readOutRel_eq_batchInRel` (`Security/Batch.lean`): its output relation is the input
  relation of the batching stage.
* `Whir.batchSeed_rbrKnowledgeSoundness`, `Whir.batchSeedOfList_rbrKnowledgeSoundness`,
  `Whir.batchSeedFor_rbrKnowledgeSoundness`: the batching seed.
* `Whir.finalMessage_rbrKnowledgeSoundness`, `Whir.finalCheck_rbrKnowledgeSoundness`,
  `Whir.finalCheckBatched_rbrKnowledgeSoundness`, `Whir.tail_rbrKnowledgeSoundness`,
  `Whir.terminal_rbrKnowledgeSoundness`: the closing stages.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/
