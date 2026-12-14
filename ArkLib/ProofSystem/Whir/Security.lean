/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Security.Candidates
public import ArkLib.ProofSystem.Whir.Security.Commit
public import ArkLib.ProofSystem.Whir.Security.Fold
public import ArkLib.ProofSystem.Whir.Security.LinearSolve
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

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
* [Bünz, B., Chiesa, A., Fenzi, G., Wang, W., *Linear-Time Accumulation Schemes*, ePrint
  2025/753][BCFW25]
-/
