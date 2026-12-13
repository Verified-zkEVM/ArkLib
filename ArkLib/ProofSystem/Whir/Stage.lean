/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.ProofSystem.Whir.Stage.Commit
public import ArkLib.ProofSystem.Whir.Stage.Final
public import ArkLib.ProofSystem.Whir.Stage.Fold
public import ArkLib.ProofSystem.Whir.Stage.Read
public import ArkLib.ProofSystem.Whir.Stage.Sample
public import ArkLib.ProofSystem.Whir.Stage.State

/-!
# The WHIR stage library

Each stage of a WHIR level is a small script in the `protocol` notation. A WHIR system is a list of
stages per level, composed with `run` and `repeat`. This module imports the stages.

## Main definitions

* `Whir.foldRound`, `Whir.foldLoop` (`Stage/Fold.lean`): the folding rounds of a level.
* `Whir.commit`, `Whir.commitOverflow` (`Stage/Commit.lean`): the commitment of the next word, with
  headroom only or with the high part of the message sent in the clear.
* `Whir.oodBlock`, `Whir.oodSeq`, `Whir.positions`, `Whir.batchSeed`, `Whir.batchSeedOfList`,
  `Whir.batchSeedFor` (`Stage/Sample.lean`): the out-of-domain samples, the positions and the
  batching seed.
* `Whir.reply`, `Whir.readColumns`, `Whir.readColumnsWord` (`Stage/Read.lean`): the announced
  symbols and the read of the old word, which keeps the other oracles.
* `Whir.finalMessage`, `Whir.finalCheck`, `Whir.finalCheckBatched`,
  `Whir.finalCheckBatchedOfList`, `Whir.finalCheckBatchedFor`, `Whir.tail`, `Whir.terminal`
  (`Stage/Final.lean`): the last level and the end of the protocol.
* `Whir.FoldStmt`, `Whir.ReadStmt`, `Whir.wordSlot` (`Stage/State.lean`): the statements and the
  word oracle that the stages share.

## References

* [Arnon, G., Chiesa, A., Fenzi, G., and Yogev, E., *WHIR: Reed–Solomon Proximity Testing
    with Super-Fast Verification*][ACFY24]
-/
