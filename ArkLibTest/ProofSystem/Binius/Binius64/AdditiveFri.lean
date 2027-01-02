/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri

/-!
# Executable single-oracle FRI tests

These small tests exercise the oracle schedule, query consistency, and repetition check.
The Rust fixtures test the same operations with concrete GHASH twiddles.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

namespace ArkLibTest.Binius64.AdditiveFri

open Binius.Binius64.AdditiveFri

-- Choosing Boolean challenges and zero twiddles makes the expected values explicit.
private def config (foldArities : List Nat) : Config where
  logDimension := 1
  logInvRate := 1
  logBatchSize := 1
  foldArities := foldArities
  queryCount := 2

private def input : Array Int := #[1, 2, 3, 4, 1, 2, 3, 4]

private def challenges : Array Int := #[1, 0]

private def twiddle (_ _ : Nat) : Int := 0

run_cmd do
  unless foldPair (0 : Int) 1 6 9 == 3 do
    throwError "The Reed–Solomon fold at one did not select the inverse-butterfly slope."
  unless prove (config []) twiddle input challenges == some #[#[2, 4, 2, 4]] do
    throwError "Unexpected oracle word after the lane fold."
  unless prove (config [1]) twiddle input challenges == some #[#[2, 4, 2, 4], #[2, 2]] do
    throwError "Unexpected oracle words in the schedule with an intermediate fold."
  unless verify (config []) twiddle input challenges #[#[2, 4, 2, 4]] #[0, 3] == some 2 do
    throwError "The query verifier rejected an honest word with a final fold."
  unless verify (config [1]) twiddle input challenges #[#[2, 4, 2, 4], #[2, 2]] #[0, 3] == some 2 do
    throwError "The query verifier rejected honest words with an intermediate fold."
  unless (verify (config [1]) twiddle input challenges #[#[2, 4, 2, 0], #[2, 2]] #[0, 3]).isNone do
    throwError "The query verifier accepted a changed symbol at an opened position."
  let oversize := #[#[2, 4, 2, 4, 9], #[2, 2]]
  unless (verify (config [1]) twiddle input challenges oversize #[0, 3]).isNone do
    throwError "The verifier accepted an oversized intermediate oracle."
  unless (verify (config []) twiddle input challenges #[#[2, 4, 3, 4]] #[0, 1]).isNone do
    throwError "The verifier accepted a terminal fold that was not constant."
  unless (verify (config []) twiddle input challenges #[#[2, 4, 2, 4]] #[0]).isNone do
    throwError "The verifier accepted a transcript with a missing query."
  unless (verify (config []) twiddle input challenges #[#[2, 4, 2, 4]] #[0, 4]).isNone do
    throwError "The verifier accepted an out-of-domain query."
  unless (prove (config [2]) twiddle input challenges).isNone do
    throwError "The prover accepted a schedule with too many folds."

private def recordRead (round index : Nat) : OptionT (StateM (Array (Nat × Nat))) Int :=
  OptionT.mk do
    modify (·.push (round, index))
    return match round with
      | 0 => input[index]?
      | 1 => (#[2, 4, 2, 4] : Array Int)[index]?
      | 2 => (#[2, 2] : Array Int)[index]?
      | _ => none

run_cmd do
  let verifier := verifyQueriesM (config [1]) twiddle recordRead
    (readBlockM recordRead 2 0 2) challenges #[0, 3]
  let (value, trace) := verifier.run.run #[]
  unless value == some 2 do
    throwError "The oracle reader changed the result of the query verifier."
  let expected := #[(0, 0), (0, 1), (0, 6), (0, 7), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1)]
  unless trace == expected do
    throwError "Query reads did not follow the oracle schedule."

end ArkLibTest.Binius64.AdditiveFri
