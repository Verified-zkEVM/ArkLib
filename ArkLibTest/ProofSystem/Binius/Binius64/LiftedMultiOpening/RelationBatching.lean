/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.RelationBatching

/-!
# Relation batching and mask folding checks

Three claims on two rounds test the Horner order. Only the second round uses a mask,
so the first round's contribution to the mask claim must remain unchanged.

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

namespace Binius.Binius64.LiftedMultiOpening.RelationBatchingTests

private def symbol (n : Nat) : Ghash := BF128Ghash.ofBitVec (BitVec.ofNat 128 n)

private def config : AdditiveFri.Batch.Config := ⟨2, 1, #[⟨0, 0, 1⟩, ⟨1, 1, 0⟩], [1], 2⟩

private def witness : RoundWitness Ghash config where
  message i x := if x.val = 0 then symbol (i.val + 2) else 0
  mask i := if i.val = 1 then some (fun x => if x.val = 0 then symbol 5 else 0) else none

private def relation (left right : Ghash) : LiteralRelation Ghash config where
  claim := symbol 2 * left + symbol 3 * right
  transparent i x := if x.val = 0 then (if i.val = 0 then left else right) else 0

run_cmd do
  let μ := symbol 6
  let gamma := some (symbol 7)
  let batched := combineRelations [relation 1 0, relation 0 1, relation (symbol 9) (symbol 10)] μ
  let left := 1 + μ ^ 2 * symbol 9
  let right := μ + μ ^ 2 * symbol 10
  let expectedClaim := symbol 2 * left + symbol 3 * right
  let expectedMask := symbol 2 * left + symbol 5 * right
  let transparents := combinedTransparents batched
  let oracles := prepareRoundOracles witness batched
  unless transparents == #[#[left, 0, 0, 0, 0, 0, 0, 0], #[right, 0]] do
    throwError "The committed multiplier tables do not use the claims' transcript order."
  unless batched.claim == expectedClaim && honestClaim oracles == expectedClaim &&
      honestMaskClaim oracles == expectedMask do
    throwError "The combined claims do not match the message and mask product sums."
  let some words := encode config oracles |
    throwError "The batched encoder rejected the fixture."
  let challenges := #[symbol 1, symbol 2, symbol 4, symbol 8]
  let some proof := prove config gaoMateerTwiddle oracles words gamma challenges |
    throwError "The batched prover rejected the fixture."
  let check := verify config gaoMateerTwiddle batched.claim
    (evaluateMultiplier config transparents) words gamma challenges
  unless proof.maskClaim == some expectedMask && (check proof #[0, 7]).isSome do
    throwError "The verifier rejected the batched relation and its honest mask claim."
  unless (check { proof with maskClaim := some (expectedMask + 1) } #[0, 7]).isNone do
    throwError "The verifier accepted a changed mask claim."

end Binius.Binius64.LiftedMultiOpening.RelationBatchingTests
