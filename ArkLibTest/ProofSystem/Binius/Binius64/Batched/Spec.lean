/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.EndToEnd

/-!
# Prepared batched opening checks

One round is unmasked and has three variables; the other is masked and has one variable.
The masked witness repeats on the lowest shared coordinate, but its multiplier does not.
-/

namespace Binius.Binius64.Batched.Tests

private def symbol (n : Nat) : Ghash := BF128Ghash.ofBitVec (BitVec.ofNat 128 n)

private def config : AdditiveFri.Batch.Config := ⟨2, 1, #[⟨0, 0, 1⟩, ⟨1, 1, 0⟩], [1], 2⟩

private def oracles : Array (RoundOracle Ghash) :=
  #[⟨Array.replicate 8 1, none, Array.replicate 8 1⟩,
    ⟨#[symbol 5, symbol 6], some #[symbol 7, symbol 8], #[1, 0]⟩]

private def queries := #[0, 7]

run_cmd do
  unless honestClaim oracles == symbol 5 && honestMaskClaim oracles == symbol 7 do
    throwError "The combined original or mask claim does not match the fixture."
  let some codewords := encode config oracles | throwError "The encoder rejected the input."
  let evaluate := evaluateMultiplier config (oracles.map (·.transparent))
  let challenges := #[1, 0, 0, 0]
  let some proof := prove config gaoMateerTwiddle oracles codewords (some 1) challenges |
    throwError "The prover rejected the mixed batch."
  unless proof.maskClaim == some (symbol 7) && proof.messages.rounds.size == 4 do
    throwError "The mask fold did not leave exactly four sumcheck rounds."
  unless proof.messages.rounds[0]? == some ⟨0, 1⟩ do
    throwError "The first oracle-index polynomial has unexpected coefficients."
  let check := verify config gaoMateerTwiddle (symbol 5) evaluate codewords
  unless check (some 1) challenges proof queries == some (symbol 7) do
    throwError "The opening did not recover the selected mask cell."
  unless (check (some 1) challenges { proof with maskClaim := none } queries).isNone do
    throwError "The verifier accepted a missing mask claim."
  unless (check none challenges proof queries).isNone do
    throwError "The verifier accepted a missing mask challenge."
  let last := proof.messages.rounds.set! 3 ⟨0, 0⟩
  let altered := { proof with messages := { proof.messages with rounds := last } }
  unless (check (some 1) challenges altered queries).isNone do
    throwError "The verifier accepted a changed last sumcheck polynomial."
  let repeated := #[1, 1, 0, 0]
  let some repeatedProof := prove config gaoMateerTwiddle oracles codewords (some 1) repeated |
    throwError "The prover rejected a point in the repeated witness support."
  unless evaluate #[1, 0, 0] #[1] == 0 do
    throwError "The lifted multiplier retained a repeated witness coordinate."
  unless check (some 1) repeated repeatedProof queries == some (symbol 7) do
    throwError "The repeated witness coordinate did not retain the local evaluation."

run_cmd do
  let malformed : AdditiveFri.Batch.Config := { config with oracles := #[⟨0, 0, 1⟩, ⟨1, 1, 1⟩] }
  unless (encode malformed oracles).isNone do
    throwError "The opening accepted a masked round with later lane challenges."
  let malformed : AdditiveFri.Batch.Config := { config with oracles := #[⟨0, 0, 1⟩, ⟨1, 0, 1⟩] }
  unless !hasOpeningProfile malformed do
    throwError "The opening accepted a lifted round with later lane challenges."
  let plain : AdditiveFri.Batch.Config := { config with oracles := #[⟨0, 0, 1⟩] }
  let plainOracles := oracles.extract 0 1
  let some codewords := encode plain plainOracles |
    throwError "The encoder rejected the unmasked batch."
  let challenges := #[0, 0, 0]
  let some proof := prove plain gaoMateerTwiddle plainOracles codewords none challenges |
    throwError "The prover rejected the unmasked batch."
  let evaluate := evaluateMultiplier plain (plainOracles.map (·.transparent))
  unless proof.maskClaim.isNone && verify plain gaoMateerTwiddle 0 evaluate codewords none
      challenges proof queries == some 1 do
    throwError "The unmasked opening did not agree with the witness."
  unless (verify plain gaoMateerTwiddle 0 evaluate codewords (some 1)
      challenges proof queries).isNone do
    throwError "The verifier accepted an unsolicited mask challenge."

run_cmd do
  let transparents := oracles.map RoundOracle.transparent
  let zeta := #[symbol 2]
  let rho := #[symbol 3, symbol 4, symbol 7]
  let point := zeta ++ rho
  let expected := RingSwitching.Packing.ProductSumcheck.Computable.evalTable
    (multiplierTable config transparents) (fun i => point.getD i.val 0)
  unless evaluateMultiplier config transparents rho zeta == expected do
    throwError "The per-oracle evaluator disagreed with the full multiplier at a field point."
  let gamma := some (symbol 11)
  let witness := RingSwitching.Packing.ProductSumcheck.Computable.evalTable
    (witnessTable config oracles gamma) (fun i => point.getD i.val 0)
  let some codewords := encode config oracles | throwError "The encoder rejected the mixed batch."
  let some proof := prove config gaoMateerTwiddle oracles codewords gamma point |
    throwError "The prover rejected the mixed batch at a non-Boolean point."
  let result := verify config gaoMateerTwiddle (honestClaim oracles)
    (evaluateMultiplier config transparents) codewords gamma point proof queries
  unless result == some witness do
    throwError "The batched opening disagreed with the combined witness evaluation."

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``sum_booleanTable_eq_openingTarget, ``evaluateMultiplier_eq_evalTable,
      ``verify_prove_eq_evalTable, ``exists_encode_prove_verify] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "{name} depends on unexpected axioms: {axioms}"

end Binius.Binius64.Batched.Tests
