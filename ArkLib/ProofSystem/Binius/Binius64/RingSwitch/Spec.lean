/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Spec
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Table
public import ArkLib.ProofSystem.Binius.Binius64.Encoding.Trace
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Correctness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.SpecCorrectness

/-!
# Single-oracle Binius64 ring-switching opening

The input statement is an evaluation claim for the bit table. The prover uses the packed
witness to send a tensor column table and to run the product-sumcheck opening. The verifier
checks the columns against the original claim, batches them with seven challenges, then uses
the prefix ring-switching multiplier in the opening.

The array verifier and prover consume explicit verifier challenges. Their scope is the interactive
oracle layer: input and prover oracles are words, not Merkle commitments.

## Main definitions

* `Statement`
* `Messages`
* `Statement.productClaim`
* `compatible`
* `encode`

## Main statements

* `prove_verify_of_fri_evaluation`
* `verify_prove_eq_evalTable`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

section

namespace Binius.Binius64.RingSwitch

open RingSwitching.Packing.TensorPrefix.Computable (materialize)

/-- The source evaluation claim. The point is split into packing coordinates, packed-table
coordinates, and any extra coordinates above the length of that table. -/
structure Statement (n s : ℕ) where
  /-- The coordinates of the bits within a packed field element. -/
  packingPoint : Fin 7 → Ghash
  /-- The coordinates of the packed Boolean table. -/
  packedPoint : Fin n → Ghash
  /-- The evaluation coordinates whose Boolean indices are fixed to zero on the support. -/
  surplusPoint : Fin s → Ghash
  /-- The number of used packed cells, before padding. -/
  packedLength : ℕ
  /-- The claimed evaluation of the source bit table. -/
  value : Ghash

/-- The ring-switching column table followed by the product-sumcheck opening. -/
structure Messages where
  /-- The tensor columns sent before the row-batching challenge. -/
  columns : RingSwitch.BasisIndex → Ghash
  /-- The prover's product-sumcheck messages and folded oracle words. -/
  opening : Opening.Messages Ghash

/-- The product-sum claim obtained from the ring-switching head. The multiplier ignores
padding cells and accounts for the surplus source coordinates. -/
def Statement.productClaim {n s : ℕ} (stmt : Statement n s) (target : Ghash)
    (row : Fin 7 → Ghash) : Opening.Statement Ghash n where
  target := target
  multiplier := RingSwitch.multiplierTable stmt.packedLength stmt.packedPoint stmt.surplusPoint row
  evaluateMultiplier := RingSwitch.evaluateMultiplier stmt.packedLength stmt.packedPoint
    stmt.surplusPoint row
  evaluateMultiplier_eq point := by
    rw [RingSwitch.evaluateMultiplier_eq_eval_mle,
      RingSwitching.Packing.ProductSumcheck.Computable.evalTable_eq]

/-- Check the fold schedule, GHASH domain size, and shape of the source evaluation point. -/
def compatible {n s : ℕ} (statement : Statement n s) (config : AdditiveFri.Config) : Bool :=
  config.isValid && 0 < config.logLength && config.logLength < 128 &&
    config.challengeCount == n && statement.packedLength ≤ 2 ^ n

/-- Apply the configured interleaved encoder to the packed witness. The array includes the
zero padding out to the full Boolean cube. -/
def encode (config : AdditiveFri.Config) (packed : Array Ghash) : Option (Array Ghash) :=
  Encoding.encodeInterleaved config.logDimension config.logInvRate config.logBatchSize packed

/-- Produce the honest column, sumcheck and folded-word messages from the packed witness.
The initial oracle is encoded from the same packed table used in sumcheck. -/
def prove {n s : ℕ} (statement : Statement n s) (config : AdditiveFri.Config)
    (packed : Array Ghash) (rowChallenge : Fin 7 → Ghash) (challenges : Array Ghash) :
    Option (Array Ghash × Messages) := do
  if !compatible statement config ||
      !(packed.extract statement.packedLength packed.size).all (· == 0) then
    failure
  let input ← encode config packed
  let table := RingSwitch.packedTable (n := n) packed
  let columns := RingSwitch.honestColumns statement.packedLength statement.packedPoint
    statement.surplusPoint table
  let multiplier := RingSwitch.multiplierTable statement.packedLength statement.packedPoint
    statement.surplusPoint rowChallenge
  let opening ← Opening.prove config gaoMateerTwiddle (materialize multiplier) table input
    challenges
  return (input, ⟨columns, opening⟩)

/-- Check the source claim and return the packed polynomial's evaluation on acceptance.
The initial oracle and all prover words are read as ideal oracle words. -/
def verify {n s : ℕ} (statement : Statement n s) (config : AdditiveFri.Config)
    (input : Array Ghash) (rowChallenge : Fin 7 → Ghash) (challenges : Array Ghash)
    (messages : Messages) (queries : Array Nat) : Option Ghash := do
  if !compatible statement config then failure
  let target ← RingSwitch.headVerify statement.packingPoint statement.value messages.columns
    rowChallenge
  let claim := statement.productClaim target rowChallenge
  let evaluate (point : Array Ghash) := claim.evaluateMultiplier fun i => point[i.val]?.getD 0
  Opening.verify config gaoMateerTwiddle claim.target evaluate input challenges
    messages.opening queries

end Binius.Binius64.RingSwitch

end

/-! ### Completeness of the array single-oracle opening

The ring-switching head reduces the source evaluation to a product sum. On an exact
encoding, the generated FRI words pass the query checks and yield the packed witness's
evaluation. The opening verifier then accepts the honest sumcheck messages.
-/

section

namespace Binius.Binius64.RingSwitch

open CompPoly
open RingSwitch (packedTable)
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable)
open RingSwitching.Packing.TensorPrefix.Computable (materialize_eq)

/-- The truthful input, honest ring-switching and sumcheck messages, and successful FRI
evaluation produce an accepted opening returning the packed witness's evaluation. -/
theorem prove_verify_of_fri_evaluation (config : AdditiveFri.Config) {s : ℕ}
    (statement : Statement config.challengeCount s) (packed input : Array Ghash)
    (rowChallenge : Fin 7 → Ghash) (challenges : Array Ghash)
    (folds : Array (Array Ghash)) (queries : Array Nat)
    (hCompatible : compatible statement config = true)
    (hPadding : ∀ x ∈ packed.extract statement.packedLength packed.size, x = 0)
    (hValue : statement.value = RingSwitch.sourceEvaluation statement.packedLength
      statement.packingPoint statement.packedPoint statement.surplusPoint (packedTable packed))
    (hEncode : encode config packed = some input)
    (hChallenges : challenges.size = config.challengeCount)
    (hFolds : AdditiveFri.prove config gaoMateerTwiddle input challenges = some folds)
    (hFri : AdditiveFri.verify config gaoMateerTwiddle input challenges folds queries =
      some (evalTable (packedTable packed)
        (fun (i : Fin config.challengeCount) => challenges[i.val]?.getD 0))) :
    ∃ messages, prove statement config packed rowChallenge challenges = some (input, messages) ∧
      verify statement config input rowChallenge challenges messages queries =
        some (evalTable (packedTable packed)
          (fun (i : Fin config.challengeCount) => challenges[i.val]?.getD 0)) := by
  let witness := packedTable (n := config.challengeCount) packed
  let columns := RingSwitch.honestColumns statement.packedLength statement.packedPoint
    statement.surplusPoint witness
  let multiplier := RingSwitch.multiplierTable statement.packedLength statement.packedPoint
    statement.surplusPoint rowChallenge
  let rounds := CompressedSumcheck.honestRounds multiplier witness challenges
  let messages : Messages := ⟨columns, ⟨rounds, folds⟩⟩
  have hPaddingCheck :
      (packed.extract statement.packedLength packed.size).all (· == 0) = true := by
    exact Array.all_eq_true_iff_forall_mem.mpr (by simpa using hPadding)
  have hProve : prove statement config packed rowChallenge challenges = some (input, messages) := by
    unfold prove
    rw [hCompatible, hPaddingCheck]
    simp [hEncode, Opening.prove, hFolds, materialize_eq,
      messages, columns, rounds, multiplier, witness]
  have hHead : RingSwitch.headVerify statement.packingPoint statement.value columns rowChallenge =
      some (∑ y, multiplier y * witness y) := by
    rw [hValue]
    simpa only [columns, multiplier, witness, mul_comm] using
      RingSwitch.headVerify_honestColumns statement.packedLength statement.packingPoint
        statement.packedPoint statement.surplusPoint rowChallenge witness
  let target := ∑ y, multiplier y * witness y
  let claim := statement.productClaim target rowChallenge
  let evaluate (point : Array Ghash) := claim.evaluateMultiplier fun i => point[i.val]?.getD 0
  have hEvaluate : evaluate challenges =
      evalTable multiplier (fun i => challenges[i.val]?.getD 0) :=
    claim.evaluateMultiplier_eq _
  refine ⟨messages, hProve, ?_⟩
  simp only [verify, hCompatible, Bool.not_true, Bool.false_eq_true, ite_false]
  change (RingSwitch.headVerify statement.packingPoint statement.value columns rowChallenge >>= _) =
    _
  rw [hHead]
  exact Opening.verify_honestRounds config gaoMateerTwiddle multiplier witness input challenges
    folds queries hChallenges evaluate hEvaluate hFri

private theorem compatible_domain {n s : ℕ} (statement : Statement n s) (config :
  AdditiveFri.Config)
    (h : compatible statement config = true) :
    config.isValid = true ∧ 0 < config.logLength ∧ config.logLength < 128 := by
  simp [compatible] at h
  tauto

private theorem verify_prove_eq_evalTable_of_encode (config : AdditiveFri.Config) {s : ℕ}
    (statement : Statement config.challengeCount s) (packed input : Array Ghash)
    (rowChallenge : Fin 7 → Ghash) (challenges : Array Ghash) (queries : Array Nat)
    (hCompatible : compatible statement config = true)
    (hPadding : ∀ x ∈ packed.extract statement.packedLength packed.size, x = 0)
    (hValue : statement.value = RingSwitch.sourceEvaluation statement.packedLength
      statement.packingPoint statement.packedPoint statement.surplusPoint (packedTable packed))
    (hEncode : encode config packed = some input)
    (hChallenges : challenges.size = config.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.logLength) :
    ∃ messages, prove statement config packed rowChallenge challenges = some (input, messages) ∧
      verify statement config input rowChallenge challenges messages queries =
        some (evalTable (packedTable packed)
          (fun (i : Fin config.challengeCount) => challenges[i.val]?.getD 0)) := by
  have hParams := compatible_domain statement config hCompatible
  have hSize : input.size = 2 ^ config.logInputLength :=
    Encoding.size_of_encodeInterleaved hEncode
  obtain ⟨folds, terminal, hFolds, hLast, _⟩ :=
    AdditiveFri.verifyQueries_eq_checkRepetitionWord_of_prove config gaoMateerTwiddle input
      challenges queries hParams.1 hSize hChallenges hQueryCount hQueries
  have hTerminal : (AdditiveFri.honestTrace config gaoMateerTwiddle input challenges).getLast? =
      some terminal := by
    have hTrace := AdditiveFri.prove_eq_honestTrace config gaoMateerTwiddle input challenges
      hParams.1 hSize hChallenges
    have hWords := Option.some.inj (hFolds.symm.trans hTrace)
    simpa [hWords] using hLast
  have hEval := Encoding.checkRepetitionWord_of_encoded_trace config hParams.2.2 hParams.1
    hChallenges hEncode hTerminal
  have hFri := AdditiveFri.verify_eq_checkRepetitionWord_of_prove config gaoMateerTwiddle input
    challenges queries folds hParams.1 hSize hChallenges hQueryCount hQueries hFolds
  rw [hLast] at hFri
  have hFriEval : AdditiveFri.verify config gaoMateerTwiddle input challenges folds queries =
      some (evalTable (packedTable packed)
        (fun (i : Fin config.challengeCount) => challenges[i.val]?.getD 0)) := by
    rw [evalTable_packed_eq_evalMle packed challenges hChallenges]
    exact hFri.trans hEval
  exact prove_verify_of_fri_evaluation config statement packed input rowChallenge challenges
    folds queries hCompatible hPadding hValue hEncode hChallenges hFolds hFriEval

/-- For any valid fold schedule, the prover encodes a correctly sized and zero-padded
witness and opens its true source claim. Every in-bounds query tuple accepts and returns
the packed witness's evaluation at the supplied field challenges. -/
theorem verify_prove_eq_evalTable (config : AdditiveFri.Config) {s : ℕ}
    (statement : Statement config.challengeCount s) (packed : Array Ghash)
    (rowChallenge : Fin 7 → Ghash) (challenges : Array Ghash) (queries : Array Nat)
    (hCompatible : compatible statement config = true)
    (hPacked : packed.size = 2 ^ config.challengeCount)
    (hPadding : ∀ x ∈ packed.extract statement.packedLength packed.size, x = 0)
    (hValue : statement.value = RingSwitch.sourceEvaluation statement.packedLength
      statement.packingPoint statement.packedPoint statement.surplusPoint (packedTable packed))
    (hChallenges : challenges.size = config.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.logLength) :
    ∃ input messages, encode config packed = some input ∧
      prove statement config packed rowChallenge challenges = some (input, messages) ∧
      verify statement config input rowChallenge challenges messages queries =
        some (evalTable (packedTable packed)
          (fun (i : Fin config.challengeCount) => challenges[i.val]?.getD 0)) := by
  have hParams := compatible_domain statement config hCompatible
  obtain ⟨input, hEncode⟩ := Encoding.exists_encodeInterleaved packed hParams.2.1 hParams.2.2
    (logBatchSize :=
      config.logBatchSize) (by simpa only [AdditiveFri.Config.challengeCount, Nat.add_comm]
      using hPacked)
  obtain ⟨messages, hProve, hVerify⟩ := verify_prove_eq_evalTable_of_encode config statement
    packed input rowChallenge challenges queries hCompatible hPadding hValue hEncode hChallenges
    hQueryCount hQueries
  exact ⟨input, messages, hEncode, hProve, hVerify⟩

end Binius.Binius64.RingSwitch

end
