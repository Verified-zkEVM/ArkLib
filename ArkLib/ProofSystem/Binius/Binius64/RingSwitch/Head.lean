/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Choreo.Draw
public import ArkLib.Interactive.Composition.Reduction
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.Domain
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Spec
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Protocol
import ArkLib.Data.Probability.Instances
import ArkLib.ProofSystem.RingSwitching.PrefixHead.Soundness
import VCVio.EvalDist.ProbabilityBounds

/-!
# Binius64 single-oracle ring-switching proof

The prover sends the tensor columns, then the verifier samples the seven row challenges and
the relation-batching challenge. Batching the sole relation with coefficient one leaves it
unchanged. The product-sumcheck opening uses the same input oracle as the ring-switching
reduction; the reduction does not query or replace it.

The wire protocol appends the single-relation batching challenge `μ : Ghash` to
`RingSwitching.PrefixHead.headProtocolSpec 7 Ghash`. The row-batching collision bound
delegates directly to `RingSwitching.PrefixHead.prob_headVerify_target_collision_le` at
`ghashBasis`.

## Main definitions

* `Binius.Binius64.RingSwitch.headProtocolSpec`, `protocolSpec`: head and composed protocol trees.
* `Binius.Binius64.RingSwitch.headVerifier`, `head`, `oracleProof`: oracle verifier, head
  reduction, and composed proof.
* `Binius.Binius64.RingSwitch.headUniformDraw`, `uniformDraw`: uniform challenge samplers.

## Main statements

* `Binius.Binius64.RingSwitch.headVerifier_verifyWith`, `headVerifier_verify_honest`:
  characterization and honesty of the head verifier.
* `Binius.Binius64.RingSwitch.prob_head_target_collision_le`: collision bound `7 / 2^128` for
  a false source claim, delegated to `RingSwitching.PrefixHead`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]
* [Binius64 ring-switching verifier][binius64-ring-switch]
* [Binius64 relation batching][binius64-relation-batching]

[binius64-ring-switch]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/verifier/src/ring_switch.rs
[binius64-relation-batching]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/channel.rs

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

section

namespace Binius.Binius64.RingSwitch

open Interactive Interaction OracleComp OracleSpec
open scoped BigOperators

/-- Send the columns, sample the row tuple, and sample the relation-batching challenge. -/
def headProtocolSpec : OracleProtocolSpec :=
  .message (RingSwitch.BasisIndex → Ghash) fun _ =>
    .challenge (Fin 7 → Ghash) (.challenge Ghash .done)

/-- Compose the ring-switching head with the interactive product-sumcheck opening. -/
def protocolSpec (config : AdditiveFri.Config) : OracleProtocolSpec :=
  headProtocolSpec.append fun _ => Opening.protocolSpec Ghash config

/-- Check the columns against the source claim and forward the identical input oracle. -/
def headVerifier (config : AdditiveFri.Config) (s : ℕ) :
    OracleVerifier headProtocolSpec (RingSwitch.Statement config.challengeCount s)
      (Opening.Statement Ghash config.challengeCount)
      (Opening.inputOracle Ghash config) (Opening.inputOracle Ghash config) where
  verify stmt view := do
    let ⟨columns, row, _, _⟩ := view
    if !(RingSwitch.compatible stmt config) then failure
    let target ← OptionT.mk (pure (RingSwitch.headVerify stmt.packingPoint stmt.value columns row))
    return stmt.productClaim target row
  outputMap _ _ := OracleMap.fst _ _

/-- The head outputs the product-sum claim selected by the column check. The decision does not
depend on the input oracle or on the later relation-batching challenge. -/
theorem headVerifier_verifyWith (config : AdditiveFri.Config) {s : ℕ}
    (stmt : RingSwitch.Statement config.challengeCount s)
    (input : (Opening.inputOracle Ghash config).Data)
    (columns : RingSwitch.BasisIndex → Ghash) (row : Fin 7 → Ghash) (μ : Ghash) :
    (headVerifier config s).verifyWith stmt ⟨columns, row, μ, ⟨⟩⟩ (input, ()) =
      if RingSwitch.compatible stmt config then
        (RingSwitch.headVerify stmt.packingPoint stmt.value columns row).map
          (fun target => stmt.productClaim target row)
      else none := by
  by_cases hCompat : RingSwitch.compatible stmt config = true
  · simp [OracleVerifier.verifyWith, headVerifier, hCompat]
    cases RingSwitch.headVerify stmt.packingPoint stmt.value columns row <;> rfl
  · simp [OracleVerifier.verifyWith, headVerifier, hCompat]
    rfl

/-- For the correct evaluation and honest columns, the decision accepts for every row tuple
and relation-batching challenge. The accepted target is the packed table's product sum. -/
theorem headVerifier_verify_honest (config : AdditiveFri.Config) {s : ℕ}
    (stmt : RingSwitch.Statement config.challengeCount s)
    (witness : (Fin config.challengeCount → Fin 2) → Ghash)
    (input : (Opening.inputOracle Ghash config).Data) (row : Fin 7 → Ghash) (μ : Ghash)
    (hCompat : RingSwitch.compatible stmt config = true)
    (hValue : stmt.value = RingSwitch.sourceEvaluation stmt.packedLength stmt.packingPoint
      stmt.packedPoint stmt.surplusPoint witness) :
    let columns := RingSwitch.honestColumns stmt.packedLength stmt.packedPoint
      stmt.surplusPoint witness
    (headVerifier config s).verifyWith stmt ⟨columns, row, μ, ⟨⟩⟩ (input, ()) =
      some (stmt.productClaim (∑ y, witness y * RingSwitch.multiplierTable
        stmt.packedLength stmt.packedPoint stmt.surplusPoint row y) row) := by
  have hAccepted := RingSwitch.headVerify_honestColumns stmt.packedLength stmt.packingPoint
    stmt.packedPoint stmt.surplusPoint row witness
  rw [← hValue] at hAccepted
  dsimp only
  rw [headVerifier_verifyWith]
  simp [hCompat, hAccepted]

/-- The head's output oracle is the original interleaved input oracle on every view. -/
theorem headVerifier_output_input (config : AdditiveFri.Config) {s : ℕ}
    (stmt : RingSwitch.Statement config.challengeCount s)
    (columns : RingSwitch.BasisIndex → Ghash) (row : Fin 7 → Ghash) (μ : Ghash)
    (input : (Opening.inputOracle Ghash config).Data) :
    ((headVerifier config s).outputMap stmt ⟨columns, row, μ, ⟨⟩⟩).f (input, ()) = input := rfl

/-- Send the honest columns and pass the packed witness and input oracle to the opening. -/
def head (config : AdditiveFri.Config) (s : ℕ) :
    OracleReduction headProtocolSpec (RingSwitch.Statement config.challengeCount s)
      (Opening.inputOracle Ghash config) ((Fin config.challengeCount → Fin 2) → Ghash)
      (Opening.Statement Ghash config.challengeCount) (Opening.inputOracle Ghash config)
      ((Fin config.challengeCount → Fin 2) → Ghash) where
  prover stmt data witness :=
    let columns := RingSwitch.honestColumns stmt.packedLength stmt.packedPoint
      stmt.surplusPoint witness
    pure ⟨columns, pure fun row => pure fun _ =>
      pure ((stmt.productClaim (RingSwitch.batchColumns columns row) row, data), witness)⟩
  verifier := headVerifier config s

/-- The single-oracle proof of a source evaluation claim. The witness is the packed Boolean
table, and the input oracle is its interleaved encoding. -/
def oracleProof (config : AdditiveFri.Config) (s : ℕ) :
    OracleProof (protocolSpec config) (RingSwitch.Statement config.challengeCount s)
      (Opening.inputOracle Ghash config) ((Fin config.challengeCount → Fin 2) → Ghash) :=
  OracleProof.append (head config s) (fun _ => Opening.oracleProof config gaoMateerTwiddle)
    { outputMap := fun _ _ => OracleMap.toEmpty _
      agrees := fun _ _ _ _ _ => rfl }

/-- The proof verifier appends the product-sumcheck opening to the ring-switching head. -/
theorem oracleProof_verifier_eq_append (config : AdditiveFri.Config) (s : ℕ) :
    ∃ compatible, (oracleProof config s).verifier =
      (headVerifier config s).append
        (fun _ => (Opening.oracleProof config gaoMateerTwiddle).verifier) compatible := by
  unfold oracleProof
  exact ⟨_, rfl⟩


/-- Draw the head's row tuple and relation-batching challenge uniformly. -/
def headUniformDraw : QueryImpl (challengeSpec oracleRoles headProtocolSpec) ProbComp :=
  ⟨fun node => match node with
    | ⟨.inl _, h⟩ => nomatch h
    | ⟨.inr ⟨_, .inl _⟩, _⟩ => $ᵗ (Fin 7 → Ghash)
    | ⟨.inr ⟨_, .inr ⟨_, .inl _⟩⟩, _⟩ => $ᵗ Ghash
    | ⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, impossible⟩⟩⟩, _⟩ => impossible.elim⟩

/-- Draw the ring-switching challenges followed by the independent opening challenges. -/
@[no_expose]
def uniformDraw (config : AdditiveFri.Config) :
    QueryImpl (challengeSpec oracleRoles (protocolSpec config)) ProbComp :=
  ⟨combineDraw oracleRoles headProtocolSpec (fun _ => Opening.protocolSpec Ghash config)
    headUniformDraw (fun _ => Opening.uniformDraw Ghash config)⟩

/-- The composed sampler uses the head sampler on the prefix and the opening sampler afterward. -/
theorem uniformDraw_eq (config : AdditiveFri.Config) :
    uniformDraw config =
      ⟨combineDraw oracleRoles headProtocolSpec (fun _ => Opening.protocolSpec Ghash config)
        headUniformDraw (fun _ => Opening.uniformDraw Ghash config)⟩ := by
  unfold uniformDraw
  rfl

/-- Uniform challenge sampler synthesis for `headProtocolSpec`. -/
instance instHasUniformChallengesHeadProtocolSpec :
    Choreo.HasUniformChallenges headProtocolSpec :=
  Choreo.HasUniformChallenges.message _ _

/-- Uniform challenge sampler synthesis for `protocolSpec config`. -/
instance instHasUniformChallengesProtocolSpec (config : AdditiveFri.Config) :
    Choreo.HasUniformChallenges (protocolSpec config) :=
  Choreo.HasUniformChallenges.append _ _

/-- The explicit head uniform sampler matches the canonical `challengeQueryImpl`. -/
theorem headUniformDraw_eq_challengeQueryImpl :
    headUniformDraw = challengeQueryImpl oracleRoles headProtocolSpec := by
  apply QueryImpl.ext
  rintro ⟨node, h⟩
  rcases node with ⟨⟨⟩, impossible⟩ | ⟨cols, rest⟩
  · exact nomatch h
  · rcases rest with ⟨⟨⟩⟩ | ⟨⟨⟩, rest'⟩
    · rfl
    · rcases rest' with ⟨⟨⟩⟩ | ⟨⟨⟩, impossible⟩
      · rfl
      · exact impossible.elim

/-- The explicit composed sampler matches the canonical `challengeQueryImpl`. -/
theorem uniformDraw_eq_challengeQueryImpl (config : AdditiveFri.Config) :
    uniformDraw config = challengeQueryImpl oracleRoles (protocolSpec config) := by
  have hHead := headUniformDraw_eq_challengeQueryImpl
  have hOpen := Opening.uniformDraw_eq_challengeQueryImpl Ghash config
  rw [Choreo.challengeQueryImpl_eq_uniformDraw headProtocolSpec] at hHead
  rw [Choreo.challengeQueryImpl_eq_uniformDraw (Opening.protocolSpec Ghash config)] at hOpen
  have hAppend := Choreo.uniformDraw_append headProtocolSpec
    (fun _ => Opening.protocolSpec Ghash config)
  rw [uniformDraw_eq, Choreo.challengeQueryImpl_eq_uniformDraw (protocolSpec config)]
  change QueryImpl.mk _ = QueryImpl.mk (Choreo.uniformDraw
    (headProtocolSpec.append fun _ => Opening.protocolSpec Ghash config))
  rw [hAppend]
  congr 1
  exact congrArg₂ (combineDraw oracleRoles headProtocolSpec
    (fun _ => Opening.protocolSpec Ghash config))
    (congrArg QueryImpl.toFun hHead)
    (funext fun _ => congrArg QueryImpl.toFun hOpen)

end Binius.Binius64.RingSwitch

end

/-! ### The Binius64 ring-switching head's collision bound

A false source claim can reach the honest product-sum target only if the
transmitted columns collide with the honest columns under the uniform row draw.
-/

section

namespace Binius.Binius64.RingSwitch

open Encoding Interactive OracleComp Probability
open scoped BigOperators Binius.Binius64 NNReal ENNReal


private theorem headVerifier_target (config : AdditiveFri.Config) {s : ℕ}
    (stmt : RingSwitch.Statement config.challengeCount s)
    (input : (Opening.inputOracle Ghash config).Data)
    (columns : RingSwitch.BasisIndex → Ghash) (row : Fin 7 → Ghash) (μ : Ghash) :
    ((headVerifier config s).verifyWith stmt ⟨columns, row, μ, ⟨⟩⟩ (input, ())).map
        Opening.Statement.target =
      if RingSwitch.compatible stmt config then
        RingSwitch.headVerify stmt.packingPoint stmt.value columns row
      else none := by
  rw [headVerifier_verifyWith]
  split <;> simp [Option.map_map, Function.comp_def, RingSwitch.Statement.productClaim]

/-- For a false source evaluation, the probability that the head accepts with the honest
product-sum target is at most seven divided by the GHASH field cardinality.
The source, witness, prover columns and input oracle are fixed before drawing the row tuple.
The later relation-batching challenge does not affect this check. -/
theorem prob_head_target_collision_le (config : AdditiveFri.Config) {s : ℕ}
    (stmt : RingSwitch.Statement config.challengeCount s) (witness : PackedWitness config)
    (input : (Opening.inputOracle Ghash config).Data)
    (columns : RingSwitch.BasisIndex → Ghash) (μ : (Fin 7 → Ghash) → Ghash)
    (hFalse : stmt.value ≠ statementEvaluation config stmt witness) :
    Pr{let row ← $ᵗ (Fin 7 → Ghash)}[
      ((headVerifier config s).verifyWith stmt ⟨columns, row, μ row, ⟨⟩⟩ (input, ())).map
        Opening.Statement.target =
        some (∑ y, witness y * RingSwitch.multiplierTable stmt.packedLength stmt.packedPoint
          stmt.surplusPoint row y)] ≤ ((7 : ℝ≥0) / (2 ^ 128 : ℝ≥0) : ℝ≥0) := by
  by_cases hCompat : RingSwitch.compatible stmt config = true
  · have hBound := RingSwitching.PrefixHead.prob_headVerify_target_collision_le
      ghashBasis stmt.packedLength stmt.packingPoint stmt.packedPoint stmt.surplusPoint
      stmt.value witness columns hFalse
    rw [card_ghash] at hBound
    refine (prEvent_mono _ _ _ fun row hEvent => ?_).trans
      (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hBound)
    rw [headVerifier_target] at hEvent
    simpa [hCompat] using hEvent
  · apply le_of_eq_of_le _ bot_le
    apply prEvent_eq_zero_of_forall_not
    intro row
    rw [headVerifier_target]
    simp [hCompat]

end Binius.Binius64.RingSwitch

end
