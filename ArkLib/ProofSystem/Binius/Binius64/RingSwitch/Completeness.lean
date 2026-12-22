/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Head
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Protocol
public import ArkLib.Interactive.Security.Composition.Completeness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Completeness

/-!
# Completeness of the Binius64 ring-switching head

On an exact input, every verifier challenge leads to the claimed product sum and
the same input oracle, ready for the Binius64 opening.

## Main statements

* `head_perfectCompleteness`
* `oracleProof_perfectCompleteness`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

section

namespace Binius.Binius64.RingSwitch

open Encoding Interactive Interaction OracleComp OracleSpec
open Binius.Binius64.Opening (productClaimRelation)
open PFunctor FreeM Interaction.TwoParty.Lens
open scoped BigOperators ENNReal

private def rowNode (columns : RingSwitch.BasisIndex → Ghash) :
    ChallengeNode oracleRoles headProtocolSpec :=
  ⟨.inr ⟨columns, .inl ⟨⟩⟩, rfl⟩

private def batchNode (columns : RingSwitch.BasisIndex → Ghash) :
    ChallengeNode oracleRoles headProtocolSpec :=
  ⟨.inr ⟨columns, .inr ⟨⟨⟩, .inl ⟨⟩⟩⟩, rfl⟩

private abbrev Claim (config : AdditiveFri.Config) :=
  OracleVerifier.Output (Opening.Statement Ghash config.challengeCount)
    (Opening.inputOracle Ghash config)

private abbrev HeadOutcome (config : AdditiveFri.Config) :=
  Outcome oracleRoles headProtocolSpec (fun _ => Claim config × PackedWitness config) (Claim config)

private def headStrategy {m : Type → Type} [Pure m] {α : Type}
    (columns : RingSwitch.BasisIndex → Ghash) (output : (Fin 7 → Ghash) → α) :
    Focal oracleRoles m headProtocolSpec (fun _ => α) :=
  pure ⟨columns, pure fun row => pure fun _ => pure (output row)⟩

private theorem simulate_headStrategy {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (impl : QueryImpl unifSpec m) (columns : RingSwitch.BasisIndex → Ghash)
    (output : (Fin 7 → Ghash) → α) :
    Generic.ProverStrategy.simulate impl (headStrategy columns output) =
      headStrategy columns output := by
  simp only [headStrategy, headProtocolSpec, OracleProtocolSpec.message,
    OracleProtocolSpec.challenge, OracleProtocolSpec.done, Generic.ProverStrategy.simulate,
    simulateQ_pure, LawfulApplicative.map_pure, owner, oracleRoles, Choice.map]
  erw [simulateQ_pure, LawfulApplicative.map_pure]
  congr 3
  funext row
  erw [simulateQ_pure, LawfulApplicative.map_pure]
  congr 1

private theorem run_headStrategy {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (columns : RingSwitch.BasisIndex → Ghash) (output : (Fin 7 → Ghash) → α)
    (draw : (node : ChallengeNode oracleRoles headProtocolSpec) →
      m (challengeSpec oracleRoles headProtocolSpec node))
    (k : ((_ : OracleTranscript headProtocolSpec) × α × Unit) → m β) :
    (run headProtocolSpec (headStrategy columns output)
      (sampler oracleRoles headProtocolSpec draw) >>= k) =
    (do
      let row ← draw (rowNode columns)
      let μ ← draw (batchNode columns)
      k ⟨⟨columns, row, μ, ⟨⟩⟩, output row, ()⟩) := by
  unfold headStrategy
  erw [run_sampler_sender (roles := oracleRoles) rfl]
  change (pure (⟨columns, pure fun row => pure fun _ => pure (output row)⟩ :
    (c : RingSwitch.BasisIndex → Ghash) × m ((Fin 7 → Ghash) → m (Ghash → m α))) >>= _) = _
  erw [LawfulMonad.pure_bind]
  erw [run_sampler_receiver (roles := oracleRoles) rfl]
  change (pure (fun row : Fin 7 → Ghash => pure fun _ : Ghash => pure (output row)) >>= _) = _
  erw [LawfulMonad.pure_bind]
  refine bind_congr fun row => ?_
  erw [run_sampler_receiver (roles := oracleRoles) rfl]
  change (pure (fun _ : Ghash => pure (output row)) >>= _) = _
  erw [LawfulMonad.pure_bind]
  refine bind_congr fun μ => ?_
  erw [run_pure]
  erw [LawfulMonad.pure_bind, LawfulMonad.pure_bind, LawfulMonad.pure_bind]
  rfl

/-- The honest head sends the columns, draws the two challenges, and outputs the claim and
unchanged oracle to both parties. -/
private theorem head_runOutcome (config : AdditiveFri.Config) {s : ℕ}
    (stmt : RingSwitch.Statement config.challengeCount s)
    (input : (Opening.inputOracle Ghash config).Data) (witness : PackedWitness config)
    (hCompat : RingSwitch.compatible stmt config = true)
    (hValue : stmt.value = statementEvaluation config stmt witness) :
    (head config s).runOutcome stmt input witness = (do
      let columns := RingSwitch.honestColumns stmt.packedLength stmt.packedPoint
        stmt.surplusPoint witness
      let row ← (unifSpec + challengeSpec oracleRoles headProtocolSpec).query
        (.inr (rowNode columns))
      let μ ← (unifSpec + challengeSpec oracleRoles headProtocolSpec).query
        (.inr (batchNode columns))
      let claim := stmt.productClaim (RingSwitch.batchColumns columns row) row
      pure ⟨⟨columns, row, μ, ⟨⟩⟩, ((claim, input), witness), some (claim, input)⟩) := by
  let columns := RingSwitch.honestColumns stmt.packedLength stmt.packedPoint
    stmt.surplusPoint witness
  let output := fun row =>
    ((stmt.productClaim (RingSwitch.batchColumns columns row) row, input), witness)
  rw [OracleReduction.runOutcome, OracleVerifier.run_eq]
  change (run headProtocolSpec (Generic.ProverStrategy.simulate _ (headStrategy columns output))
    (sampler oracleRoles headProtocolSpec _) >>= fun r => _) = _
  rw [simulate_headStrategy]
  erw [run_headStrategy columns output]
  refine bind_congr fun row => ?_
  refine bind_congr fun μ => ?_
  change (Fin 7 → Ghash) at row
  change Ghash at μ
  have hVerify := headVerifier_verify_honest config stmt witness input row μ hCompat hValue
  dsimp only at hVerify
  change (pure ⟨_, _, Option.map (fun t => (t, input))
    ((headVerifier config s).verifyWith stmt ⟨columns, row, μ, ⟨⟩⟩ (input, ()))⟩ :
    OracleComp (unifSpec + challengeSpec oracleRoles headProtocolSpec) (HeadOutcome config)) = _
  dsimp only [output, columns]
  erw [hVerify, RingSwitch.batchColumns_honestColumns]
  rfl

/-- The head is perfectly complete for every challenge implementation, including the
uniform sampler of the composed Binius64 proof. -/
theorem head_perfectCompleteness (config : AdditiveFri.Config) (s : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles headProtocolSpec)) :
    (head config s).completeness oracle (exactEncodingRelation config s)
      (productClaimRelation config) 0 := by
  let : MeasurableSpace (HeadOutcome config) := ⊤
  rintro ⟨stmt, input⟩ witness ⟨hCompat, hValue, _, hEncoding⟩
  change 1 - 0 ≤ 𝒟[oracle.experiment ((head config s).runOutcome stmt input witness)] _
  rw [head_runOutcome config stmt input witness hCompat hValue]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hobs
    obtain ⟨row, _, μ, _, rfl⟩ := hobs
    refine OutputJudgement.ofPair_honest_iff.mpr ⟨_, rfl, rfl, ?_⟩
    have hParams := hCompat
    simp only [RingSwitch.compatible, Bool.and_eq_true] at hParams
    refine ⟨hParams.1.1.1.1, of_decide_eq_true hParams.1.1.1.2,
      of_decide_eq_true hParams.1.1.2, ?_, hEncoding⟩
    exact RingSwitch.batchColumns_honestColumns _ _ _ _ _

end Binius.Binius64.RingSwitch

end

/-! ### End-to-end completeness of the Binius64 single-oracle opening

The ring-switching head forwards the original oracle and a true product-sum claim.
The opening verifies that claim using the same input oracle and freshly drawn challenges.
-/

section

namespace Binius.Binius64.RingSwitch

open Interactive OracleComp

/-- The composed oracle-layer proof accepts a true source evaluation on the exact encoding of its
packed, zero-padded witness with probability one. -/
theorem oracleProof_perfectCompleteness (config : AdditiveFri.Config) (s : ℕ) :
    (oracleProof config s).completeness (.ofStateless (uniformDraw config))
      (exactEncodingRelation config s) Set.univ 0 := by
  unfold oracleProof
  apply OracleReduction.append_perfectCompleteness
  · exact head_perfectCompleteness config s _
  · exact fun _ => Opening.oracleProof_perfectCompleteness config _

end Binius.Binius64.RingSwitch

end
