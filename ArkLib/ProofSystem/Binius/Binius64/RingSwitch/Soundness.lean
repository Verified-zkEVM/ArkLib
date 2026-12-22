/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.Interactive.Security.Implications.UnitWitness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.ArraySoundness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Soundness
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Head
public import ArkLib.ProofSystem.Binius.Binius64.RingSwitch.Protocol
import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness
import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree
import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.ErrorAccounting

/-!
# Soundness of the Binius64 single-oracle opening

The input oracle determines at most one packed witness. Thus the bad transition at
the row challenge can only match the product sum of this fixed witness. The later
relation-batching challenge does not affect the claim or the witness.
The opening then checks the product-sum claim against the same input oracle.

## Main definitions

* `Binius.Binius64.RingSwitch.headError`, `rbrError`: per-node round-by-round errors.
* `Binius.Binius64.RingSwitch.totalError`: summed row, field, and query soundness error.

## Main statements

* `Binius.Binius64.RingSwitch.head_rbrKnowledgeSoundness`: headline
  `OracleVerifier.rbrKnowledgeSoundness` for the ring-switching head.
* `Binius.Binius64.RingSwitch.oracleProof_rbrKnowledgeSoundness`: headline
  `OracleVerifier.rbrKnowledgeSoundness` for the composed protocol.
* `Binius.Binius64.RingSwitch.oracleProof_nonAdaptiveSoundness_concrete`: headline
  `OracleVerifier.nonAdaptiveSoundness` with error `totalError config`.
* `Binius.Binius64.RingSwitch.oracleProof_nonAdaptiveKnowledgeSoundness`: headline
  `OracleVerifier.nonAdaptiveKnowledgeSoundness` with error `totalError config`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

section

namespace Binius.Binius64.RingSwitch

open Encoding Interactive Interaction OracleComp OracleSpec
open Binius.Binius64.Opening (productClaimProximity)
open PFunctor FreeM Interaction.TwoParty.Lens
open scoped BigOperators Binius.Binius64 NNReal ENNReal


/-- Only the row challenge contributes error to the ring-switching head. -/
noncomputable def headError (node : ChallengeNode oracleRoles headProtocolSpec) : ℝ≥0∞ :=
  match node with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => ((7 : ℝ≥0) / (2 ^ 128 : ℝ≥0) : ℝ≥0)
  | _ => 0

private def goodAfterRow (config : AdditiveFri.Config) {s : ℕ}
    (claim : SourceClaim config s) (columns : RingSwitch.BasisIndex → Ghash)
    (row : Fin 7 → Ghash) (witness : PackedWitness config) : Prop :=
  RingSwitch.compatible claim.1 config = true ∧ oracleCompatible config claim.2 witness ∧
    RingSwitch.headVerify claim.1.packingPoint claim.1.value columns row =
      some (∑ y, witness y * RingSwitch.multiplierTable claim.1.packedLength claim.1.packedPoint
        claim.1.surplusPoint row y)

private theorem badRows_bound (config : AdditiveFri.Config) {s : ℕ}
    (claim : SourceClaim config s) (columns : RingSwitch.BasisIndex → Ghash) :
    Pr{let row ← $ᵗ (Fin 7 → Ghash)}[∃ w,
      (claim, w) ∉ proximityRelation config s ∧ goodAfterRow config claim columns row w] ≤
      ((7 : ℝ≥0) / (2 ^ 128 : ℝ≥0) : ℝ≥0) := by
  by_cases hExists : ∃ w, oracleCompatible config claim.2 w
  · obtain ⟨w₀, h₀⟩ := hExists
    by_cases hClaim : claim.1.value = statementEvaluation config claim.1 w₀
    · rw [prEvent_eq_zero_of_forall_not]
      · exact zero_le
      · intro row
        rintro ⟨w, hBad, hShape, hOracle, _⟩
        have hw := oracleCompatible_witness_unique config h₀ hOracle
        exact hBad ⟨hShape, hw ▸ hClaim, hOracle⟩
    · refine (prEvent_mono _ _ _ ?_).trans
        (prob_head_target_collision_le config claim.1 w₀ claim.2 columns (fun _ => 0) hClaim)
      rintro row ⟨w, _, hShape, hOracle, hTarget⟩
      obtain rfl := oracleCompatible_witness_unique config hOracle h₀
      rw [headVerifier_verifyWith]
      simp [hShape, hTarget, RingSwitch.Statement.productClaim]
  · rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · intro row
      rintro ⟨w, _, _, hOracle, _⟩
      exact hExists ⟨w, hOracle⟩

private theorem validAcceptance_goodAfterRow (config : AdditiveFri.Config) {s : ℕ}
    (claim : SourceClaim config s) (columns : RingSwitch.BasisIndex → Ghash)
    (row : Fin 7 → Ghash) (μ : Ghash) (witness : PackedWitness config)
    (h : (headVerifier config s).validAcceptance claim ⟨columns, row, μ, ⟨⟩⟩
      {out | productClaimProximity config out witness}) :
    goodAfterRow config claim columns row witness := by
  obtain ⟨out, hVerify, hOut⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp h
  change (headVerifier config s).verifyWith claim.1 ⟨columns, row, μ, ⟨⟩⟩ (claim.2, ()) =
    some out at hVerify
  change productClaimProximity config (out, ((headVerifier config s).outputMap claim.1
    ⟨columns, row, μ, ⟨⟩⟩).f (claim.2, ())) witness at hOut
  rw [headVerifier_output_input] at hOut
  rw [headVerifier_verifyWith] at hVerify
  by_cases hShape : RingSwitch.compatible claim.1 config = true
  · simp only [hShape, ite_true, Option.map_eq_some_iff] at hVerify
    obtain ⟨target, hTarget, rfl⟩ := hVerify
    obtain ⟨hSum, hOracle⟩ := hOut
    change target = ∑ y, witness y * RingSwitch.multiplierTable claim.1.packedLength
      claim.1.packedPoint claim.1.surplusPoint row y at hSum
    exact ⟨hShape, hOracle, hTarget.trans (congrArg some hSum)⟩
  · simp [hShape] at hVerify

private noncomputable def headCert (config : AdditiveFri.Config) {s : ℕ}
    (claim : SourceClaim config s) :
    RBRKnowledgeCert oracleRoles headProtocolSpec (PackedWitness config)
      (fun w => (claim, w) ∈ proximityRelation config s) (fun _ => PackedWitness config)
      (fun tr w => (headVerifier config s).validAcceptance claim tr
        {out | productClaimProximity config out w}) headUniformDraw headError := by
  apply RBRKnowledgeCert.ofTree
  change RBRKnowledgeTree oracleRoles
    (OracleProtocolSpec.message (RingSwitch.BasisIndex → Ghash) fun _ =>
      OracleProtocolSpec.challenge (Fin 7 → Ghash) (OracleProtocolSpec.challenge Ghash .done))
    _ _ _ _ _ _
  refine .messageKeep fun columns => ?_
  refine .oracleChallenge (fun _ => PackedWitness config)
    (goodAfterRow config claim columns) (fun _ => id) ?_ fun row => ?_
  · exact badRows_bound config claim columns
  · refine .oracleChallenge (fun _ => PackedWitness config)
      (fun _ => goodAfterRow config claim columns row) (fun _ => id) ?_ ?_
    · rw [prEvent_eq_zero_of_forall_not]
      · exact zero_le
      · exact fun _ ⟨_, hn, hg⟩ => hn hg
    · exact fun μ => .done id fun w => validAcceptance_goodAfterRow config claim columns row μ w

/-- The head reduces a source evaluation claim to a product-sum claim with the same witness
and input oracle, with error `7 / 2^128` at the row challenge and zero elsewhere. -/
theorem head_rbrKnowledgeSoundness (config : AdditiveFri.Config) (s : ℕ) :
    (headVerifier config s).rbrKnowledgeSoundness
      (fun claim w => (claim, w) ∈ proximityRelation config s)
      (fun _ _ => productClaimProximity config) headError := by
  rw [OracleVerifier.rbrKnowledgeSoundness_iff_using, ← headUniformDraw_eq_challengeQueryImpl]
  exact RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ (headCert config)

private def headAccepts (config : AdditiveFri.Config) (s : ℕ) : (headVerifier config s).Accepts
  where
  out stmt v _ := stmt.productClaim (RingSwitch.batchColumns v.1 v.2.1) v.2.1
  outQ stmt v := pure (stmt.productClaim (RingSwitch.batchColumns v.1 v.2.1) v.2.1)
  simulateQ_outQ := by intros; rfl
  accepted := by
    rintro stmt ⟨columns, row, μ, ⟨⟩⟩ ⟨input, ⟨⟩⟩ out h
    rw [headVerifier_verifyWith] at h
    by_cases hShape : RingSwitch.compatible stmt config = true
    · by_cases hReadback : stmt.value = RingSwitch.reconstruct stmt.packingPoint columns
      · simpa [hShape, RingSwitch.headVerify, RingSwitching.PrefixHead.headVerify,
          hReadback] using h.symm
      · simp [hShape, RingSwitch.headVerify, RingSwitching.PrefixHead.headVerify,
          hReadback] at h
    · simp [hShape] at h

/-- The head errors followed by the opening's local errors. -/
noncomputable def rbrError (config : AdditiveFri.Config)
    (openingError : ChallengeNode oracleRoles (Opening.protocolSpec Ghash config) → ℝ≥0∞) :
    ChallengeNode oracleRoles (protocolSpec config) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles headProtocolSpec
    (fun _ => Opening.protocolSpec Ghash config) headError (fun _ => openingError)

/-- A round-by-round knowledge soundness theorem for the opening yields one for the
composed verifier, with the two components' challenge draws and local errors unchanged. -/
theorem rbrKnowledgeSoundness_of_opening (config : AdditiveFri.Config) (s : ℕ)
    (openingError : ChallengeNode oracleRoles (Opening.protocolSpec Ghash config) → ℝ≥0∞)
    (hOpening : (Opening.verifier config gaoMateerTwiddle).rbrKnowledgeSoundness
      (productClaimProximity config) (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) openingError) :
    (oracleProof config s).verifier.rbrKnowledgeSoundness
      (fun claim w => (claim, w) ∈ proximityRelation config s) (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) (rbrError config openingError) := by
  rw [OracleVerifier.rbrKnowledgeSoundness_iff_using, ← uniformDraw_eq_challengeQueryImpl]
  obtain ⟨compatible, hverifier⟩ := oracleProof_verifier_eq_append config s
  rw [hverifier, uniformDraw_eq]
  have hHead := (OracleVerifier.rbrKnowledgeSoundness_iff_using _ _ _ _).mp
    (head_rbrKnowledgeSoundness config s)
  rw [← headUniformDraw_eq_challengeQueryImpl] at hHead
  have hOpen := (OracleVerifier.rbrKnowledgeSoundness_iff_using _ _ _ _).mp hOpening
  rw [← Opening.uniformDraw_eq_challengeQueryImpl] at hOpen
  exact OracleVerifier.rbrKnowledgeSoundnessUsing_append
    (W := fun _ _ => Unit) (relOut := fun _ _ _ _ => True) _ _ compatible (headAccepts config s)
    (fun _ _ => id) (fun _ _ _ _ => ()) hHead
    (fun _ => by rw [Opening.oracleProof_verifier]; exact hOpen)
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ => trivial)

/-- The composed verifier is round-by-round knowledge sound for a source
evaluation with an input oracle within the witness encoding's unique-decoding radius. -/
theorem oracleProof_rbrKnowledgeSoundness (config : AdditiveFri.Config) (s : ℕ)
    [NeZero config.logInvRate] (hValid : config.IsValid) (hDomain : FitsGhash config.logLength) :
    (oracleProof config s).verifier.rbrKnowledgeSoundness
      (fun claim w => (claim, w) ∈ proximityRelation config s) (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) (rbrError config (Opening.openingRbrError config)) :=
  rbrKnowledgeSoundness_of_opening config s _ (Opening.rbrKnowledgeSoundness config
    hValid hDomain)

/-- With fresh challenges, the composed verifier accepts a false source claim with probability
at most the supremum of the summed local errors along a protocol path. -/
theorem oracleProof_nonAdaptiveSoundness (config : AdditiveFri.Config) (s : ℕ)
    [NeZero config.logInvRate] (hValid : config.IsValid) (hDomain : FitsGhash config.logLength) :
    (oracleProof config s).verifier.nonAdaptiveSoundness
      (.ofStateless (challengeQueryImpl oracleRoles (protocolSpec config)))
      { claim | ∃ w, (claim, w) ∈ proximityRelation config s } Set.univ
      (⨆ path : Path (protocolSpec config),
        ∑ node ∈ challengeNodesOn oracleRoles (protocolSpec config) path,
          rbrError config (Opening.openingRbrError config) node) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrKnowledgeSoundness_trueUnit
    (oracleProof_rbrKnowledgeSoundness config s hValid hDomain)

end Binius.Binius64.RingSwitch

end

/-! ### The Binius64 total soundness error

Every path pays for one ring-switching row draw, `challengeCount` field draws in
the opening, and one draw of the full query tuple. The relation-batching draw
does not contribute error.
-/

section

open scoped ENNReal

namespace Binius.Binius64.Opening

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped Binius.Binius64

private theorem opening_sum (config : AdditiveFri.Config)
    (path : Path (protocolSpec Ghash config)) :
    ∑ node ∈ challengeNodesOn oracleRoles (protocolSpec Ghash config) path,
        openingRbrError config node =
      config.challengeCount • openingFieldError config + config.queryError := by
  unfold protocolSpec at path ⊢
  unfold openingRbrError
  have hCount : (preQuerySchedule config).countP Move.isFieldChallenge = config.challengeCount := by
    have h := (SuffixPrefix.Reachable.root (F := Ghash) (config := config)).field_count
    simpa [SuffixPrefix.empty] using h
  generalize hMoves : schedule config = moves at path ⊢
  rw [schedule_eq_preQuerySchedule] at hMoves
  subst moves
  rw [sum_suffixErrors config _ _ _ (not_query_in_preQuerySchedule config), hCount]

end Binius.Binius64.Opening

namespace Binius.Binius64.RingSwitch

open Interactive Interaction PFunctor FreeM Interaction.TwoParty.Lens
open scoped Binius.Binius64 NNReal

private theorem head_sum (path : Path headProtocolSpec) :
    ∑ node ∈ challengeNodesOn oracleRoles headProtocolSpec path, headError node =
      (7 : ℝ≥0∞) / 2 ^ 128 := by
  obtain ⟨cols, ⟨⟩, ⟨⟩, rest⟩ := path
  erw [sum_challengeNodesOn_sender (roles := oracleRoles)
      (a := .message (RingSwitch.BasisIndex → Ghash)) rfl,
    sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge (Fin 7 → Ghash)) rfl,
    sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge Ghash) rfl]
  simp only [headError, OracleProtocolSpec.done, challengeNodesOn_pure, Finset.sum_empty, add_zero]
  rw [ENNReal.coe_div (pow_ne_zero _ (by norm_num))]
  simp

/-- The row, field, and query contributions to non-adaptive soundness. -/
noncomputable def totalError (config : AdditiveFri.Config) : ℝ≥0∞ :=
  7 / 2 ^ 128 + config.challengeCount * Opening.openingFieldError config + config.queryError

/-- All shape paths have the same sum of challenge errors. -/
theorem sum_rbrError (config : AdditiveFri.Config) (path : Path (protocolSpec config)) :
    ∑ node ∈ challengeNodesOn oracleRoles (protocolSpec config) path,
        rbrError config (Opening.openingRbrError config) node = totalError config := by
  unfold protocolSpec at path ⊢
  unfold rbrError totalError
  erw [Interactive.sum_challengeNodesOn_combineDraw, head_sum, Opening.opening_sum,
    nsmul_eq_mul, add_assoc]

/-- The path supremum in the non-adaptive soundness theorem is the sum for any single path. -/
theorem iSup_sum_rbrError (config : AdditiveFri.Config) :
    (⨆ path : Path (protocolSpec config),
      ∑ node ∈ challengeNodesOn oracleRoles (protocolSpec config) path,
        rbrError config (Opening.openingRbrError config) node) = totalError config := by
  have hNonempty : Nonempty (Path (protocolSpec config)) :=
    ⟨Path.append headProtocolSpec (fun _ => Opening.protocolSpec Ghash config)
      ⟨fun _ => 0, (), (), ⟨⟩⟩ (Opening.zeroPath Ghash (Opening.schedule config))⟩
  simp_rw [sum_rbrError]
  exact ciSup_const

/-- Under fresh challenges, the sum of the row, field, and query contributions bounds
acceptance of inputs outside the proximity language. -/
theorem oracleProof_nonAdaptiveSoundness_concrete (config : AdditiveFri.Config) (s : ℕ)
    [NeZero config.logInvRate] (hValid : config.IsValid) (hDomain : FitsGhash config.logLength) :
    (oracleProof config s).verifier.nonAdaptiveSoundness
      (.ofStateless (challengeQueryImpl oracleRoles (protocolSpec config)))
      {claim | ∃ w, (claim, w) ∈ proximityRelation config s} Set.univ
      (totalError config) := by
  rw [← iSup_sum_rbrError]
  exact oracleProof_nonAdaptiveSoundness config s hValid hDomain

end Binius.Binius64.RingSwitch

end

/-! ### Straight-line knowledge soundness of the Binius64 single-oracle opening
-/

section

namespace Binius.Binius64.RingSwitch

open Interactive

/-- With fresh challenges, the composed single-oracle opening admits a non-adaptive straight-line
extractor for the source evaluation and proximity relation. The extractor's error is bounded
by the same row, field, and query contributions as non-adaptive soundness. -/
theorem oracleProof_nonAdaptiveKnowledgeSoundness (config : AdditiveFri.Config) (s : ℕ)
    [NeZero config.logInvRate] (hValid : config.IsValid) (hDomain : FitsGhash config.logLength)
    {ProverOut : OracleTranscript (protocolSpec config) → Type} :
    (oracleProof config s).verifier.nonAdaptiveKnowledgeSoundness
      (.ofStateless (challengeQueryImpl oracleRoles (protocolSpec config)))
      (proximityRelation config s)
      Set.univ (OracleVerifier.acceptanceDecoder (ProverOut := ProverOut))
      (totalError config) := by
  rw [← iSup_sum_rbrError]
  exact OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_trueUnit
    (oracleProof_rbrKnowledgeSoundness config s hValid hDomain)

end Binius.Binius64.RingSwitch

end
