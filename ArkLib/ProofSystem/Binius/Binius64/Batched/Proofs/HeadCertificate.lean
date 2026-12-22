/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Head
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree

/-!
# Round-by-round knowledge soundness of the Binius64 prefix

The relation-batching challenge can turn a false claim into a true combined claim.
In the masked profile, the mask challenge can hide a discrepancy in that combined
claim or bring the virtual input within the lane decoding radius. Each bound applies
at the corresponding node of the actual prefix verifier.

## Main definitions

* `inputLaneBad`
* `suffixClaimProximity`
* `maskHeadError`
* `batchedHeadError`
* `batchedHeadCert`

## Main statements

* `proximityRelationWithinCap_iff`
* `batchedHead_rbrKnowledgeSoundness`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open AdditiveFri.Batch (virtualInterleavedInput)
open Batched
open Interactive Interaction OracleComp OracleSpec
open PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal

/-- The virtual lane event for the original typed input words. -/
abbrev inputLaneBad (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (input : InputWords Ghash config)
    (challenges : Array Ghash) : Prop :=
  Opening.laneBad hDomain
    (virtualInterleavedInput config (Array.ofFn fun i => Array.ofFn (input i))) challenges

/-- The suffix starts with a true effective claim and its compatible witness, or the
mask challenge has already taken the original input into the lane decoding radius. -/
def suffixClaimProximity (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (out : OracleVerifier.Output (SuffixStatement Ghash config) (inputOracle Ghash config))
    (witness : RoundWitness Ghash config) : Prop :=
  inputLaneBad config hDomain out.2 (out.1.mask.map Prod.snd).toArray ∨
    (oracleCompatible config hDomain out.2 witness ∧ suffixClaimHolds out.1 witness)

private abbrev afterBatch (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (claim : Claim config) (μ : Ghash) (witness : RoundWitness Ghash config) : Prop :=
  oracleCompatible config hDomain claim.2 witness ∧ (combineRelations claim.1 μ).holds witness

private theorem prob_bad_batch (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (claim : Claim config) :
    Pr{let μ ← @uniformSample Ghash sample}[∃ w,
      (claim, w) ∉ proximityRelation config hDomain ∧ afterBatch config hDomain claim μ w] ≤
      ((claim.1.length - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash := by
  by_cases hGood : ∃ w, (claim, w) ∈ proximityRelation config hDomain
  · obtain ⟨w₀, h₀⟩ := hGood
    rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · rintro μ ⟨w, hBad, hCompatible, _⟩
      have hw := oracleCompatible_witness_unique config hDomain hCompatible h₀.2
      exact hBad (hw.symm ▸ h₀)
  · exact (prEvent_mono _ _ _ (fun _ ⟨w, _, h⟩ => ⟨w, h⟩)).trans
      (prob_combinedClaimGood_of_invalid sample config hDomain claim hGood)

private theorem prob_bad_mask_claim (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (claim : Claim config) (μ maskClaim : Ghash) :
    Pr{let gamma ← @uniformSample Ghash sample}[∃ w,
      ¬ afterBatch config hDomain claim μ w ∧
        (oracleCompatible config hDomain claim.2 w ∧
          suffixClaimHolds ⟨combineRelations claim.1 μ, some (maskClaim, gamma)⟩ w)] ≤
      1 / (Fintype.card Ghash : ℝ≥0∞) := by
  by_cases hGood : combinedClaimGood config hDomain claim.2 (combineRelations claim.1 μ)
  · obtain ⟨w₀, h₀, hTrue⟩ := hGood
    rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · rintro gamma ⟨w, hBad, hCompatible, _⟩
      have hw := oracleCompatible_witness_unique config hDomain hCompatible h₀
      exact hBad ⟨hCompatible, hw.symm ▸ hTrue⟩
  · exact (prEvent_mono _ _ _ (fun _ ⟨w, _, h⟩ => ⟨w, h⟩)).trans
      (prob_suffixClaimGood_of_invalid sample config hDomain hProfile claim.2
        (combineRelations claim.1 μ) maskClaim hGood)

private theorem prob_bad_mask_lane (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (input : InputWords Ghash config) :
    Pr{let gamma ← @uniformSample Ghash sample}[inputLaneBad config hDomain input #[gamma]] ≤
      (2 : ℝ≥0∞) ^ config.toFri.logLength / 2 ^ 128 := by
  let words := Array.ofFn fun i => Array.ofFn (input i)
  have hEmpty := Opening.laneBad_empty hDomain (virtualInterleavedInput config words)
  by_cases hLane : 0 < config.firstChallengeCount
  · refine (prEvent_mono _ _
      (fun gamma => ¬ inputLaneBad config hDomain input #[] ∧
        inputLaneBad config hDomain input #[gamma]) (fun _ h => ⟨hEmpty, h⟩)).trans ?_
    exact prob_virtual_laneBad_fresh_le config sample hDomain words #[] hLane
  · have hDone : config.toFri.logBatchSize ≤ (#[] : Array Ghash).size := by
      change config.firstChallengeCount ≤ 0
      omega
    rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · intro gamma h
      exact hEmpty ((Opening.laneBad_push_of_batch_finished hDomain
        (virtualInterleavedInput config words) #[] gamma hDone).mp h)

/-- The mask draw pays for an affine claim collision or fresh lane proximity. -/
noncomputable def maskHeadError (config : Config) : ℝ≥0∞ :=
  1 / (Fintype.card Ghash : ℝ≥0∞) + (2 : ℝ≥0∞) ^ config.toFri.logLength / 2 ^ 128

private theorem prob_bad_mask (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (claim : Claim config) (μ maskClaim : Ghash) :
    Pr{let gamma ← @uniformSample Ghash sample}[∃ w,
      ¬ afterBatch config hDomain claim μ w ∧
        suffixClaimProximity config hDomain
          (⟨combineRelations claim.1 μ, some (maskClaim, gamma)⟩, claim.2) w] ≤
      maskHeadError config := by
  refine (prEvent_mono _ _ _ ?_).trans
    ((prEvent_or_le _ _ _).trans
      (add_le_add (prob_bad_mask_claim sample config hDomain hProfile claim μ maskClaim)
        (prob_bad_mask_lane sample config hDomain claim.2)))
  rintro gamma ⟨w, hBad, hLane | hClaim⟩
  · exact Or.inr hLane
  · exact Or.inl ⟨w, hBad, hClaim⟩
/-! ### Unmasked and masked head certificates -/

private theorem afterBatch_of_unmasked (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (hProfile : hasOpeningProfile config = true)
    (claim : Claim config) (μ : Ghash) (w : RoundWitness Ghash config)
    (h : suffixClaimProximity config hDomain (⟨combineRelations claim.1 μ, none⟩, claim.2) w) :
    afterBatch config hDomain claim μ w := by
  obtain hLane | h := h
  · exact (Opening.laneBad_empty hDomain _ hLane).elim
  obtain ⟨w₀, hCompat, hGood⟩ :=
    (suffixClaimGood_unmasked_iff config hDomain hProfile claim.2
      (combineRelations claim.1 μ)).mp ⟨w, h⟩
  have hw := oracleCompatible_witness_unique config hDomain hCompat h.1
  exact ⟨h.1, hw ▸ hGood⟩

/-- The relation-batching draw always pays its polynomial bound; only the masked
profile has a second challenge and pays the mask-fold bound. -/
noncomputable def batchedHeadError (config : Config) (relationCount : ℕ) :
    (masked : Bool) → ChallengeNode oracleRoles (headProtocolSpec Ghash masked) → ℝ≥0∞
  | false, _ => ((relationCount - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash
  | true, ⟨.inl _, _⟩ => ((relationCount - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash
  | true, ⟨.inr _, _⟩ => maskHeadError config

private def headLeaf (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (claim : Claim config) (masked : Bool)
    (tr : OracleTranscript (headProtocolSpec Ghash masked)) (w : RoundWitness Ghash config) :
    Prop :=
  let data := prefixData masked (toView (headProtocolSpec Ghash masked) tr)
  suffixClaimProximity config hDomain (⟨combineRelations claim.1 data.1, data.2⟩, claim.2) w

private noncomputable def headTree (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (claim : Claim config) (count : ℕ)
    (rootGood : RoundWitness Ghash config → Prop)
    (hBatch : Pr{let μ ← @uniformSample Ghash sample}[∃ w,
      ¬ rootGood w ∧ afterBatch config hDomain claim μ w] ≤
      ((count - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash) (masked : Bool) :
    RBRKnowledgeTree oracleRoles (headProtocolSpec Ghash masked) (RoundWitness Ghash config)
      rootGood (fun _ => RoundWitness Ghash config) (headLeaf config hDomain claim masked)
      (@headUniformDraw Ghash sample masked) (batchedHeadError config count masked) := by
  cases masked with
  | false =>
    refine .oracleChallenge (fun _ => RoundWitness Ghash config)
      (afterBatch config hDomain claim) (fun _ => id) ?_ ?_
    · exact hBatch
    · intro μ
      exact .done id (fun w hw => afterBatch_of_unmasked config hDomain hProfile claim μ w hw)
  | true =>
    refine .oracleChallenge (fun _ => RoundWitness Ghash config)
      (afterBatch config hDomain claim) (fun _ => id) ?_ ?_
    · exact hBatch
    · intro μ
      refine .messageKeep fun maskClaim => ?_
      refine .oracleChallenge (fun _ => RoundWitness Ghash config)
        (fun gamma w => suffixClaimProximity config hDomain
          (⟨combineRelations claim.1 μ, some (maskClaim, gamma)⟩, claim.2) w)
        (fun _ => id) ?_ ?_
      · exact prob_bad_mask sample config hDomain hProfile claim μ maskClaim
      · exact fun _ => .done id fun _ h => h

private noncomputable def batchedHeadCertOf (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (claim : Claim config) (count : ℕ)
    (rootGood : RoundWitness Ghash config → Prop)
    (hBatch : Pr{let μ ← @uniformSample Ghash sample}[∃ w,
      ¬ rootGood w ∧ afterBatch config hDomain claim μ w] ≤
      ((count - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash) :
    RBRKnowledgeCert oracleRoles (headProtocolSpec Ghash (isMasked config))
      (RoundWitness Ghash config) rootGood (fun _ => RoundWitness Ghash config)
      (fun tr w => (headVerifier config).validAcceptance claim tr
        {out | suffixClaimProximity config hDomain out w})
      (@headUniformDraw Ghash sample (isMasked config))
      (batchedHeadError config count (isMasked config)) := by
  apply RBRKnowledgeCert.ofTree
  refine (headTree sample config hDomain hProfile claim count rootGood hBatch
    (isMasked config)).weaken
    (fun _ h => h) ?_
  intro tr w h
  obtain ⟨out, hOut, hClaim⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp h
  rw [headVerifier_verifyWith] at hOut
  rw [headVerifier_output_input] at hClaim
  change suffixClaimProximity config hDomain (out, claim.2) w at hClaim
  rw [← Option.some.inj hOut] at hClaim
  exact hClaim

/-- The actual prefix verifier has a certificate for each fixed list of public relations. -/
@[no_expose]
noncomputable def batchedHeadCert (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (claim : Claim config) :
    RBRKnowledgeCert oracleRoles (headProtocolSpec Ghash (isMasked config))
      (RoundWitness Ghash config) (fun w => (claim, w) ∈ proximityRelation config hDomain)
      (fun _ => RoundWitness Ghash config)
      (fun tr w => (headVerifier config).validAcceptance claim tr
        {out | suffixClaimProximity config hDomain out w})
      (@headUniformDraw Ghash sample (isMasked config))
      (batchedHeadError config claim.1.length (isMasked config)) :=
  batchedHeadCertOf sample config hDomain hProfile claim claim.1.length _
    (prob_bad_batch sample config hDomain claim)

/-- The proximity guarantee applies to claims with at most the given number of relations.
Claims outside that scope impose no condition on the witness. -/
def proximityRelationWithinCap (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (cap : ℕ)
    (claim : Claim config) (witness : RoundWitness Ghash config) : Prop :=
  cap < claim.1.length ∨ (claim, witness) ∈ proximityRelation config hDomain

/-- On the stated size scope, the capped guarantee is the original proximity relation. -/
theorem proximityRelationWithinCap_iff (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (cap : ℕ)
    (claim : Claim config) (witness : RoundWitness Ghash config) (hCount : claim.1.length ≤ cap) :
    proximityRelationWithinCap config hDomain cap claim witness ↔
      (claim, witness) ∈ proximityRelation config hDomain := by
  simp [proximityRelationWithinCap, Nat.not_lt.mpr hCount]

private theorem prob_bad_batch_of_cap (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (claim : Claim config) (cap : ℕ) :
    Pr{let μ ← @uniformSample Ghash sample}[∃ w,
      ¬ proximityRelationWithinCap config hDomain cap claim w ∧
      afterBatch config hDomain claim μ w] ≤
      ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash := by
  by_cases hCap : claim.1.length ≤ cap
  · refine ((prEvent_mono _ _ _ fun _ ⟨w, hBad, hGood⟩ =>
      ⟨w, fun hProx => hBad (Or.inr hProx), hGood⟩).trans
        (prob_bad_batch sample config hDomain claim)).trans ?_
    exact ENNReal.div_le_div_right (by exact_mod_cast Nat.sub_le_sub_right hCap 1) _
  · rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · rintro μ ⟨_, hBad, _⟩
      exact hBad (Or.inl (Nat.lt_of_not_ge hCap))

/-- Round-by-round knowledge soundness of the actual prefix for lists up to the specified cap. -/
theorem batchedHead_rbrKnowledgeSoundness (sample : SampleableType Ghash) (config : Config)
    [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (cap : ℕ) :
    (headVerifier config).rbrKnowledgeSoundnessUsing
      (proximityRelationWithinCap config hDomain cap) (W := fun _ _ => RoundWitness Ghash config)
      (fun _ _ => suffixClaimProximity config hDomain)
      (@headUniformDraw Ghash sample (isMasked config))
      (batchedHeadError config cap (isMasked config)) :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ fun claim =>
    batchedHeadCertOf sample config hDomain hProfile claim cap _
      (prob_bad_batch_of_cap sample config hDomain claim cap)

end Binius.Binius64.Batched
