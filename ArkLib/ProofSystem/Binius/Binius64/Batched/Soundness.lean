/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.SuffixSoundness
import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness
public import ArkLib.Interactive.Security.Implications.UnitWitness
import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.Schedule
import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.ErrorAccounting

/-!
# Soundness of the Binius64 batched opening

The prefix batches evaluation claims and, in masked openings, samples the mask challenge.
The suffix performs sumcheck and FRI on the resulting claim.

## Main definitions

* `Binius.Binius64.Batched.batchedRbrError`: per-challenge-node error function for the
  batched opening.
* `Binius.Binius64.Batched.totalError`: total non-adaptive error, summing relation batching,
  optional mask challenge, suffix sumcheck challenges, and the query tuple.

## Main statements

* `Binius.Binius64.Batched.rbrKnowledgeSoundness`: headline
  `OracleVerifier.rbrKnowledgeSoundness` for claim lists of length at most `cap`.
* `Binius.Binius64.Batched.oracleProof_nonAdaptiveSoundness`: non-adaptive soundness
  with error `totalError config cap`.
* `Binius.Binius64.Batched.oracleProof_nonAdaptiveKnowledgeSoundness`: non-adaptive
  straight-line knowledge soundness with error `totalError config cap`.

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

section

namespace Binius.Binius64.Batched

open Batched
open AdditiveFri.Batch (Config)
open Interactive Interaction OracleComp OracleSpec
open scoped ENNReal


/-- Per-challenge errors on the batched opening, with a cap on the claim count. -/
noncomputable def batchedRbrError (config : Config) (cap : ℕ) :
    ChallengeNode oracleRoles (protocolSpec Ghash config) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (headProtocolSpec Ghash (isMasked config))
    (fun _ => Opening.protocolSpecOf Ghash (suffixSchedule config))
    (batchedHeadError config cap (isMasked config)) (fun _ => batchedSuffixError config)

/-- Round-by-round knowledge soundness for the batched verifier and its typed
oracle messages. The input relation requires the proximity and evaluation conditions
for all claim lists of length at most `cap`. -/
theorem rbrKnowledgeSoundness (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : FitsGhash config.toFri.logLength)
    (hProfile : Batched.hasOpeningProfile config = true) (cap : ℕ) :
    (oracleProof (F := Ghash) config gaoMateerTwiddle).verifier.rbrKnowledgeSoundness
      (proximityRelationWithinCap config hDomain cap) (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) (batchedRbrError config cap) := by
  unfold OracleVerifier.rbrKnowledgeSoundness
  rw [← uniformDraw_eq_challengeQueryImpl]
  have hValid : config.toFri.IsValid := by
    simp only [hasOpeningProfile, Config.isValid, Bool.and_eq_true] at hProfile
    exact hProfile.1.1.1.2
  rw [oracleProof_verifier]
  unfold verifier uniformDraw batchedRbrError
  exact OracleVerifier.rbrKnowledgeSoundnessUsing_append
    (W := fun _ _ => Unit) (relOut := fun _ _ _ _ => True) _ _ _ (headAccepts config)
    (fun _ _ => id) (fun _ _ _ _ => ())
    (batchedHead_rbrKnowledgeSoundness sampleableGhash config hDomain hProfile cap)
    (fun _ => suffix_rbrKnowledgeSoundness config hValid hDomain hProfile)
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ => trivial)

end Binius.Binius64.Batched

end

/-! ### Non-adaptive security of the Binius64 batched opening

All paths pay the same sum of local errors. Relation batching uses the bound for
the specified claim-count cap. Only the masked profile pays for a mask challenge,
and the suffix pays for the sumcheck challenges and the final query tuple.
-/

section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open Batched (hasOpeningProfile sumcheckChallengeCount)
open Interactive Interaction OracleComp OracleSpec
open PFunctor FreeM Interaction.TwoParty.Lens
open scoped BigOperators ENNReal

private theorem sum_batchedHeadError (config : Config) (cap : ℕ) (masked : Bool)
    (path : Path (headProtocolSpec Ghash masked)) :
    ∑ node ∈ challengeNodesOn oracleRoles (headProtocolSpec Ghash masked) path,
      batchedHeadError config cap masked node =
        ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash +
          if masked then maskHeadError config else 0 := by
  cases masked with
  | false =>
    obtain ⟨⟨⟩, rest⟩ := path
    erw [sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge Ghash) rfl]
    simp only [batchedHeadError, OracleProtocolSpec.done, challengeNodesOn_pure,
      Finset.sum_empty, Bool.false_eq_true, ite_false, add_zero]
  | true =>
    obtain ⟨⟨⟩, maskClaim, ⟨⟩, rest⟩ := path
    erw [sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge Ghash) rfl,
      sum_challengeNodesOn_sender (roles := oracleRoles) (a := .message Ghash) rfl,
      sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge Ghash) rfl]
    simp only [batchedHeadError, OracleProtocolSpec.done, challengeNodesOn_pure,
      Finset.sum_empty, ite_true, add_zero]

private theorem sum_batchedSuffixError (config : Config)
    (hProfile : hasOpeningProfile config = true)
    (path : Path (Opening.protocolSpecOf Ghash (suffixSchedule config))) :
    ∑ node ∈ challengeNodesOn oracleRoles _ path, batchedSuffixError config node =
      sumcheckChallengeCount config • Opening.openingFieldError config.toFri +
        config.toFri.queryError := by
  unfold batchedSuffixError
  generalize hMoves : suffixSchedule config = moves at path ⊢
  rw [suffixSchedule_eq_preQuerySuffixSchedule] at hMoves
  subst moves
  rw [Opening.sum_suffixErrors config.toFri _ _ _
    (not_query_in_preQuerySuffixSchedule config), preQuerySuffix_fieldCount config hProfile]

/-- The total error pays for relation batching, the optional mask draw, each
sumcheck challenge in the suffix, and the final query tuple. -/
noncomputable def totalError (config : Config) (cap : ℕ) : ℝ≥0∞ :=
  (((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash +
    (if isMasked config then maskHeadError config else 0)) +
    (sumcheckChallengeCount config * Opening.openingFieldError config.toFri +
      config.toFri.queryError)

/-- Every path pays the same sum of the batched verifier's local errors. -/
theorem sum_batchedRbrError (config : Config) (cap : ℕ)
    (hProfile : hasOpeningProfile config = true)
    (path : Path (protocolSpec Ghash config)) :
    ∑ node ∈ challengeNodesOn oracleRoles (protocolSpec Ghash config) path,
      batchedRbrError config cap node =
        totalError config cap := by
  unfold protocolSpec at path ⊢
  unfold batchedRbrError totalError
  erw [Interactive.sum_challengeNodesOn_combineDraw, sum_batchedHeadError,
    sum_batchedSuffixError config hProfile, nsmul_eq_mul]

private def zeroHeadPath : (masked : Bool) → Path (headProtocolSpec Ghash masked)
  | false => ⟨(), ⟨⟩⟩
  | true => ⟨(), (0 : Ghash), (), ⟨⟩⟩

/-- The path supremum in the non-adaptive security theorems is the sum for any single path. -/
theorem iSup_sum_batchedRbrError (config : Config) (cap : ℕ)
    (hProfile : hasOpeningProfile config = true) :
    (⨆ path : Path (protocolSpec Ghash config),
      ∑ node ∈ challengeNodesOn oracleRoles (protocolSpec Ghash config) path,
        batchedRbrError config cap node) =
      totalError config cap := by
  let : Nonempty (Path (protocolSpec Ghash config)) :=
    ⟨Path.append (headProtocolSpec Ghash (isMasked config))
      (fun _ => Opening.protocolSpecOf Ghash (suffixSchedule config))
      (zeroHeadPath (isMasked config)) (Opening.zeroPath Ghash (suffixSchedule config))⟩
  simp_rw [sum_batchedRbrError config cap hProfile]
  exact ciSup_const


/-- Under fresh uniform challenges, the error bounds acceptance of false inputs with at
most `cap` public relations. The theorem makes no claim for larger lists. -/
theorem oracleProof_nonAdaptiveSoundness (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : FitsGhash config.toFri.logLength)
    (hProfile : hasOpeningProfile config = true) (cap : ℕ) :
    (oracleProof (F := Ghash) config gaoMateerTwiddle).verifier.nonAdaptiveSoundness
      (.ofStateless (challengeQueryImpl oracleRoles (protocolSpec Ghash config)))
      {claim | ∃ w, proximityRelationWithinCap config hDomain cap claim w} Set.univ
      (totalError config cap) := by
  rw [← iSup_sum_batchedRbrError config cap hProfile]
  exact OracleVerifier.nonAdaptiveSoundness_of_rbrKnowledgeSoundness_trueUnit
    (rbrKnowledgeSoundness config hDomain hProfile cap)

/-- Under fresh uniform challenges, the verifier admits a non-adaptive straight-line extractor
for the proximity relation on inputs with at most `cap` public relations. Its error is
the same sum of local errors as in non-adaptive soundness. -/
theorem oracleProof_nonAdaptiveKnowledgeSoundness (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : FitsGhash config.toFri.logLength)
    (hProfile : hasOpeningProfile config = true) (cap : ℕ)
    {ProverOut : OracleTranscript (protocolSpec Ghash config) → Type} :
    (oracleProof (F := Ghash) config gaoMateerTwiddle).verifier.nonAdaptiveKnowledgeSoundness
      (.ofStateless (challengeQueryImpl oracleRoles (protocolSpec Ghash config)))
      {pair | proximityRelationWithinCap config hDomain cap pair.1 pair.2}
      Set.univ (OracleVerifier.acceptanceDecoder (ProverOut := ProverOut))
      (totalError config cap) := by
  rw [← iSup_sum_batchedRbrError config cap hProfile]
  exact OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundness_trueUnit
    (rbrKnowledgeSoundness config hDomain hProfile cap)

end Binius.Binius64.Batched

end
