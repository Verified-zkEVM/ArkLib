/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.HeadCertificate
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.KnowledgeTree
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.PartialSumcheck
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.QueryReachability
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.FoldingState

/-!
# Round-by-round knowledge soundness of the Binius64 batched suffix

The folding state uses the original input oracles and the mask challenge, when present.
The sumcheck state starts from the effective claim established by the prefix.

## Main definitions

* `batchedSuffixError`

## Main statements

* `suffix_rbrKnowledgeSoundness`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open Batched AdditiveFri.Batch
open Interactive Interaction OracleComp OracleSpec Probability
open Binius.Binius64.Opening (Move Payload SuffixPrefix Word)
open scoped Binius.Binius64 ENNReal


variable {config : Config} [NeZero config.toFri.logInvRate]

private abbrev virtualInput (input : InputWords Ghash config) :
    Word Ghash config.toFri.logInputLength :=
  virtualInterleavedInput config (Array.ofFn fun i => Array.ofFn (input i))

private noncomputable def suffixGood
    (hValid : config.toFri.isValid = true) (hDomain : config.toFri.logLength < 128)
    (stmt : SuffixStatement Ghash config) (input : InputWords Ghash config)
    (p : SuffixPrefix Ghash) (w : RoundWitness Ghash config) : Prop :=
  (foldingPrefix (stmt.mask.map Prod.snd) p).foldingBad hValid hDomain (virtualInput input) ∨
    oracleCompatible config hDomain input w ∧ partialSumcheckState stmt p.rounds p.challenges w

private theorem root_of_suffixGood
    (hValid : config.toFri.isValid = true) (hDomain : config.toFri.logLength < 128)
    (stmt : SuffixStatement Ghash config) (input : InputWords Ghash config)
    (w : RoundWitness Ghash config)
    (h : suffixGood hValid hDomain stmt input (.empty Ghash) w) :
    suffixClaimProximity config hDomain (stmt, input) w := by
  obtain (hLane | ⟨j, _⟩) | ⟨hCompat, hScalar⟩ := h
  · exact Or.inl (by simpa [foldingPrefix, SuffixPrefix.empty] using hLane)
  · exact j.elim0
  · exact Or.inr ⟨hCompat, (partialSumcheckState_empty_iff_suffixClaimHolds stmt w).mp hScalar⟩

private theorem polynomial_back_of_suffixGood
    (hValid : config.toFri.isValid = true) (hDomain : config.toFri.logLength < 128)
    (stmt : SuffixStatement Ghash config) (input : InputWords Ghash config)
    (hMask : (stmt.mask.map Prod.snd).isSome = isMasked config)
    {rest : List Move} {p : SuffixPrefix Ghash}
    (hp : SuffixPrefix.ReachableFrom Ghash (preQuerySuffixSchedule config)
      (.polynomial :: rest) p)
    (msg : CompressedSumcheck.RoundMessage Ghash) (w : RoundWitness Ghash config) :
    suffixGood hValid hDomain stmt input (p.push .polynomial msg) w →
      suffixGood hValid hDomain stmt input p w := by
  rintro (hBad | ⟨hCompat, hScalar⟩)
  · rw [foldingPrefix_push _ p .polynomial (show Payload Ghash .polynomial from msg)] at hBad
    exact Or.inl ((SuffixPrefix.foldingBad_polynomial_iff (config := config.toFri)
      _ hValid hDomain _ msg).mp hBad)
  · exact Or.inr ⟨hCompat, partialSumcheckState_push_round_back stmt _ _ msg w
      (foldingPrefix_polynomial_sizes (reachable_foldingPrefix config _ hMask hp)) hScalar⟩

private theorem word_back_of_suffixGood
    (hValid : config.toFri.isValid = true) (hDomain : config.toFri.logLength < 128)
    (stmt : SuffixStatement Ghash config) (input : InputWords Ghash config)
    (hMask : (stmt.mask.map Prod.snd).isSome = isMasked config)
    {rest : List Move} {p : SuffixPrefix Ghash} {n : ℕ}
    (hp : SuffixPrefix.ReachableFrom Ghash (preQuerySuffixSchedule config) (.word n :: rest) p)
    (word : Word Ghash n) (w : RoundWitness Ghash config) :
    suffixGood hValid hDomain stmt input (p.push (.word n) word) w →
      suffixGood hValid hDomain stmt input p w := by
  rintro (hBad | ⟨hCompat, hScalar⟩)
  · rw [foldingPrefix_push _ p (.word n) (show Payload Ghash (.word n) from word)] at hBad
    exact Or.inl ((reachable_foldingPrefix config _ hMask hp).foldingBad_word_back
      hValid hDomain (virtualInput input) word hBad)
  · exact Or.inr ⟨hCompat, hScalar⟩

private theorem prob_suffixGood_field_le
    (hValid : config.toFri.isValid = true) (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true)
    (stmt : SuffixStatement Ghash config) (input : InputWords Ghash config)
    (hMask : (stmt.mask.map Prod.snd).isSome = isMasked config)
    {rest : List Move} {p : SuffixPrefix Ghash}
    (hp : SuffixPrefix.ReachableFrom Ghash (preQuerySuffixSchedule config)
      (.fieldChallenge :: rest) p) :
    Pr{let c ← $ᵗ Ghash}[∃ w, ¬ suffixGood hValid hDomain stmt input p w ∧
      suffixGood hValid hDomain stmt input (p.push .fieldChallenge c) w] ≤
        Opening.openingFieldError config.toFri := by
  let γ := stmt.mask.map Prod.snd
  have hReach := reachable_foldingPrefix config γ hMask hp
  obtain ⟨hRounds, hFriCount⟩ := foldingPrefix_field_sizes hReach
  have hGamma : γ.toArray.size = config.maxEarly := by
    rw [maxEarly_eq_maskBit config hProfile, ← hMask]
    change (stmt.mask.map Prod.snd).toArray.size = _
    cases stmt.mask <;> rfl
  have hCount : p.challenges.size < sumcheckChallengeCount config := by
    rw [hGamma, fri_challengeCount] at hFriCount
    omega
  let bad (q : SuffixPrefix Ghash) := q.foldingBad hValid hDomain (virtualInput input)
  have hLocal := prob_partialSumcheckState_joint_transition_le sampleableGhash
    stmt p.rounds p.challenges hRounds hCount (oracleCompatible config hDomain input)
    (fun _ => True) (fun _ _ => True) (bad (foldingPrefix γ p))
    (fun c => bad ((foldingPrefix γ p).push .fieldChallenge c))
    (fun {_ _} ha hb => oracleCompatible_witness_unique config hDomain ha hb)
    (fun _ _ _ _ _ => trivial)
  refine (prEvent_mono _ _ _ ?_).trans (hLocal.trans (add_le_add
    (hReach.prob_foldingBad_fresh_le sampleableGhash hValid hDomain (virtualInput input)) le_rfl))
  rintro c ⟨w, hFalse, hTrue⟩
  refine ⟨w, (fun h => ?_), ?_⟩
  · exact hFalse (h.elim Or.inl (fun ⟨hc, _, hs⟩ => Or.inr ⟨hc, hs⟩))
  · obtain hBad | ⟨hCompat, hScalar⟩ := hTrue
    · rw [foldingPrefix_push _ p .fieldChallenge (show Payload Ghash .fieldChallenge from c)]
        at hBad
      exact Or.inl hBad
    · exact Or.inr ⟨hCompat, trivial, hScalar⟩

omit [NeZero config.toFri.logInvRate] in
private theorem verifyPrefix_eq_none_of_mask_mismatch
    (stmt : SuffixStatement Ghash config) (input : InputWords Ghash config)
    (p : SuffixPrefix Ghash) (qs : Opening.QueryTuple config.toFri)
    (hMask : (stmt.mask.map Prod.snd).isSome ≠ isMasked config) :
    verifyPrefix config gaoMateerTwiddle stmt input p qs = none := by
  have hChallenge : challengesMatch config (stmt.mask.map Prod.snd) p.challenges = false := by
    unfold challengesMatch
    rw [show (config.maxEarly == 1) = isMasked config from rfl]
    simp only [Option.isSome_map] at hMask
    simp [hMask]
  simp only [verifyPrefix, Batched.verifyQueriesM, Batched.verifyWithFri, hChallenge,
    Bool.not_false, Bool.or_true, ite_true]
  rfl

/-- The errors of the actual batched suffix's field and final query challenges. -/
noncomputable def batchedSuffixError (config : Config)
    (node : ChallengeNode oracleRoles (Opening.protocolSpecOf Ghash (suffixSchedule config))) :
    ℝ≥0∞ :=
  Opening.suffixErrors Ghash (fun _ => Opening.openingFieldError config.toFri)
    config.toFri.queryError (suffixSchedule config) node

private noncomputable def suffixRules
    (hValid : config.toFri.isValid = true) (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (claim : SuffixClaim config) :
    SuffixRules config (fun _ => Opening.openingFieldError config.toFri)
      config.toFri.queryError := by
  by_cases hMask : (claim.1.mask.map Prod.snd).isSome = isMasked config
  · exact
      { good := fun _ => suffixGood hValid hDomain claim.1 claim.2
        accepts := fun p qs => (verifyPrefix config gaoMateerTwiddle claim.1 claim.2 p qs).isSome
        extract := fun _ => queryWitness config hDomain claim.2
        polynomialBack := fun _ _ hp => polynomial_back_of_suffixGood hValid hDomain _ _ hMask hp
        wordBack := fun _ _ _ hp => word_back_of_suffixGood hValid hDomain _ _ hMask hp
        fieldBound := fun _ _ hp => prob_suffixGood_field_le hValid hDomain hProfile _ _ hMask hp
        queryBound := fun p hp => prob_verifyPrefix_le_of_false_state config claim.1 claim.2
          p hDomain hProfile hValid hMask hp }
  · exact
      { good := fun _ _ _ => False
        accepts := fun _ _ => False
        extract := fun _ => queryWitness config hDomain claim.2
        polynomialBack := fun _ _ _ _ _ h => h
        wordBack := fun _ _ _ _ _ _ h => h
        fieldBound := fun _ _ _ =>
          (prEvent_eq_zero_of_forall_not _ _ (fun _ ⟨_, _, h⟩ => h)).le.trans zero_le
        queryBound := fun _ _ =>
          (prEvent_eq_zero_of_forall_not _ _ (fun _ h => h.2)).le.trans zero_le }

/-- The protocol suffix is round-by-round knowledge sound for its effective product-sum claim. -/
theorem suffix_rbrKnowledgeSoundness (config : Config) [NeZero config.toFri.logInvRate]
    (hValid : config.toFri.isValid = true) (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) :
    (suffixVerifier config gaoMateerTwiddle).rbrKnowledgeSoundnessUsing
      (suffixClaimProximity config hDomain) (W := fun _ _ => Unit) (fun _ _ _ _ => True)
      (Opening.suffixDraw Ghash (suffixSchedule config)) (batchedSuffixError config) := by
  exact suffix_rbrKnowledgeSoundness_of_executableRules config hValid hDomain
    (suffixRules hValid hDomain hProfile) (fun claim w => by
      unfold suffixRules
      split
      · exact root_of_suffixGood hValid hDomain claim.1 claim.2 w
      · exact False.elim) (fun claim p qs h => by
      unfold suffixRules
      split
      · exact h
      · rename_i hMask
        rw [verifyPrefix_eq_none_of_mask_mismatch claim.1 claim.2 p qs hMask] at h
        exact Bool.noConfusion h)

end Binius.Binius64.Batched
