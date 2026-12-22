/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Protocol
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.CommitDepths

/-!
# Binius64 batched opening schedule

Each suffix view has the configured number of sumcheck rounds and ends with the joint query
challenge. Its oracle messages have the lengths required by the shared FRI verifier.

## Main definitions

* `preQuerySuffixSchedule`

## Main statements

* `maxEarly_eq_maskBit`
* `suffix_view_lengths`
* `suffixSchedule_eq_preQuerySuffixSchedule`
* `preQuerySuffix_fieldCount`
* `not_query_in_preQuerySuffixSchedule`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveFri.Batch (Config)
open Batched
open Interactive
open Binius.Binius64.Opening (Move)
open Binius.Binius64.Opening.Move

/-- The prefix supplies the entire early challenge window: none or the mask challenge. -/
theorem maxEarly_eq_maskBit (config : Config) (hProfile : hasOpeningProfile config = true) :
    config.maxEarly = (if isMasked config then 1 else 0) := by
  cases hMasked : isMasked config
  · have hMax := Batched.opening_profile_maxEarly_le config hProfile
    have hNot : config.maxEarly ≠ 1 := by simpa [isMasked] using hMasked
    simp only [Bool.false_eq_true, ite_false]
    omega
  · have hOne : config.maxEarly = 1 := by simpa [isMasked] using hMasked
    simpa using hOne

private theorem suffix_counts (config : Config) (hProfile : hasOpeningProfile config = true) :
    (suffixSchedule config).countP Move.isPolynomial = sumcheckChallengeCount config ∧
    (suffixSchedule config).countP Move.isFieldChallenge = sumcheckChallengeCount config ∧
    ((suffixSchedule config).map Move.queryCount).sum = config.queryCount := by
  have hFull := Opening.schedule_counts config.toFri
  cases hMasked : isMasked config
  · have hEarly : config.maxEarly = 0 := by
      simpa only [hMasked, Bool.false_eq_true, ite_false] using maxEarly_eq_maskBit config hProfile
    rw [← unmasked_suffixSchedule config hMasked, fri_challengeCount, hEarly,
      Nat.zero_add] at hFull
    exact hFull
  · have hEarly : config.maxEarly = 1 := by
      simpa only [hMasked, ite_true] using maxEarly_eq_maskBit config hProfile
    rw [masked_schedule config hMasked, fri_challengeCount, hEarly] at hFull
    simp only [List.countP_cons, Move.isPolynomial, Move.isFieldChallenge,
      Move.queryCount, List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false,
      ite_true, Nat.add_zero, Nat.zero_add] at hFull
    change _ ∧ _ ∧ _ = config.queryCount at hFull
    omega

/-- The batched suffix has one polynomial per non-mask challenge and the configured query count. -/
theorem suffix_view_lengths {F : Type} (config : Config)
    (hProfile : hasOpeningProfile config = true)
    (view : ViewTranscript (Opening.protocolSpecOf F (suffixSchedule config))) :
    (Opening.viewData (suffixSchedule config) view).rounds.length =
      sumcheckChallengeCount config ∧
    (Opening.viewData (suffixSchedule config) view).challenges.length =
      sumcheckChallengeCount config ∧
    (Opening.viewData (suffixSchedule config) view).queries.length = config.queryCount := by
  obtain ⟨hRound, hChallenge, hQuery⟩ :=
    Opening.viewData_lengths (suffixSchedule config) view
  obtain ⟨hR, hC, hQ⟩ := suffix_counts config hProfile
  exact ⟨hRound.trans hR, hChallenge.trans hC, hQuery.trans hQ⟩

/-- The batched suffix before its independent query tuple. -/
def preQuerySuffixSchedule (config : Config) : List Move :=
  if isMasked config then (Opening.preQuerySchedule config.toFri).drop 2
  else Opening.preQuerySchedule config.toFri

/-- Both batched profiles end in the same query tuple as the shared FRI schedule. -/
theorem suffixSchedule_eq_preQuerySuffixSchedule (config : Config) :
    suffixSchedule config =
      preQuerySuffixSchedule config ++ [Opening.queryMove config.toFri] := by
  cases hMasked : isMasked config
  · simp [preQuerySuffixSchedule, unmasked_suffixSchedule config hMasked, hMasked,
      Opening.schedule_eq_preQuerySchedule]
  · have hLen : 2 ≤ (Opening.preQuerySchedule config.toFri).length := by
      have h := masked_schedule config hMasked
      rw [Opening.schedule_eq_preQuerySchedule] at h
      cases he : Opening.preQuerySchedule config.toFri with
      | nil => simp [he, Opening.queryMove] at h
      | cons first tail =>
        cases tail with
        | nil => simp [he, Opening.queryMove] at h
        | cons second rest => simp
    simp only [suffixSchedule, preQuerySuffixSchedule, hMasked, ite_true]
    rw [Opening.schedule_eq_preQuerySchedule, List.drop_append_of_le_length hLen]

/-- The suffix draws one field challenge for each sumcheck variable. -/
theorem preQuerySuffix_fieldCount (config : Config) (hProfile : hasOpeningProfile config = true) :
    (preQuerySuffixSchedule config).countP Opening.Move.isFieldChallenge =
      sumcheckChallengeCount config := by
  have hCount := (suffix_counts config hProfile).2.1
  rw [suffixSchedule_eq_preQuerySuffixSchedule, List.countP_append] at hCount
  simpa [Opening.queryMove, Opening.Move.isFieldChallenge] using hCount

/-- No query draw precedes the batched suffix's final query tuple. -/
theorem not_query_in_preQuerySuffixSchedule (config : Config) (n c : ℕ) :
    Move.queryChallenge n c ∉ preQuerySuffixSchedule config := by
  intro h
  apply Opening.not_query_in_preQuerySchedule config.toFri n c
  cases hMasked : isMasked config
  · simpa [preQuerySuffixSchedule, hMasked] using h
  · exact (List.drop_sublist 2 _).subset (by simpa [preQuerySuffixSchedule, hMasked] using h)

/-- Every query received by the verifier belongs to the shared Reed–Solomon domain. -/
theorem suffix_view_query_bounds {F : Type} (config : Config)
    (view : ViewTranscript (Opening.protocolSpecOf F (suffixSchedule config))) :
    ∀ q ∈ (Opening.viewData (suffixSchedule config) view).queries,
      q < 2 ^ config.toFri.logLength := by
  apply Opening.viewData_query_bounds
  intro n c h
  rw [suffixSchedule_eq_preQuerySuffixSchedule, List.mem_append, List.mem_singleton] at h
  rcases h with hPre | hFinal
  · exact (not_query_in_preQuerySuffixSchedule config n c hPre).elim
  · cases hFinal
    exact le_rfl

/-- Removing the initial mask slot does not change the scheduled FRI word lengths. -/
theorem suffix_wordLengths (config : Config) (hValid : config.toFri.isValid = true) :
    (suffixSchedule config).filterMap (fun move => match move with
      | .word n => some n
      | _ => none) = config.toFri.foldedLogLengths := by
  change (suffixSchedule config).filterMap Move.wordLength = _
  have hFull : (Opening.schedule config.toFri).filterMap Move.wordLength =
      config.toFri.foldedLogLengths := by
    rw [Opening.schedule_eq_preQuerySchedule]
    have h := Opening.preQuerySchedule_wordLengths config.toFri hValid
    simpa only [List.filterMap_append, List.filterMap_cons, Opening.queryMove, Move.wordLength,
      List.filterMap_nil, List.append_nil] using h
  cases hMasked : isMasked config
  · rwa [unmasked_suffixSchedule config hMasked]
  · rw [masked_schedule config hMasked] at hFull
    exact hFull

/-- Every sent array has exactly the number of symbols required by its shared FRI level. -/
theorem suffix_foldedWordsMatch {F : Type} (config : Config) (hValid : config.toFri.isValid = true)
    (tr : OracleTranscript (Opening.protocolSpecOf F (suffixSchedule config))) :
    config.toFri.foldedWordsMatch (Opening.committedWords (suffixSchedule config) tr).toArray =
      true := by
  have h := (Opening.committedWords_sizes (suffixSchedule config) tr).trans
    (congrArg (List.map (2 ^ ·)) (suffix_wordLengths config hValid))
  unfold AdditiveFri.Config.foldedWordsMatch
  apply beq_iff_eq.mpr
  simpa using congrArg List.toArray h

end Binius.Binius64.Batched
