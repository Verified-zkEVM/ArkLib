/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.FirstQuerySoundness
public import ArkLib.ProofSystem.Binius.Binius64.LiftedMultiOpening.Fri.QuerySelection

/-!
# Final queries on a fixed FRI trace

A successful terminal repetition test identifies an exact word outside the residual
folding bad event. A noncompliant committed block or an incompatible first decoded
word then gives many rejecting indices. In the remaining case the opening can check
its last scalar claim against the evaluation of the compatible input.

## Main statements

* `prob_accept_le_of_query_trace`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.AdditiveFri

open AdditiveNTT BinaryBasefold OracleComp OracleSpec Probability
open scoped Binius.Binius64 ENNReal

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

/-- If an opening implies FRI acceptance and rejects when a compliant suffix links a
compatible first decoding to an exact terminal word, its acceptance is bounded by
the FRI query error. -/
theorem prob_accept_le_of_query_trace (config : Config) [NeZero config.logInvRate]
    (hConfig : config.isValid = true) (hDomain : config.logLength < 128)
    (input challenges : Array Ghash) (read : Nat → Nat → Option Ghash)
    (hInputSize : input.size = 2 ^ config.logInputLength)
    (hRead : ∀ i, read 0 i = input[i]?)
    (hCount : challenges.size = config.challengeCount)
    (initial terminal : IndexedGaoMateerWord config.logDimension config.logInvRate)
    (hInitial : initial.level.val = 0)
    (trace : QueryTrace hDomain read challenges config.foldArities 1
      config.logBatchSize initial terminal)
    (hTerminalNoBad : TerminalNoBad config hDomain terminal.level
      (terminal.word hDomain) challenges)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (hPoints : ∀ i, domain i = gaoMateerPoint config.logLength i.val)
    (accept : (Fin config.queryCount → Fin (2 ^ config.logLength)) → Prop)
    (hAccept : ∀ qs, accept qs →
      (verifyQueries config gaoMateerTwiddle read terminal.symbols challenges
        (Array.ofFn fun i => (qs i).val)).isSome)
    (hReject : ∀ (first last : GaoMateerOracle hDomain) (hFirst : first.level.val = 0),
      CompliantQueryPath hDomain read challenges config.foldArities 1
        config.logBatchSize first last →
      terminal.symbols.size = 2 ^ (config.logLength - last.level.val) →
      (∀ i, last.word (last.point i) = terminal.symbols.getD i.val 0) →
      last.word ∈ code (ZMod 2) gaoMateerBasis (h_ℓ_add_R_rate := hDomain) last.level →
      Encoding.LaneCompatible domain (2 ^ config.logDimension)
        (Encoding.residualLaneWord config input (challenges.extract 0 config.logBatchSize) 0)
        (firstDecodedLaneWord hDomain first hFirst) → ∀ qs, ¬ accept qs) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[accept qs] ≤
      config.queryError := by
  classical
  have hBound :
      Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[accept qs] ≤
      Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.logLength))}[
        (verifyQueries config gaoMateerTwiddle read terminal.symbols challenges
          (Array.ofFn fun i => (qs i).val)).isSome] := by
    apply prEvent_mono
    exact hAccept
  have hLevel : terminal.level.val = config.foldArities.sum := by
    rw [trace.level_eq_add_sum hDomain, hInitial, Nat.zero_add]
  have hSize : terminal.symbols.size = 2 ^ config.logTerminalLength := by
    simpa only [Config.logTerminalLength, hLevel, Config.logLength] using terminal.size_eq
  cases hRepeat : terminalRepetitionDecision config gaoMateerTwiddle terminal.symbols
      challenges with
  | none =>
    apply hBound.trans
    rw [prob_verifyQueries config gaoMateerTwiddle read terminal.symbols challenges
      hConfig hCount hSize, hRepeat]
    simp
  | some value =>
    have hExact := terminal_word_mem_code_of_decision config hDomain terminal.level hLevel
      terminal.level_le (terminal.word hDomain) terminal.symbols challenges hCount
      (terminal.word_finToSDomain hDomain) hTerminalNoBad hRepeat
    let last := terminal.toDecodable hDomain (terminal.close_of_mem_code hDomain hExact)
    obtain ⟨hInitialClose, hCompliant⟩ | hSelected :=
      trace.compliant_or_last_noncompliant hDomain (terminal.close_of_mem_code hDomain hExact)
    · let first := initial.toDecodable hDomain hInitialClose
      let contracted := Encoding.residualLaneWord config input
        (challenges.extract 0 config.logBatchSize) 0
      by_cases hNear : Encoding.LaneCompatible domain (2 ^ config.logDimension) contracted
          (firstDecodedLaneWord hDomain first hInitial)
      · exact (prEvent_eq_zero_of_forall_not _ _
          (hReject first last hInitial hCompliant terminal.size_eq
            (terminal.word_finToSDomain hDomain) hExact hNear)).le.trans zero_le
      · obtain ⟨bad, hDistance, hRejectIndices⟩ :=
          exists_rejectedIndices_of_first_decoded_not_compatible hDomain hInitial hCompliant
            input terminal.symbols hInputSize hRead hCount terminal.size_eq
            (terminal.word_finToSDomain hDomain) hExact domain hPoints hNear
        exact hBound.trans (prob_verifyQueries_le_of_half_distance_rejected
          config gaoMateerTwiddle read terminal.symbols challenges hConfig hCount hSize
          bad hRejectIndices (by omega))
    · obtain ⟨selected⟩ := hSelected
      exact hBound.trans (selected.prob_verifyQueries_le config hDomain hConfig hCount hInitial
        terminal.symbols hSize (terminal.word_finToSDomain hDomain) hTerminalNoBad)

end Binius.Binius64.AdditiveFri
