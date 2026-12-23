/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.QuerySoundness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.FoldingState
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.QueryTrace
public import ArkLib.ProofSystem.Binius.Binius64.Opening.SpecCorrectness
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.LaneCompatibility
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.FinalQuery

/-!
# The query bound for a fixed oracle trace

A successful terminal repetition test identifies an exact Reed–Solomon codeword outside
the residual folding bad event. Reading the trace backwards finds either a noncompliant
block or a compliant path back to the first folded oracle. In the latter case either
the first fold supplies many rejecting indices or the final sumcheck claim is tested
against the evaluation of the corresponding input witness.

## Main definitions

* `queryWitness`

## Main statements

* `queryWitness_compatible`
* `SuffixPrefix.Reachable.prob_verify_le_of_no_foldingBad`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open AdditiveNTT BinaryBasefold AdditiveFri OracleComp OracleSpec Probability
open Encoding (oracleCompatible)
open scoped Binius.Binius64 ENNReal

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

/-- On a complete protocol prefix with no folding bad events, bound acceptance when any
compatible first decoding must come from an input witness with a false sumcheck state.
The lane hypothesis is used only if the first decoded word is close to the lane-folded input. -/
private theorem SuffixPrefix.Reachable.prob_verify_le_of_query_trace (config : Config)
    [NeZero config.logInvRate] {p : SuffixPrefix Ghash} (hp : Reachable Ghash config [] p)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength)
    (hConfig : config.isValid = true) (hDomain : config.logLength < 128)
    (initial terminal : IndexedGaoMateerWord config.logDimension config.logInvRate)
    (hInitial : initial.level.val = 0) (hTerminal : p.wordArrays.back? = some terminal.symbols)
    (trace : QueryTrace hDomain (p.reader input) p.challenges config.foldArities 1
      config.logBatchSize initial terminal)
    (hTerminalNoBad : TerminalNoBad config hDomain terminal.level
      (terminal.word hDomain) p.challenges)
    (domain : Fin (2 ^ config.logLength) ↪ Ghash)
    (hPoints : ∀ i, domain i = gaoMateerPoint config.logLength i.val)
    (hLane : ∀ (first : GaoMateerOracle hDomain) (hFirst : first.level.val = 0),
      Encoding.LaneCompatible domain (2 ^ config.logDimension)
        (Encoding.residualLaneWord config (Array.ofFn input)
          (p.challenges.extract 0 config.logBatchSize) 0)
        (firstDecodedLaneWord hDomain first hFirst) →
      ∃ (witness : SuffixWitness Ghash config) (encoded : Array Ghash),
        Encoding.encodeInterleaved config.logDimension config.logInvRate config.logBatchSize
          (Array.ofFn (witness ∘ finFunctionFinEquiv.symm)) = some encoded ∧
        first.decodedArray = foldInterleaved config.logLength encoded
          (p.challenges.extract 0 config.logBatchSize) ∧ ¬ p.sumcheckState stmt witness) :
    Pr{let qs ← $ᵗ (QueryTuple config)}[(p.verify gaoMateerTwiddle stmt input qs).isSome] ≤
      config.queryError := by
  classical
  obtain ⟨actual, hActual, hSize, hRead⟩ := hp.read_terminal hConfig input
  have hSame : actual = terminal.symbols := Option.some.inj (hActual.symm.trans hTerminal)
  subst actual
  have hCount : p.challenges.size = config.challengeCount := by simpa using hp.field_count
  refine prob_accept_le_of_query_trace config hConfig hDomain (Array.ofFn input) p.challenges
    (p.reader input) (by simp) (p.reader_zero input) hCount initial terminal hInitial
    trace hTerminalNoBad domain hPoints (fun qs => (p.verify gaoMateerTwiddle stmt input qs).isSome)
    ?_ ?_
  · intro qs hAccept
    obtain ⟨answer, hAnswer⟩ := Option.isSome_iff_exists.mp hAccept
    obtain ⟨_, _, _, hFri, _⟩ := (Opening.verifyQueries_eq_some_iff config gaoMateerTwiddle
      stmt.target (fun cs => stmt.evaluateMultiplier fun i => cs[i.val]?.getD 0)
      (p.reader input) p.rounds terminal.symbols p.challenges _ answer hRead).mp hAnswer
    exact Option.isSome_iff_exists.mpr ⟨answer, hFri⟩
  · intro first last hFirst path hTerminalSize hIndexed hExact hNear qs
    obtain ⟨witness, encoded, hEncoded, hDecoded, hBad⟩ := hLane first hFirst hNear
    have hEval := Opening.terminal_repetition_eq_eval_of_compliant config hDomain hConfig
      hCount witness hEncoded first last hFirst hDecoded path hTerminalSize hIndexed hExact
    rw [hp.verify_eq_none_of_bad_sumcheck gaoMateerTwiddle hConfig input stmt witness
      hTerminal (by simpa only [Array.getD_eq_getD_getElem?] using hEval) hBad qs]
    simp

/-- Select the uniquely compatible witness when it exists, before drawing the query tuple.
This specification does not implement unique decoding of a noisy word. -/
noncomputable def queryWitness (config : Config) (input : Word Ghash config.logInputLength) :
    SuffixWitness Ghash config := by
  classical
  exact if existsWitness : ∃ w, oracleCompatible config input w then existsWitness.choose else 0

/-- The choice from the input oracle is compatible whenever there is a compatible witness. -/
theorem queryWitness_compatible (config : Config) (input : Word Ghash config.logInputLength)
    (h : ∃ w, oracleCompatible config input w) :
    oracleCompatible config input (queryWitness config input) := by
  rw [queryWitness, dite_eq_left h]
  exact h.choose_spec

/-- At the query challenge, a false state for the selected witness leads to acceptance
with probability at most the FRI query error if no folding bad event has occurred. -/
theorem SuffixPrefix.Reachable.prob_verify_le_of_no_foldingBad {config : Config}
    [NeZero config.logInvRate] {p : SuffixPrefix Ghash} (hp : Reachable Ghash config [] p)
    (stmt : Opening.Statement Ghash config.challengeCount)
    (input : Word Ghash config.logInputLength)
    (hConfig : config.isValid = true) (hDomain : config.logLength < 128)
    (hNoLaneBad : ¬ laneBad hDomain input p.challenges)
    (hNoBlockBad : ∀ i, ¬ hp.blockBadEvent hConfig hDomain i)
    (hNoTerminalBad :
      let terminal := hp.indexedWord hConfig hDomain config.foldArities.length le_rfl
      TerminalNoBad config hDomain terminal.level (terminal.word hDomain) p.challenges)
    (hFalse : ¬ (oracleCompatible config input (queryWitness config input) ∧
      p.sumcheckState stmt (queryWitness config input))) :
    Pr{let qs ← $ᵗ (QueryTuple config)}[(p.verify gaoMateerTwiddle stmt input qs).isSome] ≤
      config.queryError := by
  let initial := hp.indexedWord hConfig hDomain 0 (Nat.zero_le _)
  let terminal := hp.indexedWord hConfig hDomain config.foldArities.length le_rfl
  have hInitial : initial.level.val = 0 := by
    simp only [initial, hp.indexedWord_level, List.take_zero, List.sum_nil]
  apply hp.prob_verify_le_of_query_trace config stmt input hConfig hDomain initial terminal
    hInitial (hp.indexedWord_last hConfig hDomain) (hp.queryTrace hConfig hDomain input hNoBlockBad)
    hNoTerminalBad (laneDomain hDomain) (fun _ => rfl)
  intro first hFirst hNear
  have hCount : p.challenges.size = config.challengeCount := by simpa using hp.field_count
  have hBatchLe : config.logBatchSize ≤ p.challenges.size := by
    rw [hCount, Config.challengeCount]
    exact Nat.le_add_right _ _
  have hBatch : (p.challenges.extract 0 config.logBatchSize).size = config.logBatchSize := by
    simp [Array.size_extract_of_le hBatchLe]
  have hNearAfter := (laneNear_full_iff hDomain input p.challenges hBatchLe).mpr ⟨_, hNear⟩
  have hNearBefore : laneNear hDomain input #[] := by
    by_contra h
    exact hNoLaneBad ⟨h, hNearAfter⟩
  have hPositive : 0 < config.logLength :=
    Nat.add_pos_right config.logDimension (NeZero.pos config.logInvRate)
  have hInitialNear := (laneNear_empty_iff hDomain input).mp hNearBefore
  have hExists := (Opening.exists_laneCompatible_residual_empty_iff config hDomain hPositive
    (laneDomain hDomain) (fun _ => rfl) input).mp hInitialNear
  have hWitness := queryWitness_compatible config input hExists
  obtain ⟨encoded, hEncoded, hFirstDecoded⟩ := Opening.exists_encodeInterleaved_decodedArray_eq
    config hDomain (laneDomain hDomain) (fun _ => rfl) input (queryWitness config input)
    hWitness _ hBatch first hFirst hNear
  exact ⟨queryWitness config input, encoded, hEncoded, hFirstDecoded, fun h => hFalse ⟨hWitness, h⟩⟩

end Binius.Binius64.Opening
