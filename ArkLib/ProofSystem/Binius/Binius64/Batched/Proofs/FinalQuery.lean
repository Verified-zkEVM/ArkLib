/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.SumcheckSoundness
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.FinalEvaluation
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.VirtualLaneSoundness
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.WitnessRecovery
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Batch.QueryBridge
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.FinalQuery
import ArkLib.ProofSystem.Binius.Binius64.Batched.BatchEncoding

/-!
# Final queries of the Binius64 batched opening

The batch's query verifier reads the actual input oracles. For the analysis its
first claims agree with the scalar lane fold of the virtual interleaving, so the
standard FRI query bound applies to the same folded words.

## Main definitions

* `completedSumcheckState`

## Main statements

* `prob_accept_le_queryError_of_false_residual`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveNTT BinaryBasefold Encoding MvPolynomial OracleComp OracleSpec Probability
open AdditiveFri.Batch (Config virtualColumns)
open AdditiveFri.Batch (virtualInterleavedInput virtualInterleavedWord virtualReader)
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable)
open scoped Binius.Binius64 ENNReal

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

private theorem verify_fri_eq_virtual (config : Config) (inputs : Array (Array Ghash))
    (readFolded : Nat → Nat → Option Ghash) (terminal challenges : Array Ghash)
    (queries : Array Nat) (hConfig : config.isValid = true)
    (hInputs : AdditiveFri.Batch.inputSizesMatch config inputs = true)
    (hCount : challenges.size = config.toFri.challengeCount)
    (hQueryCount : queries.size = config.queryCount)
    (hQueries : ∀ q ∈ queries, q < 2 ^ config.toFri.logLength) :
    (AdditiveFri.Batch.verifyQueriesM (m := Id) config gaoMateerTwiddle
      (fun i j => inputs[i]?.bind (·[j]?)) readFolded (some terminal) challenges queries).run =
      AdditiveFri.verifyQueries config.toFri gaoMateerTwiddle (virtualReader (m := Id) config inputs
        readFolded) terminal challenges queries := by
  let readInput : Nat → Nat → Option Ghash := fun i j => inputs[i]?.bind (·[j]?)
  exact congrArg OptionT.run <| AdditiveFri.Batch.verifyQueriesM_eq_virtual (m := Id)
    config gaoMateerTwiddle inputs readInput readFolded (some terminal) challenges queries
    (fun _ _ => rfl) hConfig hInputs hCount hQueryCount hQueries

private theorem accepted_fri (config : Config) (relation : LiteralRelation Ghash config)
    (inputs : Array (Array Ghash)) (readFolded : Nat → Nat → Option Ghash)
    (terminal : Array Ghash) (gamma maskClaim : Option Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) (challenges : Array Ghash) (queries :
      Array Nat)
    (answer : Ghash) (hProfile : hasOpeningProfile config = true)
    (hChallenges : challengesMatch config gamma challenges = true)
    (hAccept : (verifyQueriesM (m := Id) config gaoMateerTwiddle relation.claim
      (evaluateMultiplier config (combinedTransparents relation))
      (fun i j => inputs[i]?.bind (·[j]?))
      readFolded (some terminal) gamma maskClaim rounds challenges queries).run = some answer) :
    (AdditiveFri.Batch.verifyQueriesM (m :=
      Id) config gaoMateerTwiddle (fun i j => inputs[i]?.bind (·[j]?))
      readFolded (some terminal) (gamma.toArray ++ challenges) queries).run = some answer := by
  obtain ⟨_, _, _, _, hResult, _⟩ :=
    (verifyQueriesM_run_eq_some_iff config gaoMateerTwiddle relation.claim
      (evaluateMultiplier config (combinedTransparents relation))
      (fun i j => inputs[i]?.bind (·[j]?))
      readFolded (some terminal) gamma maskClaim rounds challenges queries answer
      hProfile hChallenges).mp hAccept
  exact hResult

/-- The last target obtained from the transcript is the full product residual
for the given witness. The initial target includes the optional mask fold. -/
def completedSumcheckState (config : Config) (relation : LiteralRelation Ghash config)
    (gamma maskClaim : Option Ghash) (rounds : Array (CompressedSumcheck.RoundMessage Ghash))
    (challenges : Array Ghash) (witness : RoundWitness Ghash config) : Prop :=
  let n := sumcheckChallengeCount config
  let a := multiplierTable config (combinedTransparents relation)
  let p := witnessTable config (prepareRoundOracles witness relation) gamma
  let r : Fin n → Ghash := fun i => challenges[i.val]?.getD 0
  ∃ target, openingTarget relation.claim gamma maskClaim = some target ∧
    Opening.roundTarget target rounds challenges = some (hypercubeSum n (MLE a * MLE p) n r)

/-- Without folding bad events, the query error bounds acceptance if the final
sumcheck state is false for every compatible input witness. -/
theorem prob_accept_le_queryError_of_false_residual
    (config : Config) [NeZero config.toFri.logInvRate] (hDomain : config.toFri.logLength < 128)
    (inputs : Array (Array Ghash)) (relation : LiteralRelation Ghash config)
    (readFolded : Nat → Nat → Option Ghash) (gamma maskClaim : Option Ghash)
    (rounds : Array (CompressedSumcheck.RoundMessage Ghash)) (challenges : Array Ghash)
    (initial terminal : AdditiveFri.IndexedGaoMateerWord config.logDimension config.logInvRate)
    (hProfile : hasOpeningProfile config = true)
    (hInputs : AdditiveFri.Batch.inputSizesMatch config inputs = true)
    (hChallenges : challengesMatch config gamma challenges = true)
    (hInitial : initial.level.val = 0)
    (hTrace : AdditiveFri.QueryTrace hDomain (virtualReader (m := Id) config inputs readFolded)
      (gamma.toArray ++ challenges) config.foldArities 1 config.firstChallengeCount
      initial terminal)
    (hTerminalNoBad : AdditiveFri.TerminalNoBad config.toFri hDomain terminal.level
      (terminal.word hDomain) (gamma.toArray ++ challenges))
    (hLaneNoBad : ¬ Opening.laneBad hDomain (virtualInterleavedInput config inputs)
      (gamma.toArray ++ challenges))
    (hFalse : ∀ witness codewords,
      encode config (prepareRoundOracles witness relation) = some codewords →
      LaneCompatible (Opening.laneDomain hDomain) (2 ^ config.logDimension)
        (virtualColumns config inputs) (virtualColumns config codewords) →
      ¬ completedSumcheckState config relation gamma maskClaim rounds challenges witness) :
    Pr{let qs ← $ᵗ (Fin config.queryCount → Fin (2 ^ config.toFri.logLength))}[
      (verifyQueriesM (m := Id) config gaoMateerTwiddle relation.claim
        (evaluateMultiplier config (combinedTransparents relation))
        (fun i j => inputs[i]?.bind (·[j]?)) readFolded (some terminal.symbols)
        gamma maskClaim rounds challenges (Array.ofFn fun i => (qs i).val)).run.isSome] ≤
      config.toFri.queryError := by
  classical
  let friChallenges := gamma.toArray ++ challenges
  let domain := Opening.laneDomain hDomain
  let read := virtualReader (m := Id) config inputs readFolded
  let eval := evaluateMultiplier config (combinedTransparents relation)
  let readInput : Nat → Nat → Option Ghash := fun i j => inputs[i]?.bind (·[j]?)
  let accept (qs : Fin config.queryCount → Fin (2 ^ config.toFri.logLength)) : Prop :=
    (verifyQueriesM (m := Id) config gaoMateerTwiddle relation.claim eval readInput readFolded
      (some terminal.symbols) gamma maskClaim rounds challenges
      (Array.ofFn fun i => (qs i).val)).run.isSome
  have hValid : config.isValid = true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp hProfile).1).1
  have hFri : config.toFri.isValid = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hValid).1).2
  have hGamma := gamma_size_eq_maxEarly config hProfile gamma challenges hChallenges
  have hSize : challenges.size = sumcheckChallengeCount config :=
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp hChallenges).2
  have hCount : friChallenges.size = config.toFri.challengeCount := by
    change (gamma.toArray ++ challenges).size = _
    rw [Array.size_append, hGamma, hSize, fri_challengeCount]
  have hLaneCount : config.firstChallengeCount ≤ friChallenges.size := by
    rw [hCount]
    exact Nat.le_add_right _ _
  have hLanes : (friChallenges.extract 0 config.firstChallengeCount).size =
      config.firstChallengeCount := by simp [Array.size_extract_of_le hLaneCount]
  have hRead : ∀ i, read 0 i = (virtualInterleavedWord config inputs)[i]? := fun _ => rfl
  have hQueries (qs : Fin config.queryCount → Fin (2 ^ config.toFri.logLength)) :
      ∀ q ∈ Array.ofFn (fun i => (qs i).val), q < 2 ^ config.toFri.logLength := by
    intro q hq
    obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hq
    exact (qs i).isLt
  have hFriEval (qs : Fin config.queryCount → Fin (2 ^ config.toFri.logLength)) :=
    verify_fri_eq_virtual config inputs readFolded terminal.symbols friChallenges
      (Array.ofFn fun i => (qs i).val) hValid hInputs hCount Array.size_ofFn (hQueries qs)
  refine AdditiveFri.prob_accept_le_of_query_trace config.toFri hFri hDomain
    (virtualInterleavedWord config inputs) friChallenges read
    (AdditiveFri.Batch.size_virtualInterleavedWord config inputs) hRead hCount initial terminal
      hInitial
    hTrace hTerminalNoBad domain (fun _ => rfl) accept ?_ ?_
  · intro qs hAccept
    obtain ⟨answer, hAnswer⟩ := Option.isSome_iff_exists.mp hAccept
    have hResult := accepted_fri config relation inputs readFolded terminal.symbols gamma maskClaim
      rounds challenges _ answer hProfile hChallenges hAnswer
    exact Option.isSome_iff_exists.mpr ⟨answer, (hFriEval qs).symm.trans hResult⟩
  · intro first last hFirst hPath hLastSize hIndexed hExact hNear qs hAccept
    change LaneCompatible domain (2 ^ config.logDimension)
      (residualLaneWord config.toFri (virtualInterleavedWord config inputs)
        (friChallenges.extract 0 config.firstChallengeCount) 0)
      (AdditiveFri.firstDecodedLaneWord hDomain first hFirst) at hNear
    have hNear' := hNear
    rw [residual_virtual_lane_word_eq_pointwiseClaim config inputs hValid hInputs
      _ hLanes] at hNear'
    have hClose := virtual_laneNear_initial_of_full config hDomain inputs hValid hInputs
      friChallenges hLaneCount hLaneNoBad ⟨_, hNear'⟩
    obtain ⟨decoded, hDecoded⟩ := hClose
    let : NeZero config.logInvRate := ‹NeZero config.toFri.logInvRate›
    obtain ⟨witness, codewords, hEncode, _, hCodewords⟩ :=
      exists_roundWitness_of_virtual_decoding config inputs relation hDomain hProfile domain
        (fun _ => rfl) hDecoded
    have hCompatible : LaneCompatible domain (2 ^ config.logDimension)
        (virtualColumns config inputs) (virtualColumns config codewords) :=
      hCodewords ▸ hDecoded
    obtain ⟨answer, hAnswer⟩ := Option.isSome_iff_exists.mp hAccept
    have hAnswerFri := accepted_fri config relation inputs readFolded terminal.symbols gamma
      maskClaim rounds challenges _ answer hProfile hChallenges hAnswer
    have hAnswerVirtual := (hFriEval qs).symm.trans hAnswerFri
    have hTerminalLevel : last.level.val = config.toFri.foldArities.sum := by
      rw [hPath.level_eq_add_sum hDomain, hFirst, Nat.zero_add]
    have hTerminalSize : terminal.symbols.size = 2 ^ config.toFri.logTerminalLength := by
      simpa only [AdditiveFri.Config.logTerminalLength, hTerminalLevel] using hLastSize
    have hTerminal : AdditiveFri.terminalRepetitionDecision config.toFri gaoMateerTwiddle
        terminal.symbols friChallenges = some answer := by
      change AdditiveFri.verifyQueries config.toFri gaoMateerTwiddle read terminal.symbols
        friChallenges (Array.ofFn fun i => (qs i).val) = some answer at hAnswerVirtual
      rw [AdditiveFri.verifyQueries_eq_if_checkQueries config.toFri gaoMateerTwiddle read
        terminal.symbols
        friChallenges (Array.ofFn fun i => (qs i).val) hFri hCount Array.size_ofFn hTerminalSize]
        at hAnswerVirtual
      split at hAnswerVirtual
      · exact hAnswerVirtual
      · contradiction
    have hEval := terminal_repetition_eq_evalTable_of_compliant config hDomain domain
      (prepareRoundOracles witness relation) hEncode hInputs hCompatible gamma challenges
      hChallenges first last hFirst hNear hPath terminal.symbols hLastSize hIndexed hExact
    have hValue := Option.some.inj (hTerminal.symm.trans hEval)
    have hAnswerEval := hAnswerFri.trans (congrArg some hValue)
    apply hFalse witness codewords hEncode hCompatible
    have hState := verifyQueriesM_roundTarget_eq_residual_of_accept config gaoMateerTwiddle
      (prepareRoundOracles witness relation) relation.claim readInput readFolded
      (some terminal.symbols) gamma maskClaim rounds challenges _ answer hProfile
      (encode_conditions config (prepareRoundOracles witness relation) hEncode).2
      hChallenges hAnswerEval (by simpa only [prepareRoundOracles_transparents] using hAnswer)
    simpa only [completedSumcheckState, prepareRoundOracles_transparents] using hState

end Binius.Binius64.Batched
