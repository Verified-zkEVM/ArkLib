/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Batched.Head
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.PartialSumcheck
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.VerifierCorrectness
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.ProximityRelation
public import ArkLib.ProofSystem.Binius.Binius64.Batched.Proofs.FinalQuery
public import ArkLib.ProofSystem.Binius.Binius64.Opening.Proofs.FoldingTrace

/-!
# The query node of the Binius64 batched opening

The fixed suffix transcript and the optional mask challenge determine the shared FRI trace.
The query verifier reads the suffix's original commitments and runs the original sumcheck rounds.
Without folding bad events, a false completed sumcheck for every compatible witness bounds
acceptance by the FRI query error.

## Main definitions

* `collectSuffix`
* `verifyPrefix`
* `queryWitness`

## Main statements

* `foldingPrefix_polynomial_sizes`
* `foldingPrefix_field_sizes`
* `collectSuffix_reachable`
* `collectSuffix_data`
* `suffix_verifyWith_eq_collected_queries`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Codex, Antigravity, and Claude.
-/

@[expose] public section

namespace Binius.Binius64.Batched

open AdditiveNTT BinaryBasefold Interactive OracleComp OracleSpec Probability
open AdditiveFri.Batch (Config virtualInterleavedInput virtualReader)
open Binius.Binius64.Opening
  (Move QueryTuple SuffixPrefix queryMove protocolSpecOf)
open scoped Binius.Binius64 ENNReal

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

/-- At a polynomial message, every earlier polynomial has already been evaluated
at its field challenge. -/
theorem foldingPrefix_polynomial_sizes {F : Type} [Zero F] {config : Config} {γ : Option F}
    {moves : List Move} {p : SuffixPrefix F}
    (h : SuffixPrefix.Reachable F config.toFri (.polynomial :: moves) (foldingPrefix γ p)) :
    p.rounds.size = p.challenges.size := by
  obtain ⟨_, hShape, hSize⟩ := h.sumcheck_shape
  cases hShape
  change (γ.toArray.map (fun _ => (⟨0, 0⟩ : CompressedSumcheck.RoundMessage F)) ++ p.rounds).size =
    (γ.toArray ++ p.challenges).size at hSize
  simp only [Array.size_append, Array.size_map] at hSize
  exact Nat.add_left_cancel hSize

/-- At a batched sumcheck challenge, the real suffix has exactly one pending polynomial. -/
theorem foldingPrefix_field_sizes {F : Type} [Zero F] {config : Config} {γ : Option F}
    {moves : List Move} {p : SuffixPrefix F}
    (h : SuffixPrefix.Reachable F config.toFri (.fieldChallenge :: moves) (foldingPrefix γ p)) :
    p.rounds.size = p.challenges.size + 1 ∧
      γ.toArray.size + p.challenges.size < config.toFri.challengeCount := by
  obtain ⟨hShape, hCount⟩ := h.field_sizes
  change (γ.toArray.map (fun _ => (⟨0, 0⟩ : CompressedSumcheck.RoundMessage F)) ++ p.rounds).size =
    (γ.toArray ++ p.challenges).size + 1 at hShape
  change (γ.toArray ++ p.challenges).size < config.toFri.challengeCount at hCount
  simp only [Array.size_append, Array.size_map] at hShape hCount
  exact ⟨by omega, hCount⟩

private theorem complete_reachable {F : Type} {config : AdditiveFri.Config} {initial : List Move} :
    ∀ (moves : List Move) (p : SuffixPrefix F)
      (tr : OracleTranscript (protocolSpecOf F (moves ++ [queryMove config]))),
      SuffixPrefix.ReachableFrom F initial moves p →
      SuffixPrefix.ReachableFrom F initial [] (p.complete config moves tr).1 := by
  intro moves
  induction moves with
  | nil =>
    intro p tr h
    obtain ⟨qs, tail⟩ := tr
    exact h
  | cons move moves ih =>
    intro p tr h
    cases move <;> obtain ⟨value, tail⟩ := tr <;> exact ih _ tail (.step h value)

/-- The actual suffix transcript, completed from the real empty prefix. -/
def collectSuffix {F : Type} (config : Config)
    (tr : OracleTranscript (protocolSpecOf F (suffixSchedule config))) :
    SuffixPrefix F × Opening.QueryTuple config.toFri :=
  (SuffixPrefix.empty F).complete config.toFri (preQuerySuffixSchedule config)
    (cast (congrArg (fun moves => OracleTranscript (protocolSpecOf F moves))
      (suffixSchedule_eq_preQuerySuffixSchedule config)) tr)

/-- The collected messages and words are reachable on the batched suffix schedule. -/
theorem collectSuffix_reachable {F : Type} (config : Config)
    (tr : OracleTranscript (protocolSpecOf F (suffixSchedule config))) :
    SuffixPrefix.ReachableFrom F (preQuerySuffixSchedule config) [] (collectSuffix config tr).1 :=
  complete_reachable _ _ _ .root

private theorem cast_transcript_elim {F : Type} {α : Type}
    (f : (moves : List Move) → OracleTranscript (protocolSpecOf F moves) → α)
    {moves moves' : List Move} (h : moves = moves')
    (tr : OracleTranscript (protocolSpecOf F moves)) :
    f moves' (cast (congrArg (fun s => OracleTranscript (protocolSpecOf F s)) h) tr) =
      f moves tr := by
  cases h
  rfl

/-- The collected data give exactly the arrays on which the actual suffix verifier runs. -/
theorem collectSuffix_data {F : Type} (config : Config)
    (tr : OracleTranscript (protocolSpecOf F (suffixSchedule config))) :
    let p := collectSuffix config tr
    let data := Opening.viewData (suffixSchedule config) (toView _ tr)
    p.1.rounds = data.rounds.toArray ∧ p.1.challenges = data.challenges.toArray ∧
      p.1.wordArrays = (Opening.committedWords (suffixSchedule config) tr).toArray ∧
      (Array.ofFn fun j => (p.2 j).val) = data.queries.toArray := by
  let moves := preQuerySuffixSchedule config ++ [queryMove config.toFri]
  let tr' : OracleTranscript (protocolSpecOf F moves) :=
    cast (congrArg (fun moves => OracleTranscript (protocolSpecOf F moves))
      (suffixSchedule_eq_preQuerySuffixSchedule config)) tr
  have hView : Opening.viewData moves (toView _ tr') =
      Opening.viewData (suffixSchedule config) (toView _ tr) :=
    cast_transcript_elim (fun s t => Opening.viewData s (toView _ t))
      (suffixSchedule_eq_preQuerySuffixSchedule config) tr
  have hWords : Opening.committedWords moves tr' =
      Opening.committedWords (suffixSchedule config) tr :=
    cast_transcript_elim Opening.committedWords
      (suffixSchedule_eq_preQuerySuffixSchedule config) tr
  obtain ⟨hr, hc, hw, hq⟩ := Opening.complete_data config.toFri
    (preQuerySuffixSchedule config) (.empty F) tr' (not_query_in_preQuerySuffixSchedule config)
  change _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _
  rw [← hView, ← hWords]
  refine ⟨Array.toList_inj.mp ?_, Array.toList_inj.mp ?_, Array.toList_inj.mp ?_,
    Array.toList_inj.mp ?_⟩
  · simpa [collectSuffix, tr', SuffixPrefix.empty] using hr
  · simpa [collectSuffix, tr', SuffixPrefix.empty] using hc
  · simpa [collectSuffix, tr', SuffixPrefix.empty, SuffixPrefix.wordArrays] using hw
  · simpa [collectSuffix, tr'] using hq

open Batched (RoundWitness evaluateMultiplier combinedTransparents)

/-- The suffix decision reads the typed input, collected FRI words and sampled query tuple. -/
def verifyPrefix {F : Type} [CommRing F] [DecidableEq F] (config : Config)
    (twiddle : ℕ → ℕ → F) (stmt : SuffixStatement F config)
    (input : InputWords F config) (p : SuffixPrefix F)
    (qs : Opening.QueryTuple config.toFri) : Option F :=
  let inputs := Array.ofFn (fun i : Fin config.oracles.size => Array.ofFn (input i))
  (Batched.verifyQueriesM (m := Id) config twiddle stmt.relation.claim
    (evaluateMultiplier config (combinedTransparents stmt.relation))
    (fun r i => OptionT.mk (inputs[r]?.bind (·[i]?)))
    (fun r i => OptionT.mk (p.wordArrays[r]?.bind (·[i]?)))
    (OptionT.mk p.wordArrays.back?) (stmt.mask.map Prod.snd) (stmt.mask.map Prod.fst)
    p.rounds p.challenges (Array.ofFn fun j => (qs j).val)).run

/-- Read the original input and collected folded words, including the full terminal word,
without introducing an additional message at the query draw. -/
theorem suffix_verifyWith_eq_collected_queries {F : Type} [CommRing F] [DecidableEq F]
    (config : Config) (twiddle : ℕ → ℕ → F) (stmt : SuffixStatement F config)
    (input : InputWords F config)
    (tr : OracleTranscript (protocolSpecOf F (suffixSchedule config)))
    (hValid : config.toFri.isValid = true) :
    let view := toView (protocolSpecOf F (suffixSchedule config)) tr
    let result := collectSuffix config tr
    (suffixVerifier config twiddle).verifyWith stmt view (input, viewMessages _ tr) =
      (verifyPrefix config twiddle stmt input result.1 result.2).map (fun _ => ()) := by
  obtain ⟨hr, hc, hw, hq⟩ := collectSuffix_data config tr
  have hShape : config.toFri.foldedWordsMatch (collectSuffix config tr).1.wordArrays = true := by
    rw [hw]
    exact suffix_foldedWordsMatch config hValid tr
  obtain ⟨terminal, hTerm, hRead⟩ := terminal_of_foldedWordsMatch config.toFri
    (collectSuffix config tr).1.wordArrays hShape
  change AdditiveFri.readBlockM (m := Id) (fun r i =>
    OptionT.mk ((collectSuffix config tr).1.wordArrays[r]?.bind (·[i]?)))
    config.foldArities.length 0 (2 ^ config.toFri.logTerminalLength) = pure terminal at hRead
  dsimp only
  rw [verifyPrefix, suffix_verifyWith_eq_verifyQueries, ← hr, ← hc, ← hw, ← hq, hRead, hTerm]
  rfl
/-! ### Prefix reader equivalence -/

private theorem foldingPrefix_reader_eq_virtualReader {F : Type} [CommRing F] (config : Config)
    (γ : Option F) (p : SuffixPrefix F) (inputs : Array (Array F)) :
    (foldingPrefix γ p).reader (virtualInterleavedInput config inputs) =
      virtualReader (m := Id) config inputs (fun i j => p.wordArrays[i]?.bind (·[j]?)) := by
  funext r j
  cases r with
  | zero => rfl
  | succ r =>
    have h := (foldingPrefix γ p).reader_succ (virtualInterleavedInput config inputs) r j
    simpa [virtualReader, foldingPrefix, SuffixPrefix.wordArrays] using h

/-- At a reachable query node, the original folded-reader words and the virtual
input instantiate the existing FRI trace and terminal good condition. -/
theorem queryTrace_of_not_foldingBad (config : Config) [NeZero config.toFri.logInvRate]
    (γ : Option Ghash) (p : SuffixPrefix Ghash) (inputs : Array (Array Ghash))
    (hReach : SuffixPrefix.Reachable Ghash config.toFri [] (foldingPrefix γ p))
    (hValid : config.toFri.isValid = true) (hDomain : config.toFri.logLength < 128)
    (hGood : ¬ (foldingPrefix γ p).foldingBad hValid hDomain
      (virtualInterleavedInput config inputs)) :
    let initial := hReach.indexedWord hValid hDomain 0 (Nat.zero_le _)
    let terminal := hReach.indexedWord hValid hDomain config.foldArities.length le_rfl
    let challenges := γ.toArray ++ p.challenges
    let read := virtualReader (m := Id) config inputs (fun i j => p.wordArrays[i]?.bind (·[j]?))
    initial.level.val = 0 ∧ p.wordArrays.back? = some terminal.symbols ∧
    AdditiveFri.QueryTrace hDomain read challenges config.foldArities 1 config.firstChallengeCount
      initial terminal ∧
    AdditiveFri.TerminalNoBad config.toFri hDomain terminal.level (terminal.word hDomain) challenges
      ∧
    ¬ Opening.laneBad hDomain (virtualInterleavedInput config inputs) challenges := by
  have hTrace := hReach.queryTrace hValid hDomain (virtualInterleavedInput config inputs)
    (hReach.not_blockBadEvent_of_not_foldingBad hValid hDomain _ hGood)
  rw [foldingPrefix_reader_eq_virtualReader] at hTrace
  refine ⟨?_, hReach.indexedWord_last hValid hDomain, hTrace,
    hReach.terminalNoBad_of_not_foldingBad hValid hDomain _ hGood, fun h => hGood (Or.inl h)⟩
  simp [hReach.indexedWord_level]

/-- Reachability accounts for every FRI challenge; removing the optional mask
draw leaves exactly the scheduled sumcheck challenges. -/
private theorem foldingPrefix_challengesMatch (config : Config) (γ : Option Ghash)
    (p : SuffixPrefix Ghash)
    (hProfile : Batched.hasOpeningProfile config = true)
    (hMask : γ.isSome = isMasked config)
    (hReach : SuffixPrefix.Reachable Ghash config.toFri [] (foldingPrefix γ p)) :
    Batched.challengesMatch config γ p.challenges = true := by
  have hCount : (γ.toArray ++ p.challenges).size = config.toFri.challengeCount := by
    simpa only [foldingPrefix, List.countP_nil, Nat.add_zero] using hReach.field_count
  have hMaskCount : γ.toArray.size = config.maxEarly := by
    rw [maxEarly_eq_maskBit config hProfile]
    cases γ <;> simp_all
  rw [Array.size_append, hMaskCount, Batched.fri_challengeCount] at hCount
  have hSize := Nat.add_left_cancel hCount
  simp [Batched.challengesMatch, hMask, hSize, isMasked]

/-- At the query draw, all real polynomial messages and their challenges have been collected. -/
theorem foldingPrefix_query_sizes (config : Config) (γ : Option Ghash) (p : SuffixPrefix Ghash)
    (hProfile : Batched.hasOpeningProfile config = true)
    (hMask : γ.isSome = isMasked config)
    (h : SuffixPrefix.Reachable Ghash config.toFri [] (foldingPrefix γ p)) :
    p.rounds.size = p.challenges.size ∧ p.challenges.size =
      Batched.sumcheckChallengeCount config := by
  obtain ⟨_, hShape, hSize⟩ := h.sumcheck_shape
  cases hShape
  change (γ.toArray.map (fun _ => (⟨0, 0⟩ : CompressedSumcheck.RoundMessage Ghash)) ++
    p.rounds).size =
    (γ.toArray ++ p.challenges).size at hSize
  simp only [Array.size_append, Array.size_map] at hSize
  exact ⟨Nat.add_left_cancel hSize,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp
      (foldingPrefix_challengesMatch config γ p hProfile hMask h)).2⟩

/-- At a reachable batched query draw, a false completed sumcheck for every compatible
witness bounds actual suffix acceptance by the FRI query error outside folding bad events. -/
theorem prob_verifyPrefix_le_of_no_foldingBad (config : Config) [NeZero config.toFri.logInvRate]
    (stmt : SuffixStatement Ghash config) (input : InputWords Ghash config)
    (p : SuffixPrefix Ghash) (hDomain : config.toFri.logLength < 128)
    (hProfile : Batched.hasOpeningProfile config = true)
    (hValid : config.toFri.isValid = true)
    (hMask : (stmt.mask.map Prod.snd).isSome = isMasked config)
    (hReach : SuffixPrefix.Reachable Ghash config.toFri []
      (foldingPrefix (stmt.mask.map Prod.snd) p))
    (hGood : ¬ (foldingPrefix (stmt.mask.map Prod.snd) p).foldingBad hValid hDomain
      (virtualInterleavedInput config (Array.ofFn fun i => Array.ofFn (input i))))
    (hFalse : ∀ witness, oracleCompatible config hDomain input witness →
      ¬ Batched.completedSumcheckState config stmt.relation (stmt.mask.map Prod.snd)
        (stmt.mask.map Prod.fst) p.rounds p.challenges witness) :
    Pr{let qs ← $ᵗ (Opening.QueryTuple config.toFri)}[
      (verifyPrefix config gaoMateerTwiddle stmt input p qs).isSome] ≤
        config.toFri.queryError := by
  let γ := stmt.mask.map Prod.snd
  let inputs := Array.ofFn (fun i : Fin config.oracles.size => Array.ofFn (input i))
  obtain ⟨hi, hTerminal, hTrace, hTerminalGood, hLaneGood⟩ :=
    queryTrace_of_not_foldingBad config γ p inputs hReach hValid hDomain hGood
  have hBound := Batched.prob_accept_le_queryError_of_false_residual config hDomain
    inputs stmt.relation (fun r i => p.wordArrays[r]?.bind (·[i]?)) γ (stmt.mask.map Prod.fst)
    p.rounds p.challenges _ _ hProfile (input_sizes config input)
    (foldingPrefix_challengesMatch config γ p hProfile hMask hReach)
    hi hTrace hTerminalGood hLaneGood
    (fun w code hEncode hCompat => hFalse w
      ((oracleCompatible_iff_encode config hDomain input w stmt.relation).mpr
        ⟨code, hEncode, hCompat⟩))
  unfold verifyPrefix
  rw [hTerminal]
  exact hBound

/-- Select the witness determined by the input oracles, using zero tables as a
fallback when no compatible witness exists. -/
noncomputable def queryWitness (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (input : InputWords Ghash config) :
    RoundWitness Ghash config :=
  (compatibleWitness config hDomain input).getD ⟨0, fun _ => none⟩

/-- A compatible witness must be the selected query witness. -/
theorem eq_queryWitness_of_compatible (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128) (input : InputWords Ghash config)
    (witness : RoundWitness Ghash config) (h : oracleCompatible config hDomain input witness) :
    witness = queryWitness config hDomain input := by
  simp [queryWitness, (compatibleWitness_eq_some_iff config hDomain input witness).mpr h]

/-- At the final query draw, a false suffix state can reach acceptance with probability
at most the FRI query error. The state tracks folding bad events and the sumcheck claim
for the witness determined by the original input oracles. -/
theorem prob_verifyPrefix_le_of_false_state (config : Config) [NeZero config.toFri.logInvRate]
    (stmt : SuffixStatement Ghash config) (input : InputWords Ghash config) (p : SuffixPrefix Ghash)
    (hDomain : config.toFri.logLength < 128)
    (hProfile : Batched.hasOpeningProfile config = true)
    (hValid : config.toFri.isValid = true)
    (hMask : (stmt.mask.map Prod.snd).isSome = isMasked config)
    (hp : SuffixPrefix.ReachableFrom Ghash (preQuerySuffixSchedule config) [] p) :
    let witness := queryWitness config hDomain input
    let inputWord := virtualInterleavedInput config (Array.ofFn fun i => Array.ofFn (input i))
    Pr{let qs ← $ᵗ (QueryTuple config.toFri)}[
      ¬ ((foldingPrefix (stmt.mask.map Prod.snd) p).foldingBad hValid hDomain inputWord ∨
        oracleCompatible config hDomain input witness ∧
          partialSumcheckState stmt p.rounds p.challenges witness) ∧
      (verifyPrefix config gaoMateerTwiddle stmt input p qs).isSome] ≤
        config.toFri.queryError := by
  let γ := stmt.mask.map Prod.snd
  let witness := queryWitness config hDomain input
  let inputWord := virtualInterleavedInput config (Array.ofFn fun i => Array.ofFn (input i))
  let bad := (foldingPrefix γ p).foldingBad hValid hDomain inputWord
  let good := bad ∨ oracleCompatible config hDomain input witness ∧
    partialSumcheckState stmt p.rounds p.challenges witness
  change Pr{let qs ← $ᵗ (QueryTuple config.toFri)}[¬ good ∧
    (verifyPrefix config gaoMateerTwiddle stmt input p qs).isSome] ≤ config.toFri.queryError
  by_cases hGood : good
  · simp only [hGood, not_true_eq_false, false_and, prEvent_false, zero_le]
  · have hReach := reachable_foldingPrefix config γ hMask hp
    obtain ⟨hRounds, hCount⟩ := foldingPrefix_query_sizes config γ p hProfile hMask hReach
    refine le_trans (prEvent_mono _ _ _ fun _ h => h.2) ?_
    refine prob_verifyPrefix_le_of_no_foldingBad config stmt input p hDomain hProfile hValid
      hMask hReach (fun h => hGood (Or.inl h)) ?_
    intro w hw hState
    have hSame : w = witness := eq_queryWitness_of_compatible config hDomain input w hw
    subst w
    exact hGood (Or.inr ⟨hw, (partialSumcheckState_iff_completed_of_full stmt p.rounds
      p.challenges witness hRounds hCount).mpr hState⟩)

end Binius.Binius64.Batched
