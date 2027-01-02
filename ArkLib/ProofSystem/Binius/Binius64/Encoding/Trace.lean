/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/
module

public import ArkLib.ProofSystem.Binius.Binius64.Encoding.Evaluation
public import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Trace

/-!
# Terminal evaluation of honest encoded FRI traces

Contracting the lanes and folding every Reed–Solomon variable gives a repetition
word whose common value is the multilinear evaluation of the message. The
schedule determines when words are sent, but does not change this final value.

## Main statements

* `terminal_repetition_of_encoded_firstWord`
* `checkRepetitionWord_of_encoded_trace`

## References

* [Diamond, B. E., and Posen, J., *Polylogarithmic Proofs for Multilinears over
  Binary Towers*][DP24]

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

namespace Binius.Binius64.Encoding

open CompPoly AdditiveFri

private theorem fold_terminal_eq_fold_rs (config : Config)
    (challenges first terminal : Array Ghash) (hConfig : config.isValid = true)
    (hChallenges : challenges.size = config.challengeCount)
    (hTerminal : (foldTrace gaoMateerTwiddle challenges config.foldArities config.logBatchSize
      config.logLength first).getLast? = some terminal) :
    foldWord gaoMateerTwiddle config.logTerminalLength terminal
      (challenges.extract (config.logBatchSize + config.foldArities.sum) challenges.size) =
    foldWord gaoMateerTwiddle config.logLength first
      (challenges.extract config.logBatchSize challenges.size) := by
  have hSchedule : config.logBatchSize + config.foldArities.sum ≤ challenges.size := by
    have hSum := (Bool.and_eq_true_iff.mp hConfig).2
    simpa [hChallenges, Config.challengeCount] using hSum
  have hBudget : challenges.size - config.logBatchSize ≤ config.logLength := by
    simp [hChallenges, Config.challengeCount, Config.logLength]
  have hFold := foldTrace_terminal gaoMateerTwiddle challenges config.foldArities
    config.logBatchSize challenges.size config.logLength first hSchedule le_rfl hBudget
  simpa only [hTerminal, Option.map_some, Option.some.injEq, Config.logTerminalLength] using hFold

private theorem check_repetition_of_matching_encoded_lane {n rate : Nat}
    (rs : List Ghash) (hLength : n = 0 + rs.length) (hDomain : n + rate < 128)
    (word : Array Ghash) (coefficients : Fin (2 ^ n) → Ghash)
    (hWord : ∀ i : Fin (2 ^ (n + rate)),
      word.getD i.val 0 = (encodeLane hDomain coefficients).getD i.val 0) :
    checkRepetitionWord (foldWord gaoMateerTwiddle (n + rate) word rs.toArray) =
      some (CMlPolynomialEval.evalMle (Vector.ofFn coefficients)
        (⟨rs.toArray, by simpa using hLength.symm⟩ : Vector Ghash n)) := by
  subst n
  rw [check_repetition_foldWord_of_encoding rs hDomain word coefficients hWord,
    foldCoefficientBlock_eq_evalMle]
  rfl

/-- An honest fold schedule starting from an encoded lane returns the multilinear
evaluation of its coefficients at the Reed–Solomon challenge suffix. -/
theorem terminal_repetition_of_encoded_firstWord (config : Config)
    (challenges first terminal : Array Ghash) (hDomain : config.logLength < 128)
    (hConfig : config.isValid = true) (hChallenges : challenges.size = config.challengeCount)
    (coefficients : Fin (2 ^ config.logDimension) → Ghash)
    (hFirst : ∀ i : Fin (2 ^ config.logLength),
      first.getD i.val 0 = (encodeLane hDomain coefficients).getD i.val 0)
    (hTerminal : (foldTrace gaoMateerTwiddle challenges config.foldArities config.logBatchSize
      config.logLength first).getLast? = some terminal) :
    terminalRepetitionDecision config gaoMateerTwiddle terminal challenges =
      some (CMlPolynomialEval.evalMle (Vector.ofFn coefficients)
        (⟨challenges.extract config.logBatchSize challenges.size,
          by simp [hChallenges, Config.challengeCount]⟩ : Vector Ghash config.logDimension)) := by
  let rs := challenges.extract config.logBatchSize challenges.size
  have hRs : rs.size = config.logDimension := by simp [rs, hChallenges, Config.challengeCount]
  unfold terminalRepetitionDecision
  dsimp only
  rw [fold_terminal_eq_fold_rs config challenges first terminal hConfig hChallenges hTerminal]
  simpa only [rs, Array.toArray_toList, Config.logLength] using
    check_repetition_of_matching_encoded_lane rs.toList (by simpa using hRs.symm)
      hDomain first coefficients hFirst

private theorem check_repetition_after_all_folds {n rate count : Nat}
    (laneChallenges : Array Ghash) (rsChallenges : List Ghash)
    (hLength : n = 0 + rsChallenges.length) (hDomain : n + rate < 128)
    {message input : Array Ghash} (point : Vector Ghash count)
    (hPoint : point.toList = laneChallenges.toList ++ rsChallenges)
    (hEncode : encodeInterleaved n rate laneChallenges.size message = some input) :
    checkRepetitionWord (foldWord gaoMateerTwiddle (n + rate)
      (foldInterleaved (n + rate) input laneChallenges) rsChallenges.toArray) =
    some (CMlPolynomialEval.evalMle (Vector.ofFn fun i => message.getD i.val 0) point) := by
  subst n
  rw [check_repetition_foldWord_of_encoding rsChallenges hDomain _
    (contractLanes _ message laneChallenges)
    (getD_foldInterleaved_encode hDomain laneChallenges hEncode)]
  congr 1
  have hEval := foldCoefficientBlock_contractLanes_eq_evalMle
    message laneChallenges rsChallenges point hPoint
  convert hEval using 2
  funext i
  cases i
  rfl

/-- On an encoded input, the residual fold of the honestly generated terminal word
is constant and returns the multilinear evaluation at the full challenge point. -/
theorem checkRepetitionWord_of_encoded_trace (config : Config)
    {message input challenges terminal : Array Ghash}
    (hDomain : config.logLength < 128) (hConfig : config.isValid = true)
    (hCount : challenges.size = config.challengeCount)
    (hEncode : encodeInterleaved config.logDimension config.logInvRate config.logBatchSize
      message = some input)
    (hTerminal : (honestTrace config gaoMateerTwiddle input challenges).getLast? =
      some terminal) :
    checkRepetitionWord (foldWord gaoMateerTwiddle config.logTerminalLength terminal
      (challenges.extract (config.logBatchSize + config.foldArities.sum) challenges.size)) =
    some (CMlPolynomialEval.evalMle (Vector.ofFn fun i => message.getD i.val 0)
      (⟨challenges, hCount⟩ : Vector Ghash config.challengeCount)) := by
  let lanes := challenges.extract 0 config.logBatchSize
  let rs := challenges.extract config.logBatchSize challenges.size
  have hLanes : lanes.size = config.logBatchSize := by
    simpa [lanes] using Array.size_extract_of_le (as := challenges) (i := 0)
      (j := config.logBatchSize) (by simp [hCount, Config.challengeCount])
  have hRs : rs.size = config.logDimension := by
    simp [rs, hCount, Config.challengeCount]
  rw [fold_terminal_eq_fold_rs config challenges _ _ hConfig hCount hTerminal]
  have hStart : config.logBatchSize ≤ challenges.size := by
    simp [hCount, Config.challengeCount]
  have hConcat : lanes ++ rs = challenges := by
    simp [lanes, rs, Array.extract_append_extract, Nat.max_eq_right hStart]
  have hPoint : (⟨challenges, hCount⟩ : Vector Ghash config.challengeCount).toList =
      lanes.toList ++ rs.toList := by
    change challenges.toList = lanes.toList ++ rs.toList
    rw [← Array.toList_append, hConcat]
  have hFull := check_repetition_after_all_folds lanes rs.toList
    (by simpa using hRs.symm) (rate := config.logInvRate) hDomain
    (⟨challenges, hCount⟩ : Vector Ghash config.challengeCount) hPoint
    (by rw [hLanes]; exact hEncode)
  simpa [Config.logLength] using hFull

end Binius.Binius64.Encoding
