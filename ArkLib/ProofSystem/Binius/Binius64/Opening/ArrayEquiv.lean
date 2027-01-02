/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen
-/

module

public import ArkLib.ProofSystem.Binius.Binius64.Opening.ArrayQueryEquiv
import ArkLib.ProofSystem.Binius.Binius64.AdditiveFri.Correctness

/-!
# Verifier-Level Equivalence for the Binius64 Single-Oracle Opening

This module proves the headline verifier-level equivalence between:

1. the **main specification** (`Binius.Binius64.Opening.openingVerifier`, instantiating
   `Binius.BinaryBasefold.Scheduled.scheduledBasefold` at GHASH with the Gao–Mateer basis), and
2. the **second view** (`Binius.Binius64.Opening.verify`, the array verifier matching the
   Binius64 Rust verifier).

Given any valid configuration fitting in the GHASH domain, any well-sized `(input, messages)` whose
oracle view agrees with the array tables on the Gao–Mateer domains, and any multiplier evaluator
matching `foldCoeffs`, the scheduled oracle verifier accepts `arrayTranscript` if and only if
`Opening.verify` accepts and returns `some c`.

## Main statements

* `Binius.Binius64.Opening.openingVerifier_verifyWith_eq_some_iff_verify`: exact verifier-level
  equivalence between `openingVerifier` and `Opening.verify`.

## References

* [DP24] Benjamin E. Diamond and Jim Posen, *Polylogarithmic Proofs for Multilinears over Binary
  Towers*, 2024.
* Binius64 verifier reference:
  <https://github.com/IrreducibleOSS/binius64/blob/main/crates/verifier/src/protocols/basefold.rs>

Parts of this file were produced with Antigravity, Claude, and Codex.
-/

@[expose] public section

open Interactive Interactive.Choreo
open Binius.BinaryBasefold
open Binius.BinaryBasefold.Scheduled
open Binius.Binius64

namespace Binius.Binius64.Opening

/-! ### Generic monadic-unfolding lemmas (polymorphic over `F` and `twiddle`) -/

private theorem openingVerify_eq_bind {F : Type} [Field F] [DecidableEq F]
    (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F) (target : F)
    (evalMult : Array F → F) (input challenges : Array F)
    (messages : Opening.Messages F) (queries : Array ℕ) :
    Opening.verify config twiddle target evalMult input challenges messages queries =
      (roundTarget target messages.rounds challenges).bind fun tgt =>
        (AdditiveFri.verify config twiddle input challenges messages.folds queries).bind fun val =>
          checkFinal tgt (evalMult challenges) val := by
  unfold Opening.verify Opening.verifyWithFri
  cases roundTarget target messages.rounds challenges with
  | none => rfl
  | some tgt =>
    cases AdditiveFri.verify config twiddle input challenges messages.folds queries <;> rfl

private theorem additiveFri_verify_eq_bind {F : Type} [Field F] [DecidableEq F]
    (config : AdditiveFri.Config) (twiddle : ℕ → ℕ → F)
    (input challenges : Array F) (folds : Array (Array F)) (queries : Array ℕ)
    (hInput : input.size = 2 ^ config.logInputLength)
    (hFolds : config.foldedWordsMatch folds = true)
    (hValid : config.isValid = true)
    (hCh : challenges.size = config.challengeCount)
    (hQ : queries.size = config.queryCount)
    (terminal : Array F) (hBack : folds.back? = some terminal) :
    let read : ℕ → ℕ → OptionT Id F := fun round i =>
      OptionT.mk (if round = 0 then input[i]? else folds[round - 1]?.bind fun w => w[i]?)
    AdditiveFri.verify config twiddle input challenges folds queries =
      ((queries.mapM (AdditiveFri.initialClaimM read config.logLength
          (challenges.extract 0 config.logBatchSize))).run).bind fun claims =>
        ((AdditiveFri.reduceCommittedQueriesM config.foldArities twiddle read challenges 1
            config.logBatchSize config.logLength claims).run).bind fun claims =>
          if terminal.size != 2 ^ config.logTerminalLength ||
              !claims.all (fun (idx, cl) => terminal[idx]? == some cl) then none
          else AdditiveFri.terminalRepetitionDecision config twiddle terminal challenges := by
  intro read
  unfold AdditiveFri.verify AdditiveFri.verifyQueries AdditiveFri.verifyQueriesM
    AdditiveFri.verifyFoldedQueriesM AdditiveFri.verifyTerminalM
  have h1 :
      (input.size != 2 ^ config.logInputLength || !config.foldedWordsMatch folds) = false := by
    simp [hInput, hFolds]
  have h2 : (!config.isValid || challenges.size != config.challengeCount ||
      queries.size != config.queryCount) = false := by
    simp [hValid, hCh, hQ]
  have hbind : ∀ {α β : Type} (x : OptionT Id α) (f : α → OptionT Id β),
      (OptionT.bind x f).run = x.run.bind (fun a => (f a).run) := by
    intro α β x f; cases x <;> rfl
  simp only [h1, Bool.false_eq_true, ↓reduceIte, hBack, Bind.bind, Option.bind_some, h2]
  change (OptionT.bind (queries.mapM (AdditiveFri.initialClaimM read config.logLength
      (challenges.extract 0 config.logBatchSize))) fun claims =>
    OptionT.bind (AdditiveFri.reduceCommittedQueriesM config.foldArities twiddle read
      challenges 1 config.logBatchSize config.logLength claims) fun claims =>
    OptionT.bind (OptionT.mk (m := Id) (some terminal)) fun t =>
      if (t.size != 2 ^ config.logTerminalLength ||
          !claims.all fun a => t[a.1]? == some a.2) = true then
        OptionT.bind failure fun _ =>
          OptionT.mk (m := Id) (AdditiveFri.terminalRepetitionDecision config twiddle t challenges)
      else
        OptionT.mk (m := Id)
          (AdditiveFri.terminalRepetitionDecision config twiddle t challenges)).run = _
  rw [hbind]
  cases hInit : (queries.mapM (AdditiveFri.initialClaimM read config.logLength
      (challenges.extract 0 config.logBatchSize))).run with
  | none => rfl
  | some claims0 =>
    simp only [Option.bind_some, hbind]
    cases hRed : (AdditiveFri.reduceCommittedQueriesM config.foldArities twiddle read challenges 1
        config.logBatchSize config.logLength claims0).run with
    | none => rfl
    | some claims1 =>
      simp only [Option.bind_some, OptionT.run_mk]
      split_ifs <;> rfl

/-! ### Initial-claim and committed-query reduction lemmas -/

private theorem initClaims_mapM_eq (config : AdditiveFri.Config)
    [NeZero config.logInvRate] (hValid : config.IsValid) (hDom : FitsGhash config.logLength)
    (input : Array Ghash) (folds : Array (Array Ghash))
    (hInputSize : input.size = 2 ^ config.logInputLength)
    (w₀ : Ghash → Fin (2 ^ (toFoldSchedule config).logBatchSize) → Ghash)
    (w : Fin ((toFoldSchedule config).numBlocks + 1) → Ghash → Ghash)
    (hAgree : OracleAgreesWithArrays config input folds w₀ w)
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2) :
    let s := toFoldSchedule config
    let read : ℕ → ℕ → OptionT Id Ghash := fun round i =>
      OptionT.mk (if round = 0 then input[i]? else folds[round - 1]?.bind fun word => word[i]?)
    let chArr := Array.ofFn challenges
    let qArr := Array.ofFn fun m : Fin config.queryCount => bitsToNat (queries m)
    (qArr.mapM (AdditiveFri.initialClaimM read config.logLength
        (chArr.extract 0 config.logBatchSize))).run =
      some (Array.ofFn fun m : Fin config.queryCount =>
        (bitsToNat (queries m),
          BinaryBasefold.Scheduled.foldLanes s.logBatchSize (laneChallenges s challenges)
            (w₀ (domainPoint gaoMateerBasisFn 0 (queries m))))) := by
  intro s read chArr qArr
  have hdom : s.logDomain = config.logLength := toFoldSchedule_logDomain hValid
  have hdom' : (toFoldSchedule config).logDomain = config.logLength := hdom
  have hlb : s.logBatchSize = config.logBatchSize := rfl
  have hlb' : (toFoldSchedule config).logBatchSize = config.logBatchSize := rfl
  have hrate : s.logDimension + s.logInvRate < 128 := schedule_rate_lt_ghash hValid hDom
  have _ : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have _ : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨by rw [ZMod.ringChar_zmod_n]; decide⟩
  have _ : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have _ : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have _ : NeZero s.logInvRate := ‹NeZero config.logInvRate›
  have hRead0 : ∀ i, read 0 i = OptionT.mk (pure input[i]?) := fun _ => rfl
  have hBatchSize : (chArr.extract 0 config.logBatchSize).size = config.logBatchSize := by
    simp only [chArr, Array.size_extract, Array.size_ofFn, Nat.sub_zero]
    rw [show (toFoldSchedule config).totalRounds = s.totalRounds from rfl]
    unfold FoldSchedule.totalRounds; rw [hlb]; omega
  rw [optionT_id_mapM_run, arrayMapM_option_eq_some_iff]
  refine ⟨by simp [qArr], fun i h1 h2 => ?_⟩
  simp only [qArr, Array.size_ofFn] at h1 h2
  simp only [qArr, Array.getElem_ofFn]
  have hqlt : bitsToNat (queries ⟨i, h1⟩) < 2 ^ config.logLength := by
    simpa only [hdom'] using bitsToNat_lt (queries ⟨i, h1⟩)
  have hInSz :
      input.size = 2 ^ config.logLength * 2 ^ (chArr.extract 0 config.logBatchSize).size := by
    rw [hInputSize, hBatchSize, AdditiveFri.Config.logInputLength, Nat.pow_add]
  have hstep := AdditiveFri.initial_claimM_eq_foldInterleaved (m := Id)
    read config.logLength (bitsToNat (queries ⟨i, h1⟩))
    input (chArr.extract 0 config.logBatchSize) hInSz hqlt hRead0
  rw [hstep]
  change some (_, (AdditiveFri.foldInterleaved config.logLength input
    (chArr.extract 0 config.logBatchSize))[bitsToNat (queries ⟨i, h1⟩)]?.getD 0) = _
  rw [Option.some.injEq, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  have hflen : bitsToNat (queries ⟨i, h1⟩) <
      (AdditiveFri.foldInterleaved config.logLength input
        (chArr.extract 0 config.logBatchSize)).size := by
    simpa [AdditiveFri.foldInterleaved] using hqlt
  rw [Array.getElem?_eq_getElem hflen, Option.getD_some, AdditiveFri.getElem_foldInterleaved,
    scheduled_foldLanes_eq_additiveFri]
  have hch_eq : chArr.extract 0 config.logBatchSize = Array.ofFn (laneChallenges s challenges) := by
    apply Array.ext
    · simp [hBatchSize, hlb]
    · intro k hk1 hk2
      simp only [chArr, Array.getElem_extract, Array.getElem_ofFn, Nat.zero_add]
      rfl
  have hblk_eq :
      input.extract (bitsToNat (queries ⟨i, h1⟩) * 2 ^ (chArr.extract 0 config.logBatchSize).size)
        ((bitsToNat (queries ⟨i, h1⟩) + 1) * 2 ^ (chArr.extract 0 config.logBatchSize).size) =
        Array.ofFn (w₀ (domainPoint gaoMateerBasisFn 0 (queries ⟨i, h1⟩))) := by
    apply Array.ext
    · simp only [Array.size_extract, Array.size_ofFn, hBatchSize, hlb']
      have hle : (bitsToNat (queries ⟨i, h1⟩) + 1) * 2 ^ config.logBatchSize ≤ input.size := by
        rw [hInputSize, AdditiveFri.Config.logInputLength, Nat.pow_add]
        exact Nat.mul_le_mul_right _ hqlt
      rw [Nat.min_eq_left hle, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    · intro k hk1 hk2
      simp only [Array.size_ofFn, hlb'] at hk2
      rw [Array.getElem_extract, Array.getElem_ofFn]
      have hdp := domainPoint_gaoMateer_eq hrate 0
        (by have := NeZero.pos s.logInvRate; omega) (queries ⟨i, h1⟩)
      simp only [Nat.sub_zero, pow_zero, Nat.div_one, hdom] at hdp
      have hinit := hAgree.init_eq ⟨bitsToNat (queries ⟨i, h1⟩), hqlt⟩ ⟨k, hk2⟩
      have hlt_in : bitsToNat (queries ⟨i, h1⟩) * 2 ^ config.logBatchSize + k < input.size := by
        rw [hInputSize, AdditiveFri.Config.logInputLength, Nat.pow_add]
        have h1' : (bitsToNat (queries ⟨i, h1⟩) + 1) * 2 ^ config.logBatchSize ≤
            2 ^ config.logLength * 2 ^ config.logBatchSize := Nat.mul_le_mul_right _ hqlt
        rw [Nat.add_mul, Nat.one_mul] at h1'
        omega
      have hlt_in' :
          bitsToNat (queries ⟨i, h1⟩) * 2 ^ (chArr.extract 0 config.logBatchSize).size + k <
            input.size := by rwa [hBatchSize]
      have hinit_eq :
          w₀ (gaoMateerPoint config.logLength (bitsToNat (queries ⟨i, h1⟩))) ⟨k, hk2⟩ =
            input[bitsToNat (queries ⟨i, h1⟩) *
              2 ^ (chArr.extract 0 config.logBatchSize).size + k]'hlt_in' := by
        have hget : input.getD (bitsToNat (queries ⟨i, h1⟩) * 2 ^ config.logBatchSize + k) 0 =
            input[bitsToNat (queries ⟨i, h1⟩) *
              2 ^ (chArr.extract 0 config.logBatchSize).size + k]'hlt_in' := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt_in, Option.getD_some]
          congr 1; simp [hBatchSize]
        exact hinit.trans hget
      change input[bitsToNat (queries ⟨i, h1⟩) *
            2 ^ (chArr.extract 0 config.logBatchSize).size + k]'hlt_in' =
        w₀ (domainPoint gaoMateerBasisFn 0 (queries ⟨i, h1⟩)) ⟨k, hk2⟩
      rw [hdp]
      exact hinit_eq.symm
  rw [hblk_eq, hch_eq]

private def expectedQueryClaim (config : AdditiveFri.Config)
    (w₀ : Ghash → Fin (2 ^ (toFoldSchedule config).logBatchSize) → Ghash)
    (w : Fin ((toFoldSchedule config).numBlocks + 1) → Ghash → Ghash)
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2)
    (b : ℕ) (hb : b ≤ config.foldArities.length) (m : Fin config.queryCount) : ℕ × Ghash :=
  let s := toFoldSchedule config
  match b with
  | 0 =>
    (bitsToNat (queries m),
      BinaryBasefold.Scheduled.foldLanes s.logBatchSize (laneChallenges s challenges)
        (w₀ (domainPoint gaoMateerBasisFn 0 (queries m))))
  | b' + 1 =>
    (bitsToNat (queries m) / 2 ^ s.prefixWidth (b' + 1),
      iteratedFoldFiber gaoMateerBasisFn (queries m) (s.prefixWidth b')
        (scheduledBlockChallenges s challenges ⟨b', by
          change b' < config.foldArities.length; omega⟩)
        (fun u => w ⟨b', by change b' < config.foldArities.length + 1; omega⟩
          (fiberPoint gaoMateerBasisFn (queries m) (s.prefixWidth b') (s.blockWidth b') u)))

private theorem expectedQueryClaim_fst (config : AdditiveFri.Config)
    (w₀ : Ghash → Fin (2 ^ (toFoldSchedule config).logBatchSize) → Ghash)
    (w : Fin ((toFoldSchedule config).numBlocks + 1) → Ghash → Ghash)
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2)
    (b : ℕ) (hb : b ≤ config.foldArities.length) (m : Fin config.queryCount) :
    (expectedQueryClaim config w₀ w challenges queries b hb m).1 =
      bitsToNat (queries m) / 2 ^ (toFoldSchedule config).prefixWidth b := by
  cases b with
  | zero => simp [expectedQueryClaim, FoldSchedule.prefixWidth]
  | succ b' => rfl

private theorem reduceCommittedQueriesM_eq_if (config : AdditiveFri.Config)
    [NeZero config.logInvRate] (hValid : config.IsValid) (hDom : FitsGhash config.logLength)
    (input : Array Ghash) (folds : Array (Array Ghash))
    (hFoldsSize : folds.size = config.foldArities.length + 1)
    (hFoldSizes : ∀ j : Fin (config.foldArities.length + 1),
      (folds.getD j.val #[]).size =
        2 ^ (config.logLength - (toFoldSchedule config).prefixWidth j.val))
    (w₀ : Ghash → Fin (2 ^ (toFoldSchedule config).logBatchSize) → Ghash)
    (w : Fin ((toFoldSchedule config).numBlocks + 1) → Ghash → Ghash)
    (hAgree : OracleAgreesWithArrays config input folds w₀ w)
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2)
    (rem b0 : ℕ) (hb0eq : b0 + rem = config.foldArities.length) :
    let s := toFoldSchedule config
    let read : ℕ → ℕ → OptionT Id Ghash := fun round i =>
      OptionT.mk (if round = 0 then input[i]? else folds[round - 1]?.bind fun word => word[i]?)
    (AdditiveFri.reduceCommittedQueriesM (config.foldArities.drop b0) gaoMateerTwiddle
        read (Array.ofFn challenges) (b0 + 1)
        (config.logBatchSize + s.prefixWidth b0) (config.logLength - s.prefixWidth b0)
        (Array.ofFn (expectedQueryClaim config w₀ w challenges queries b0 (by omega)))).run =
      if ∀ (m : Fin config.queryCount) (b : Fin config.foldArities.length), b0 ≤ b.val →
          (expectedQueryClaim config w₀ w challenges queries b.val (by omega) m).2 =
            w ⟨b.val, by change b.val < config.foldArities.length + 1; omega⟩
              (domainPoint gaoMateerBasisFn (s.prefixWidth b.val) (queries m)) then
        some (Array.ofFn (expectedQueryClaim config w₀ w challenges queries
          config.foldArities.length le_rfl))
      else none := by
  intro s read
  have hdom : s.logDomain = config.logLength := toFoldSchedule_logDomain hValid
  have hdom' : (toFoldSchedule config).logDomain = config.logLength := hdom
  have hlb : s.logBatchSize = config.logBatchSize := rfl
  have hnum : s.numBlocks = config.foldArities.length := rfl
  have hnum' : (toFoldSchedule config).numBlocks = config.foldArities.length := rfl
  have hrate : s.logDimension + s.logInvRate < 128 := schedule_rate_lt_ghash hValid hDom
  have _ : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have _ : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨by rw [ZMod.ringChar_zmod_n]; decide⟩
  have _ : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have _ : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have _ : NeZero s.logInvRate := ‹NeZero config.logInvRate›
  have hReadB : ∀ (b : Fin config.foldArities.length) i,
      read (b.val + 1) i = OptionT.mk (pure (folds.getD b.val #[])[i]?) := fun b i => by
    have hb : b.val < folds.size := by omega
    simp only [read, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb, Option.bind_some, Option.getD_some]
    rfl
  induction rem generalizing b0 with
  | zero =>
    obtain rfl : b0 = config.foldArities.length := by omega
    simp only [List.drop_length, AdditiveFri.reduceCommittedQueriesM]
    split_ifs with h
    · rfl
    · exact absurd (fun _ b hb => by omega) h
  | succ rem ih =>
    have hb0 : b0 < config.foldArities.length := by omega
    have hdrop : config.foldArities.drop b0 =
        s.blockWidth b0 :: config.foldArities.drop (b0 + 1) := by
      rw [List.drop_eq_getElem_cons hb0]
      congr 1; unfold FoldSchedule.blockWidth s toFoldSchedule
      exact (List.getD_eq_getElem config.foldArities 0 hb0).symm
    rw [hdrop, AdditiveFri.reduceCommittedQueriesM]
    let chArr := Array.ofFn challenges
    let blkCh := chArr.extract (config.logBatchSize + s.prefixWidth b0)
      (config.logBatchSize + s.prefixWidth b0 + s.blockWidth b0)
    have hblk_sz : blkCh.size = s.blockWidth b0 := by
      simp only [blkCh, chArr, Array.size_extract, Array.size_ofFn]
      rw [show (toFoldSchedule config).totalRounds = s.totalRounds from rfl]
      have := s.prefixWidth_succ_le_logDimension (by omega : b0 < s.numBlocks)
      dsimp [FoldSchedule.prefixWidth] at this; unfold FoldSchedule.totalRounds; rw [hlb]; omega
    have hOne : ∀ m : Fin config.queryCount,
        (AdditiveFri.reduceClaimM gaoMateerTwiddle read
          (b0 + 1) (config.logLength - s.prefixWidth b0) blkCh
          (expectedQueryClaim config w₀ w challenges queries b0 (by omega) m)).run =
        if (expectedQueryClaim config w₀ w challenges queries b0 (by omega) m).2 =
            w ⟨b0, by omega⟩ (domainPoint gaoMateerBasisFn (s.prefixWidth b0) (queries m)) then
          some (expectedQueryClaim config w₀ w challenges queries (b0 + 1) (by omega) m)
        else none := fun m => by
      have hq0 := expectedQueryClaim_fst config w₀ w challenges queries b0 (by omega) m
      have hpb : s.prefixWidth b0 ≤ s.prefixWidth (b0 + 1) := s.prefixWidth_mono (Nat.le_succ b0)
      have hq0_lt : bitsToNat (queries m) / 2 ^ s.prefixWidth b0 < (folds.getD b0 #[]).size := by
        rw [hFoldSizes ⟨b0, by omega⟩, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          Nat.sub_add_cancel (by
            have := s.prefixWidth_succ_le_logDimension (by omega : b0 < s.numBlocks)
            have := NeZero.pos s.logInvRate
            change s.prefixWidth b0 ≤ config.logLength
            rw [← hdom]; unfold FoldSchedule.logDomain; omega)]
        simpa only [hdom'] using bitsToNat_lt (queries m)
      have harity : blkCh.size ≤ config.logLength - s.prefixWidth b0 := by
        rw [hblk_sz]
        have := s.prefixWidth_succ_le_logDimension (by omega : b0 < s.numBlocks)
        dsimp [FoldSchedule.prefixWidth] at this; have := NeZero.pos s.logInvRate
        rw [← hdom]; unfold FoldSchedule.logDomain; omega
      have hrc := AdditiveFri.reduce_claimM_eq_if_of_word (m := Id) gaoMateerTwiddle
        read (b0 + 1) (config.logLength - s.prefixWidth b0)
        (bitsToNat (queries m) / 2 ^ s.prefixWidth b0) (folds.getD b0 #[]) blkCh
        (expectedQueryClaim config w₀ w challenges queries b0 (by omega) m).2 harity
        (hFoldSizes ⟨b0, by omega⟩) hq0_lt (hReadB ⟨b0, hb0⟩)
      have hpair : expectedQueryClaim config w₀ w challenges queries b0 (by omega) m =
          (bitsToNat (queries m) / 2 ^ s.prefixWidth b0,
            (expectedQueryClaim config w₀ w challenges queries b0 (by omega) m).2) :=
        Prod.ext hq0 rfl
      rw [hpair]
      change (AdditiveFri.reduceClaimM (m := Id) _ _ _ _ _ _).run = _
      rw [hrc]
      have hsym : (folds.getD b0 #[])[bitsToNat (queries m) / 2 ^ s.prefixWidth b0] =
          w ⟨b0, by omega⟩ (domainPoint gaoMateerBasisFn (s.prefixWidth b0) (queries m)) := by
        rw [domainPoint_gaoMateer_eq hrate (s.prefixWidth b0)
          (by have := s.prefixWidth_succ_le_logDimension (by omega : b0 < s.numBlocks)
              have := NeZero.pos s.logInvRate; omega) (queries m)]
        have hf := hAgree.fold_eq ⟨b0, by omega⟩
          ⟨bitsToNat (queries m) / 2 ^ s.prefixWidth b0, by rwa [← hFoldSizes ⟨b0, by omega⟩]⟩
        dsimp only at hf
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hq0_lt, Option.getD_some] at hf
        simpa [hdom] using hf.symm
      have hqnext : (bitsToNat (queries m) / 2 ^ s.prefixWidth b0) / 2 ^ blkCh.size =
          bitsToNat (queries m) / 2 ^ s.prefixWidth (b0 + 1) := by
        rw [hblk_sz, Nat.div_div_eq_div_mul, ← Nat.pow_add]; rfl
      have hfold_val := blockFold_eq_getD_foldWord config hValid hDom folds w hAgree.fold_eq
        challenges (queries m) ⟨b0, hb0⟩
      by_cases heq : (expectedQueryClaim config w₀ w challenges queries b0 (by omega) m).2 =
          w ⟨b0, by omega⟩ (domainPoint gaoMateerBasisFn (s.prefixWidth b0) (queries m))
      · simp only [heq, hsym, ↓reduceIte]; change some _ = some _
        rw [Option.some.injEq, Prod.mk.injEq]
        exact ⟨hqnext, by rw [hqnext]; exact hfold_val.symm⟩
      · simp only [heq, hsym, ↓reduceIte]; rfl
    rw [OptionT.run_bind]
    by_cases hAll0 : ∀ m : Fin config.queryCount,
        (expectedQueryClaim config w₀ w challenges queries b0 (by omega) m).2 =
          w ⟨b0, by omega⟩ (domainPoint gaoMateerBasisFn (s.prefixWidth b0) (queries m))
    · have hMap : ((Array.ofFn
          (expectedQueryClaim config w₀ w challenges queries b0 (by omega))).mapM
          (m := OptionT Id)
          (AdditiveFri.reduceClaimM gaoMateerTwiddle read (b0 + 1)
            (config.logLength - s.prefixWidth b0) blkCh)).run =
          some (Array.ofFn (expectedQueryClaim config w₀ w challenges queries
            (b0 + 1) (by omega))) := by
        rw [optionT_id_mapM_run, arrayMapM_option_eq_some_iff]
        refine ⟨by simp, fun i h1 h2 => ?_⟩
        simp only [Array.size_ofFn] at h1 h2
        simp only [Array.getElem_ofFn, hOne ⟨i, h1⟩, hAll0 ⟨i, h1⟩, ↓reduceIte]
      rw [hMap]
      change (AdditiveFri.reduceCommittedQueriesM (m := Id) _ _ _ _ _ _ _ _).run = _
      have hsub2 : config.logLength - s.prefixWidth b0 - s.blockWidth b0 =
          config.logLength - s.prefixWidth (b0 + 1) := by rw [Nat.sub_sub]; rfl
      have hadd : config.logBatchSize + s.prefixWidth b0 + s.blockWidth b0 =
          config.logBatchSize + s.prefixWidth (b0 + 1) := by rw [Nat.add_assoc]; rfl
      rw [hadd, hsub2, ih (b0 + 1) (by omega)]
      have hiff : (∀ (m : Fin config.queryCount) (b : Fin config.foldArities.length),
            b0 + 1 ≤ b.val →
              (expectedQueryClaim config w₀ w challenges queries b.val (by omega) m).2 =
                w ⟨b.val, by omega⟩
                  (domainPoint gaoMateerBasisFn (s.prefixWidth b.val) (queries m))) ↔
          (∀ (m : Fin config.queryCount) (b : Fin config.foldArities.length),
            b0 ≤ b.val →
              (expectedQueryClaim config w₀ w challenges queries b.val (by omega) m).2 =
                w ⟨b.val, by omega⟩
                  (domainPoint gaoMateerBasisFn (s.prefixWidth b.val) (queries m))) := by
        constructor
        · intro h m b hb
          rcases Nat.eq_or_lt_of_le hb with rfl | hlt
          · exact hAll0 m
          · exact h m b hlt
        · intro h m b hb; exact h m b (by omega)
      exact if_congr hiff rfl rfl
    · have hNone : ((Array.ofFn
          (expectedQueryClaim config w₀ w challenges queries b0 (by omega))).mapM
          (m := OptionT Id)
          (AdditiveFri.reduceClaimM gaoMateerTwiddle read (b0 + 1)
            (config.logLength - s.prefixWidth b0) blkCh)).run = none := by
        rw [optionT_id_mapM_run]
        cases hM : ((Array.ofFn
            (expectedQueryClaim config w₀ w challenges queries b0 (by omega))).mapM
            (m := Option) (fun cl =>
              (AdditiveFri.reduceClaimM gaoMateerTwiddle read (b0 + 1)
                (config.logLength - s.prefixWidth b0) blkCh cl).run)) with
        | none => rfl
        | some ys =>
          exfalso
          obtain ⟨hsz, hget⟩ := (arrayMapM_option_eq_some_iff _ _ _).mp hM
          apply hAll0; intro m; by_contra hne
          have hm := hget m.val (by simp) (by simp at hsz; omega)
          simp only [Array.getElem_ofFn, hOne m, hne, ↓reduceIte] at hm; cases hm
      rw [hNone]
      have hNot : ¬ ∀ (m : Fin config.queryCount) (b : Fin config.foldArities.length),
          b0 ≤ b.val →
            (expectedQueryClaim config w₀ w challenges queries b.val (by omega) m).2 =
              w ⟨b.val, by omega⟩
                (domainPoint gaoMateerBasisFn (s.prefixWidth b.val) (queries m)) := by
        intro h; apply hAll0; intro m; exact h m ⟨b0, hb0⟩ le_rfl
      split_ifs with h
      · exact absurd h hNot
      · rfl

private theorem scheduledQueryChecks_iff_expectedQueryClaim (config : AdditiveFri.Config)
    (w₀ : Ghash → Fin (2 ^ (toFoldSchedule config).logBatchSize) → Ghash)
    (w : Fin ((toFoldSchedule config).numBlocks + 1) → Ghash → Ghash)
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2) :
    (∀ m : Fin config.queryCount,
      (scheduledQueryChecks gaoMateerBasisFn (toFoldSchedule config) w₀ w challenges
        (queries m)).all VerifierCheck.holds = true) ↔
    ((∀ (m : Fin config.queryCount) (b : Fin config.foldArities.length),
        (expectedQueryClaim config w₀ w challenges queries b.val (by omega) m).2 =
          w ⟨b.val, by change b.val < config.foldArities.length + 1; omega⟩
            (domainPoint gaoMateerBasisFn ((toFoldSchedule config).prefixWidth b.val)
              (queries m))) ∧
      ∀ m : Fin config.queryCount,
        (expectedQueryClaim config w₀ w challenges queries config.foldArities.length le_rfl m).2 =
          w (Fin.last (toFoldSchedule config).numBlocks)
            (domainPoint gaoMateerBasisFn
              ((toFoldSchedule config).prefixWidth config.foldArities.length)
              (queries m))) := by
  let s := toFoldSchedule config
  have hnum : s.numBlocks = config.foldArities.length := rfl
  have hnum' : (toFoldSchedule config).numBlocks = config.foldArities.length := rfl
  have hbeq : ∀ x y : Ghash, (@BEq.beq Ghash instBEqOfDecidableEq x y = true) ↔ x = y := by
    intro x y; simp [BEq.beq]
  simp only [scheduledQueryChecks, List.all_cons, List.all_eq_true, Bool.and_eq_true,
    List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff, hbeq]
  have hExpZero : ∀ m (h0 : 0 ≤ config.foldArities.length),
      (expectedQueryClaim config w₀ w challenges queries 0 h0 m).2 =
        BinaryBasefold.Scheduled.foldLanes s.logBatchSize (laneChallenges s challenges)
          (w₀ (domainPoint gaoMateerBasisFn 0 (queries m))) := fun _ _ => rfl
  have hExpSucc : ∀ b' (hb' : b' + 1 ≤ config.foldArities.length) m,
      (expectedQueryClaim config w₀ w challenges queries (b' + 1) hb' m).2 =
        iteratedFoldFiber gaoMateerBasisFn (queries m) (s.prefixWidth b')
          (scheduledBlockChallenges s challenges ⟨b', by omega⟩)
          (fun u => w ⟨b', by omega⟩
            (fiberPoint gaoMateerBasisFn (queries m) (s.prefixWidth b') (s.blockWidth b') u)) :=
    fun _ _ _ => rfl
  have hExpEq : ∀ {b₁ b₂ : ℕ} (h : b₁ = b₂) (h1 : b₁ ≤ config.foldArities.length)
      (h2 : b₂ ≤ config.foldArities.length) m,
      (expectedQueryClaim config w₀ w challenges queries b₁ h1 m).2 =
        (expectedQueryClaim config w₀ w challenges queries b₂ h2 m).2 := by
    rintro b₁ _ rfl _ _ _; rfl
  constructor
  · intro h
    refine ⟨fun m b => ?_, fun m => ?_⟩
    · rcases b with ⟨_ | b', hb'⟩
      · exact (h m).1
      · exact (h m).2 ⟨b', by omega⟩
    · rcases Nat.eq_zero_or_pos config.foldArities.length with hk | hk
      · rw [hExpEq hk le_rfl (Nat.zero_le _), hExpZero]
        have hw0 : Fin.last s.numBlocks = (0 : Fin (s.numBlocks + 1)) := by
          apply Fin.ext; simp [hnum, hk]
        rw [hw0, show s.prefixWidth config.foldArities.length = 0 from by rw [hk]; rfl]
        exact (h m).1
      · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
        rw [hExpEq hk' le_rfl (by omega), hExpSucc]
        have hlast := (h m).2 ⟨k', by omega⟩
        have hwL : (⟨k', by omega⟩ : Fin s.numBlocks).succ = Fin.last s.numBlocks := by
          apply Fin.ext; simp [hnum, hk']
        rw [hwL] at hlast
        have hpw : s.prefixWidth config.foldArities.length =
            s.prefixWidth k' + s.blockWidth k' := by rw [hk']; rfl
        rw [hpw]; exact hlast
  · rintro ⟨hEarly, hLast⟩ m
    constructor
    · rcases Nat.eq_zero_or_pos config.foldArities.length with hk | hk
      · have hL := hLast m
        rw [hExpEq hk le_rfl (Nat.zero_le _), hExpZero] at hL
        have hw0 : Fin.last s.numBlocks = (0 : Fin (s.numBlocks + 1)) := by
          apply Fin.ext; simp [hnum, hk]
        rw [hw0, show s.prefixWidth config.foldArities.length = 0 from by rw [hk]; rfl] at hL
        exact hL
      · exact hEarly m ⟨0, hk⟩
    · intro b
      by_cases hlt : b.val + 1 < config.foldArities.length
      · exact hEarly m ⟨b.val + 1, hlt⟩
      · have heq : config.foldArities.length = b.val + 1 := by have := b.isLt; omega
        have hL := hLast m
        rw [hExpEq heq le_rfl (by omega), hExpSucc] at hL
        have hwL : Fin.last (toFoldSchedule config).numBlocks = b.succ := by
          apply Fin.ext; simp only [Fin.val_last, Fin.val_succ]; exact heq
        have hpw : (toFoldSchedule config).prefixWidth config.foldArities.length =
            (toFoldSchedule config).prefixWidth b.val +
              (toFoldSchedule config).blockWidth b.val := by
          rw [heq]; rfl
        rw [hwL, hpw] at hL
        exact hL

/-! ### Equivalence of `AdditiveFri.verify` with scheduled terminal and query checks -/

private theorem arrayVerify_eq_some_iff_scheduledChecks (config : AdditiveFri.Config)
    [NeZero config.logInvRate] (hValid : config.IsValid) (hDom : FitsGhash config.logLength)
    (input : Array Ghash) (folds : Array (Array Ghash))
    (hInputSize : input.size = 2 ^ config.logInputLength)
    (hFoldsMatch : config.foldedWordsMatch folds = true)
    (w₀ : Ghash → Fin (2 ^ (toFoldSchedule config).logBatchSize) → Ghash)
    (w : Fin ((toFoldSchedule config).numBlocks + 1) → Ghash → Ghash)
    (hAgree : OracleAgreesWithArrays config input folds w₀ w)
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash) (c : Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2) :
    let s := toFoldSchedule config
    AdditiveFri.verify config gaoMateerTwiddle input (Array.ofFn challenges) folds
        (Array.ofFn fun m => bitsToNat (queries m)) = some c ↔
      (terminalChecks gaoMateerBasisFn s w challenges c).all VerifierCheck.holds = true ∧
      ∀ m : Fin config.queryCount,
        (scheduledQueryChecks gaoMateerBasisFn s w₀ w challenges (queries m)).all
          VerifierCheck.holds = true := by
  let s := toFoldSchedule config
  have hdom : s.logDomain = config.logLength := toFoldSchedule_logDomain hValid
  have hdom' : (toFoldSchedule config).logDomain = config.logLength := hdom
  have htot : s.totalRounds = config.challengeCount := toFoldSchedule_totalRounds hValid
  have hnum : s.numBlocks = config.foldArities.length := rfl
  have hnum' : (toFoldSchedule config).numBlocks = config.foldArities.length := rfl
  have hrate : s.logDimension + s.logInvRate < 128 := schedule_rate_lt_ghash hValid hDom
  have _ : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
  have _ : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨by rw [ZMod.ringChar_zmod_n]; decide⟩
  have _ : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
    ⟨linearIndependent_gaoMateerBasis⟩
  have _ : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩
  have _ : NeZero s.logInvRate := ‹NeZero config.logInvRate›
  obtain ⟨hFoldsSize, hFoldSizes⟩ := (foldedWordsMatch_iff_sizes config folds).mp hFoldsMatch
  have hTermIdx : config.foldArities.length < folds.size := by omega
  have hBack : folds.back? = some (folds.getD config.foldArities.length #[]) := by
    rw [Array.back?, Array.getD_eq_getD_getElem?, hFoldsSize, Nat.add_sub_cancel,
      Array.getElem?_eq_getElem hTermIdx, Option.getD_some]
  have hValidBool : config.isValid = true := hValid
  have hChSz : (Array.ofFn challenges).size = config.challengeCount := by
    rw [Array.size_ofFn]; exact htot
  have hQSz : (Array.ofFn fun m => bitsToNat (queries m)).size = config.queryCount :=
    Array.size_ofFn
  rw [additiveFri_verify_eq_bind config gaoMateerTwiddle input (Array.ofFn challenges) folds
    (Array.ofFn fun m => bitsToNat (queries m)) hInputSize hFoldsMatch hValidBool hChSz hQSz
    (folds.getD config.foldArities.length #[]) hBack]
  dsimp only
  rw [initClaims_mapM_eq config hValid hDom input folds hInputSize w₀ w hAgree challenges queries,
    Option.bind_some]
  have hRedAll := reduceCommittedQueriesM_eq_if config hValid hDom input folds hFoldsSize
    hFoldSizes w₀ w hAgree challenges queries config.foldArities.length 0 (Nat.zero_add _)
  simp only [List.drop_zero, Nat.zero_add, FoldSchedule.prefixWidth, Nat.add_zero,
    Nat.sub_zero, Nat.zero_le, forall_true_left] at hRedAll
  have hInitEq :
      (Array.ofFn fun m : Fin config.queryCount =>
        (bitsToNat (queries m),
          BinaryBasefold.Scheduled.foldLanes s.logBatchSize (laneChallenges s challenges)
            (w₀ (domainPoint gaoMateerBasisFn 0 (queries m))))) =
      Array.ofFn (expectedQueryClaim config w₀ w challenges queries 0 (Nat.zero_le _)) := rfl
  rw [hInitEq, hRedAll]
  have hQueryIff := scheduledQueryChecks_iff_expectedQueryClaim config w₀ w challenges queries
  have hTermSize :
      (folds.getD config.foldArities.length #[]).size = 2 ^ config.logTerminalLength := by
    have h := hFoldSizes (Fin.last config.foldArities.length)
    rwa [Fin.val_last, toFoldSchedule_prefixWidth_last] at h
  have hTermLenEq : config.logLength -
      (toFoldSchedule config).prefixWidth (Fin.last config.foldArities.length).val =
      config.logTerminalLength := by
    rw [Fin.val_last, toFoldSchedule_prefixWidth_last]; rfl
  have hTermClaimIff :
      ((Array.ofFn (expectedQueryClaim config w₀ w challenges queries
          config.foldArities.length le_rfl)).all fun a =>
        @BEq.beq (Option Ghash) (@instBEqOption Ghash instBEqOfDecidableEq)
          (folds.getD config.foldArities.length #[])[a.1]? (some a.2)) = true ↔
      ∀ m : Fin config.queryCount,
        (expectedQueryClaim config w₀ w challenges queries config.foldArities.length le_rfl m).2 =
          w (Fin.last s.numBlocks)
            (domainPoint gaoMateerBasisFn (s.prefixWidth config.foldArities.length)
              (queries m)) := by
    have hbeqOpt : ∀ x y : Option Ghash,
        (@BEq.beq (Option Ghash) (@instBEqOption Ghash instBEqOfDecidableEq) x y = true) ↔
          x = y := by
      intro x y; cases x <;> cases y <;> simp [instBEqOption.beq, BEq.beq]
    rw [Array.all_eq_true]
    simp only [Array.size_ofFn, Array.getElem_ofFn, hbeqOpt]
    have hpref_le_dom : s.prefixWidth config.foldArities.length ≤ config.logLength := by
      have := NeZero.pos s.logInvRate
      rw [← hdom]; unfold FoldSchedule.logDomain FoldSchedule.logDimension; rw [hnum]; omega
    have hqlt_fn : ∀ m : Fin config.queryCount,
        bitsToNat (queries m) / 2 ^ s.prefixWidth config.foldArities.length <
          (folds.getD config.foldArities.length #[]).size := fun m => by
      rw [hTermSize, AdditiveFri.Config.logTerminalLength, ← toFoldSchedule_prefixWidth_last]
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        Nat.sub_add_cancel hpref_le_dom]
      simpa only [hdom'] using bitsToNat_lt (queries m)
    have hfold_at : ∀ m : Fin config.queryCount,
        (folds.getD config.foldArities.length #[])[
          bitsToNat (queries m) / 2 ^ s.prefixWidth config.foldArities.length]'(hqlt_fn m) =
        w (Fin.last s.numBlocks)
          (domainPoint gaoMateerBasisFn (s.prefixWidth config.foldArities.length)
            (queries m)) := fun m => by
      rw [domainPoint_gaoMateer_eq hrate (s.prefixWidth config.foldArities.length)
        (by have := NeZero.pos s.logInvRate; unfold FoldSchedule.logDimension; rw [hnum]; omega)
        (queries m)]
      have hidx_lt : bitsToNat (queries m) / 2 ^ s.prefixWidth config.foldArities.length <
          2 ^ (config.logLength -
            (toFoldSchedule config).prefixWidth (Fin.last config.foldArities.length).val) := by
        rw [hTermLenEq, ← hTermSize]; exact hqlt_fn m
      have hf := hAgree.fold_eq (Fin.last config.foldArities.length) ⟨_, hidx_lt⟩
      dsimp only at hf
      simp only [Fin.val_last] at hf
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hqlt_fn m),
        Option.getD_some] at hf
      have hlen_eq : s.logDimension + s.logInvRate - s.prefixWidth config.foldArities.length =
          config.logLength - (toFoldSchedule config).prefixWidth config.foldArities.length :=
        congrArg (· - _) hdom
      rw [hlen_eq]; exact hf.symm
    constructor
    · intro h m
      have hm := h m.val m.isLt
      have hq := expectedQueryClaim_fst config w₀ w challenges queries
        config.foldArities.length le_rfl m
      rw [hq, Array.getElem?_eq_getElem (hqlt_fn m), Option.some.injEq] at hm
      exact hm.symm.trans (hfold_at m)
    · intro h i hi
      let m : Fin config.queryCount := ⟨i, hi⟩
      have hq := expectedQueryClaim_fst config w₀ w challenges queries
        config.foldArities.length le_rfl m
      rw [hq, Array.getElem?_eq_getElem (hqlt_fn m), Option.some.injEq]
      exact (hfold_at m).trans (h m).symm
  have hFoldLast : ∀ idx : Fin (2 ^ config.logTerminalLength),
      w (Fin.last s.numBlocks) (gaoMateerPoint config.logTerminalLength idx.val) =
        (folds.getD config.foldArities.length #[]).getD idx.val 0 := fun idx => by
    have h := hAgree.fold_eq (Fin.last config.foldArities.length)
      (Fin.cast (congrArg (2 ^ ·) hTermLenEq.symm) idx)
    change w (Fin.last config.foldArities.length)
        (gaoMateerPoint config.logTerminalLength idx.val) =
      (folds.getD config.foldArities.length #[]).getD idx.val 0
    have hTermLenEq' : config.logLength -
        (toFoldSchedule config).prefixWidth config.foldArities.length =
        config.logTerminalLength := by
      rw [toFoldSchedule_prefixWidth_last]; rfl
    simpa only [Fin.val_cast, Fin.val_last, hTermLenEq'] using h
  have hTermRep := terminalChecks_iff_terminalRepetitionDecision config hValid hDom folds w
    hFoldLast challenges c
  rw [hQueryIff]
  split_ifs with hEarly
  · have htermGet : folds.getInternal config.foldArities.length hTermIdx =
        folds.getD config.foldArities.length #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hTermIdx, Option.getD_some]; rfl
    simp only [Option.bind_some, htermGet, hTermSize, bne_self_eq_false, Bool.false_or]
    by_cases hLast : ∀ m : Fin config.queryCount,
        (expectedQueryClaim config w₀ w challenges queries config.foldArities.length le_rfl m).2 =
          w (Fin.last s.numBlocks)
            (domainPoint gaoMateerBasisFn (s.prefixWidth config.foldArities.length) (queries m))
    · rw [hTermClaimIff.mpr hLast, Bool.not_true]
      simp only [Bool.false_eq_true, ↓reduceIte, hTermRep]
      exact ⟨fun h => ⟨h, hEarly, hLast⟩, fun h => h.1⟩
    · have hFalse : ((Array.ofFn (expectedQueryClaim config w₀ w challenges queries
          config.foldArities.length le_rfl)).all fun a =>
            @BEq.beq (Option Ghash) (@instBEqOption Ghash instBEqOfDecidableEq)
              (folds.getD config.foldArities.length #[])[a.1]? (some a.2)) = false :=
        Bool.eq_false_iff.mpr fun h => hLast (hTermClaimIff.mp h)
      rw [hFalse, Bool.not_false]
      simp only [↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _ _; exact hLast
  · simp only [Option.bind_none, reduceCtorEq, false_iff, not_and]
    intro _ h _; exact absurd h hEarly

/-! ### Headline verifier-level equivalence -/

/-- **Verifier-level equivalence between the main opening protocol and the Rust array verifier**:
for any valid configuration `config` fitting in the GHASH domain, any well-sized `(input, messages)`
whose oracle view `(w₀, w)` agrees with `(input, messages.folds)` on the Gao–Mateer evaluation
domains, and any multiplier evaluator `evalMult` matching `foldCoeffs _ _ A 0`, the main
`BinaryBasefold.Scheduled` oracle verifier (`openingVerifier config`) accepts `arrayTranscript` if
and only if the Rust-matching array verifier (`Opening.verify`) accepts and returns `some c`. -/
theorem openingVerifier_verifyWith_eq_some_iff_verify (config : AdditiveFri.Config)
    [NeZero config.logInvRate] (hValid : config.IsValid) (hDom : FitsGhash config.logLength)
    (target : Ghash) (A : ℕ → Ghash) (evalMult : Array Ghash → Ghash)
    (hEvalMult : ∀ r : Fin (toFoldSchedule config).totalRounds → Ghash,
      evalMult (Array.ofFn r) = foldCoeffs (toFoldSchedule config).totalRounds r A 0)
    (input : Array Ghash) (messages : Opening.Messages Ghash)
    (hInputSize : input.size = 2 ^ config.logInputLength)
    (hRoundsSize : messages.rounds.size = config.challengeCount)
    (hFoldsMatch : config.foldedWordsMatch messages.folds = true)
    (w₀ : Ghash → Fin (2 ^ config.logBatchSize) → Ghash)
    (w : Fin (config.foldArities.length + 1) → Ghash → Ghash)
    (hAgree : OracleAgreesWithArrays config input messages.folds w₀ w)
    (challenges : Fin (toFoldSchedule config).totalRounds → Ghash) (c : Ghash)
    (queries : Fin config.queryCount → Fin (toFoldSchedule config).logDomain → Fin 2) :
    let tr := arrayTranscript config target messages.rounds challenges w c queries
    (openingVerifier config).verifyWith (target, A)
        (toView (openingProtocolSpec config) tr)
        (w₀, viewMessages (openingProtocolSpec config) tr) = some () ↔
      Opening.verify config gaoMateerTwiddle target evalMult input
        (Array.ofFn challenges) messages
        (Array.ofFn fun m => bitsToNat (queries m)) = some c := by
  intro tr
  have hve := (Choreo.oracleVerifier_verifyWith_eq (openingProtocol config) (target, A) w₀ tr).1
  rw [openingVerifier, hve]
  have hcond :
      ((if ((openingProtocol config (target, A)).eval w₀ tr).1.all VerifierCheck.holds then
          some ((openingProtocol config (target, A)).eval w₀ tr).2.1 else none) = some ()) ↔
      ((openingProtocol config (target, A)).eval w₀ tr).1.all VerifierCheck.holds = true := by
    cases ((openingProtocol config (target, A)).eval w₀ tr).1.all VerifierCheck.holds <;> simp
  rw [hcond, eval_openingProtocol_arrayTranscript]
  let w₀' : Ghash → Fin (2 ^ (toFoldSchedule config).logBatchSize) → Ghash := w₀
  let w' : Fin ((toFoldSchedule config).numBlocks + 1) → Ghash → Ghash := w
  have hcls := eval_scheduledClosingSteps gaoMateerBasisFn (toFoldSchedule config) A
    (runningClaim target messages.rounds challenges (toFoldSchedule config).totalRounds)
    challenges c (w₀', w') queries
  rw [show ((scheduledClosingSteps gaoMateerBasisFn (toFoldSchedule config) A
        (runningClaim target messages.rounds challenges (toFoldSchedule config).totalRounds,
          challenges, c)).eval (w₀, w) ⟨queries, ⟨⟩⟩).1.all VerifierCheck.holds = _ from
      congrArg (fun l => l.all VerifierCheck.holds) hcls]
  simp only [List.all_cons, List.all_append, Bool.and_eq_true, decide_eq_true_eq,
    List.all_flatMap, List.all_eq_true, List.mem_finRange, true_implies]
  have htot : (toFoldSchedule config).totalRounds = config.challengeCount :=
    toFoldSchedule_totalRounds hValid
  have hRun :
      runningClaim target messages.rounds challenges (toFoldSchedule config).totalRounds =
        CompressedSumcheck.finalClaim target
          (messages.rounds.toList.zip (Array.ofFn challenges).toList) :=
    runningClaim_eq_finalClaim target messages.rounds challenges (by rw [hRoundsSize, htot])
  have hRoundTarget :
      roundTarget target messages.rounds (Array.ofFn challenges) =
        some (runningClaim target messages.rounds challenges
          (toFoldSchedule config).totalRounds) := by
    unfold roundTarget
    have hsz : messages.rounds.size = (Array.ofFn challenges).size := by
      rw [Array.size_ofFn, htot, hRoundsSize]
    simp [hRun, hsz]
  have hFriIff := arrayVerify_eq_some_iff_scheduledChecks config hValid hDom input messages.folds
    hInputSize hFoldsMatch w₀' w' hAgree challenges c queries
  rw [openingVerify_eq_bind, hRoundTarget, Option.bind_some, hEvalMult challenges]
  constructor
  · rintro ⟨hClaim, hTerm, hQ⟩
    have hFri : AdditiveFri.verify config gaoMateerTwiddle input (Array.ofFn challenges)
        messages.folds (Array.ofFn fun m => bitsToNat (queries m)) = some c :=
      hFriIff.mpr ⟨List.all_eq_true.mpr hTerm, fun m => List.all_eq_true.mpr (hQ m)⟩
    rw [hFri, Option.bind_some, checkFinal_eq_some_iff]
    exact ⟨by rw [mul_comm]; exact hClaim.symm, rfl⟩
  · intro hAcc
    cases hFri : AdditiveFri.verify config gaoMateerTwiddle input (Array.ofFn challenges)
        messages.folds (Array.ofFn fun m => bitsToNat (queries m)) with
    | none => rw [hFri] at hAcc; cases hAcc
    | some val =>
      rw [hFri, Option.bind_some, checkFinal_eq_some_iff] at hAcc
      obtain ⟨hProd, rfl⟩ := hAcc
      obtain ⟨hTerm, hQ⟩ := hFriIff.mp hFri
      exact ⟨by rw [mul_comm]; exact hProd.symm, List.all_eq_true.mp hTerm,
        fun m => List.all_eq_true.mp (hQ m)⟩

end Binius.Binius64.Opening
